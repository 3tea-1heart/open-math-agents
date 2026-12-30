import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1` (A1H2.H3.H2 S0 Wave 9):
Proves `False` unconditionally on both regimes of `H1`:
(1) `ν(H[S0]) = 4` (`|M| = 4`, Exact Sharp Elimination via Ramsey `R(3,3)/R(4,3)`, `C_5 + K_1` structure, König-4, and 10-vertex `K_4`/`M_tri` case closure),
(2) Precolored-Disjoint-Family + Exact-Peel + Alon-Tarsi (`EE(A) ≠ EO(A)`) on `L(S0)`. -/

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

namespace E19TargetAS0Wave9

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


private lemma disj_of_not_meet {n : ℕ} {x y : Finset (Fin n)} (h : ¬ (x ∩ y).Nonempty) : Disjoint x y :=
  Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)

private lemma not_disj_of_meet {n : ℕ} {x y : Finset (Fin n)} (h : (x ∩ y).Nonempty) : ¬ Disjoint x y :=
  fun hd => h.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)

private lemma inter_nonempty_of_not_disj {n : ℕ} {x y : Finset (Fin n)} (h : ¬ Disjoint x y) :
    (x ∩ y).Nonempty := by
  by_contra hne
  exact h (disj_of_not_meet hne)

private lemma nodup_of_toFinset_card {α : Type*} [DecidableEq α] :
    ∀ (l : List α), l.toFinset.card = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    have hle := List.toFinset_card_le t
    by_cases ha : a ∈ t
    · have hsub : (a :: t).toFinset = t.toFinset := by
        ext x; simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun hx => hx.elim (fun h1 => h1 ▸ ha) id, Or.inr⟩
      rw [hsub] at h; simp only [List.length_cons] at h; omega
    · have ha' : a ∉ t.toFinset := by simpa using ha
      rw [List.toFinset_cons, Finset.card_insert_of_notMem ha', List.length_cons] at h
      exact List.nodup_cons.mpr ⟨ha, nodup_of_toFinset_card t (by omega)⟩

private theorem not_colK_of_union {n : ℕ} (hn : 0 < n)
    {S0 T R : Finset (Finset (Fin n))} {k : ℕ}
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hsub : S0 ⊆ T ∪ R) (hcol : ColK T k) (hle : k + R.card ≤ n) : False := by
  obtain ⟨c, hlt, hc⟩ := colK_of_le (colK_mono hsub (colK_union hcol (colK_of_card R))) hle
  apply hbad
  refine ⟨fun x => if h : x ∈ S0 then ⟨c x, hlt x h⟩ else ⟨0, hn⟩, fun x hx y hy hxy hmeet heq => ?_⟩
  dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
  exact hc x hx y hy hxy hmeet (by simpa using congrArg Fin.val heq)

private lemma capK_of_missing_clique' {n : ℕ} {S0 T W : Finset (Finset (Fin n))} {r r' : ℕ}
    (hcap : CapK S0 r) (hTS : T ⊆ S0) (hWS : W ⊆ S0) (hTW : Disjoint T W)
    (hWinter : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).Nonempty)
    (hmiss : ∀ x ∈ T, ∀ w ∈ W, (x ∩ w).Nonempty) (hle : r - W.card ≤ r') :
    CapK T r' := fun I hIT hIm => (capK_of_missing_clique hcap hTS hWS hTW hWinter hmiss I hIT hIm).trans hle

private lemma triple_swap12 {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, a, c} : Finset α) = {a, b, c} := Finset.insert_comm b a {c}

private lemma triple_swap23 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, c, b} : Finset α) = {a, b, c} := congrArg (insert a) (Finset.pair_comm c b)

private lemma triple_rot1 {α : Type*} [DecidableEq α] (a b c : α) :
    ({b, c, a} : Finset α) = {a, b, c} := by rw [triple_swap23, triple_swap12]

private lemma triple_rot2 {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, a, b} : Finset α) = {a, b, c} := by rw [triple_swap12, triple_swap23]

private lemma triple_rev {α : Type*} [DecidableEq α] (a b c : α) :
    ({c, b, a} : Finset α) = {a, b, c} := by rw [triple_swap23, triple_swap12, triple_swap23]

private lemma six_perm_p1 {α : Type*} [DecidableEq α] (x1 y1 x2 y2 w1 w2 : α) :
    ({y1, x1, x2, y2, w1, w2} : Finset α) = {x1, y1, x2, y2, w1, w2} :=
  Finset.insert_comm y1 x1 _

private lemma six_perm_p2 {α : Type*} [DecidableEq α] (x1 y1 x2 y2 w1 w2 : α) :
    ({x1, y1, y2, x2, w1, w2} : Finset α) = {x1, y1, x2, y2, w1, w2} :=
  congrArg (insert x1) (congrArg (insert y1) (Finset.insert_comm y2 x2 _))

private lemma six_perm_sw {α : Type*} [DecidableEq α] (x1 y1 x2 y2 w1 w2 : α) :
    ({x2, y2, x1, y1, w1, w2} : Finset α) = {x1, y1, x2, y2, w1, w2} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)

/-- **Dual Ramsey `R(4, 3) = 9`**: Any 9-vertex set `T` with `CapK T 2` (no 3-independent set)
contains a `K_4` (4 pairwise-disjoint blocks). -/
private lemma ramsey_4_3_clique {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : T.card = 9) (hcap : CapK T 2) :
    ∃ K ⊆ T, K.card = 4 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b := by
  classical
  let mdeg (u : Finset (Fin n)) : ℕ := ((T.erase u).filter fun v => (u ∩ v).Nonempty).card
  by_cases h4 : ∃ u ∈ T, 4 ≤ mdeg u
  · obtain ⟨u, huT, hu4⟩ := h4
    obtain ⟨K, hKN, hK4⟩ := Finset.exists_subset_card_eq hu4
    refine ⟨K, hKN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hK4, ?_⟩
    intro a ha b hb hab
    by_contra hnd
    have hmeet := inter_nonempty_of_not_disj hnd
    obtain ⟨haE, hmua⟩ := Finset.mem_filter.mp (hKN ha)
    obtain ⟨hbE, hmub⟩ := Finset.mem_filter.mp (hKN hb)
    have haT := (Finset.mem_erase.mp haE).2
    have hbT := (Finset.mem_erase.mp hbE).2
    have hau := (Finset.mem_erase.mp haE).1
    have hbu := (Finset.mem_erase.mp hbE).1
    have h3 : ({u, a, b} : Finset (Finset (Fin n))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hau.symm, hbu.symm]),
          Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    have hle := hcap {u, a, b} (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) (by
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hmua
      · exact hmub
      · rw [Finset.inter_comm]; exact hmua
      · exact (hxy rfl).elim
      · exact hmeet
      · rw [Finset.inter_comm]; exact hmub
      · rw [Finset.inter_comm]; exact hmeet
      · exact (hxy rfl).elim)
    omega
  · push Not at h4
    have hex_le2 : ∃ u ∈ T, mdeg u ≤ 2 := by
      by_contra hall3; push Not at hall3
      have hsum27 : ∑ u ∈ T, mdeg u = 27 := by
        calc ∑ u ∈ T, mdeg u = ∑ _u ∈ T, 3 := Finset.sum_congr rfl fun u hu => by
              have h1 := h4 u hu; have h2 := hall3 u hu; omega
          _ = T.card * 3 := by simp
          _ = 27 := by omega
      let Eord := (T ×ˢ T).filter fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty
      have hsum_eq : ∑ u ∈ T, mdeg u = Eord.card := by
        have hbi : Eord = T.biUnion (fun u => ((T.erase u).filter fun v => (u ∩ v).Nonempty).image fun v => (u, v)) := by
          ext p; simp only [Eord, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨⟨h1, h2⟩, hne, hm⟩; exact ⟨p.1, h1, p.2, ⟨⟨hne.symm, h2⟩, hm⟩, Prod.ext rfl rfl⟩
          · rintro ⟨u, hu, v, ⟨⟨hvu, hv⟩, hm⟩, rfl⟩; exact ⟨⟨hu, hv⟩, hvu.symm, hm⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ => (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
        · intro u _ v _ huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro p h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
          exact huv (Prod.mk.inj hEq).1.symm
      let P2 := Eord.image fun p => ({p.1, p.2} : Finset (Finset (Fin n)))
      have heven : Even Eord.card := by
        have h2 : Eord.card = 2 * P2.card := by
          have hfiber : ∀ e ∈ P2, (Eord.filter fun p => ({p.1, p.2} : Finset _) = e).card = 2 := by
            intro e he
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
            obtain ⟨habP, hne, hm⟩ := Finset.mem_filter.mp hab
            obtain ⟨haT, hbT⟩ := Finset.mem_product.mp habP
            have hset : Eord.filter (fun p => ({p.1, p.2} : Finset _) = {a, b}) = {(a, b), (b, a)} := by
              ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨hxy, hpeq⟩
                have hx : x = a ∨ x = b := by
                  have := Finset.mem_insert_self x {y}; rw [hpeq] at this; simpa using this
                have hy : y = a ∨ y = b := by
                  have : y ∈ ({x, y} : Finset _) := by simp
                  rw [hpeq] at this; simpa using this
                have hxy_ne := (Finset.mem_filter.mp hxy).2.1
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact (hxy_ne rfl).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
                · exact (hxy_ne rfl).elim
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨hab, rfl⟩
                · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbT, haT⟩, hne.symm, by rw [Finset.inter_comm]; exact hm⟩, Finset.pair_comm _ _⟩
            rw [hset, Finset.card_pair (fun h => hne (Prod.mk.inj h).1)]
          rw [Finset.card_eq_sum_card_image (fun p => ({p.1, p.2} : Finset _)) Eord]
          calc ∑ e ∈ P2, (Eord.filter fun p => ({p.1, p.2} : Finset _) = e).card
              = ∑ _e ∈ P2, 2 := Finset.sum_congr rfl hfiber
            _ = P2.card * 2 := by simp
            _ = 2 * P2.card := Nat.mul_comm _ _
        exact ⟨P2.card, by omega⟩
      rcases heven with ⟨k, hk⟩; omega
    obtain ⟨u, huT, hu2⟩ := hex_le2
    let D := (T.erase u).filter fun v => Disjoint u v
    have hD_card : 6 ≤ D.card := by
      have hpart : D.card + mdeg u = (T.erase u).card := by
        have hdisj : Disjoint D ((T.erase u).filter fun v => (u ∩ v).Nonempty) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact not_disj_of_meet (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hun : D ∪ ((T.erase u).filter fun v => (u ∩ v).Nonempty) = T.erase u := by
          ext v; simp only [D, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hv; by_cases hm : (u ∩ v).Nonempty
            · exact Or.inr ⟨hv, hm⟩
            · exact Or.inl ⟨hv, disj_of_not_meet hm⟩
        rw [← Finset.card_union_of_disjoint hdisj, hun]
      have her := Finset.card_erase_of_mem huT
      omega
    obtain ⟨D6, hD6sub, hD6c⟩ := Finset.exists_subset_card_eq hD_card
    have hD6T : D6 ⊆ T := hD6sub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
    have hnot_tf : ¬ TriFree D6 := by
      intro htf
      obtain ⟨I, hIsub, hI3, hImeet⟩ := ramsey_3_3_indep (le_of_eq hD6c.symm) htf
      have := hcap I (hIsub.trans hD6T) hImeet
      omega
    unfold TriFree at hnot_tf; push Not at hnot_tf
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hdxy, hdxz, hdyz⟩ := hnot_tf
    have hux : u ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp (hD6sub hx)).1).1.symm
    have huy : u ≠ y := (Finset.mem_erase.mp (Finset.mem_filter.mp (hD6sub hy)).1).1.symm
    have huz : u ≠ z := (Finset.mem_erase.mp (Finset.mem_filter.mp (hD6sub hz)).1).1.symm
    have hdux : Disjoint u x := (Finset.mem_filter.mp (hD6sub hx)).2
    have hduy : Disjoint u y := (Finset.mem_filter.mp (hD6sub hy)).2
    have hduz : Disjoint u z := (Finset.mem_filter.mp (hD6sub hz)).2
    refine ⟨{u, x, y, z}, ?_, ?_, ?_⟩
    · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact huT
      · exact hD6T hx
      · exact hD6T hy
      · exact hD6T hz
    · rw [Finset.card_insert_of_notMem (by simp [hux, huy, huz]),
          Finset.card_insert_of_notMem (by simp [hxy, hxz]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hdux
      · exact hduy
      · exact hduz
      · exact hdux.symm
      · exact (hab rfl).elim
      · exact hdxy
      · exact hdxz
      · exact hduy.symm
      · exact hdxy.symm
      · exact (hab rfl).elim
      · exact hdyz
      · exact hduz.symm
      · exact hdxz.symm
      · exact hdyz.symm
      · exact (hab rfl).elim

/-- **5-vertex `C_5` structure lemma**: If `|R| = 5`, `CapK R 2`, and `¬ ColK R 2`, then
(1) `R` is triangle-free in `H` (`TriFree R`), and
(2) for EVERY `v ∈ R`, `R.erase v` partitions into TWO disjoint pairs `{a, b}` and `{c, d}` (so `ColK (R.erase v) 2`). -/
private lemma struct_5_alpha2_not_col2 {n : ℕ} {R : Finset (Finset (Fin n))}
    (hcard : R.card = 5) (hcap : CapK R 2) (hnc : ¬ ColK R 2) :
    TriFree R ∧
    ∀ v ∈ R, ∃ a b c d : Finset (Fin n),
      R.erase v = {a, b, c, d} ∧ Disjoint a b ∧ Disjoint c d := by
  classical
  have htf : TriFree R := by
    intro x hx y hy z hz hxy hxz hyz hdxy hdxz hdyz
    let K3 : Finset (Finset (Fin n)) := {x, y, z}
    have hK3sub : K3 ⊆ R := by
      intro v hv; simp only [K3, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hK3c : K3.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
          Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hR2c : (R \ K3).card = 2 := by rw [Finset.card_sdiff_of_subset hK3sub, hcard, hK3c]
    obtain ⟨w, z0, hwz, hR2eq⟩ := Finset.card_eq_two.mp hR2c
    have hwR : w ∈ R := (Finset.mem_sdiff.mp (hR2eq ▸ Finset.mem_insert_self w {z0})).1
    have hz0R : z0 ∈ R := (Finset.mem_sdiff.mp (hR2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z0))).1
    have hwK3 : w ∉ K3 := (Finset.mem_sdiff.mp (hR2eq ▸ Finset.mem_insert_self w {z0})).2
    have hz0K3 : z0 ∉ K3 := (Finset.mem_sdiff.mp (hR2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z0))).2
    by_cases hdwz : Disjoint w z0
    · apply hnc
      have hun : K3 ∪ ({w, z0} : Finset _) = R := by rw [← hR2eq, Finset.union_sdiff_of_subset hK3sub]
      rw [← hun]; exact colK_union (colK_of_triple hdxy hdxz hdyz) (colK_of_pair hdwz)
    · have hmwz := inter_nonempty_of_not_disj hdwz
      have hhit : ∀ t ∈ K3, Disjoint t w ∨ Disjoint t z0 := by
        intro t ht
        by_contra hboth; push Not at hboth
        have hmtw := inter_nonempty_of_not_disj hboth.1
        have hmtz := inter_nonempty_of_not_disj hboth.2
        have htw : t ≠ w := fun h => hwK3 (h ▸ ht)
        have htz : t ≠ z0 := fun h => hz0K3 (h ▸ ht)
        have h3c : ({t, w, z0} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [htw, htz]),
              Finset.card_insert_of_notMem (by simp [hwz]), Finset.card_singleton]
        have hle := hcap {t, w, z0} (by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl; exact hK3sub ht; exact hwR; exact hz0R) (by
          intro a ha b hb hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          · exact (hab rfl).elim
          · exact hmtw
          · exact hmtz
          · rw [Finset.inter_comm]; exact hmtw
          · exact (hab rfl).elim
          · exact hmwz
          · rw [Finset.inter_comm]; exact hmtz
          · rw [Finset.inter_comm]; exact hmwz
          · exact (hab rfl).elim)
        omega
      let Fw := K3.filter fun t => Disjoint t w
      let Fz := K3.filter fun t => Disjoint t z0
      have hK3_sub_un : K3 ⊆ Fw ∪ Fz := fun t ht => by
        rcases hhit t ht with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h2⟩)
      have hsum3 : 3 ≤ Fw.card + Fz.card := by
        have h1 := Finset.card_le_card hK3_sub_un
        have h2 := Finset.card_union_le Fw Fz
        omega
      have hK3_disj : ∀ a ∈ K3, ∀ b ∈ K3, a ≠ b → Disjoint a b := by
        intro a ha b hb hab
        simp only [K3, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hdxy
        · exact hdxz
        · exact hdxy.symm
        · exact (hab rfl).elim
        · exact hdyz
        · exact hdxz.symm
        · exact hdyz.symm
        · exact (hab rfl).elim
      have hpair2 : ∀ (u v : Finset (Fin n)), ({u, v} : Finset _) = {w, z0} →
          2 ≤ (K3.filter fun t => Disjoint t u).card → False := by
        intro u v huv h2
        obtain ⟨P, hPsub, hPc⟩ := Finset.exists_subset_card_eq h2
        obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp hPc
        have hpF := hPsub (hPeq ▸ Finset.mem_insert_self p {q})
        have hqF := hPsub (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
        have hpK := (Finset.mem_filter.mp hpF).1
        have hqK := (Finset.mem_filter.mp hqF).1
        have hpu := (Finset.mem_filter.mp hpF).2
        have hqu := (Finset.mem_filter.mp hqF).2
        have hP_K3 : P ⊆ K3 := hPsub.trans (Finset.filter_subset _ _)
        have hrem1 : (K3 \ P).card = 1 := by rw [Finset.card_sdiff_of_subset hP_K3, hK3c, hPc]
        obtain ⟨r, hreq⟩ := Finset.card_eq_one.mp hrem1
        have hrK : r ∈ K3 := (Finset.mem_sdiff.mp (hreq ▸ Finset.mem_singleton_self r)).1
        have hrnotP : r ∉ P := (Finset.mem_sdiff.mp (hreq ▸ Finset.mem_singleton_self r)).2
        have hpr : p ≠ r := fun h => hrnotP (hPeq ▸ (h ▸ Finset.mem_insert_self p {q}))
        have hqr : q ≠ r := fun h => hrnotP (hPeq ▸ (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
        have hru_or_v : Disjoint r u ∨ Disjoint r v := by
          have h1 := hhit r hrK
          have hw_in : w ∈ ({u, v} : Finset _) := huv.symm ▸ Finset.mem_insert_self w {z0}
          have hz_in : z0 ∈ ({u, v} : Finset _) := huv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z0)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in hz_in
          rcases h1 with hrw | hrz
          · rcases hw_in with rfl | rfl; exact Or.inl hrw; exact Or.inr hrw
          · rcases hz_in with rfl | rfl; exact Or.inl hrz; exact Or.inr hrz
        have hReq : R = {p, q, r, u, v} := by
          have hun : K3 ∪ {w, z0} = R := by rw [← hR2eq, Finset.union_sdiff_of_subset hK3sub]
          have hK3_eq : K3 = {p, q, r} := by
            have h := Finset.union_sdiff_of_subset hP_K3; rw [hreq, hPeq] at h
            rw [← h]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ((rfl | rfl) | rfl) <;> simp
            · rintro (rfl | rfl | rfl) <;> simp
          rw [← hun, hK3_eq, ← huv]
          ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ((rfl | rfl | rfl) | (rfl | rfl)) <;> simp
          · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
        apply hnc
        rcases hru_or_v with hru | hrv
        · have hsub : R ⊆ {p, q, r, u} ∪ {v} := by
            rw [hReq]; intro a ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
            rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp
          exact colK_mono hsub (colK_union (colK_of_quad (hK3_disj p hpK q hqK hpq) (hK3_disj p hpK r hrK hpr) hpu (hK3_disj q hqK r hrK hqr) hqu hru) (colK_singleton v))
        · have hsub : R ⊆ {p, q, u} ∪ {r, v} := by
            rw [hReq]; intro a ha; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
            rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp
          exact colK_mono hsub (colK_union (colK_of_triple (hK3_disj p hpK q hqK hpq) hpu hqu) (colK_of_pair hrv))
      by_cases hw2 : 2 ≤ Fw.card
      · exact hpair2 w z0 rfl hw2
      · exact hpair2 z0 w (Finset.pair_comm _ _) (by change 2 ≤ Fz.card; omega)
  refine ⟨htf, ?_⟩
  intro v hv
  let Mv := (R.erase v).filter fun x => (v ∩ x).Nonempty
  let Dv := (R.erase v).filter fun x => Disjoint v x
  have hMv_disj : ∀ a ∈ Mv, ∀ b ∈ Mv, a ≠ b → Disjoint a b := by
    intro a ha b hb hab
    by_contra hnd
    have hmab := inter_nonempty_of_not_disj hnd
    obtain ⟨haE, hmva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbE, hmvb⟩ := Finset.mem_filter.mp hb
    have h3c : ({v, a, b} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [(Finset.mem_erase.mp haE).1.symm, (Finset.mem_erase.mp hbE).1.symm]),
          Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    have hle := hcap {v, a, b} (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exact hv; exact (Finset.mem_erase.mp haE).2; exact (Finset.mem_erase.mp hbE).2) (by
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hmva
      · exact hmvb
      · rw [Finset.inter_comm]; exact hmva
      · exact (hxy rfl).elim
      · exact hmab
      · rw [Finset.inter_comm]; exact hmvb
      · rw [Finset.inter_comm]; exact hmab
      · exact (hxy rfl).elim)
    omega
  have hMv_le2 : Mv.card ≤ 2 := by
    by_contra h3; push Not at h3
    obtain ⟨T3, hT3sub, hT3c⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ Mv.card)
    obtain ⟨a, b, c, hab, hac, hbc, hT3eq⟩ := Finset.card_eq_three.mp hT3c
    have ha := hT3sub (hT3eq ▸ Finset.mem_insert_self a {b, c})
    have hb := hT3sub (hT3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))
    have hc := hT3sub (hT3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
    exact htf a (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
      b (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2
      c (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).2
      hab hac hbc (hMv_disj a ha b hb hab) (hMv_disj a ha c hc hac) (hMv_disj b hb c hc hbc)
  have hDv_le2 : Dv.card ≤ 2 := by
    by_contra h3; push Not at h3
    obtain ⟨T3, hT3sub, hT3c⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ Dv.card)
    have hnot_meet : ¬ (∀ a ∈ T3, ∀ b ∈ T3, a ≠ b → (a ∩ b).Nonempty) := by
      intro hm
      have hle := hcap T3 (hT3sub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))) hm
      omega
    push Not at hnot_meet
    obtain ⟨a, ha, b, hb, hab, hnm⟩ := hnot_meet
    have haD := hT3sub ha; have hbD := hT3sub hb
    exact htf v hv a (Finset.mem_erase.mp (Finset.mem_filter.mp haD).1).2
      b (Finset.mem_erase.mp (Finset.mem_filter.mp hbD).1).2
      (Finset.mem_erase.mp (Finset.mem_filter.mp haD).1).1.symm
      (Finset.mem_erase.mp (Finset.mem_filter.mp hbD).1).1.symm
      hab (Finset.mem_filter.mp haD).2 (Finset.mem_filter.mp hbD).2 (Finset.disjoint_iff_inter_eq_empty.mpr hnm)
  have hpart : Mv ∪ Dv = R.erase v := by
    ext x; simp only [Mv, Dv, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; by_cases hm : (v ∩ x).Nonempty
      · exact Or.inl ⟨hx, hm⟩
      · exact Or.inr ⟨hx, disj_of_not_meet hm⟩
  have hMD_disj : Disjoint Mv Dv := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact not_disj_of_meet (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsum4 : Mv.card + Dv.card = 4 := by
    rw [← Finset.card_union_of_disjoint hMD_disj, hpart, Finset.card_erase_of_mem hv, hcard]
  have hMv2 : Mv.card = 2 := by omega
  have hDv2 : Dv.card = 2 := by omega
  obtain ⟨y1, y2, hy12, hMveq⟩ := Finset.card_eq_two.mp hMv2
  obtain ⟨u1, u2, hu12, hDveq⟩ := Finset.card_eq_two.mp hDv2
  have hy1M : y1 ∈ Mv := hMveq ▸ Finset.mem_insert_self y1 {y2}
  have hy2M : y2 ∈ Mv := hMveq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y2)
  have hu1D : u1 ∈ Dv := hDveq ▸ Finset.mem_insert_self u1 {u2}
  have hu2D : u2 ∈ Dv := hDveq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u2)
  have hy1R : y1 ∈ R := (Finset.mem_erase.mp (Finset.mem_filter.mp hy1M).1).2
  have hy2R : y2 ∈ R := (Finset.mem_erase.mp (Finset.mem_filter.mp hy2M).1).2
  have hu1R : u1 ∈ R := (Finset.mem_erase.mp (Finset.mem_filter.mp hu1D).1).2
  have hu2R : u2 ∈ R := (Finset.mem_erase.mp (Finset.mem_filter.mp hu2D).1).2
  have hdy12 : Disjoint y1 y2 := hMv_disj y1 hy1M y2 hy2M hy12
  have hmu12 : (u1 ∩ u2).Nonempty := inter_nonempty_of_not_disj fun hd =>
    htf v hv u1 hu1R u2 hu2R
      (Finset.mem_erase.mp (Finset.mem_filter.mp hu1D).1).1.symm
      (Finset.mem_erase.mp (Finset.mem_filter.mp hu2D).1).1.symm
      hu12 (Finset.mem_filter.mp hu1D).2 (Finset.mem_filter.mp hu2D).2 hd
  have hhit_u : ∀ y ∈ Mv, Disjoint y u1 ∨ Disjoint y u2 := by
    intro y hyM
    by_contra hboth; push Not at hboth
    have hmy1 := inter_nonempty_of_not_disj hboth.1
    have hmy2 := inter_nonempty_of_not_disj hboth.2
    have hyu1 : y ≠ u1 := fun h => Finset.disjoint_left.mp hMD_disj hyM (h ▸ hu1D)
    have hyu2 : y ≠ u2 := fun h => Finset.disjoint_left.mp hMD_disj hyM (h ▸ hu2D)
    have h3c : ({y, u1, u2} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hyu1, hyu2]),
          Finset.card_insert_of_notMem (by simp [hu12]), Finset.card_singleton]
    have hle := hcap {y, u1, u2} (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hyM).1).2
      · exact hu1R
      · exact hu2R) (by
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hmy1
      · exact hmy2
      · rw [Finset.inter_comm]; exact hmy1
      · exact (hab rfl).elim
      · exact hmu12
      · rw [Finset.inter_comm]; exact hmy2
      · rw [Finset.inter_comm]; exact hmu12
      · exact (hab rfl).elim)
    omega
  have hRev : R.erase v = {y1, u1, y2, u2} := by
    rw [← hpart, hMveq, hDveq]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hRev' : R.erase v = {y1, u2, y2, u1} := by
    rw [← hpart, hMveq, hDveq]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hy1u1_ne : y1 ≠ u1 := fun h => Finset.disjoint_left.mp hMD_disj hy1M (h ▸ hu1D)
  have hy2u1_ne : y2 ≠ u1 := fun h => Finset.disjoint_left.mp hMD_disj hy2M (h ▸ hu1D)
  have hy1u2_ne : y1 ≠ u2 := fun h => Finset.disjoint_left.mp hMD_disj hy1M (h ▸ hu2D)
  have hy2u2_ne : y2 ≠ u2 := fun h => Finset.disjoint_left.mp hMD_disj hy2M (h ▸ hu2D)
  rcases hhit_u y1 hy1M with hd11 | hd12 <;> rcases hhit_u y2 hy2M with hd21 | hd22
  · exact (htf u1 hu1R y1 hy1R y2 hy2R hy1u1_ne.symm hy2u1_ne.symm hy12 hd11.symm hd21.symm hdy12).elim
  · exact ⟨y1, u1, y2, u2, hRev, hd11, hd22⟩
  · exact ⟨y1, u2, y2, u1, hRev', hd12, hd21⟩
  · exact (htf u2 hu2R y1 hy1R y2 hy2R hy1u2_ne.symm hy2u2_ne.symm hy12 hd12.symm hd22.symm hdy12).elim

/-- Any block `x ∉ R` whose insertion into a `TriFree` 5-set `R` preserves `CapK · 2` is disjoint from `≥ 3` elements of `R`. -/
private lemma card_disj_ge3_of_triFree5 {n : ℕ} {R : Finset (Finset (Fin n))} {x : Finset (Fin n)}
    (hcard : R.card = 5) (htf : TriFree R) (hxR : x ∉ R)
    (hcap : CapK (insert x R) 2) :
    3 ≤ (R.filter fun y => Disjoint x y).card := by
  classical
  let M := R.filter fun y => (x ∩ y).Nonempty
  let D := R.filter fun y => Disjoint x y
  have hpart : M.card + D.card = 5 := by
    have hdisj : Disjoint M D := by
      rw [Finset.disjoint_left]; intro y h1 h2
      exact not_disj_of_meet (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun : M ∪ D = R := by
      ext y; simp only [M, D, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hy; by_cases hm : (x ∩ y).Nonempty
        · exact Or.inl ⟨hy, hm⟩
        · exact Or.inr ⟨hy, disj_of_not_meet hm⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun, hcard]
  have hM_le2 : M.card ≤ 2 := by
    by_contra h3; push Not at h3
    obtain ⟨T3, hT3sub, hT3c⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ M.card)
    obtain ⟨a, b, c, hab, hac, hbc, hT3eq⟩ := Finset.card_eq_three.mp hT3c
    have haM := hT3sub (hT3eq ▸ Finset.mem_insert_self a {b, c})
    have hbM := hT3sub (hT3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))
    have hcM := hT3sub (hT3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
    have hdisjM : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → Disjoint u v := by
      intro u hu v hv huv
      by_contra hnd
      have hmuv := inter_nonempty_of_not_disj hnd
      have huR := (Finset.mem_filter.mp hu).1
      have hvR := (Finset.mem_filter.mp hv).1
      have hxu : x ≠ u := fun h => hxR (h ▸ huR)
      have hxv : x ≠ v := fun h => hxR (h ▸ hvR)
      have h3c : ({x, u, v} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxu, hxv]),
            Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
      have hle := hcap {x, u, v} (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ R
        · exact Finset.mem_insert_of_mem huR
        · exact Finset.mem_insert_of_mem hvR) (by
        intro p hp q hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact (hpq rfl).elim
        · exact (Finset.mem_filter.mp hu).2
        · exact (Finset.mem_filter.mp hv).2
        · rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hu).2
        · exact (hpq rfl).elim
        · exact hmuv
        · rw [Finset.inter_comm]; exact (Finset.mem_filter.mp hv).2
        · rw [Finset.inter_comm]; exact hmuv
        · exact (hpq rfl).elim)
      omega
    exact htf a (Finset.mem_filter.mp haM).1 b (Finset.mem_filter.mp hbM).1 c (Finset.mem_filter.mp hcM).1
      hab hac hbc (hdisjM a haM b hbM hab) (hdisjM a haM c hcM hac) (hdisjM b hbM c hcM hbc)
  change 3 ≤ D.card; omega

/-- Given `{a, b, c, d}` (`Disjoint a b`, `Disjoint c d`), if `x` is disjoint from `≥ 3` elements of `{a, b, c, d}`,
then `ColK {x, a, b, c, d} 2`! -/
private lemma colK_5_of_two_pairs_and_deg3 {n : ℕ} {a b c d x : Finset (Fin n)}
    (hdab : Disjoint a b) (hdcd : Disjoint c d)
    (hdeg3 : 3 ≤ (({a, b, c, d} : Finset (Finset (Fin n))).filter fun y => Disjoint x y).card) :
    ColK ({x, a, b, c, d} : Finset (Finset (Fin n))) 2 := by
  classical
  let F := ({a, b, c, d} : Finset (Finset (Fin n))).filter fun y => Disjoint x y
  have hF3 : 3 ≤ F.card := hdeg3
  by_cases h1 : a ∈ F ∧ b ∈ F
  · have hsub : ({x, a, b, c, d} : Finset _) ⊆ {x, a, b} ∪ {c, d} := by
      intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp h1.2).2 hdab) (colK_of_pair hdcd))
  · by_cases h2 : c ∈ F ∧ d ∈ F
    · have hsub : ({x, a, b, c, d} : Finset _) ⊆ {x, c, d} ∪ {a, b} := by
        intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple (Finset.mem_filter.mp h2.1).2 (Finset.mem_filter.mp h2.2).2 hdcd) (colK_of_pair hdab))
    · exfalso
      have hFsub : F ⊆ {a, b, c, d} := Finset.filter_subset _ _
      have hnot1 : a ∉ F ∨ b ∉ F := not_and_or.mp h1
      have hnot2 : c ∉ F ∨ d ∉ F := not_and_or.mp h2
      rcases hnot1 with hna | hnb <;> rcases hnot2 with hnc | hnd
      · have hsub : F ⊆ {b, d} := by
          intro z hz; have hz4 := hFsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl; exact (hna hz).elim; exact Or.inl rfl; exact (hnc hz).elim; exact Or.inr rfl
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      · have hsub : F ⊆ {b, c} := by
          intro z hz; have hz4 := hFsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl; exact (hna hz).elim; exact Or.inl rfl; exact Or.inr rfl; exact (hnd hz).elim
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      · have hsub : F ⊆ {a, d} := by
          intro z hz; have hz4 := hFsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact (hnb hz).elim; exact (hnc hz).elim; exact Or.inr rfl
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
      · have hsub : F ⊆ {a, c} := by
          intro z hz; have hz4 := hFsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact (hnb hz).elim; exact Or.inr rfl; exact (hnd hz).elim
        have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega

/-- **Lemma 8-2 (`colK_8_of_alpha_le_2`)**: Any 8-vertex `T` with `CapK T 2` is 3-colorable (`ColK T 3`). -/
private lemma colK_8_of_alpha_le_2 {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : T.card = 8) (hcap : CapK T 2) : ColK T 3 := by
  classical
  obtain ⟨S6, hS6sub, hS6c⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ T.card)
  have hnot_tf : ¬ TriFree S6 := by
    intro htf
    obtain ⟨I, hIsub, hI3, hIm⟩ := ramsey_3_3_indep (le_of_eq hS6c.symm) htf
    have := hcap I (hIsub.trans hS6sub) hIm; omega
  unfold TriFree at hnot_tf; push Not at hnot_tf
  obtain ⟨a, ha6, b, hb6, c, hc6, hab, hac, hbc, hdab, hdac, hdbc⟩ := hnot_tf
  let K3 : Finset (Finset (Fin n)) := {a, b, c}
  have hK3sub : K3 ⊆ T := by
    intro z hz; simp only [K3, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl; exact hS6sub ha6; exact hS6sub hb6; exact hS6sub hc6
  have hK3c : K3.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  let R := T \ K3
  have hRc : R.card = 5 := by rw [Finset.card_sdiff_of_subset hK3sub, hcard, hK3c]
  by_cases hR2 : ColK R 2
  · rw [← Finset.union_sdiff_of_subset hK3sub]
    exact colK_union (colK_of_triple hdab hdac hdbc) hR2
  · have hRcap : CapK R 2 := fun I hI => hcap I (hI.trans Finset.sdiff_subset)
    obtain ⟨hRtf, hRer⟩ := struct_5_alpha2_not_col2 hRc hRcap hR2
    have hda : 3 ≤ (R.filter fun y => Disjoint a y).card :=
      card_disj_ge3_of_triFree5 hRc hRtf (by simp [R, K3])
        (fun I hI => hcap I (hI.trans (Finset.insert_subset (hS6sub ha6) Finset.sdiff_subset)))
    have hdb : 3 ≤ (R.filter fun y => Disjoint b y).card :=
      card_disj_ge3_of_triFree5 hRc hRtf (by simp [R, K3])
        (fun I hI => hcap I (hI.trans (Finset.insert_subset (hS6sub hb6) Finset.sdiff_subset)))
    have hdc : 3 ≤ (R.filter fun y => Disjoint c y).card :=
      card_disj_ge3_of_triFree5 hRc hRtf (by simp [R, K3])
        (fun I hI => hcap I (hI.trans (Finset.insert_subset (hS6sub hc6) Finset.sdiff_subset)))
    have hab_meet : ((R.filter fun y => Disjoint a y) ∩ (R.filter fun y => Disjoint b y)).Nonempty := by
      apply Finset.card_pos.mp
      have hu := Finset.card_union_add_card_inter (R.filter fun y => Disjoint a y) (R.filter fun y => Disjoint b y)
      have hle : ((R.filter fun y => Disjoint a y) ∪ (R.filter fun y => Disjoint b y)).card ≤ R.card :=
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      omega
    obtain ⟨v, hv⟩ := hab_meet
    obtain ⟨hva, hvb⟩ := Finset.mem_inter.mp hv
    have hvR : v ∈ R := (Finset.mem_filter.mp hva).1
    have hdav : Disjoint a v := (Finset.mem_filter.mp hva).2
    have hdbv : Disjoint b v := (Finset.mem_filter.mp hvb).2
    obtain ⟨p, q, r, s, hRveq, hdpq, hdrs⟩ := hRer v hvR
    by_cases hdcv : Disjoint c v
    · have hsub : T ⊆ {a, b, c, v} ∪ ({p, q} ∪ {r, s}) := by
        intro z hz
        by_cases hzK : z ∈ K3
        · simp only [K3, Finset.mem_insert, Finset.mem_singleton] at hzK
          rcases hzK with rfl | rfl | rfl <;> simp
        · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hz, hzK⟩
          by_cases hzv : z = v
          · subst hzv; simp
          · have hze : z ∈ ({p, q, r, s} : Finset _) := hRveq ▸ Finset.mem_erase.mpr ⟨hzv, hzR⟩
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hze ⊢
            rcases hze with rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_quad hdab hdac hdav hdbc hdbv hdcv)
        (colK_union (colK_of_pair hdpq) (colK_of_pair hdrs)))
    · have hdc4 : 3 ≤ (({p, q, r, s} : Finset _).filter fun y => Disjoint c y).card := by
        have hsub : (R.filter fun y => Disjoint c y) ⊆ (R.erase v).filter fun y => Disjoint c y := by
          intro y hy; obtain ⟨hyR, hdcy⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hdcv (h ▸ hdcy), hyR⟩, hdcy⟩
        rw [← hRveq]; exact hdc.trans (Finset.card_le_card hsub)
      have hcol2 := colK_5_of_two_pairs_and_deg3 hdpq hdrs hdc4
      have hsub : T ⊆ {a, b, v} ∪ {c, p, q, r, s} := by
        intro z hz
        by_cases hzK : z ∈ K3
        · simp only [K3, Finset.mem_insert, Finset.mem_singleton] at hzK
          rcases hzK with rfl | rfl | rfl <;> simp
        · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hz, hzK⟩
          by_cases hzv : z = v
          · subst hzv; simp
          · have hze : z ∈ ({p, q, r, s} : Finset _) := hRveq ▸ Finset.mem_erase.mpr ⟨hzv, hzR⟩
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hze ⊢
            rcases hze with rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple hdab hdav hdbv) hcol2)

/-- **Lemma 9-2 (`colK_9_of_alpha_le_2`)**: Any 9-vertex `T` with `CapK T 2` is 3-colorable (`ColK T 3`). -/
private lemma colK_9_of_alpha_le_2 {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : T.card = 9) (hcap : CapK T 2) : ColK T 3 := by
  classical
  obtain ⟨K4, hK4sub, hK4c, hK4d⟩ := ramsey_4_3_clique hcard hcap
  let R := T \ K4
  have hRc : R.card = 5 := by rw [Finset.card_sdiff_of_subset hK4sub, hcard, hK4c]
  by_cases hR2 : ColK R 2
  · rw [← Finset.union_sdiff_of_subset hK4sub]
    exact colK_union (colK_of_pairwise_disj hK4d) hR2
  · have hRcap : CapK R 2 := fun I hI => hcap I (hI.trans Finset.sdiff_subset)
    obtain ⟨hRtf, hRer⟩ := struct_5_alpha2_not_col2 hRc hRcap hR2
    have hdegK : ∀ x ∈ K4, 3 ≤ (R.filter fun y => Disjoint x y).card := fun x hx =>
      card_disj_ge3_of_triFree5 hRc hRtf (fun h => (Finset.mem_sdiff.mp h).2 hx)
        (fun I hI => hcap I (hI.trans (Finset.insert_subset (hK4sub hx) Finset.sdiff_subset)))
    have hsum12 : 12 ≤ ∑ x ∈ K4, (R.filter fun y => Disjoint x y).card := by
      calc 12 = ∑ _x ∈ K4, 3 := by simp [hK4c]
        _ ≤ ∑ x ∈ K4, (R.filter fun y => Disjoint x y).card := Finset.sum_le_sum fun x hx => hdegK x hx
    have hswap : ∑ x ∈ K4, (R.filter fun y => Disjoint x y).card =
        ∑ y ∈ R, (K4.filter fun x => Disjoint x y).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hex_v : ∃ v ∈ R, 3 ≤ (K4.filter fun x => Disjoint x v).card := by
      by_contra hall; push Not at hall
      have hle10 : ∑ y ∈ R, (K4.filter fun x => Disjoint x y).card ≤ 10 := by
        calc ∑ y ∈ R, (K4.filter fun x => Disjoint x y).card
            ≤ ∑ _y ∈ R, 2 := Finset.sum_le_sum fun y hy => by have := hall y hy; omega
          _ = 10 := by simp [hRc]
      omega
    obtain ⟨v, hvR, hv3⟩ := hex_v
    obtain ⟨p, q, r, s, hRveq, hdpq, hdrs⟩ := hRer v hvR
    by_cases hv4 : (K4.filter fun x => Disjoint x v).card = 4
    · have hKv : ∀ x ∈ K4, Disjoint x v := fun x hx => by
        have heq : K4.filter (fun x => Disjoint x v) = K4 :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hx' : x ∈ K4.filter (fun x => Disjoint x v) := by rw [heq]; exact hx
        exact (Finset.mem_filter.mp hx').2
      have hK5d : ∀ x ∈ insert v K4, ∀ y ∈ insert v K4, x ≠ y → Disjoint x y := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact (hKv y hy').symm
        · exact hKv x hx'
        · exact hK4d x hx' y hy' hxy
      have hsub : T ⊆ insert v K4 ∪ ({p, q} ∪ {r, s}) := by
        intro z hz
        by_cases hzK : z ∈ K4
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hzK)
        · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hz, hzK⟩
          by_cases hzv : z = v
          · rw [hzv]; exact Finset.mem_union_left _ (Finset.mem_insert_self v K4)
          · have hze : z ∈ ({p, q, r, s} : Finset _) := hRveq ▸ Finset.mem_erase.mpr ⟨hzv, hzR⟩
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hze ⊢
            rcases hze with rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_pairwise_disj hK5d)
        (colK_union (colK_of_pair hdpq) (colK_of_pair hdrs)))
    · have hrem1 : (K4 \ (K4.filter fun x => Disjoint x v)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hK4c]
        have hle4 : (K4.filter fun x => Disjoint x v).card ≤ 4 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hK4c)
        omega
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hrem1
      have hdK4 : d ∈ K4 := (Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)).1
      have hdv : ¬ Disjoint d v := fun hd =>
        (Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)).2 (Finset.mem_filter.mpr ⟨hdK4, hd⟩)
      have hK3d : ∀ x ∈ insert v (K4.erase d), ∀ y ∈ insert v (K4.erase d), x ≠ y → Disjoint x y := by
        have hdisj_er : ∀ x ∈ K4.erase d, Disjoint x v := by
          intro x hx
          obtain ⟨hxd, hxK⟩ := Finset.mem_erase.mp hx
          by_contra hnd
          have hxm : x ∈ K4 \ (K4.filter fun x => Disjoint x v) :=
            Finset.mem_sdiff.mpr ⟨hxK, fun h => hnd (Finset.mem_filter.mp h).2⟩
          rw [hd_eq, Finset.mem_singleton] at hxm; exact hxd hxm
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact (hdisj_er y hy').symm
        · exact hdisj_er x hx'
        · exact hK4d x (Finset.mem_erase.mp hx').2 y (Finset.mem_erase.mp hy').2 hxy
      have hdd4 : 3 ≤ (({p, q, r, s} : Finset _).filter fun y => Disjoint d y).card := by
        have hsub : (R.filter fun y => Disjoint d y) ⊆ (R.erase v).filter fun y => Disjoint d y := by
          intro y hy; obtain ⟨hyR, hddy⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hdv (h ▸ hddy), hyR⟩, hddy⟩
        rw [← hRveq]; exact (hdegK d hdK4).trans (Finset.card_le_card hsub)
      have hcol2 := colK_5_of_two_pairs_and_deg3 hdpq hdrs hdd4
      have hsub : T ⊆ insert v (K4.erase d) ∪ {d, p, q, r, s} := by
        intro z hz
        by_cases hzK : z ∈ K4
        · by_cases hzd : z = d
          · subst hzd; simp
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzd, hzK⟩))
        · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hz, hzK⟩
          by_cases hzv : z = v
          · rw [hzv]; exact Finset.mem_union_left _ (Finset.mem_insert_self v _)
          · have hze : z ∈ ({p, q, r, s} : Finset _) := hRveq ▸ Finset.mem_erase.mpr ⟨hzv, hzR⟩
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hze ⊢
            rcases hze with rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_pairwise_disj hK3d) hcol2)

/-- Step 1 of `struct_6_of_not_col3`: any 6-vertex `R` with `CapK R 3` and `¬ ColK R 3` is triangle-free in `H`. -/
private lemma struct_6_triFree {n : ℕ} {R : Finset (Finset (Fin n))}
    (hcard : R.card = 6) (hcap : CapK R 3) (hnc : ¬ ColK R 3) : TriFree R := by
  classical
  intro x hx y hy z hz hxy hxz hyz hdxy hdxz hdyz
  let K3 : Finset (Finset (Fin n)) := {x, y, z}
  have hK3sub : K3 ⊆ R := by
    intro v hv; simp only [K3, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hK3c : K3.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hR3c : (R \ K3).card = 3 := by rw [Finset.card_sdiff_of_subset hK3sub, hcard, hK3c]
  obtain ⟨a, b, c, hab, hac, hbc, hR3eq⟩ := Finset.card_eq_three.mp hR3c
  have haR : a ∈ R := (Finset.mem_sdiff.mp (hR3eq ▸ Finset.mem_insert_self a {b, c})).1
  have hbR : b ∈ R := (Finset.mem_sdiff.mp (hR3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))).1
  have hcR : c ∈ R := (Finset.mem_sdiff.mp (hR3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))).1
  have haK : a ∉ K3 := (Finset.mem_sdiff.mp (hR3eq ▸ Finset.mem_insert_self a {b, c})).2
  have hbK : b ∉ K3 := (Finset.mem_sdiff.mp (hR3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))).2
  have hcK : c ∉ K3 := (Finset.mem_sdiff.mp (hR3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))).2
  have hun : R = {x, y, z, a, b, c} := by
    have h := Finset.union_sdiff_of_subset hK3sub; rw [hR3eq] at h
    rw [← h]; ext t; simp only [K3, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  by_cases hdab : Disjoint a b
  · apply hnc
    have hsub : R ⊆ {x, y, z} ∪ ({a, b} ∪ {c}) := by
      rw [hun]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hdxy hdxz hdyz) (colK_union (colK_of_pair hdab) (colK_singleton c)))
  by_cases hdac : Disjoint a c
  · apply hnc
    have hsub : R ⊆ {x, y, z} ∪ ({a, c} ∪ {b}) := by
      rw [hun]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hdxy hdxz hdyz) (colK_union (colK_of_pair hdac) (colK_singleton b)))
  by_cases hdbc : Disjoint b c
  · apply hnc
    have hsub : R ⊆ {x, y, z} ∪ ({b, c} ∪ {a}) := by
      rw [hun]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hdxy hdxz hdyz) (colK_union (colK_of_pair hdbc) (colK_singleton a)))
  have hmab := inter_nonempty_of_not_disj hdab
  have hmac := inter_nonempty_of_not_disj hdac
  have hmbc := inter_nonempty_of_not_disj hdbc
  have hhit : ∀ t ∈ K3, Disjoint t a ∨ Disjoint t b ∨ Disjoint t c := by
    intro t ht
    by_contra hnone; push Not at hnone
    have hmta := inter_nonempty_of_not_disj hnone.1
    have hmtb := inter_nonempty_of_not_disj hnone.2.1
    have hmtc := inter_nonempty_of_not_disj hnone.2.2
    have hta : t ≠ a := fun h => haK (h ▸ ht)
    have htb : t ≠ b := fun h => hbK (h ▸ ht)
    have htc : t ≠ c := fun h => hcK (h ▸ ht)
    have h4c : ({t, a, b, c} : Finset _).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hta, htb, htc]),
          Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hle := hcap {t, a, b, c} (by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl; exact hK3sub ht; exact haR; exact hbR; exact hcR) (by
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact hmta
      · exact hmtb
      · exact hmtc
      · rw [Finset.inter_comm]; exact hmta
      · exact (huv rfl).elim
      · exact hmab
      · exact hmac
      · rw [Finset.inter_comm]; exact hmtb
      · rw [Finset.inter_comm]; exact hmab
      · exact (huv rfl).elim
      · exact hmbc
      · rw [Finset.inter_comm]; exact hmtc
      · rw [Finset.inter_comm]; exact hmac
      · rw [Finset.inter_comm]; exact hmbc
      · exact (huv rfl).elim)
    omega
  have hK3_disj : ∀ p ∈ K3, ∀ q ∈ K3, p ≠ q → Disjoint p q := by
    intro p hp q hq hpq
    simp only [K3, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact (hpq rfl).elim
    · exact hdxy
    · exact hdxz
    · exact hdxy.symm
    · exact (hpq rfl).elim
    · exact hdyz
    · exact hdxz.symm
    · exact hdyz.symm
    · exact (hpq rfl).elim
  have hge2 : ∀ (u v w : Finset (Fin n)), ({u, v, w} : Finset _) = {a, b, c} →
      2 ≤ (K3.filter fun t => Disjoint t u).card → False := by
    intro u v w huvw h2
    obtain ⟨P, hPsub, hPc⟩ := Finset.exists_subset_card_eq h2
    obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp hPc
    have hpF := hPsub (hPeq ▸ Finset.mem_insert_self p {q})
    have hqF := hPsub (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hpK := (Finset.mem_filter.mp hpF).1
    have hqK := (Finset.mem_filter.mp hqF).1
    have hpu := (Finset.mem_filter.mp hpF).2
    have hqu := (Finset.mem_filter.mp hqF).2
    have hP_K3 : P ⊆ K3 := hPsub.trans (Finset.filter_subset _ _)
    have hrem1 : (K3 \ P).card = 1 := by rw [Finset.card_sdiff_of_subset hP_K3, hK3c, hPc]
    obtain ⟨r, hreq⟩ := Finset.card_eq_one.mp hrem1
    have hrK : r ∈ K3 := (Finset.mem_sdiff.mp (hreq ▸ Finset.mem_singleton_self r)).1
    have hrnotP : r ∉ P := (Finset.mem_sdiff.mp (hreq ▸ Finset.mem_singleton_self r)).2
    have hpr : p ≠ r := fun h => hrnotP (hPeq ▸ (h ▸ Finset.mem_insert_self p {q}))
    have hqr : q ≠ r := fun h => hrnotP (hPeq ▸ (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
    have hruvw : Disjoint r u ∨ Disjoint r v ∨ Disjoint r w := by
      have ha_in : a ∈ ({u, v, w} : Finset _) := huvw.symm ▸ by simp
      have hb_in : b ∈ ({u, v, w} : Finset _) := huvw.symm ▸ by simp
      have hc_in : c ∈ ({u, v, w} : Finset _) := huvw.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in hc_in
      rcases hhit r hrK with hra | hrb | hrc
      · rcases ha_in with rfl | rfl | rfl
        · exact Or.inl hra
        · exact Or.inr (Or.inl hra)
        · exact Or.inr (Or.inr hra)
      · rcases hb_in with rfl | rfl | rfl
        · exact Or.inl hrb
        · exact Or.inr (Or.inl hrb)
        · exact Or.inr (Or.inr hrb)
      · rcases hc_in with rfl | rfl | rfl
        · exact Or.inl hrc
        · exact Or.inr (Or.inl hrc)
        · exact Or.inr (Or.inr hrc)
    have hReq : R = {p, q, r, u, v, w} := by
      have hK3_eq : K3 = {p, q, r} := by
        have h := Finset.union_sdiff_of_subset hP_K3; rw [hreq, hPeq] at h
        rw [← h]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | rfl) <;> simp
        · rintro (rfl | rfl | rfl) <;> simp
      have h := Finset.union_sdiff_of_subset hK3sub; rw [hR3eq, hK3_eq, ← huvw] at h
      rw [← h]; ext t; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    apply hnc
    rcases hruvw with hru | hrv | hrw
    · have hsub : R ⊆ {p, q, r, u} ∪ ({v} ∪ {w}) := by
        rw [hReq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_quad (hK3_disj p hpK q hqK hpq) (hK3_disj p hpK r hrK hpr) hpu (hK3_disj q hqK r hrK hqr) hqu hru) (colK_union (colK_singleton v) (colK_singleton w)))
    · have hsub : R ⊆ {p, q, u} ∪ ({r, v} ∪ {w}) := by
        rw [hReq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple (hK3_disj p hpK q hqK hpq) hpu hqu) (colK_union (colK_of_pair hrv) (colK_singleton w)))
    · have hsub : R ⊆ {p, q, u} ∪ ({r, w} ∪ {v}) := by
        rw [hReq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple (hK3_disj p hpK q hqK hpq) hpu hqu) (colK_union (colK_of_pair hrw) (colK_singleton v)))
  let Fa := K3.filter fun t => Disjoint t a
  let Fb := K3.filter fun t => Disjoint t b
  let Fc := K3.filter fun t => Disjoint t c
  by_cases ha2 : 2 ≤ Fa.card
  · exact hge2 a b c rfl ha2
  by_cases hb2 : 2 ≤ Fb.card
  · exact hge2 b a c (triple_swap12 _ _ _) hb2
  by_cases hc2 : 2 ≤ Fc.card
  · exact hge2 c a b (triple_rot2 _ _ _) hc2
  have hK3_sub : K3 ⊆ Fa ∪ (Fb ∪ Fc) := fun t ht => by
    rcases hhit t ht with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h3⟩))
  have hle_sum : 3 ≤ Fa.card + Fb.card + Fc.card := by
    have h1 := Finset.card_le_card hK3_sub
    have h2 := Finset.card_union_le Fa (Fb ∪ Fc)
    have h3 := Finset.card_union_le Fb Fc
    omega
  obtain ⟨pa, hpaeq⟩ := Finset.card_eq_one.mp (by omega : Fa.card = 1)
  obtain ⟨pb, hpbeq⟩ := Finset.card_eq_one.mp (by omega : Fb.card = 1)
  obtain ⟨pc, hpceq⟩ := Finset.card_eq_one.mp (by omega : Fc.card = 1)
  have hpa := hpaeq ▸ Finset.mem_singleton_self pa
  have hpb := hpbeq ▸ Finset.mem_singleton_self pb
  have hpc := hpceq ▸ Finset.mem_singleton_self pc
  have hsubR : R ⊆ {pa, a} ∪ ({pb, b} ∪ {pc, c}) := by
    intro t ht
    by_cases htK : t ∈ K3
    · have htU := hK3_sub htK
      rw [hpaeq, hpbeq, hpceq] at htU
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at htU ⊢
      rcases htU with rfl | rfl | rfl <;> simp
    · have ht3 : t ∈ ({a, b, c} : Finset _) := hR3eq ▸ Finset.mem_sdiff.mpr ⟨ht, htK⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht3 ⊢
      rcases ht3 with rfl | rfl | rfl <;> simp
  exact hnc (colK_mono hsubR (colK_union (colK_of_pair (Finset.mem_filter.mp hpa).2)
    (colK_union (colK_of_pair (Finset.mem_filter.mp hpb).2) (colK_of_pair (Finset.mem_filter.mp hpc).2))))

/-- **6-vertex `C_5 + K_1` structure lemma**: If `|R| = 6`, `CapK R 3`, and `¬ ColK R 3`,
then `R` contains a universal-meeting vertex `u ∈ R` (`∀ x ∈ R.erase u, (u ∩ x).Nonempty`). -/
private lemma struct_6_of_not_col3 {n : ℕ} {R : Finset (Finset (Fin n))}
    (hcard : R.card = 6) (hcap : CapK R 3) (hnc : ¬ ColK R 3) :
    ∃ u ∈ R, ∀ x ∈ R.erase u, (u ∩ x).Nonempty := by
  classical
  have htf : TriFree R := struct_6_triFree hcard hcap hnc
  by_contra hno_u; push Not at hno_u
  have hdeg1 : ∀ u ∈ R, ∃ v ∈ R, u ≠ v ∧ Disjoint u v := fun u hu => by
    obtain ⟨v, hv, hnm⟩ := hno_u u hu
    exact ⟨v, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1.symm, Finset.disjoint_iff_inter_eq_empty.mpr hnm⟩
  obtain ⟨M, hM, hMmax⟩ := exists_max_matching R
  have hM_le2 : M.card ≤ 2 := by
    by_contra h3; push Not at h3
    exact hnc (colK_of_le (colK_of_matching hM) (by omega))
  have hM_ge2 : 2 ≤ M.card := by
    by_contra hlt; push Not at hlt
    have hW_meet : ∀ x ∈ R \ VM M, ∀ y ∈ R \ VM M, x ≠ y → (x ∩ y).Nonempty := by
      intro x hx y hy hxy
      by_contra hnm
      have hxR := (Finset.mem_sdiff.mp hx).1; have hxV := (Finset.mem_sdiff.mp hx).2
      have hyR := (Finset.mem_sdiff.mp hy).1; have hyV := (Finset.mem_sdiff.mp hy).2
      have hM' : IsMatch R (insert (x, y) M) := by
        refine ⟨Finset.insert_subset (Finset.mem_product.mpr ⟨hxR, hyR⟩) hM.1, ?_, ?_⟩
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact ⟨hxy, disj_of_not_meet hnm⟩
          · exact hM.2.1 p hp'
        · intro p hp q hq hpq
          rcases Finset.mem_insert.mp hp with rfl | hp' <;> rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact (hpq rfl).elim
          · exact ⟨fun h => hxV (mem_VM_iff.mpr ⟨q, hq', Or.inl h⟩),
                   fun h => hxV (mem_VM_iff.mpr ⟨q, hq', Or.inr h⟩),
                   fun h => hyV (mem_VM_iff.mpr ⟨q, hq', Or.inl h⟩),
                   fun h => hyV (mem_VM_iff.mpr ⟨q, hq', Or.inr h⟩)⟩
          · exact ⟨fun h => hxV (mem_VM_iff.mpr ⟨p, hp', Or.inl h.symm⟩),
                   fun h => hyV (mem_VM_iff.mpr ⟨p, hp', Or.inl h.symm⟩),
                   fun h => hxV (mem_VM_iff.mpr ⟨p, hp', Or.inr h.symm⟩),
                   fun h => hyV (mem_VM_iff.mpr ⟨p, hp', Or.inr h.symm⟩)⟩
          · exact hM.2.2 p hp' q hq' hpq
      have hnot_in : (x, y) ∉ M := fun h => hxV (mem_VM_iff.mpr ⟨(x, y), h, Or.inl rfl⟩)
      have hle := hMmax (insert (x, y) M) hM'
      rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
    have hW_c : (R \ VM M).card = 6 - 2 * M.card := by
      rw [Finset.card_sdiff_of_subset (VM_sub hM), hcard, VM_card hM]
    have := hcap (R \ VM M) Finset.sdiff_subset hW_meet
    omega
  have hM2 : M.card = 2 := by omega
  obtain ⟨p, q, hpq, hMeq⟩ := Finset.card_eq_two.mp hM2
  have hpM : p ∈ M := hMeq ▸ Finset.mem_insert_self p {q}
  have hqM : q ∈ M := hMeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hR2c : (R \ VM M).card = 2 := by
    rw [Finset.card_sdiff_of_subset (VM_sub hM), hcard, VM_card hM, hM2]
  obtain ⟨w1, w2, hw12, hWeq⟩ := Finset.card_eq_two.mp hR2c
  have hw1R : w1 ∈ R := (Finset.mem_sdiff.mp (hWeq ▸ Finset.mem_insert_self w1 {w2})).1
  have hw2R : w2 ∈ R := (Finset.mem_sdiff.mp (hWeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).1
  have hw1V : w1 ∉ VM M := (Finset.mem_sdiff.mp (hWeq ▸ Finset.mem_insert_self w1 {w2})).2
  have hw2V : w2 ∉ VM M := (Finset.mem_sdiff.mp (hWeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w2))).2
  have hVM4 : VM M = {p.1, p.2, q.1, q.2} := by
    ext x; simp only [mem_VM_iff, hMeq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl | rfl, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨p, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨p, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨q, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨q, Or.inr rfl, Or.inr rfl⟩
  have hReq : R = {p.1, p.2, q.1, q.2, w1, w2} := by
    have h := Finset.union_sdiff_of_subset (VM_sub hM); rw [hWeq, hVM4] at h
    rw [← h]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  have hcol3_of_3pairs : ∀ (a1 b1 a2 b2 a3 b3 : Finset (Fin n)),
      R ⊆ {a1, b1} ∪ ({a2, b2} ∪ {a3, b3}) → Disjoint a1 b1 → Disjoint a2 b2 → Disjoint a3 b3 → False :=
    fun a1 b1 a2 b2 a3 b3 hsub h1 h2 h3 =>
      hnc (colK_mono hsub (colK_union (colK_of_pair h1) (colK_union (colK_of_pair h2) (colK_of_pair h3))))
  have hdp : Disjoint p.1 p.2 := (hM.2.1 p hpM).2
  have hdq : Disjoint q.1 q.2 := (hM.2.1 q hqM).2
  have hdw12 : ¬ Disjoint w1 w2 := fun hd =>
    hcol3_of_3pairs p.1 p.2 q.1 q.2 w1 w2 (by rw [hReq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hdp hdq hd
  have hmw12 := inter_nonempty_of_not_disj hdw12
  -- Helper: if w1 hits x1 and w2 hits x2 where {x1,y1},{x2,y2} are the two matching edges, instant contradiction!
  have hdiff_edges : ∀ (x1 y1 x2 y2 : Finset (Fin n)),
      R = {x1, y1, x2, y2, w1, w2} →
      x1 ∈ R → y1 ∈ R → x2 ∈ R → y2 ∈ R →
      x1 ≠ y1 → x1 ≠ w1 → y1 ≠ w1 → y1 ≠ w2 → x2 ≠ y2 → x2 ≠ w2 → y2 ≠ w1 → y2 ≠ w2 → y1 ≠ y2 →
      Disjoint x1 y1 → Disjoint x2 y2 → Disjoint w1 x1 → Disjoint w2 x2 → False := by
    intro x1 y1 x2 y2 hR' hx1R hy1R hx2R hy2R hx1y1 hx1w1 hy1w1 hy1w2 hx2y2 hx2w2 hy2w1 hy2w2 hy1y2 hdx1y1 hdx2y2 hdw1x1 hdw2x2
    have hdy1y2 : ¬ Disjoint y1 y2 := fun hd =>
      hcol3_of_3pairs w1 x1 w2 x2 y1 y2 (by rw [hR']; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hdw1x1 hdw2x2 hd
    have hdy1w1 : ¬ Disjoint y1 w1 := fun hd => htf x1 hx1R y1 hy1R w1 hw1R hx1y1 hx1w1 hy1w1 hdx1y1 hdw1x1.symm hd
    have hdy1w2 : ¬ Disjoint y1 w2 := fun hd =>
      hcol3_of_3pairs w1 x1 w2 y1 x2 y2 (by rw [hR']; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hdw1x1 hd.symm hdx2y2
    have hdy2w2 : ¬ Disjoint y2 w2 := fun hd => htf x2 hx2R y2 hy2R w2 hw2R hx2y2 hx2w2 hy2w2 hdx2y2 hdw2x2.symm hd
    have hdy2w1 : ¬ Disjoint y2 w1 := fun hd =>
      hcol3_of_3pairs w1 y2 w2 x2 x1 y1 (by rw [hR']; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hd.symm hdw2x2 hdx1y1
    have h4c : ({y1, y2, w1, w2} : Finset _).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hy1y2, hy1w1, hy1w2]),
          Finset.card_insert_of_notMem (by simp [hy2w1, hy2w2]),
          Finset.card_insert_of_notMem (by simp [hw12]), Finset.card_singleton]
    have hle := hcap {y1, y2, w1, w2} (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption) (by
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact inter_nonempty_of_not_disj hdy1y2
      · exact inter_nonempty_of_not_disj hdy1w1
      · exact inter_nonempty_of_not_disj hdy1w2
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy1y2
      · exact (hab rfl).elim
      · exact inter_nonempty_of_not_disj hdy2w1
      · exact inter_nonempty_of_not_disj hdy2w2
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy1w1
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy2w1
      · exact (hab rfl).elim
      · exact hmw12
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy1w2
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy2w2
      · rw [Finset.inter_comm]; exact hmw12
      · exact (hab rfl).elim)
    omega
  -- Helper: if w1 AND w2 both hit the SAME vertex x1 of edge (x1, y1), contradiction!
  have hsame_v : ∀ (x1 y1 x2 y2 : Finset (Fin n)),
      R = {x1, y1, x2, y2, w1, w2} →
      x1 ∈ R → y1 ∈ R → x2 ∈ R → y2 ∈ R →
      x1 ≠ y1 → x1 ≠ w1 → x1 ≠ w2 → y1 ≠ w1 → y1 ≠ w2 →
      x2 ≠ y2 → x2 ≠ y1 → y2 ≠ y1 → x2 ≠ w1 → x2 ≠ w2 → y2 ≠ w1 → y2 ≠ w2 →
      Disjoint x1 y1 → Disjoint x2 y2 → Disjoint w1 x1 → Disjoint w2 x1 → False := by
    intro x1 y1 x2 y2 hR' hx1R hy1R hx2R hy2R hx1y1 hx1w1 hx1w2 hy1w1 hy1w2 hx2y2 hx2y1 hy2y1 hx2w1 hx2w2 hy2w1 hy2w2 hdx1y1 hdx2y2 hdw1x1 hdw2x1
    have hdy1w1 : ¬ Disjoint y1 w1 := fun hd => htf x1 hx1R y1 hy1R w1 hw1R hx1y1 hx1w1 hy1w1 hdx1y1 hdw1x1.symm hd
    have hdy1w2 : ¬ Disjoint y1 w2 := fun hd => htf x1 hx1R y1 hy1R w2 hw2R hx1y1 hx1w2 hy1w2 hdx1y1 hdw2x1.symm hd
    by_cases hdx2w1 : Disjoint x2 w1
    · exact hdiff_edges x2 y2 x1 y1 (hR'.trans (six_perm_sw x1 y1 x2 y2 w1 w2).symm) hx2R hy2R hx1R hy1R hx2y2 hx2w1 hy2w1 hy2w2 hx1y1 hx1w2 hy1w1 hy1w2 hy2y1 hdx2y2 hdx1y1 hdx2w1.symm hdw2x1
    by_cases hdx2w2 : Disjoint x2 w2
    · exact hdiff_edges x1 y1 x2 y2 hR' hx1R hy1R hx2R hy2R hx1y1 hx1w1 hy1w1 hy1w2 hx2y2 hx2w2 hy2w1 hy2w2 hy2y1.symm hdx1y1 hdx2y2 hdw1x1 hdx2w2.symm
    by_cases hdy2w1 : Disjoint y2 w1
    · exact hdiff_edges y2 x2 x1 y1 (hR'.trans ((six_perm_p1 x2 y2 x1 y1 w1 w2).trans (six_perm_sw x1 y1 x2 y2 w1 w2)).symm) hy2R hx2R hx1R hy1R hx2y2.symm hy2w1 hx2w1 hx2w2 hx1y1 hx1w2 hy1w1 hy1w2 hx2y1 hdx2y2.symm hdx1y1 hdy2w1.symm hdw2x1
    by_cases hdy2w2 : Disjoint y2 w2
    · exact hdiff_edges x1 y1 y2 x2 (hR'.trans (six_perm_p2 x1 y1 x2 y2 w1 w2).symm) hx1R hy1R hy2R hx2R hx1y1 hx1w1 hy1w1 hy1w2 hx2y2.symm hy2w2 hx2w1 hx2w2 hx2y1.symm hdx1y1 hdx2y2.symm hdw1x1 hdy2w2.symm
    have hdx2y1 : Disjoint x2 y1 := by
      by_contra hnd
      have h4c : ({x2, y1, w1, w2} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hx2y1, hx2w1, hx2w2]),
            Finset.card_insert_of_notMem (by simp [hy1w1, hy1w2]),
            Finset.card_insert_of_notMem (by simp [hw12]), Finset.card_singleton]
      have hle := hcap {x2, y1, w1, w2} (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption) (by
        intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact inter_nonempty_of_not_disj hnd
        · exact inter_nonempty_of_not_disj hdx2w1
        · exact inter_nonempty_of_not_disj hdx2w2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hnd
        · exact (hab rfl).elim
        · exact inter_nonempty_of_not_disj hdy1w1
        · exact inter_nonempty_of_not_disj hdy1w2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdx2w1
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy1w1
        · exact (hab rfl).elim
        · exact hmw12
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdx2w2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy1w2
        · rw [Finset.inter_comm]; exact hmw12
        · exact (hab rfl).elim)
      omega
    have hdy2y1 : Disjoint y2 y1 := by
      by_contra hnd
      have h4c : ({y2, y1, w1, w2} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hy2y1, hy2w1, hy2w2]),
            Finset.card_insert_of_notMem (by simp [hy1w1, hy1w2]),
            Finset.card_insert_of_notMem (by simp [hw12]), Finset.card_singleton]
      have hle := hcap {y2, y1, w1, w2} (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption) (by
        intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact inter_nonempty_of_not_disj hnd
        · exact inter_nonempty_of_not_disj hdy2w1
        · exact inter_nonempty_of_not_disj hdy2w2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hnd
        · exact (hab rfl).elim
        · exact inter_nonempty_of_not_disj hdy1w1
        · exact inter_nonempty_of_not_disj hdy1w2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy2w1
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy1w1
        · exact (hab rfl).elim
        · exact hmw12
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy2w2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdy1w2
        · rw [Finset.inter_comm]; exact hmw12
        · exact (hab rfl).elim)
      omega
    exact htf y1 hy1R x2 hx2R y2 hy2R hx2y1.symm hy2y1.symm hx2y2 hdx2y1.symm hdy2y1.symm hdx2y2
  -- Extract pairwise distinctness of p.1, p.2, q.1, q.2, w1, w2
  have hp1R : p.1 ∈ R := (Finset.mem_product.mp (hM.1 hpM)).1
  have hp2R : p.2 ∈ R := (Finset.mem_product.mp (hM.1 hpM)).2
  have hq1R : q.1 ∈ R := (Finset.mem_product.mp (hM.1 hqM)).1
  have hq2R : q.2 ∈ R := (Finset.mem_product.mp (hM.1 hqM)).2
  have hp12 : p.1 ≠ p.2 := (hM.2.1 p hpM).1
  have hq12 : q.1 ≠ q.2 := (hM.2.1 q hqM).1
  have hpw := hM.2.2 p hpM q hqM hpq
  have hp1w1 : p.1 ≠ w1 := fun h => hw1V (h ▸ mem_VM_iff.mpr ⟨p, hpM, Or.inl rfl⟩)
  have hp1w2 : p.1 ≠ w2 := fun h => hw2V (h ▸ mem_VM_iff.mpr ⟨p, hpM, Or.inl rfl⟩)
  have hp2w1 : p.2 ≠ w1 := fun h => hw1V (h ▸ mem_VM_iff.mpr ⟨p, hpM, Or.inr rfl⟩)
  have hp2w2 : p.2 ≠ w2 := fun h => hw2V (h ▸ mem_VM_iff.mpr ⟨p, hpM, Or.inr rfl⟩)
  have hq1w1 : q.1 ≠ w1 := fun h => hw1V (h ▸ mem_VM_iff.mpr ⟨q, hqM, Or.inl rfl⟩)
  have hq1w2 : q.1 ≠ w2 := fun h => hw2V (h ▸ mem_VM_iff.mpr ⟨q, hqM, Or.inl rfl⟩)
  have hq2w1 : q.2 ≠ w1 := fun h => hw1V (h ▸ mem_VM_iff.mpr ⟨q, hqM, Or.inr rfl⟩)
  have hq2w2 : q.2 ≠ w2 := fun h => hw2V (h ▸ mem_VM_iff.mpr ⟨q, hqM, Or.inr rfl⟩)
  obtain ⟨v1, hv1R, hne1, hdw1v1⟩ := hdeg1 w1 hw1R
  obtain ⟨v2, hv2R, hne2, hdw2v2⟩ := hdeg1 w2 hw2R
  have hv1V : v1 = p.1 ∨ v1 = p.2 ∨ v1 = q.1 ∨ v1 = q.2 := by
    rw [hReq] at hv1R; simp only [Finset.mem_insert, Finset.mem_singleton] at hv1R
    rcases hv1R with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact (hne1 rfl).elim
    · exact (hdw12 hdw1v1).elim
  have hv2V : v2 = p.1 ∨ v2 = p.2 ∨ v2 = q.1 ∨ v2 = q.2 := by
    rw [hReq] at hv2R; simp only [Finset.mem_insert, Finset.mem_singleton] at hv2R
    rcases hv2R with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact (hdw12 hdw2v2.symm).elim
    · exact (hne2 rfl).elim
  rcases hv1V with rfl | rfl | rfl | rfl <;> rcases hv2V with rfl | rfl | rfl | rfl
  · exact hsame_v p.1 p.2 q.1 q.2 hReq hp1R hp2R hq1R hq2R hp12 hp1w1 hp1w2 hp2w1 hp2w2 hq12 hpw.2.2.1.symm hpw.2.2.2.symm hq1w1 hq1w2 hq2w1 hq2w2 hdp hdq hdw1v1 hdw2v2
  · exact hcol3_of_3pairs w1 p.1 w2 p.2 q.1 q.2 (by rw [hReq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hdw1v1 hdw2v2 hdq
  · exact hdiff_edges p.1 p.2 q.1 q.2 hReq hp1R hp2R hq1R hq2R hp12 hp1w1 hp2w1 hp2w2 hq12 hq1w2 hq2w1 hq2w2 hpw.2.2.2 hdp hdq hdw1v1 hdw2v2
  · exact hdiff_edges p.1 p.2 q.2 q.1 (hReq.trans (six_perm_p2 _ _ _ _ _ _).symm) hp1R hp2R hq2R hq1R hp12 hp1w1 hp2w1 hp2w2 hq12.symm hq2w2 hq1w1 hq1w2 hpw.2.2.1 hdp hdq.symm hdw1v1 hdw2v2
  · exact hcol3_of_3pairs w1 p.2 w2 p.1 q.1 q.2 (by rw [hReq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hdw1v1 hdw2v2 hdq
  · exact hsame_v p.2 p.1 q.1 q.2 (hReq.trans (six_perm_p1 _ _ _ _ _ _).symm) hp2R hp1R hq1R hq2R hp12.symm hp2w1 hp2w2 hp1w1 hp1w2 hq12 hpw.1.symm hpw.2.1.symm hq1w1 hq1w2 hq2w1 hq2w2 hdp.symm hdq hdw1v1 hdw2v2
  · exact hdiff_edges p.2 p.1 q.1 q.2 (hReq.trans (six_perm_p1 _ _ _ _ _ _).symm) hp2R hp1R hq1R hq2R hp12.symm hp2w1 hp1w1 hp1w2 hq12 hq1w2 hq2w1 hq2w2 hpw.2.1 hdp.symm hdq hdw1v1 hdw2v2
  · exact hdiff_edges p.2 p.1 q.2 q.1 (hReq.trans ((six_perm_p2 _ _ _ _ _ _).trans (six_perm_p1 _ _ _ _ _ _)).symm) hp2R hp1R hq2R hq1R hp12.symm hp2w1 hp1w1 hp1w2 hq12.symm hq2w2 hq1w1 hq1w2 hpw.1 hdp.symm hdq.symm hdw1v1 hdw2v2
  · exact hdiff_edges q.1 q.2 p.1 p.2 (hReq.trans (six_perm_sw _ _ _ _ _ _).symm) hq1R hq2R hp1R hp2R hq12 hq1w1 hq2w1 hq2w2 hp12 hp1w2 hp2w1 hp2w2 hpw.2.2.2.symm hdq hdp hdw1v1 hdw2v2
  · exact hdiff_edges q.1 q.2 p.2 p.1 (hReq.trans ((six_perm_p2 _ _ _ _ _ _).trans (six_perm_sw _ _ _ _ _ _)).symm) hq1R hq2R hp2R hp1R hq12 hq1w1 hq2w1 hq2w2 hp12.symm hp2w2 hp1w1 hp1w2 hpw.2.1.symm hdq hdp.symm hdw1v1 hdw2v2
  · exact hsame_v q.1 q.2 p.1 p.2 (hReq.trans (six_perm_sw _ _ _ _ _ _).symm) hq1R hq2R hp1R hp2R hq12 hq1w1 hq1w2 hq2w1 hq2w2 hp12 hpw.2.1 hpw.2.2.2 hp1w1 hp1w2 hp2w1 hp2w2 hdq hdp hdw1v1 hdw2v2
  · exact hcol3_of_3pairs w1 q.1 w2 q.2 p.1 p.2 (by rw [hReq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hdw1v1 hdw2v2 hdp
  · exact hdiff_edges q.2 q.1 p.1 p.2 (hReq.trans ((six_perm_p1 _ _ _ _ _ _).trans (six_perm_sw _ _ _ _ _ _)).symm) hq2R hq1R hp1R hp2R hq12.symm hq2w1 hq1w1 hq1w2 hp12 hp1w2 hp2w1 hp2w2 hpw.2.2.1.symm hdq.symm hdp hdw1v1 hdw2v2
  · exact hdiff_edges q.2 q.1 p.2 p.1 (hReq.trans ((six_perm_p2 _ _ _ _ _ _).trans ((six_perm_p1 _ _ _ _ _ _).trans (six_perm_sw _ _ _ _ _ _))).symm) hq2R hq1R hp2R hp1R hq12.symm hq2w1 hq1w1 hq1w2 hp12.symm hp2w2 hp1w1 hp1w2 hpw.1.symm hdq.symm hdp.symm hdw1v1 hdw2v2
  · exact hcol3_of_3pairs w1 q.2 w2 q.1 p.1 p.2 (by rw [hReq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hdw1v1 hdw2v2 hdp
  · exact hsame_v q.2 q.1 p.1 p.2 (hReq.trans ((six_perm_p1 _ _ _ _ _ _).trans (six_perm_sw _ _ _ _ _ _)).symm) hq2R hq1R hp1R hp2R hq12.symm hq2w1 hq2w2 hq1w1 hq1w2 hp12 hpw.1 hpw.2.2.1 hp1w1 hp1w2 hp2w1 hp2w2 hdq.symm hdp hdw1v1 hdw2v2

/-- **Lemma 10-K4 (`colK_10_of_K4_and_alpha_le_3`)**: Any 10-vertex `T` with `CapK T 3` containing a `K_4`
is 4-colorable (`ColK T 4`)! -/
private lemma colK_10_of_K4_and_alpha_le_3 {n : ℕ} {T : Finset (Finset (Fin n))}
    (hcard : T.card = 10) (hcap : CapK T 3)
    (hK4 : ∃ B ⊆ T, B.card = 4 ∧ ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint a b) :
    ColK T 4 := by
  classical
  obtain ⟨B, hBsub, hBc, hBd⟩ := hK4
  let R := T \ B
  have hRc : R.card = 6 := by rw [Finset.card_sdiff_of_subset hBsub, hcard, hBc]
  by_cases hR3 : ColK R 3
  · rw [← Finset.union_sdiff_of_subset hBsub]
    exact colK_union (colK_of_pairwise_disj hBd) hR3
  · have hRcap : CapK R 3 := fun I hI => hcap I (hI.trans Finset.sdiff_subset)
    obtain ⟨u, huR, hu_all⟩ := struct_6_of_not_col3 hRc hRcap hR3
    let R' := R.erase u
    have hR'c : R'.card = 5 := by rw [Finset.card_erase_of_mem huR, hRc]
    have hR'cap : CapK R' 2 := by
      intro I hI hIm
      have huI : u ∉ I := fun h => (Finset.mem_erase.mp (hI h)).1 rfl
      have hle := hRcap (insert u I) (Finset.insert_subset huR (hI.trans (Finset.erase_subset u R))) (by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · exact hu_all b (hI hb')
        · rw [Finset.inter_comm]; exact hu_all a (hI ha')
        · exact hIm a ha' b hb' hab)
      rw [Finset.card_insert_of_notMem huI] at hle; omega
    have hR'nc : ¬ ColK R' 2 := fun h2 => by
      have hun : insert u R' = R := Finset.insert_erase huR
      have hsub : R ⊆ {u} ∪ R' := by rw [← hun]; intro z hz; simpa using hz
      exact hR3 (colK_mono hsub (colK_union (colK_singleton u) h2))
    obtain ⟨hR'tf, hR'er⟩ := struct_5_alpha2_not_col2 hR'c hR'cap hR'nc
    let Bu := B.filter fun x => Disjoint u x
    have hBu_le4 : Bu.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq hBc)
    have huT : u ∈ T := (Finset.mem_sdiff.mp huR).1
    have huB : u ∉ B := (Finset.mem_sdiff.mp huR).2
    have hTu_eq : T.erase u = B ∪ R' := by
      ext z; simp only [R', R, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hzu, hzT⟩; by_cases hzB : z ∈ B; exact Or.inl hzB; exact Or.inr ⟨hzu, hzT, hzB⟩
      · rintro (hzB | ⟨hzu, hzT, _⟩)
        · exact ⟨fun h => huB (h ▸ hzB), hBsub hzB⟩
        · exact ⟨hzu, hzT⟩
    -- Helper: any x ∈ B \ Bu meets u, hence CapK (insert x R') 2!
    have hcap_xR' : ∀ x ∈ B, ¬ Disjoint u x → CapK (insert x R') 2 := by
      intro x hxB hnd I hI hIm
      have huI : u ∉ I := fun h => by
        rcases Finset.mem_insert.mp (hI h) with hux | huR'
        · exact huB (hux ▸ hxB)
        · exact (Finset.mem_erase.mp huR').1 rfl
      have hle := hcap (insert u I) (Finset.insert_subset huT (hI.trans (Finset.insert_subset (hBsub hxB) ((Finset.erase_subset u R).trans Finset.sdiff_subset)))) (by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · rcases Finset.mem_insert.mp (hI hb') with rfl | hbR'
          · exact inter_nonempty_of_not_disj hnd
          · exact hu_all b hbR'
        · rcases Finset.mem_insert.mp (hI ha') with rfl | haR'
          · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hnd
          · rw [Finset.inter_comm]; exact hu_all a haR'
        · exact hIm a ha' b hb' hab)
      rw [Finset.card_insert_of_notMem huI] at hle; omega
    -- Dispatch on Bu.card ∈ {0, 1, 2, 3, 4}
    by_cases h0 : Bu.card = 0
    · have hu_allT : ∀ x ∈ T.erase u, (u ∩ x).Nonempty := by
        intro x hx; rw [hTu_eq] at hx
        rcases Finset.mem_union.mp hx with hxB | hxR'
        · exact inter_nonempty_of_not_disj fun hd => by
            have : x ∈ Bu := Finset.mem_filter.mpr ⟨hxB, hd⟩
            rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty x this
        · exact hu_all x hxR'
      have hcap9 : CapK (T.erase u) 2 := by
        intro I hI hIm
        have huI : u ∉ I := fun h => (Finset.mem_erase.mp (hI h)).1 rfl
        have hle := hcap (insert u I) (Finset.insert_subset huT (hI.trans (Finset.erase_subset u T))) (by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (hab rfl).elim
          · exact hu_allT b (hI hb')
          · rw [Finset.inter_comm]; exact hu_allT a (hI ha')
          · exact hIm a ha' b hb' hab)
        rw [Finset.card_insert_of_notMem huI] at hle; omega
      have hcol3 := colK_9_of_alpha_le_2 (by rw [Finset.card_erase_of_mem huT, hcard]) hcap9
      have hsub : T ⊆ {u} ∪ T.erase u := by intro z hz; by_cases h : z = u; subst h; simp; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h, hz⟩)
      exact colK_mono hsub (colK_union (colK_singleton u) hcol3)
    by_cases h1 : Bu.card = 1
    · obtain ⟨b1, hb1eq⟩ := Finset.card_eq_one.mp h1
      have hb1Bu : b1 ∈ Bu := hb1eq ▸ Finset.mem_singleton_self b1
      have hb1B : b1 ∈ B := (Finset.mem_filter.mp hb1Bu).1
      have hdub1 : Disjoint u b1 := (Finset.mem_filter.mp hb1Bu).2
      let T8 := (T.erase u).erase b1
      have hb1_in : b1 ∈ T.erase u := Finset.mem_erase.mpr ⟨fun h => huB (h ▸ hb1B), hBsub hb1B⟩
      have hT8c : T8.card = 8 := by rw [Finset.card_erase_of_mem hb1_in, Finset.card_erase_of_mem huT, hcard]
      have hu_all8 : ∀ x ∈ T8, (u ∩ x).Nonempty := by
        intro x hx; obtain ⟨hxb1, hxTu⟩ := Finset.mem_erase.mp hx
        rw [hTu_eq] at hxTu
        rcases Finset.mem_union.mp hxTu with hxB | hxR'
        · exact inter_nonempty_of_not_disj fun hd => by
            have : x ∈ Bu := Finset.mem_filter.mpr ⟨hxB, hd⟩
            rw [hb1eq, Finset.mem_singleton] at this; exact hxb1 this
        · exact hu_all x hxR'
      have hcap8 : CapK T8 2 := by
        intro I hI hIm
        have huI : u ∉ I := fun h => (Finset.mem_erase.mp (Finset.erase_subset b1 _ (hI h))).1 rfl
        have hle := hcap (insert u I) (Finset.insert_subset huT (hI.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))) (by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (hab rfl).elim
          · exact hu_all8 b (hI hb')
          · rw [Finset.inter_comm]; exact hu_all8 a (hI ha')
          · exact hIm a ha' b hb' hab)
        rw [Finset.card_insert_of_notMem huI] at hle; omega
      have hcol3 := colK_8_of_alpha_le_2 hT8c hcap8
      have hsub : T ⊆ {u, b1} ∪ T8 := by
        intro z hz; by_cases hzu : z = u; subst hzu; simp
        by_cases hzb : z = b1; subst hzb; simp
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩)
      exact colK_mono hsub (colK_union (colK_of_pair hdub1) hcol3)
    by_cases h4 : Bu.card = 4
    · have hBuB : Bu = B := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hB5d : ∀ x ∈ insert u B, ∀ y ∈ insert u B, x ≠ y → Disjoint x y := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact (Finset.mem_filter.mp (hBuB.symm ▸ hy')).2
        · exact (Finset.mem_filter.mp (hBuB.symm ▸ hx')).2.symm
        · exact hBd x hx' y hy' hxy
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < R'.card)
      obtain ⟨p, q, r, s, hRveq, hdpq, hdrs⟩ := hR'er v0 hv0
      have hsub : T ⊆ insert u B ∪ ({v0} ∪ ({p, q} ∪ {r, s})) := by
        intro z hz; by_cases hzu : z = u; rw [hzu]; exact Finset.mem_union_left _ (Finset.mem_insert_self u B)
        by_cases hzB : z ∈ B; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hzB)
        have hzR' : z ∈ R' := Finset.mem_erase.mpr ⟨hzu, Finset.mem_sdiff.mpr ⟨hz, hzB⟩⟩
        by_cases hzv : z = v0; subst hzv; simp
        have hze : z ∈ ({p, q, r, s} : Finset _) := hRveq ▸ Finset.mem_erase.mpr ⟨hzv, hzR'⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hze ⊢
        rcases hze with rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_pairwise_disj hB5d)
        (colK_union (colK_singleton v0) (colK_union (colK_of_pair hdpq) (colK_of_pair hdrs))))
    by_cases h3 : Bu.card = 3
    · have hrem1 : (B \ Bu).card = 1 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, h3]
      obtain ⟨b4, hb4eq⟩ := Finset.card_eq_one.mp hrem1
      have hb4B : b4 ∈ B := (Finset.mem_sdiff.mp (hb4eq ▸ Finset.mem_singleton_self b4)).1
      have hnd4 : ¬ Disjoint u b4 := fun hd =>
        (Finset.mem_sdiff.mp (hb4eq ▸ Finset.mem_singleton_self b4)).2 (Finset.mem_filter.mpr ⟨hb4B, hd⟩)
      have hb4_notR' : b4 ∉ R' := fun h => (Finset.mem_sdiff.mp (Finset.erase_subset u R h)).2 hb4B
      have hdeg4 : 3 ≤ (R'.filter fun y => Disjoint b4 y).card :=
        card_disj_ge3_of_triFree5 hR'c hR'tf hb4_notR' (hcap_xR' b4 hb4B hnd4)
      have hex_pair : ∃ v ∈ R', ∃ w ∈ R', v ≠ w ∧ Disjoint b4 v ∧ Disjoint b4 w ∧ Disjoint v w := by
        let D4 := R'.filter fun y => Disjoint b4 y
        have hD4_ge3 : 3 ≤ D4.card := hdeg4
        have hnot_m : ¬ (∀ a ∈ D4, ∀ b ∈ D4, a ≠ b → (a ∩ b).Nonempty) := by
          intro hm; have := hR'cap D4 (Finset.filter_subset _ _) hm; omega
        push Not at hnot_m; obtain ⟨v, hv, w, hw, hvw, hnm⟩ := hnot_m
        exact ⟨v, (Finset.mem_filter.mp hv).1, w, (Finset.mem_filter.mp hw).1, hvw,
          (Finset.mem_filter.mp hv).2, (Finset.mem_filter.mp hw).2, Finset.disjoint_iff_inter_eq_empty.mpr hnm⟩
      obtain ⟨v, hvR', w, hwR', hvw, hdb4v, hdb4w, hdvw⟩ := hex_pair
      let R3 := (R'.erase v).erase w
      have hw_er : w ∈ R'.erase v := Finset.mem_erase.mpr ⟨hvw.symm, hwR'⟩
      have hR3c : R3.card = 3 := by rw [Finset.card_erase_of_mem hw_er, Finset.card_erase_of_mem hvR', hR'c]
      have hR3_col2 : ColK R3 2 := by
        have hnot_m : ¬ (∀ a ∈ R3, ∀ b ∈ R3, a ≠ b → (a ∩ b).Nonempty) := by
          intro hm; have := hR'cap R3 ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hm; omega
        push Not at hnot_m; obtain ⟨a, ha, b, hb, hab, hnm⟩ := hnot_m
        have hrem : (R3 \ {a, b}).card = 1 := by
          rw [Finset.card_sdiff_of_subset (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption),
              hR3c, Finset.card_pair hab]
        obtain ⟨c, hceq⟩ := Finset.card_eq_one.mp hrem
        have hsub : R3 ⊆ {a, b} ∪ {c} := by
          intro z hz; by_cases h : z ∈ ({a, b} : Finset _); exact Finset.mem_union_left _ h
          have : z ∈ R3 \ {a, b} := Finset.mem_sdiff.mpr ⟨hz, h⟩
          rw [hceq] at this; exact Finset.mem_union_right _ this
        exact colK_mono hsub (colK_union (colK_of_pair (Finset.disjoint_iff_inter_eq_empty.mpr hnm)) (colK_singleton c))
      have hBu_d : ∀ x ∈ insert u Bu, ∀ y ∈ insert u Bu, x ≠ y → Disjoint x y := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact (Finset.mem_filter.mp hy').2
        · exact (Finset.mem_filter.mp hx').2.symm
        · exact hBd x (Finset.mem_filter.mp hx').1 y (Finset.mem_filter.mp hy').1 hxy
      have hsub : T ⊆ insert u Bu ∪ ({b4, v, w} ∪ R3) := by
        intro z hz
        by_cases hzu : z = u; rw [hzu]; exact Finset.mem_union_left _ (Finset.mem_insert_self u Bu)
        by_cases hzBu : z ∈ Bu; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hzBu)
        by_cases hzB : z ∈ B
        · have : z ∈ B \ Bu := Finset.mem_sdiff.mpr ⟨hzB, hzBu⟩
          rw [hb4eq, Finset.mem_singleton] at this; subst this; simp
        · have hzR' : z ∈ R' := Finset.mem_erase.mpr ⟨hzu, Finset.mem_sdiff.mpr ⟨hz, hzB⟩⟩
          by_cases hzv : z = v; subst hzv; simp
          by_cases hzw : z = w; subst hzw; simp
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzv, hzR'⟩⟩))
      exact colK_mono hsub (colK_union (colK_of_pairwise_disj hBu_d)
        (colK_union (colK_of_triple hdb4v hdb4w hdvw) hR3_col2))
    · -- Remaining case: Bu.card = 2!
      have h2 : Bu.card = 2 := by omega
      have hrem2 : (B \ Bu).card = 2 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, h2]
      obtain ⟨b3, b4, hb34, hremeq⟩ := Finset.card_eq_two.mp hrem2
      have hb3B : b3 ∈ B := (Finset.mem_sdiff.mp (hremeq ▸ Finset.mem_insert_self b3 {b4})).1
      have hb4B : b4 ∈ B := (Finset.mem_sdiff.mp (hremeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b4))).1
      have hnd3 : ¬ Disjoint u b3 := fun hd =>
        (Finset.mem_sdiff.mp (hremeq ▸ Finset.mem_insert_self b3 {b4})).2 (Finset.mem_filter.mpr ⟨hb3B, hd⟩)
      have hnd4 : ¬ Disjoint u b4 := fun hd =>
        (Finset.mem_sdiff.mp (hremeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b4))).2 (Finset.mem_filter.mpr ⟨hb4B, hd⟩)
      have hb3_notR' : b3 ∉ R' := fun h => (Finset.mem_sdiff.mp (Finset.erase_subset u R h)).2 hb3B
      have hb4_notR' : b4 ∉ R' := fun h => (Finset.mem_sdiff.mp (Finset.erase_subset u R h)).2 hb4B
      have hd3 : 3 ≤ (R'.filter fun y => Disjoint b3 y).card :=
        card_disj_ge3_of_triFree5 hR'c hR'tf hb3_notR' (hcap_xR' b3 hb3B hnd3)
      have hd4 : 3 ≤ (R'.filter fun y => Disjoint b4 y).card :=
        card_disj_ge3_of_triFree5 hR'c hR'tf hb4_notR' (hcap_xR' b4 hb4B hnd4)
      have hmeet34 : ((R'.filter fun y => Disjoint b3 y) ∩ (R'.filter fun y => Disjoint b4 y)).Nonempty := by
        apply Finset.card_pos.mp
        have hu := Finset.card_union_add_card_inter (R'.filter fun y => Disjoint b3 y) (R'.filter fun y => Disjoint b4 y)
        have hle : ((R'.filter fun y => Disjoint b3 y) ∪ (R'.filter fun y => Disjoint b4 y)).card ≤ R'.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        omega
      obtain ⟨v, hv⟩ := hmeet34
      obtain ⟨hv3, hv4⟩ := Finset.mem_inter.mp hv
      have hvR' : v ∈ R' := (Finset.mem_filter.mp hv3).1
      have hdb3v : Disjoint b3 v := (Finset.mem_filter.mp hv3).2
      have hdb4v : Disjoint b4 v := (Finset.mem_filter.mp hv4).2
      have hdb34 : Disjoint b3 b4 := hBd b3 hb3B b4 hb4B hb34
      obtain ⟨p, q, r, s, hRveq, hdpq, hdrs⟩ := hR'er v hvR'
      have hBu_d : ∀ x ∈ insert u Bu, ∀ y ∈ insert u Bu, x ≠ y → Disjoint x y := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact (Finset.mem_filter.mp hy').2
        · exact (Finset.mem_filter.mp hx').2.symm
        · exact hBd x (Finset.mem_filter.mp hx').1 y (Finset.mem_filter.mp hy').1 hxy
      have hsub : T ⊆ insert u Bu ∪ ({b3, b4, v} ∪ ({p, q} ∪ {r, s})) := by
        intro z hz
        by_cases hzu : z = u; rw [hzu]; exact Finset.mem_union_left _ (Finset.mem_insert_self u Bu)
        by_cases hzBu : z ∈ Bu; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hzBu)
        by_cases hzB : z ∈ B
        · have : z ∈ B \ Bu := Finset.mem_sdiff.mpr ⟨hzB, hzBu⟩
          rw [hremeq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> simp
        · have hzR' : z ∈ R' := Finset.mem_erase.mpr ⟨hzu, Finset.mem_sdiff.mpr ⟨hz, hzB⟩⟩
          by_cases hzv : z = v; subst hzv; simp
          have hze : z ∈ ({p, q, r, s} : Finset _) := hRveq ▸ Finset.mem_erase.mpr ⟨hzv, hzR'⟩
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hze ⊢
          rcases hze with rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_pairwise_disj hBu_d)
        (colK_union (colK_of_triple hdb34 hdb3v hdb4v) (colK_union (colK_of_pair hdpq) (colK_of_pair hdrs))))

/-- **10-vertex subcase `|M_tri| = 2`**: Two `K_3`'s sharing `w0`, plus `b3, b4` (`K_2`) and `a3, a4` hitting `w1`. -/
private lemma colK_10_case_mtri2 {n : ℕ}
    (w0 x1 y1 x2 y2 b3 b4 a3 a4 w1 : Finset (Fin n))
    (T10 : Finset (Finset (Fin n)))
    (hTeq : T10 = {w0, x1, y1, x2, y2, b3, b4, a3, a4, w1})
    (hT10c : T10.card = 10)
    (hcap10 : CapK T10 3)
    (hcap7 : CapK ({w0, x1, y1, x2, y2, b3, b4} : Finset (Finset (Fin n))) 2)
    (hdw0x1 : Disjoint w0 x1) (hdw0y1 : Disjoint w0 y1) (hdx1y1 : Disjoint x1 y1)
    (hdw0x2 : Disjoint w0 x2) (hdw0y2 : Disjoint w0 y2) (hdx2y2 : Disjoint x2 y2)
    (hdb34 : Disjoint b3 b4) (hda3b3 : Disjoint a3 b3) (hda4b4 : Disjoint a4 b4)
    (hdw1a3 : Disjoint w1 a3) (hdw1a4 : Disjoint w1 a4) :
    ColK T10 4 := by
  classical
  have hnodup : [w0, x1, y1, x2, y2, b3, b4, a3, a4, w1].Nodup := by
    have hL : T10 = [w0, x1, y1, x2, y2, b3, b4, a3, a4, w1].toFinset := by
      rw [hTeq]; ext z; simp
    exact nodup_of_toFinset_card _ (by rw [← hL, hT10c]; rfl)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨_, _, _, _, _, _, _, _, _⟩,
    ⟨hx1y1, hx1x2, hx1y2, hx1b3, hx1b4, _, _, _⟩,
    ⟨hy1x2, hy1y2, hy1b3, hy1b4, hy1a3, hy1a4, _⟩,
    ⟨hx2y2, hx2b3, hx2b4, _, _, _⟩,
    ⟨hy2b3, hy2b4, hy2a3, hy2a4, _⟩,
    ⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨ha3a4, _⟩, _⟩
  by_cases hK4 : ∃ K ⊆ T10, K.card = 4 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b
  · exact colK_10_of_K4_and_alpha_le_3 hT10c hcap10 hK4
  by_cases hda34 : Disjoint a3 a4
  · have hsub : T10 ⊆ {w1, a3, a4} ∪ ({w0, x1, y1} ∪ ({x2, y2} ∪ {b3, b4})) := by
      rw [hTeq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hdw1a3 hdw1a4 hda34)
      (colK_union (colK_of_triple hdw0x1 hdw0y1 hdx1y1) (colK_union (colK_of_pair hdx2y2) (colK_of_pair hdb34))))
  -- Helper: if b3 is disjoint from both of a K_2 (x1, y1), instant 4-coloring!
  by_cases hb3_1 : Disjoint b3 x1 ∧ Disjoint b3 y1
  · have hsub : T10 ⊆ {b3, x1, y1} ∪ ({w0, x2, y2} ∪ ({b4, a4} ∪ {w1, a3})) := by
      rw [hTeq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hb3_1.1 hb3_1.2 hdx1y1)
      (colK_union (colK_of_triple hdw0x2 hdw0y2 hdx2y2) (colK_union (colK_of_pair hda4b4.symm) (colK_of_pair hdw1a3))))
  by_cases hb3_2 : Disjoint b3 x2 ∧ Disjoint b3 y2
  · have hsub : T10 ⊆ {b3, x2, y2} ∪ ({w0, x1, y1} ∪ ({b4, a4} ∪ {w1, a3})) := by
      rw [hTeq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hb3_2.1 hb3_2.2 hdx2y2)
      (colK_union (colK_of_triple hdw0x1 hdw0y1 hdx1y1) (colK_union (colK_of_pair hda4b4.symm) (colK_of_pair hdw1a3))))
  by_cases hb4_1 : Disjoint b4 x1 ∧ Disjoint b4 y1
  · have hsub : T10 ⊆ {b4, x1, y1} ∪ ({w0, x2, y2} ∪ ({b3, a3} ∪ {w1, a4})) := by
      rw [hTeq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hb4_1.1 hb4_1.2 hdx1y1)
      (colK_union (colK_of_triple hdw0x2 hdw0y2 hdx2y2) (colK_union (colK_of_pair hda3b3.symm) (colK_of_pair hdw1a4))))
  by_cases hb4_2 : Disjoint b4 x2 ∧ Disjoint b4 y2
  · have hsub : T10 ⊆ {b4, x2, y2} ∪ ({w0, x1, y1} ∪ ({b3, a3} ∪ {w1, a4})) := by
      rw [hTeq]; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hb4_2.1 hb4_2.2 hdx2y2)
      (colK_union (colK_of_triple hdw0x1 hdw0y1 hdx1y1) (colK_union (colK_of_pair hda3b3.symm) (colK_of_pair hdw1a4))))
  -- Core WLOG helper: given b3 meets p1 ∈ {x1,y1} (other q1) and p2 ∈ {x2,y2} (other q2), produces ColK T10 4!
  have hcore : ∀ (p1 q1 p2 q2 : Finset (Fin n)),
      T10 = {w0, p1, q1, p2, q2, b3, b4, a3, a4, w1} →
      ({w0, p1, q1, p2, q2, b3, b4} : Finset _) = {w0, x1, y1, x2, y2, b3, b4} →
      p1 ≠ q1 → p1 ≠ p2 → p1 ≠ q2 → q1 ≠ p2 → q1 ≠ q2 → p2 ≠ q2 →
      p1 ≠ b3 → q1 ≠ b3 → p2 ≠ b3 → q2 ≠ b3 → p1 ≠ b4 → q1 ≠ b4 → p2 ≠ b4 → q2 ≠ b4 →
      q1 ≠ a3 → q1 ≠ a4 → q2 ≠ a3 → q2 ≠ a4 →
      Disjoint w0 p1 → Disjoint w0 q1 → Disjoint p1 q1 →
      Disjoint w0 p2 → Disjoint w0 q2 → Disjoint p2 q2 →
      ¬ Disjoint b3 p1 → ¬ Disjoint b3 p2 → ¬ (Disjoint b4 p1 ∧ Disjoint b4 q1) → ¬ (Disjoint b4 p2 ∧ Disjoint b4 q2) →
      ColK T10 4 := by
    intro p1 q1 p2 q2 hT' hS7' hp1q1 hp1p2 hp1q2 hq1p2 hq1q2 hp2q2 hp1b3 hq1b3 hp2b3 hq2b3 hp1b4 hq1b4 hp2b4 hq2b4
      hq1a3 hq1a4 hq2a3 hq2a4 hdw0p1 hdw0q1 hdp1q1 hdw0p2 hdw0q2 hdp2q2 hnb3p1 hnb3p2 hnb41 hnb42
    have hcap7' : CapK ({w0, p1, q1, p2, q2, b3, b4} : Finset _) 2 := hS7'.symm ▸ hcap7
    -- Helper: if 3 distinct elements of S7 pairwise meet, contradiction with hcap7'!
    have hno3_S7 : ∀ (u v r : Finset (Fin n)),
        u ∈ ({w0, p1, q1, p2, q2, b3, b4} : Finset _) → v ∈ ({w0, p1, q1, p2, q2, b3, b4} : Finset _) →
        r ∈ ({w0, p1, q1, p2, q2, b3, b4} : Finset _) → u ≠ v → u ≠ r → v ≠ r →
        ¬ Disjoint u v → ¬ Disjoint u r → ¬ Disjoint v r → False := by
      intro u v r hu hv hr huv hur hvr h1 h2 h3
      have h3c : ({u, v, r} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, hur]),
            Finset.card_insert_of_notMem (by simp [hvr]), Finset.card_singleton]
      have hle := hcap7' {u, v, r} (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption) (by
        intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact inter_nonempty_of_not_disj h1
        · exact inter_nonempty_of_not_disj h2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj h1
        · exact (hab rfl).elim
        · exact inter_nonempty_of_not_disj h3
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj h2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj h3
        · exact (hab rfl).elim)
      omega
    have hdp1p2 : Disjoint p1 p2 := by
      by_contra hnd; exact hno3_S7 b3 p1 p2 (by simp) (by simp) (by simp) hp1b3.symm hp2b3.symm hp1p2 hnb3p1 hnb3p2 hnd
    have hnoK4 : ∀ (u v r s : Finset (Fin n)),
        u ∈ T10 → v ∈ T10 → r ∈ T10 → s ∈ T10 →
        u ≠ v → u ≠ r → u ≠ s → v ≠ r → v ≠ s → r ≠ s →
        Disjoint u v → Disjoint u r → Disjoint u s → Disjoint v r → Disjoint v s → Disjoint r s → False := by
      intro u v r s hu hv hr hs huv hur hus hvr hvs hrs d1 d2 d3 d4 d5 d6
      apply hK4
      refine ⟨{u, v, r, s}, ?_, ?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [huv, hur, hus]),
            Finset.card_insert_of_notMem (by simp [hvr, hvs]),
            Finset.card_insert_of_notMem (by simp [hrs]), Finset.card_singleton]
      · intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact d1
        · exact d2
        · exact d3
        · exact d1.symm
        · exact (hab rfl).elim
        · exact d4
        · exact d5
        · exact d2.symm
        · exact d4.symm
        · exact (hab rfl).elim
        · exact d6
        · exact d3.symm
        · exact d5.symm
        · exact d6.symm
        · exact (hab rfl).elim
    have hw0_ne : ∀ u ∈ ({p1, q1, p2, q2} : Finset _), w0 ≠ u := fun u hu h => by
      have h10 : ({w0, p1, q1, p2, q2, b3, b4, a3, a4, w1} : Finset _).card = 10 := hT' ▸ hT10c
      have hnd' : [w0, p1, q1, p2, q2, b3, b4, a3, a4, w1].Nodup :=
        nodup_of_toFinset_card _ (by rw [show [w0, p1, q1, p2, q2, b3, b4, a3, a4, w1].toFinset = {w0, p1, q1, p2, q2, b3, b4, a3, a4, w1} from by ext z; simp]; exact h10)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hnd'.1.1 h
      · exact hnd'.1.2.1 h
      · exact hnd'.1.2.2.1 h
      · exact hnd'.1.2.2.2.1 h
    have hnq1p2 : ¬ Disjoint q1 p2 := fun hd =>
      hnoK4 w0 p1 q1 p2 (hT' ▸ by simp) (hT' ▸ by simp) (hT' ▸ by simp) (hT' ▸ by simp)
        (hw0_ne p1 (by simp)) (hw0_ne q1 (by simp)) (hw0_ne p2 (by simp)) hp1q1 hp1p2 hq1p2
        hdw0p1 hdw0q1 hdw0p2 hdp1q1 hdp1p2 hd
    have hnq2p1 : ¬ Disjoint q2 p1 := fun hd =>
      hnoK4 w0 p1 p2 q2 (hT' ▸ by simp) (hT' ▸ by simp) (hT' ▸ by simp) (hT' ▸ by simp)
        (hw0_ne p1 (by simp)) (hw0_ne p2 (by simp)) (hw0_ne q2 (by simp)) hp1p2 hp1q2 hp2q2
        hdw0p1 hdw0p2 hdw0q2 hdp1p2 hd.symm hdp2q2
    have hdb3q1 : Disjoint b3 q1 := by
      by_contra hnd; exact hno3_S7 b3 q1 p2 (by simp) (by simp) (by simp) hq1b3.symm hp2b3.symm hq1p2 hnd hnb3p2 hnq1p2
    have hdb3q2 : Disjoint b3 q2 := by
      by_contra hnd; exact hno3_S7 b3 p1 q2 (by simp) (by simp) (by simp) hp1b3.symm hq2b3.symm hp1q2 hnb3p1 hnd (fun h => hnq2p1 h.symm)
    by_cases hdq1q2 : Disjoint q1 q2
    · have hsub : T10 ⊆ {b3, q1, q2} ∪ ({w0, p1, p2} ∪ ({b4, a4} ∪ {w1, a3})) := by
        rw [hT']; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple hdb3q1 hdb3q2 hdq1q2)
        (colK_union (colK_of_triple hdw0p1 hdw0p2 hdp1p2) (colK_union (colK_of_pair hda4b4.symm) (colK_of_pair hdw1a3))))
    -- Now ¬ Disjoint q1 q2! So b4 is disjoint from both q1 and q2!
    have hdb4q12 : Disjoint b4 q1 ∧ Disjoint b4 q2 := by
      have h1 : Disjoint b4 q1 ∨ Disjoint b4 q2 := by
        by_contra hboth; push Not at hboth
        exact hno3_S7 b4 q1 q2 (by simp) (by simp) (by simp) hq1b4.symm hq2b4.symm hq1q2 hboth.1 hboth.2 hdq1q2
      rcases h1 with hq1 | hq2
      · have hnp1 : ¬ Disjoint b4 p1 := fun hp1 => hnb41 ⟨hp1, hq1⟩
        refine ⟨hq1, ?_⟩
        by_contra hnd; exact hno3_S7 b4 p1 q2 (by simp) (by simp) (by simp) hp1b4.symm hq2b4.symm hp1q2 hnp1 hnd (fun h => hnq2p1 h.symm)
      · have hnp2 : ¬ Disjoint b4 p2 := fun hp2 => hnb42 ⟨hp2, hq2⟩
        refine ⟨?_, hq2⟩
        by_contra hnd; exact hno3_S7 b4 q1 p2 (by simp) (by simp) (by simp) hq1b4.symm hp2b4.symm hq1p2 hnd hnp2 hnq1p2
    -- Since ¬ Disjoint q1 q2 and ¬ Disjoint a3 a4, CapK T10 3 on {q1, q2, a3, a4} forces a cross disjoint pair!
    have hcross : Disjoint a3 q1 ∨ Disjoint a3 q2 ∨ Disjoint a4 q1 ∨ Disjoint a4 q2 := by
      by_contra hnone; push Not at hnone
      rcases hnone with ⟨h1, h2, h3, h4⟩
      have h4c : ({q1, q2, a3, a4} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hq1q2, hq1a3, hq1a4]),
            Finset.card_insert_of_notMem (by simp [hq2a3, hq2a4]),
            Finset.card_insert_of_notMem (by simp [ha3a4]), Finset.card_singleton]
      have hle := hcap10 {q1, q2, a3, a4} (by rw [hT']; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl <;> simp) (by
        intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact inter_nonempty_of_not_disj hdq1q2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj h1
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj h3
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hdq1q2
        · exact (hab rfl).elim
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj h2
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj h4
        · exact inter_nonempty_of_not_disj h1
        · exact inter_nonempty_of_not_disj h2
        · exact (hab rfl).elim
        · exact inter_nonempty_of_not_disj hda34
        · exact inter_nonempty_of_not_disj h3
        · exact inter_nonempty_of_not_disj h4
        · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj hda34
        · exact (hab rfl).elim)
      omega
    rcases hcross with h | h | h | h
    · have hsub : T10 ⊆ {b3, a3, q1} ∪ ({w0, p1, p2} ∪ ({b4, q2} ∪ {w1, a4})) := by
        rw [hT']; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple hda3b3.symm hdb3q1 h)
        (colK_union (colK_of_triple hdw0p1 hdw0p2 hdp1p2) (colK_union (colK_of_pair hdb4q12.2) (colK_of_pair hdw1a4))))
    · have hsub : T10 ⊆ {b3, a3, q2} ∪ ({w0, p1, p2} ∪ ({b4, q1} ∪ {w1, a4})) := by
        rw [hT']; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple hda3b3.symm hdb3q2 h)
        (colK_union (colK_of_triple hdw0p1 hdw0p2 hdp1p2) (colK_union (colK_of_pair hdb4q12.1) (colK_of_pair hdw1a4))))
    · have hsub : T10 ⊆ {b4, a4, q1} ∪ ({w0, p1, p2} ∪ ({b3, q2} ∪ {w1, a3})) := by
        rw [hT']; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple hda4b4.symm hdb4q12.1 h)
        (colK_union (colK_of_triple hdw0p1 hdw0p2 hdp1p2) (colK_union (colK_of_pair hdb3q2) (colK_of_pair hdw1a3))))
    · have hsub : T10 ⊆ {b4, a4, q2} ∪ ({w0, p1, p2} ∪ ({b3, q1} ∪ {w1, a3})) := by
        rw [hT']; intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple hda4b4.symm hdb4q12.2 h)
        (colK_union (colK_of_triple hdw0p1 hdw0p2 hdp1p2) (colK_union (colK_of_pair hdb3q1) (colK_of_pair hdw1a3))))
  have h1 : ¬ Disjoint b3 x1 ∨ ¬ Disjoint b3 y1 := not_and_or.mp hb3_1
  have h2 : ¬ Disjoint b3 x2 ∨ ¬ Disjoint b3 y2 := not_and_or.mp hb3_2
  have hnd10_orig : [w0, x1, y1, x2, y2, b3, b4, a3, a4, w1].Nodup :=
    nodup_of_toFinset_card _ (by rw [show [w0, x1, y1, x2, y2, b3, b4, a3, a4, w1].toFinset = T10 from by rw [hTeq]; ext z; simp]; exact hT10c)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd10_orig
  have hx1a3 : x1 ≠ a3 := hnd10_orig.2.1.2.2.2.2.2.1
  have hx1a4 : x1 ≠ a4 := hnd10_orig.2.1.2.2.2.2.2.2.1
  have hx2a3 : x2 ≠ a3 := hnd10_orig.2.2.2.1.2.2.2.1
  have hx2a4 : x2 ≠ a4 := hnd10_orig.2.2.2.1.2.2.2.2.1
  rcases h1 with hx1 | hy1 <;> rcases h2 with hx2 | hy2
  · exact hcore x1 y1 x2 y2 hTeq rfl hx1y1 hx1x2 hx1y2 hy1x2 hy1y2 hx2y2 hx1b3 hy1b3 hx2b3 hy2b3 hx1b4 hy1b4 hx2b4 hy2b4 hy1a3 hy1a4 hy2a3 hy2a4 hdw0x1 hdw0y1 hdx1y1 hdw0x2 hdw0y2 hdx2y2 hx1 hx2 hb4_1 hb4_2
  · exact hcore x1 y1 y2 x2
      (by rw [hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
      hx1y1 hx1y2 hx1x2 hy1y2 hy1x2 (Ne.symm hx2y2) hx1b3 hy1b3 hy2b3 hx2b3 hx1b4 hy1b4 hy2b4 hx2b4 hy1a3 hy1a4 hx2a3 hx2a4 hdw0x1 hdw0y1 hdx1y1 hdw0y2 hdw0x2 hdx2y2.symm hx1 hy2 hb4_1 (fun h => hb4_2 ⟨h.2, h.1⟩)
  · exact hcore y1 x1 x2 y2
      (by rw [hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
      (Ne.symm hx1y1) hy1x2 hy1y2 hx1x2 hx1y2 hx2y2 hy1b3 hx1b3 hx2b3 hy2b3 hy1b4 hx1b4 hx2b4 hy2b4 hx1a3 hx1a4 hy2a3 hy2a4 hdw0y1 hdw0x1 hdx1y1.symm hdw0x2 hdw0y2 hdx2y2 hy1 hx2 (fun h => hb4_1 ⟨h.2, h.1⟩) hb4_2
  · exact hcore y1 x1 y2 x2
      (by rw [hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
      (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))
      (Ne.symm hx1y1) hy1y2 hy1x2 hx1y2 hx1x2 (Ne.symm hx2y2) hy1b3 hx1b3 hy2b3 hx2b3 hy1b4 hx1b4 hy2b4 hx2b4 hx1a3 hx1a4 hx2a3 hx2a4 hdw0y1 hdw0x1 hdx1y1.symm hdw0y2 hdw0x2 hdx2y2.symm hy1 hy2 (fun h => hb4_1 ⟨h.2, h.1⟩) (fun h => hb4_2 ⟨h.2, h.1⟩)

/-- Helper for `colK_10_case_mtri1` Case (i): `¬ Disjoint w1 a4`. -/
private lemma colK_10_case_mtri1_meet {n : ℕ}
    (x y z b2 b3 b4 a2 a3 a4 w1 : Finset (Fin n))
    (T10 : Finset (Finset (Fin n)))
    (hTeq : T10 = {x, y, z, b2, b3, b4, a2, a3, a4, w1})
    (hT10c : T10.card = 10)
    (hcap10 : CapK T10 3)
    (hK4 : ¬ ∃ K ⊆ T10, K.card = 4 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b)
    (hdxy : Disjoint x y) (hdxz : Disjoint x z) (hdyz : Disjoint y z)
    (hdb23 : Disjoint b2 b3) (hdb24 : Disjoint b2 b4) (hdb34 : Disjoint b3 b4)
    (hda2b2 : Disjoint a2 b2) (hda3b3 : Disjoint a3 b3)
    (hdw1a2 : Disjoint w1 a2) (hdw1a3 : Disjoint w1 a3)
    (hda23 : ¬ Disjoint a2 a3) (hda4b2 : ¬ Disjoint a4 b2) (hda4b3 : ¬ Disjoint a4 b3)
    (hdw1a4 : ¬ Disjoint w1 a4)
    (hmw1 : ∀ v ∈ ({x, y, z, b2, b3, b4} : Finset (Finset (Fin n))), (w1 ∩ v).Nonempty) :
    ColK T10 4 := by
  classical
  have hnodup : [x, y, z, b2, b3, b4, a2, a3, a4, w1].Nodup := by
    have hL : T10 = [x, y, z, b2, b3, b4, a2, a3, a4, w1].toFinset := by rw [hTeq]; ext t; simp
    exact nodup_of_toFinset_card _ (by rw [← hL, hT10c]; rfl)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hxy, hxz, hxb2, hxb3, hxb4, hxa2, hxa3, hxa4, hxw1⟩,
    ⟨hyz, hyb2, hyb3, hyb4, hya2, hya3, hya4, hyw1⟩,
    ⟨hzb2, hzb3, hzb4, hza2, hza3, hza4, hzw1⟩,
    ⟨hb2b3, hb2b4, _, _, hb2a4, hb2w1⟩,
    ⟨hb3b4, _, _, hb3a4, hb3w1⟩,
    ⟨hb4a2, hb4a3, _, _⟩,
    ⟨ha2a3, _, _⟩, ⟨_, _⟩, ⟨ha4w1⟩⟩
  have hnoK4 : ∀ (u v r s : Finset (Fin n)),
      u ∈ T10 → v ∈ T10 → r ∈ T10 → s ∈ T10 →
      u ≠ v → u ≠ r → u ≠ s → v ≠ r → v ≠ s → r ≠ s →
      Disjoint u v → Disjoint u r → Disjoint u s → Disjoint v r → Disjoint v s → Disjoint r s → False := by
    intro u v r s hu hv hr hs huv hur hus hvr hvs hrs d1 d2 d3 d4 d5 d6
    apply hK4; refine ⟨{u, v, r, s}, ?_, ?_, ?_⟩
    · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [huv, hur, hus]),
          Finset.card_insert_of_notMem (by simp [hvr, hvs]),
          Finset.card_insert_of_notMem (by simp [hrs]), Finset.card_singleton]
    · intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact d1
      · exact d2
      · exact d3
      · exact d1.symm
      · exact (hab rfl).elim
      · exact d4
      · exact d5
      · exact d2.symm
      · exact d4.symm
      · exact (hab rfl).elim
      · exact d6
      · exact d3.symm
      · exact d5.symm
      · exact d6.symm
      · exact (hab rfl).elim
  have hno4_ind : ∀ (u v r s : Finset (Fin n)),
      u ∈ T10 → v ∈ T10 → r ∈ T10 → s ∈ T10 →
      u ≠ v → u ≠ r → u ≠ s → v ≠ r → v ≠ s → r ≠ s →
      ¬ Disjoint u v → ¬ Disjoint u r → ¬ Disjoint u s → ¬ Disjoint v r → ¬ Disjoint v s → ¬ Disjoint r s → False := by
    intro u v r s hu hv hr hs huv hur hus hvr hvs hrs m1 m2 m3 m4 m5 m6
    have h4c : ({u, v, r, s} : Finset _).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hur, hus]),
          Finset.card_insert_of_notMem (by simp [hvr, hvs]),
          Finset.card_insert_of_notMem (by simp [hrs]), Finset.card_singleton]
    have hle := hcap10 {u, v, r, s} (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption) (by
      intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact inter_nonempty_of_not_disj m1
      · exact inter_nonempty_of_not_disj m2
      · exact inter_nonempty_of_not_disj m3
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m1
      · exact (hab rfl).elim
      · exact inter_nonempty_of_not_disj m4
      · exact inter_nonempty_of_not_disj m5
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m2
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m4
      · exact (hab rfl).elim
      · exact inter_nonempty_of_not_disj m6
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m3
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m5
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m6
      · exact (hab rfl).elim)
    omega
  have hmeet_b23 : ∀ v ∈ ({x, y, z} : Finset _), ¬ Disjoint v a4 → Disjoint v b2 ∧ Disjoint v b3 := by
    intro v hv hnd
    have hvT : v ∈ T10 := by rw [hTeq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; rcases hv with rfl | rfl | rfl <;> simp
    have hvw : ¬ Disjoint w1 v := not_disj_of_meet (hmw1 v (by simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; rcases hv with rfl | rfl | rfl <;> simp))
    have hne : v ≠ b2 ∧ v ≠ b3 ∧ v ≠ a4 ∧ v ≠ w1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl; exact ⟨hxb2, hxb3, hxa4, hxw1⟩; exact ⟨hyb2, hyb3, hya4, hyw1⟩; exact ⟨hzb2, hzb3, hza4, hzw1⟩
    refine ⟨?_, ?_⟩
    · by_contra hnb2
      exact hno4_ind v b2 a4 w1 hvT (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp)
        hne.1 hne.2.2.1 hne.2.2.2 hb2a4 hb2w1 ha4w1 hnb2 hnd (fun h => hvw h.symm)
        (fun h => hda4b2 h.symm) (fun h => not_disj_of_meet (hmw1 b2 (by simp)) h.symm) (fun h => hdw1a4 h.symm)
    · by_contra hnb3
      exact hno4_ind v b3 a4 w1 hvT (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp)
        hne.2.1 hne.2.2.1 hne.2.2.2 hb3a4 hb3w1 ha4w1 hnb3 hnd (fun h => hvw h.symm)
        (fun h => hda4b3 h.symm) (fun h => not_disj_of_meet (hmw1 b3 (by simp)) h.symm) (fun h => hdw1a4 h.symm)
  have hone : ∀ (p q r : Finset (Fin n)),
      ({p, q, r} : Finset _) = {x, y, z} → p ∈ T10 →
      p ≠ b2 → p ≠ b3 → p ≠ b4 → p ≠ a2 → p ≠ a3 →
      Disjoint q r → Disjoint q a4 → Disjoint r a4 → Disjoint p b2 → Disjoint p b3 → ColK T10 4 := by
    intro p q r h1 hpT hpb2 hpb3 hpb4 hpa2 hpa3 hdqr hdqa4 hdra4 hdpb2 hdpb3
    have hsub_xyz : ∀ (S : Finset (Finset (Fin n))),
        p ∈ S → q ∈ S → r ∈ S → b2 ∈ S → b3 ∈ S → b4 ∈ S → a2 ∈ S → a3 ∈ S → a4 ∈ S → w1 ∈ S → T10 ⊆ S := by
      intro S hpS hqS hrS hb2S hb3S hb4S ha2S ha3S ha4S hw1S t ht
      rw [hTeq] at ht; have h1' := Finset.ext_iff.mp h1 t
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht h1'
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases h1'.mpr (Or.inl rfl) with rfl | rfl | rfl <;> assumption
      · rcases h1'.mpr (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> assumption
      · rcases h1'.mpr (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> assumption
      · exact hb2S
      · exact hb3S
      · exact hb4S
      · exact ha2S
      · exact ha3S
      · exact ha4S
      · exact hw1S
    by_cases hdb4a2 : Disjoint b4 a2
    · have hsub : T10 ⊆ {q, r, a4} ∪ ({p, b2, b3} ∪ ({b4, a2} ∪ {w1, a3})) :=
        hsub_xyz _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      exact colK_mono hsub (colK_union (colK_of_triple hdqr hdqa4 hdra4)
        (colK_union (colK_of_triple hdpb2 hdpb3 hdb23) (colK_union (colK_of_pair hdb4a2) (colK_of_pair hdw1a3))))
    by_cases hdb4a3 : Disjoint b4 a3
    · have hsub : T10 ⊆ {q, r, a4} ∪ ({p, b2, b3} ∪ ({b4, a3} ∪ {w1, a2})) :=
        hsub_xyz _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      exact colK_mono hsub (colK_union (colK_of_triple hdqr hdqa4 hdra4)
        (colK_union (colK_of_triple hdpb2 hdpb3 hdb23) (colK_union (colK_of_pair hdb4a3) (colK_of_pair hdw1a2))))
    by_cases hdpb4 : Disjoint p b4
    · exact (hnoK4 p b2 b3 b4 hpT (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hpb2 hpb3 hpb4 hb2b3 hb2b4 hb3b4 hdpb2 hdpb3 hdpb4 hdb23 hdb24 hdb34).elim
    by_cases hdpa2 : Disjoint p a2
    · have hsub : T10 ⊆ {p, b2, a2} ∪ ({q, r, a4} ∪ ({w1, a3} ∪ {b3, b4})) :=
        hsub_xyz _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      exact colK_mono hsub (colK_union (colK_of_triple hdpb2 hdpa2 hda2b2.symm)
        (colK_union (colK_of_triple hdqr hdqa4 hdra4) (colK_union (colK_of_pair hdw1a3) (colK_of_pair hdb34))))
    by_cases hdpa3 : Disjoint p a3
    · have hsub : T10 ⊆ {p, b3, a3} ∪ ({q, r, a4} ∪ ({w1, a2} ∪ {b2, b4})) :=
        hsub_xyz _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      exact colK_mono hsub (colK_union (colK_of_triple hdpb3 hdpa3 hda3b3.symm)
        (colK_union (colK_of_triple hdqr hdqa4 hdra4) (colK_union (colK_of_pair hdw1a2) (colK_of_pair hdb24))))
    exact (hno4_ind p b4 a2 a3 hpT (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp)
      hpb4 hpa2 hpa3 hb4a2 hb4a3 ha2a3 hdpb4 hdpa2 hdpa3 hdb4a2 hdb4a3 hda23).elim
  by_cases hxa4d : Disjoint x a4 <;> by_cases hya4d : Disjoint y a4 <;> by_cases hza4d : Disjoint z a4
  · exact (hnoK4 x y z a4 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa4 hyz hya4 hza4 hdxy hdxz hxa4d hdyz hya4d hza4d).elim
  · have hz23 := hmeet_b23 z (by simp) hza4d
    exact hone z x y (triple_rot2 _ _ _) (hTeq ▸ by simp) hzb2 hzb3 hzb4 hza2 hza3 hdxy hxa4d hya4d hz23.1 hz23.2
  · have hy23 := hmeet_b23 y (by simp) hya4d
    exact hone y x z (triple_swap12 _ _ _) (hTeq ▸ by simp) hyb2 hyb3 hyb4 hya2 hya3 hdxz hxa4d hza4d hy23.1 hy23.2
  · have hy23 := hmeet_b23 y (by simp) hya4d; have hz23 := hmeet_b23 z (by simp) hza4d
    exact (hnoK4 y z b2 b3 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hyz hyb2 hyb3 hzb2 hzb3 hb2b3 hdyz hy23.1 hy23.2 hz23.1 hz23.2 hdb23).elim
  · have hx23 := hmeet_b23 x (by simp) hxa4d
    exact hone x y z rfl (hTeq ▸ by simp) hxb2 hxb3 hxb4 hxa2 hxa3 hdyz hya4d hza4d hx23.1 hx23.2
  · have hx23 := hmeet_b23 x (by simp) hxa4d; have hz23 := hmeet_b23 z (by simp) hza4d
    exact (hnoK4 x z b2 b3 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxz hxb2 hxb3 hzb2 hzb3 hb2b3 hdxz hx23.1 hx23.2 hz23.1 hz23.2 hdb23).elim
  · have hx23 := hmeet_b23 x (by simp) hxa4d; have hy23 := hmeet_b23 y (by simp) hya4d
    exact (hnoK4 x y b2 b3 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxb2 hxb3 hyb2 hyb3 hb2b3 hdxy hx23.1 hx23.2 hy23.1 hy23.2 hdb23).elim
  · have hx23 := hmeet_b23 x (by simp) hxa4d; have hy23 := hmeet_b23 y (by simp) hya4d
    exact (hnoK4 x y b2 b3 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxb2 hxb3 hyb2 hyb3 hb2b3 hdxy hx23.1 hx23.2 hy23.1 hy23.2 hdb23).elim

/-- **10-vertex subcase `|M_tri| = 1`**: `K1 = {x, y, z}` (`K_3`), `B = {b2, b3, b4}` (`K_3`),
`a2, a3, a4` with `w1` meeting all of `K1 ∪ B` and disjoint from `a2, a3`. -/
private lemma colK_10_case_mtri1 {n : ℕ}
    (x y z b2 b3 b4 a2 a3 a4 w1 : Finset (Fin n))
    (T10 : Finset (Finset (Fin n)))
    (hTeq : T10 = {x, y, z, b2, b3, b4, a2, a3, a4, w1})
    (hT10c : T10.card = 10)
    (hcap10 : CapK T10 3)
    (hdxy : Disjoint x y) (hdxz : Disjoint x z) (hdyz : Disjoint y z)
    (hdb23 : Disjoint b2 b3) (hdb24 : Disjoint b2 b4) (hdb34 : Disjoint b3 b4)
    (hda2b2 : Disjoint a2 b2) (hda3b3 : Disjoint a3 b3) (hda4b4 : Disjoint a4 b4)
    (hdw1a2 : Disjoint w1 a2) (hdw1a3 : Disjoint w1 a3)
    (hmw1 : ∀ v ∈ ({x, y, z, b2, b3, b4} : Finset (Finset (Fin n))), (w1 ∩ v).Nonempty) :
    ColK T10 4 := by
  classical
  have hnodup : [x, y, z, b2, b3, b4, a2, a3, a4, w1].Nodup := by
    have hL : T10 = [x, y, z, b2, b3, b4, a2, a3, a4, w1].toFinset := by rw [hTeq]; ext t; simp
    exact nodup_of_toFinset_card _ (by rw [← hL, hT10c]; rfl)
  -- Helper: any 4 distinct elements of T10 cannot all meet, nor all be pairwise disjoint!
  by_cases hK4 : ∃ K ⊆ T10, K.card = 4 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b
  · exact colK_10_of_K4_and_alpha_le_3 hT10c hcap10 hK4
  have hnoK4 : ∀ (u v r s : Finset (Fin n)),
      u ∈ T10 → v ∈ T10 → r ∈ T10 → s ∈ T10 →
      u ≠ v → u ≠ r → u ≠ s → v ≠ r → v ≠ s → r ≠ s →
      Disjoint u v → Disjoint u r → Disjoint u s → Disjoint v r → Disjoint v s → Disjoint r s → False := by
    intro u v r s hu hv hr hs huv hur hus hvr hvs hrs d1 d2 d3 d4 d5 d6
    apply hK4; refine ⟨{u, v, r, s}, ?_, ?_, ?_⟩
    · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [huv, hur, hus]),
          Finset.card_insert_of_notMem (by simp [hvr, hvs]),
          Finset.card_insert_of_notMem (by simp [hrs]), Finset.card_singleton]
    · intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact d1
      · exact d2
      · exact d3
      · exact d1.symm
      · exact (hab rfl).elim
      · exact d4
      · exact d5
      · exact d2.symm
      · exact d4.symm
      · exact (hab rfl).elim
      · exact d6
      · exact d3.symm
      · exact d5.symm
      · exact d6.symm
      · exact (hab rfl).elim
  have hno4_ind : ∀ (u v r s : Finset (Fin n)),
      u ∈ T10 → v ∈ T10 → r ∈ T10 → s ∈ T10 →
      u ≠ v → u ≠ r → u ≠ s → v ≠ r → v ≠ s → r ≠ s →
      ¬ Disjoint u v → ¬ Disjoint u r → ¬ Disjoint u s → ¬ Disjoint v r → ¬ Disjoint v s → ¬ Disjoint r s → False := by
    intro u v r s hu hv hr hs huv hur hus hvr hvs hrs m1 m2 m3 m4 m5 m6
    have h4c : ({u, v, r, s} : Finset _).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hur, hus]),
          Finset.card_insert_of_notMem (by simp [hvr, hvs]),
          Finset.card_insert_of_notMem (by simp [hrs]), Finset.card_singleton]
    have hle := hcap10 {u, v, r, s} (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption) (by
      intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact inter_nonempty_of_not_disj m1
      · exact inter_nonempty_of_not_disj m2
      · exact inter_nonempty_of_not_disj m3
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m1
      · exact (hab rfl).elim
      · exact inter_nonempty_of_not_disj m4
      · exact inter_nonempty_of_not_disj m5
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m2
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m4
      · exact (hab rfl).elim
      · exact inter_nonempty_of_not_disj m6
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m3
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m5
      · rw [Finset.inter_comm]; exact inter_nonempty_of_not_disj m6
      · exact (hab rfl).elim)
    omega
  -- Check pairs inside A = {a2, a3, a4}
  by_cases hda23 : Disjoint a2 a3
  · have hsub : T10 ⊆ {w1, a2, a3} ∪ ({x, y, z} ∪ ({b2, b3, b4} ∪ {a4})) := by
      rw [hTeq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hdw1a2 hdw1a3 hda23)
      (colK_union (colK_of_triple hdxy hdxz hdyz) (colK_union (colK_of_triple hdb23 hdb24 hdb34) (colK_singleton a4))))
  by_cases hda24 : Disjoint a2 a4
  · have hsub : T10 ⊆ {a2, a4} ∪ ({w1, a3} ∪ ({x, y, z} ∪ {b2, b3, b4})) := by
      rw [hTeq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_pair hda24)
      (colK_union (colK_of_pair hdw1a3) (colK_union (colK_of_triple hdxy hdxz hdyz) (colK_of_triple hdb23 hdb24 hdb34))))
  by_cases hda34 : Disjoint a3 a4
  · have hsub : T10 ⊆ {a3, a4} ∪ ({w1, a2} ∪ ({x, y, z} ∪ {b2, b3, b4})) := by
      rw [hTeq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_pair hda34)
      (colK_union (colK_of_pair hdw1a2) (colK_union (colK_of_triple hdxy hdxz hdyz) (colK_of_triple hdb23 hdb24 hdb34))))
  -- Check cross pairs (a2,b3), (a3,b2), (a4,b2), (a4,b3)
  by_cases hda2b3 : Disjoint a2 b3
  · have hsub : T10 ⊆ {x, y, z} ∪ ({b2, b3, a2} ∪ ({b4, a4} ∪ {w1, a3})) := by
      rw [hTeq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hdxy hdxz hdyz)
      (colK_union (colK_of_triple hdb23 hda2b2.symm hda2b3.symm) (colK_union (colK_of_pair hda4b4.symm) (colK_of_pair hdw1a3))))
  by_cases hda3b2 : Disjoint a3 b2
  · have hsub : T10 ⊆ {x, y, z} ∪ ({b2, b3, a3} ∪ ({b4, a4} ∪ {w1, a2})) := by
      rw [hTeq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hdxy hdxz hdyz)
      (colK_union (colK_of_triple hdb23 hda3b2.symm hda3b3.symm) (colK_union (colK_of_pair hda4b4.symm) (colK_of_pair hdw1a2))))
  by_cases hda4b2 : Disjoint a4 b2
  · have hsub : T10 ⊆ {x, y, z} ∪ ({b2, b4, a4} ∪ ({b3, a3} ∪ {w1, a2})) := by
      rw [hTeq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hdxy hdxz hdyz)
      (colK_union (colK_of_triple hdb24 hda4b2.symm hda4b4.symm) (colK_union (colK_of_pair hda3b3.symm) (colK_of_pair hdw1a2))))
  by_cases hda4b3 : Disjoint a4 b3
  · have hsub : T10 ⊆ {x, y, z} ∪ ({b3, b4, a4} ∪ ({b2, a2} ∪ {w1, a3})) := by
      rw [hTeq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact colK_mono hsub (colK_union (colK_of_triple hdxy hdxz hdyz)
      (colK_union (colK_of_triple hdb34 hda4b3.symm hda4b4.symm) (colK_union (colK_of_pair hda2b2.symm) (colK_of_pair hdw1a3))))
  -- Unpack distinctness
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hxy, hxz, hxb2, hxb3, hxb4, hxa2, hxa3, hxa4, hxw1⟩,
    ⟨hyz, hyb2, hyb3, hyb4, hya2, hya3, hya4, hyw1⟩,
    ⟨hzb2, hzb3, hzb4, hza2, hza3, hza4, hzw1⟩,
    ⟨hb2b3, hb2b4, hb2a2, hb2a3, hb2a4, hb2w1⟩,
    ⟨hb3b4, hb3a2, hb3a3, hb3a4, hb3w1⟩,
    ⟨hb4a2, hb4a3, hb4a4, hb4w1⟩,
    ⟨ha2a3, ha2a4, _⟩, ⟨ha3a4, _⟩, ⟨ha4w1⟩⟩
  -- Split on Disjoint w1 a4!
  by_cases hdw1a4 : Disjoint w1 a4
  · -- Case (ii): Disjoint w1 a4! First check b4 vs a2, a3
    by_cases hdb4a2 : Disjoint b4 a2
    · have hsub : T10 ⊆ {x, y, z} ∪ ({b2, b4, a2} ∪ ({b3, a3} ∪ {w1, a4})) := by
        rw [hTeq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple hdxy hdxz hdyz)
        (colK_union (colK_of_triple hdb24 hda2b2.symm hdb4a2) (colK_union (colK_of_pair hda3b3.symm) (colK_of_pair hdw1a4))))
    by_cases hdb4a3 : Disjoint b4 a3
    · have hsub : T10 ⊆ {x, y, z} ∪ ({b3, b4, a3} ∪ ({b2, a2} ∪ {w1, a4})) := by
        rw [hTeq]; intro t ht; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact colK_mono hsub (colK_union (colK_of_triple hdxy hdxz hdyz)
        (colK_union (colK_of_triple hdb34 hda3b3.symm hdb4a3) (colK_union (colK_of_pair hda2b2.symm) (colK_of_pair hdw1a4))))
    -- Every v ∈ {x, y, z} hits {a2, a3, a4}!
    have hhitA : ∀ v ∈ ({x, y, z} : Finset _), Disjoint v a2 ∨ Disjoint v a3 ∨ Disjoint v a4 := by
      intro v hv; by_contra hnone; push Not at hnone
      have hvT : v ∈ T10 := by rw [hTeq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; rcases hv with rfl | rfl | rfl <;> simp
      have hneA : v ≠ a2 ∧ v ≠ a3 ∧ v ≠ a4 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl; exact ⟨hxa2, hxa3, hxa4⟩; exact ⟨hya2, hya3, hya4⟩; exact ⟨hza2, hza3, hza4⟩
      exact hno4_ind v a2 a3 a4 hvT (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp)
        hneA.1 hneA.2.1 hneA.2.2 ha2a3 ha2a4 ha3a4 hnone.1 hnone.2.1 hnone.2.2 hda23 hda24 hda34
    -- Helper: if 2 of K1 hit a_i and the 3rd hits a_j (distinct from a_i), 4 colors via {p, q, a_i} + {r, a_j} + B + {w1, a_k}!
    have h21 : ∀ (p q r ai aj ak : Finset (Fin n)),
        ({p, q, r} : Finset _) = {x, y, z} → ({ai, aj, ak} : Finset _) = {a2, a3, a4} →
        Disjoint p q → Disjoint p ai → Disjoint q ai → Disjoint r aj → Disjoint w1 ak → ColK T10 4 := by
      intro p q r ai aj ak h1 h2 hpq hpai hqai hraj hwak
      have hsub : T10 ⊆ {p, q, ai} ∪ ({r, aj} ∪ ({b2, b3, b4} ∪ {w1, ak})) := by
        rw [hTeq]; intro t ht
        have h1' := Finset.ext_iff.mp h1 t; have h2' := Finset.ext_iff.mp h2 t
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht h1' h2'
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases h1'.mpr (Or.inl rfl) with rfl | rfl | rfl <;> simp
        · rcases h1'.mpr (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> simp
        · rcases h1'.mpr (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> simp
        · simp
        · simp
        · simp
        · rcases h2'.mpr (Or.inl rfl) with rfl | rfl | rfl <;> simp
        · rcases h2'.mpr (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> simp
        · rcases h2'.mpr (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> simp
        · simp
      exact colK_mono hsub (colK_union (colK_of_triple hpq hpai hqai)
        (colK_union (colK_of_pair hraj) (colK_union (colK_of_triple hdb23 hdb24 hdb34) (colK_of_pair hwak))))
    -- Helper: bijection case! p hits ONLY a2 (meets a3,a4), q hits ONLY a3 (meets a2,a4), r hits ONLY a4 (meets a2,a3)
    have hbij : ∀ (p q r : Finset (Fin n)),
        ({p, q, r} : Finset _) = {x, y, z} →
        p ∈ T10 → q ∈ T10 → r ∈ T10 →
        p ≠ b2 → p ≠ a3 → p ≠ a4 → q ≠ b3 → q ≠ a2 → q ≠ a4 → r ≠ b4 → r ≠ a2 → r ≠ a3 →
        Disjoint p a2 → Disjoint q a3 → Disjoint r a4 →
        ¬ Disjoint p a3 → ¬ Disjoint p a4 → ¬ Disjoint q a2 → ¬ Disjoint q a4 → ¬ Disjoint r a2 → ¬ Disjoint r a3 →
        ColK T10 4 := by
      intro p q r h1 hpT hqT hrT hpb2 hpa3 hpa4 hqb3 hqa2 hqa4 hrb4 hra2 hra3
        hpa2 hqa3 hra4 hnpa3 hnpa4 hnqa2 hnqa4 hnra2 hnra3
      have hdpb2 : Disjoint p b2 := by
        by_contra hnd; exact hno4_ind p b2 a3 a4 hpT (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp)
          hpb2 hpa3 hpa4 hb2a3 hb2a4 ha3a4 hnd hnpa3 hnpa4 (fun h => hda3b2 h.symm) (fun h => hda4b2 h.symm) hda34
      have hdqb3 : Disjoint q b3 := by
        by_contra hnd; exact hno4_ind q b3 a2 a4 hqT (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp)
          hqb3 hqa2 hqa4 hb3a2 hb3a4 ha2a4 hnd hnqa2 hnqa4 (fun h => hda2b3 h.symm) (fun h => hda4b3 h.symm) hda24
      have hdrb4 : Disjoint r b4 := by
        by_contra hnd; exact hno4_ind r b4 a2 a3 hrT (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp)
          hrb4 hra2 hra3 hb4a2 hb4a3 ha2a3 hnd hnra2 hnra3 hdb4a2 hdb4a3 hda23
      have hsub : T10 ⊆ {p, a2, b2} ∪ ({q, a3, b3} ∪ ({r, a4, b4} ∪ {w1})) := by
        rw [hTeq]; intro t ht; have h1' := Finset.ext_iff.mp h1 t
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht h1'
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases h1'.mpr (Or.inl rfl) with rfl | rfl | rfl <;> simp
        · rcases h1'.mpr (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> simp
        · rcases h1'.mpr (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
      exact colK_mono hsub (colK_union (colK_of_triple hpa2 hdpb2 hda2b2)
        (colK_union (colK_of_triple hqa3 hdqb3 hda3b3) (colK_union (colK_of_triple hra4 hdrb4 hda4b4) (colK_singleton w1))))
    -- Check if any 2-1 pattern holds directly!
    by_cases h21_a2 : (Disjoint x a2 ∧ Disjoint y a2) ∨ (Disjoint x a2 ∧ Disjoint z a2) ∨ (Disjoint y a2 ∧ Disjoint z a2)
    · rcases h21_a2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hhitA z (by simp) with h3 | h3 | h3
        · exact (hnoK4 x y z a2 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa2 hyz hya2 hza2 hdxy hdxz h1 hdyz h2 h3).elim
        · exact h21 x y z a2 a3 a4 rfl rfl hdxy h1 h2 h3 hdw1a4
        · exact h21 x y z a2 a4 a3 rfl (triple_swap23 _ _ _) hdxy h1 h2 h3 hdw1a3
      · rcases hhitA y (by simp) with h3 | h3 | h3
        · exact (hnoK4 x y z a2 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa2 hyz hya2 hza2 hdxy hdxz h1 hdyz h3 h2).elim
        · exact h21 x z y a2 a3 a4 (triple_swap23 _ _ _) rfl hdxz h1 h2 h3 hdw1a4
        · exact h21 x z y a2 a4 a3 (triple_swap23 _ _ _) (triple_swap23 _ _ _) hdxz h1 h2 h3 hdw1a3
      · rcases hhitA x (by simp) with h3 | h3 | h3
        · exact (hnoK4 x y z a2 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa2 hyz hya2 hza2 hdxy hdxz h3 hdyz h1 h2).elim
        · exact h21 y z x a2 a3 a4 (triple_rot1 _ _ _) rfl hdyz h1 h2 h3 hdw1a4
        · exact h21 y z x a2 a4 a3 (triple_rot1 _ _ _) (triple_swap23 _ _ _) hdyz h1 h2 h3 hdw1a3
    by_cases h21_a3 : (Disjoint x a3 ∧ Disjoint y a3) ∨ (Disjoint x a3 ∧ Disjoint z a3) ∨ (Disjoint y a3 ∧ Disjoint z a3)
    · rcases h21_a3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hhitA z (by simp) with h3 | h3 | h3
        · exact h21 x y z a3 a2 a4 rfl (triple_swap12 _ _ _) hdxy h1 h2 h3 hdw1a4
        · exact (hnoK4 x y z a3 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa3 hyz hya3 hza3 hdxy hdxz h1 hdyz h2 h3).elim
        · exact h21 x y z a3 a4 a2 rfl (triple_rot1 _ _ _) hdxy h1 h2 h3 hdw1a2
      · rcases hhitA y (by simp) with h3 | h3 | h3
        · exact h21 x z y a3 a2 a4 (triple_swap23 _ _ _) (triple_swap12 _ _ _) hdxz h1 h2 h3 hdw1a4
        · exact (hnoK4 x y z a3 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa3 hyz hya3 hza3 hdxy hdxz h1 hdyz h3 h2).elim
        · exact h21 x z y a3 a4 a2 (triple_swap23 _ _ _) (triple_rot1 _ _ _) hdxz h1 h2 h3 hdw1a2
      · rcases hhitA x (by simp) with h3 | h3 | h3
        · exact h21 y z x a3 a2 a4 (triple_rot1 _ _ _) (triple_swap12 _ _ _) hdyz h1 h2 h3 hdw1a4
        · exact (hnoK4 x y z a3 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa3 hyz hya3 hza3 hdxy hdxz h3 hdyz h1 h2).elim
        · exact h21 y z x a3 a4 a2 (triple_rot1 _ _ _) (triple_rot1 _ _ _) hdyz h1 h2 h3 hdw1a2
    by_cases h21_a4 : (Disjoint x a4 ∧ Disjoint y a4) ∨ (Disjoint x a4 ∧ Disjoint z a4) ∨ (Disjoint y a4 ∧ Disjoint z a4)
    · rcases h21_a4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hhitA z (by simp) with h3 | h3 | h3
        · exact h21 x y z a4 a2 a3 rfl (triple_rot2 _ _ _) hdxy h1 h2 h3 hdw1a3
        · exact h21 x y z a4 a3 a2 rfl (triple_rev _ _ _) hdxy h1 h2 h3 hdw1a2
        · exact (hnoK4 x y z a4 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa4 hyz hya4 hza4 hdxy hdxz h1 hdyz h2 h3).elim
      · rcases hhitA y (by simp) with h3 | h3 | h3
        · exact h21 x z y a4 a2 a3 (triple_swap23 _ _ _) (triple_rot2 _ _ _) hdxz h1 h2 h3 hdw1a3
        · exact h21 x z y a4 a3 a2 (triple_swap23 _ _ _) (triple_rev _ _ _) hdxz h1 h2 h3 hdw1a2
        · exact (hnoK4 x y z a4 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa4 hyz hya4 hza4 hdxy hdxz h1 hdyz h3 h2).elim
      · rcases hhitA x (by simp) with h3 | h3 | h3
        · exact h21 y z x a4 a2 a3 (triple_rot1 _ _ _) (triple_rot2 _ _ _) hdyz h1 h2 h3 hdw1a3
        · exact h21 y z x a4 a3 a2 (triple_rot1 _ _ _) (triple_rev _ _ _) hdyz h1 h2 h3 hdw1a2
        · exact (hnoK4 x y z a4 (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) (hTeq ▸ by simp) hxy hxz hxa4 hyz hya4 hza4 hdxy hdxz h3 hdyz h1 h2).elim
    -- Now each of a2, a3, a4 is hit by AT MOST ONE of {x, y, z}, so it's a bijection!
    have hbij_from : ∀ (p q r : Finset (Fin n)), ({p, q, r} : Finset _) = {x, y, z} →
        Disjoint p a2 → Disjoint q a3 → Disjoint r a4 → ColK T10 4 := by
      intro p q r h1 hpa2 hqa3 hra4
      have hmemK : ∀ t ∈ ({x, y, z} : Finset _), t ∈ T10 ∧ t ≠ b2 ∧ t ≠ b3 ∧ t ≠ b4 ∧ t ≠ a2 ∧ t ≠ a3 ∧ t ≠ a4 := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact ⟨hTeq ▸ by simp, hxb2, hxb3, hxb4, hxa2, hxa3, hxa4⟩
        · exact ⟨hTeq ▸ by simp, hyb2, hyb3, hyb4, hya2, hya3, hya4⟩
        · exact ⟨hTeq ▸ by simp, hzb2, hzb3, hzb4, hza2, hza3, hza4⟩
      have hpK := hmemK p (h1 ▸ by simp)
      have hqK := hmemK q (h1 ▸ by simp)
      have hrK := hmemK r (h1 ▸ by simp)
      have hK3c : ({x, y, z} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
      have hnd3 : [p, q, r].Nodup := nodup_of_toFinset_card _ (by rw [show [p, q, r].toFinset = {x, y, z} from by rw [← h1]; ext t; simp]; exact hK3c)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd3
      have hno2_gen : ∀ (u v a : Finset (Fin n)),
          ((Disjoint x a ∧ Disjoint y a) ∨ (Disjoint x a ∧ Disjoint z a) ∨ (Disjoint y a ∧ Disjoint z a) → False) →
          u ∈ ({x, y, z} : Finset _) → v ∈ ({x, y, z} : Finset _) → u ≠ v → Disjoint u a → Disjoint v a → False := by
        intro u v a hno hu hv huv hdu hdv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact hno (Or.inl ⟨hdu, hdv⟩)
        · exact hno (Or.inr (Or.inl ⟨hdu, hdv⟩))
        · exact hno (Or.inl ⟨hdv, hdu⟩)
        · exact (huv rfl).elim
        · exact hno (Or.inr (Or.inr ⟨hdu, hdv⟩))
        · exact hno (Or.inr (Or.inl ⟨hdv, hdu⟩))
        · exact hno (Or.inr (Or.inr ⟨hdv, hdu⟩))
        · exact (huv rfl).elim
      exact hbij p q r h1 hpK.1 hqK.1 hrK.1 hpK.2.1 hpK.2.2.2.2.2.1 hpK.2.2.2.2.2.2
        hqK.2.2.1 hqK.2.2.2.2.1 hqK.2.2.2.2.2.2 hrK.2.2.2.1 hrK.2.2.2.2.1 hrK.2.2.2.2.2.1
        hpa2 hqa3 hra4
        (fun h => hno2_gen p q a3 h21_a3 (h1 ▸ by simp) (h1 ▸ by simp) hnd3.1.1 h hqa3)
        (fun h => hno2_gen p r a4 h21_a4 (h1 ▸ by simp) (h1 ▸ by simp) hnd3.1.2 h hra4)
        (fun h => hno2_gen p q a2 h21_a2 (h1 ▸ by simp) (h1 ▸ by simp) hnd3.1.1 hpa2 h)
        (fun h => hno2_gen q r a4 h21_a4 (h1 ▸ by simp) (h1 ▸ by simp) hnd3.2.1 h hra4)
        (fun h => hno2_gen p r a2 h21_a2 (h1 ▸ by simp) (h1 ▸ by simp) hnd3.1.2 hpa2 h)
        (fun h => hno2_gen q r a3 h21_a3 (h1 ▸ by simp) (h1 ▸ by simp) hnd3.2.1 hqa3 h)
    let K1 : Finset (Finset (Fin n)) := {x, y, z}
    let F2 := K1.filter fun t => Disjoint t a2
    let F3 := K1.filter fun t => Disjoint t a3
    let F4 := K1.filter fun t => Disjoint t a4
    have hK1_sub : K1 ⊆ F2 ∪ (F3 ∪ F4) := fun t ht => by
      rcases hhitA t ht with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h3⟩))
    have hF_le1 : ∀ (a : Finset (Fin n)),
        ((Disjoint x a ∧ Disjoint y a) ∨ (Disjoint x a ∧ Disjoint z a) ∨ (Disjoint y a ∧ Disjoint z a) → False) →
        (K1.filter fun t => Disjoint t a).card ≤ 1 := by
      intro a hno; by_contra hgt; push Not at hgt
      obtain ⟨P, hPsub, hPc⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ (K1.filter fun t => Disjoint t a).card)
      obtain ⟨u, v, huv, hPeq⟩ := Finset.card_eq_two.mp hPc
      have huF := hPsub (hPeq ▸ Finset.mem_insert_self u {v})
      have hvF := hPsub (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have huK := (Finset.mem_filter.mp huF).1; have hvK := (Finset.mem_filter.mp hvF).1
      have hdu := (Finset.mem_filter.mp huF).2; have hdv := (Finset.mem_filter.mp hvF).2
      simp only [K1, Finset.mem_insert, Finset.mem_singleton] at huK hvK
      rcases huK with rfl | rfl | rfl <;> rcases hvK with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact hno (Or.inl ⟨hdu, hdv⟩)
      · exact hno (Or.inr (Or.inl ⟨hdu, hdv⟩))
      · exact hno (Or.inl ⟨hdv, hdu⟩)
      · exact (huv rfl).elim
      · exact hno (Or.inr (Or.inr ⟨hdu, hdv⟩))
      · exact hno (Or.inr (Or.inl ⟨hdv, hdu⟩))
      · exact hno (Or.inr (Or.inr ⟨hdv, hdu⟩))
      · exact (huv rfl).elim
    have hF2le : F2.card ≤ 1 := hF_le1 a2 h21_a2
    have hF3le : F3.card ≤ 1 := hF_le1 a3 h21_a3
    have hF4le : F4.card ≤ 1 := hF_le1 a4 h21_a4
    have hK1c : K1.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hsum3 : 3 ≤ F2.card + F3.card + F4.card := by
      have h1 := Finset.card_le_card hK1_sub
      have h2 := Finset.card_union_le F2 (F3 ∪ F4)
      have h3 := Finset.card_union_le F3 F4
      omega
    obtain ⟨p, hpeq⟩ := Finset.card_eq_one.mp (by omega : F2.card = 1)
    obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp (by omega : F3.card = 1)
    obtain ⟨r, hreq⟩ := Finset.card_eq_one.mp (by omega : F4.card = 1)
    have hpF := hpeq ▸ Finset.mem_singleton_self p
    have hqF := hqeq ▸ Finset.mem_singleton_self q
    have hrF := hreq ▸ Finset.mem_singleton_self r
    have hpqr_eq : ({p, q, r} : Finset _) = {x, y, z} := by
      have hsub1 : ({p, q, r} : Finset _) ⊆ K1 := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp hpF).1
        · exact (Finset.mem_filter.mp hqF).1
        · exact (Finset.mem_filter.mp hrF).1
      have hsub2 : K1 ⊆ {p, q, r} := fun t ht => by
        have htU := hK1_sub ht; rw [hpeq, hqeq, hreq] at htU
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at htU ⊢
        rcases htU with rfl | rfl | rfl <;> simp
      exact Finset.Subset.antisymm hsub1 hsub2
    exact hbij_from p q r hpqr_eq (Finset.mem_filter.mp hpF).2 (Finset.mem_filter.mp hqF).2 (Finset.mem_filter.mp hrF).2
  · -- Case (i): ¬ Disjoint w1 a4!
    exact colK_10_case_mtri1_meet x y z b2 b3 b4 a2 a3 a4 w1 T10 hTeq hT10c hcap10 hK4
      hdxy hdxz hdyz hdb23 hdb24 hdb34 hda2b2 hda3b3 hdw1a2 hdw1a3 hda23 hda4b2 hda4b3 hdw1a4 hmw1

private lemma not_match4_mtri0 {n : ℕ}
    (hn : 13 ≤ n) (S0 : Finset (Finset (Fin n)))
    (hcap : CapK S0 (n - 1))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (M : Finset (Finset (Fin n) × Finset (Fin n)))
    (_hM : IsMatch S0 M) (hM4 : M.card = 4)
    (hVMsub : VM M ⊆ S0) (hVMc : (VM M).card = 8)
    (hWc : (S0 \ VM M).card = n - 2)
    (hW_meet : ∀ x ∈ S0 \ VM M, ∀ y ∈ S0 \ VM M, x ≠ y → (x ∩ y).Nonempty)
    (M_tri : Finset (Finset (Fin n) × Finset (Fin n)))
    (_hMtri_sub : M_tri ⊆ M)
    (_hMtri_uniq : ∀ p ∈ M_tri, ∃ w ∈ S0 \ VM M, Disjoint p.1 w ∧ Disjoint p.2 w ∧
      ∀ w' ∈ S0 \ VM M, w' ≠ w → (p.1 ∩ w').Nonempty ∧ (p.2 ∩ w').Nonempty)
    (_hMtri_same : ∀ p ∈ M_tri, ∀ q ∈ M_tri, ∀ wp ∈ S0 \ VM M, ∀ wq ∈ S0 \ VM M,
      Disjoint p.1 wp → Disjoint p.2 wp → Disjoint q.1 wq → Disjoint q.2 wq → wp = wq)
    (bOf aOf : Finset (Fin n) × Finset (Fin n) → Finset (Fin n))
    (hbOf_W : ∀ p ∈ M \ M_tri, ∀ w ∈ S0 \ VM M, (bOf p ∩ w).Nonempty)
    (_hab_disj : ∀ p ∈ M \ M_tri, Disjoint (aOf p) (bOf p))
    (hab_pair : ∀ p ∈ M \ M_tri, ({aOf p, bOf p} : Finset _) = {p.1, p.2})
    (hclique_of_meetW : ∀ C ⊆ VM M, (∀ x ∈ C, ∀ w ∈ S0 \ VM M, (x ∩ w).Nonempty) →
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y)
    (h0 : M_tri.card = 0) : False := by
  classical
  let W := S0 \ VM M
  have hWc' : W.card = n - 2 := hWc
  have hMBeq : M \ M_tri = M := by
    have h0e : M_tri = ∅ := Finset.card_eq_zero.mp h0
    simp [h0e]
  obtain ⟨p1, hp1M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  have hM3c : (M.erase p1).card = 3 := by rw [Finset.card_erase_of_mem hp1M, hM4]
  obtain ⟨p2, p3, p4, _hp23, _hp24, _hp34, hM3eq⟩ := Finset.card_eq_three.mp hM3c
  have hp2M : p2 ∈ M := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_self p2 {p3, p4})).2
  have hp3M : p3 ∈ M := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p3 {p4}))).2
  have hp4M : p4 ∈ M := (Finset.mem_erase.mp (hM3eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p4)))).2
  have hMeq4 : M = {p1, p2, p3, p4} := by
    rw [← Finset.insert_erase hp1M, hM3eq]
  let B4 : Finset (Finset (Fin n)) := {bOf p1, bOf p2, bOf p3, bOf p4}
  let A4 : Finset (Finset (Fin n)) := {aOf p1, aOf p2, aOf p3, aOf p4}
  have hb_inV : ∀ p ∈ M, bOf p ∈ VM M := fun p hp => by
    have : bOf p ∈ ({aOf p, bOf p} : Finset _) := by simp
    rw [hab_pair p (by rw [hMBeq]; exact hp)] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact mem_VM_iff.mpr ⟨p, hp, this⟩
  have ha_inV : ∀ p ∈ M, aOf p ∈ VM M := fun p hp => by
    have : aOf p ∈ ({aOf p, bOf p} : Finset _) := by simp
    rw [hab_pair p (by rw [hMBeq]; exact hp)] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact mem_VM_iff.mpr ⟨p, hp, this⟩
  have hVM_eq : VM M = B4 ∪ A4 := by
    ext z; simp only [mem_VM_iff, B4, A4, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr, hzr⟩
      rw [hMeq4] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr | hr | hr | hr
      · rw [hr] at hzr
        have : z ∈ ({aOf p1, bOf p1} : Finset _) := by rw [hab_pair p1 (by rw [hMBeq]; exact hp1M)]; simp [hzr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · rw [hr] at hzr
        have : z ∈ ({aOf p2, bOf p2} : Finset _) := by rw [hab_pair p2 (by rw [hMBeq]; exact hp2M)]; simp [hzr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · rw [hr] at hzr
        have : z ∈ ({aOf p3, bOf p3} : Finset _) := by rw [hab_pair p3 (by rw [hMBeq]; exact hp3M)]; simp [hzr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · rw [hr] at hzr
        have : z ∈ ({aOf p4, bOf p4} : Finset _) := by rw [hab_pair p4 (by rw [hMBeq]; exact hp4M)]; simp [hzr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> simp
    · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))
      · exact mem_VM_iff.mp (hb_inV p1 hp1M)
      · exact mem_VM_iff.mp (hb_inV p2 hp2M)
      · exact mem_VM_iff.mp (hb_inV p3 hp3M)
      · exact mem_VM_iff.mp (hb_inV p4 hp4M)
      · exact mem_VM_iff.mp (ha_inV p1 hp1M)
      · exact mem_VM_iff.mp (ha_inV p2 hp2M)
      · exact mem_VM_iff.mp (ha_inV p3 hp3M)
      · exact mem_VM_iff.mp (ha_inV p4 hp4M)
  have hB4_meetW : ∀ x ∈ B4, ∀ w ∈ W, (x ∩ w).Nonempty := by
    intro x hx w hw; simp only [B4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hbOf_W p1 (by rw [hMBeq]; exact hp1M) w hw
    · exact hbOf_W p2 (by rw [hMBeq]; exact hp2M) w hw
    · exact hbOf_W p3 (by rw [hMBeq]; exact hp3M) w hw
    · exact hbOf_W p4 (by rw [hMBeq]; exact hp4M) w hw
  have hB4_subV : B4 ⊆ VM M := by rw [hVM_eq]; exact Finset.subset_union_left
  have hB4_disj : ∀ x ∈ B4, ∀ y ∈ B4, x ≠ y → Disjoint x y := hclique_of_meetW B4 hB4_subV hB4_meetW
  have hB4_c : B4.card = 4 := by
    have hle4 : B4.card ≤ 4 := by
      dsimp only [B4]
      have := Finset.card_insert_le (bOf p1) {bOf p2, bOf p3, bOf p4}
      have := Finset.card_insert_le (bOf p2) {bOf p3, bOf p4}
      have := Finset.card_insert_le (bOf p3) {bOf p4}
      simp at *; omega
    have hAle4 : A4.card ≤ 4 := by
      dsimp only [A4]
      have := Finset.card_insert_le (aOf p1) {aOf p2, aOf p3, aOf p4}
      have := Finset.card_insert_le (aOf p2) {aOf p3, aOf p4}
      have := Finset.card_insert_le (aOf p3) {aOf p4}
      simp at *; omega
    have hun := Finset.card_union_le B4 A4
    rw [← hVM_eq, hVMc] at hun; omega
  -- No 3-matching from A4 to W (else B4(1) + 3 pairs + rem(1) + W\3 = n colors!)
  have hno3 : ∀ (x y z : Finset (Fin n)),
      x ∈ A4 → y ∈ A4 → z ∈ A4 → x ≠ y → x ≠ z → y ≠ z →
      ∀ (w1 w2 w3 : Finset (Fin n)), w1 ∈ W → w2 ∈ W → w3 ∈ W → w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
      ¬ (Disjoint x w1 ∧ Disjoint y w2 ∧ Disjoint z w3) := by
    intro x y z hx hy hz hxy hxz hyz w1 w2 w3 hw1 hw2 hw3 hw12 hw13 hw23 ⟨hd1, hd2, hd3⟩
    have hA4c : A4.card = 4 := by
      have hAle4 : A4.card ≤ 4 := by
        dsimp only [A4]
        have := Finset.card_insert_le (aOf p1) {aOf p2, aOf p3, aOf p4}
        have := Finset.card_insert_le (aOf p2) {aOf p3, aOf p4}
        have := Finset.card_insert_le (aOf p3) {aOf p4}
        simp at *; omega
      have hun := Finset.card_union_le B4 A4
      rw [← hVM_eq, hVMc, hB4_c] at hun; omega
    have hrem1 : (A4 \ {x, y, z}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption),
          hA4c, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    obtain ⟨r, hreq⟩ := Finset.card_eq_one.mp hrem1
    let T := B4 ∪ ({x, w1} ∪ ({y, w2} ∪ ({z, w3} ∪ {r})))
    have hcol5 : ColK T 5 := colK_union (colK_of_pairwise_disj hB4_disj)
      (colK_union (colK_of_pair hd1) (colK_union (colK_of_pair hd2) (colK_union (colK_of_pair hd3) (colK_singleton r))))
    let W3 := ((W.erase w1).erase w2).erase w3
    have hw2' : w2 ∈ W.erase w1 := Finset.mem_erase.mpr ⟨hw12.symm, hw2⟩
    have hw3' : w3 ∈ (W.erase w1).erase w2 := Finset.mem_erase.mpr ⟨hw23.symm, Finset.mem_erase.mpr ⟨hw13.symm, hw3⟩⟩
    have hW3c : W3.card = n - 5 := by
      rw [Finset.card_erase_of_mem hw3', Finset.card_erase_of_mem hw2', Finset.card_erase_of_mem hw1, hWc]; omega
    have hsub : S0 ⊆ T ∪ W3 := by
      intro t ht
      by_cases hV : t ∈ VM M
      · rw [hVM_eq] at hV; rcases Finset.mem_union.mp hV with hB | hA
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hB)
        · by_cases h1 : t = x; subst h1; simp [T]
          by_cases h2 : t = y; subst h2; simp [T]
          by_cases h3 : t = z; subst h3; simp [T]
          have : t ∈ A4 \ {x, y, z} := Finset.mem_sdiff.mpr ⟨hA, by simp [h1, h2, h3]⟩
          rw [hreq, Finset.mem_singleton] at this; subst this; simp [T]
      · have htW : t ∈ W := Finset.mem_sdiff.mpr ⟨ht, hV⟩
        by_cases h1 : t = w1; subst h1; simp [T]
        by_cases h2 : t = w2; subst h2; simp [T]
        by_cases h3 : t = w3; subst h3; simp [T]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, htW⟩⟩⟩)
    exact not_colK_of_union (by omega) hbad hsub hcol5 (by omega)
  rcases konig_4_no_3match W (by omega) (aOf p1) (aOf p2) (aOf p3) (aOf p4) hno3 with
    ⟨w1, hw1, w2, hw2, hw12, hall⟩ | ⟨a0, ha0, w1, hw1, w2, hw2, hw12, hda0w2, hall⟩ |
    ⟨a0, ha0, b0, hb0, hab0, w1, hw1, w2, hw2, hw12, hda0w1, hdb0w2, hall⟩
  · -- König Case 1: T10 = insert w1 (insert w2 (VM M)), CapK T10 3, contains K_4 B4!
    let T10 := insert w1 (insert w2 (VM M))
    have hw1V : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
    have hw2V : w2 ∉ VM M := (Finset.mem_sdiff.mp hw2).2
    have hT10c : T10.card = 10 := by
      rw [Finset.card_insert_of_notMem (by simp [hw12, hw1V]), Finset.card_insert_of_notMem hw2V, hVMc]
    let W'' := (W.erase w1).erase w2
    have hw2' : w2 ∈ W.erase w1 := Finset.mem_erase.mpr ⟨hw12.symm, hw2⟩
    have hW''c : W''.card = n - 4 := by rw [Finset.card_erase_of_mem hw2', Finset.card_erase_of_mem hw1, hWc]; omega
    have hcap10 : CapK T10 3 := capK_of_missing_clique' (r' := 3) hcap
      (Finset.insert_subset (Finset.mem_sdiff.mp hw1).1 (Finset.insert_subset (Finset.mem_sdiff.mp hw2).1 hVMsub))
      (((Finset.erase_subset w2 (W.erase w1)).trans (Finset.erase_subset w1 W)).trans Finset.sdiff_subset)
      (Finset.disjoint_left.mpr fun x hxT hxW => by
        rcases Finset.mem_insert.mp hxT with rfl | hx1
        · exact (Finset.mem_erase.mp (Finset.erase_subset w2 _ hxW)).1 rfl
        · rcases Finset.mem_insert.mp hx1 with rfl | hxV
          · exact (Finset.mem_erase.mp hxW).1 rfl
          · exact (Finset.mem_sdiff.mp (Finset.erase_subset w1 W (Finset.erase_subset w2 _ hxW))).2 hxV)
      (fun a ha b hb hab => hW_meet a (Finset.erase_subset w1 W (Finset.erase_subset w2 _ ha))
        b (Finset.erase_subset w1 W (Finset.erase_subset w2 _ hb)) hab)
      (fun x hx w hw => by
        have hww2 := (Finset.mem_erase.mp hw).1
        have hww1 := (Finset.mem_erase.mp (Finset.erase_subset w2 _ hw)).1
        have hwW := (Finset.mem_erase.mp (Finset.erase_subset w2 _ hw)).2
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact hW_meet _ hw1 w hwW hww1.symm
        · rcases Finset.mem_insert.mp hx1 with rfl | hxV
          · exact hW_meet _ hw2 w hwW hww2.symm
          · rw [hVM_eq] at hxV; rcases Finset.mem_union.mp hxV with hxB | hxA
            · exact hB4_meetW x hxB w hwW
            · exact hall x hxA w hwW hww1 hww2)
      (by change (n - 1) - W''.card ≤ 3; omega)
    have hcol4 := colK_10_of_K4_and_alpha_le_3 hT10c hcap10
      ⟨B4, hB4_subV.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)), hB4_c, hB4_disj⟩
    have hsub : S0 ⊆ T10 ∪ W'' := by
      intro z hz; by_cases hV : z ∈ VM M; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hV))
      by_cases h1 : z = w1; subst h1; simp [T10]
      by_cases h2 : z = w2; subst h2; simp [T10]
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩)
    exact not_colK_of_union (by omega) hbad hsub hcol4 (by omega)
  · -- König Case 2: T8 = insert w1 ((VM M).erase a0), CapK T8 2 → ColK T8 3 + {a0, w2} + W''!
    have ha0V : a0 ∈ VM M := by rw [hVM_eq]; exact Finset.mem_union_right _ ha0
    let T8 := insert w1 ((VM M).erase a0)
    have hw1V : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1).2
    have hT8c : T8.card = 8 := by
      rw [Finset.card_insert_of_notMem (fun h => hw1V (Finset.erase_subset _ _ h)), Finset.card_erase_of_mem ha0V, hVMc]
    let W' := W.erase w1
    have hW'c : W'.card = n - 3 := by rw [Finset.card_erase_of_mem hw1, hWc]; omega
    have hcap8 : CapK T8 2 := capK_of_missing_clique' (r' := 2) hcap
      (Finset.insert_subset (Finset.mem_sdiff.mp hw1).1 ((Finset.erase_subset _ _).trans hVMsub))
      ((Finset.erase_subset w1 W).trans Finset.sdiff_subset)
      (Finset.disjoint_left.mpr fun x hxT hxW => by
        rcases Finset.mem_insert.mp hxT with rfl | hxV
        · exact (Finset.mem_erase.mp hxW).1 rfl
        · exact (Finset.mem_sdiff.mp (Finset.erase_subset w1 W hxW)).2 (Finset.erase_subset _ _ hxV))
      (fun a ha b hb hab => hW_meet a (Finset.erase_subset w1 W ha) b (Finset.erase_subset w1 W hb) hab)
      (fun x hx w hw => by
        obtain ⟨hww1, hwW⟩ := Finset.mem_erase.mp hw
        rcases Finset.mem_insert.mp hx with rfl | hxV
        · exact hW_meet _ hw1 w hwW hww1.symm
        · obtain ⟨hxa0, hxVM⟩ := Finset.mem_erase.mp hxV
          rw [hVM_eq] at hxVM; rcases Finset.mem_union.mp hxVM with hxB | hxA
          · exact hB4_meetW x hxB w hwW
          · exact hall x hxA hxa0 w hwW hww1)
      (by change (n - 1) - W'.card ≤ 2; omega)
    have hcol4 : ColK (T8 ∪ {a0, w2}) 4 := colK_union (colK_8_of_alpha_le_2 hT8c hcap8) (colK_of_pair hda0w2)
    let W'' := (W.erase w1).erase w2
    have hw2' : w2 ∈ W.erase w1 := Finset.mem_erase.mpr ⟨hw12.symm, hw2⟩
    have hW''c : W''.card = n - 4 := by rw [Finset.card_erase_of_mem hw2', Finset.card_erase_of_mem hw1, hWc]; omega
    have hsub : S0 ⊆ (T8 ∪ {a0, w2}) ∪ W'' := by
      intro z hz; by_cases hza : z = a0; subst hza; simp
      by_cases hV : z ∈ VM M; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hV⟩)))
      by_cases h1 : z = w1; subst h1; simp [T8]
      by_cases h2 : z = w2; subst h2; simp
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩)
    exact not_colK_of_union (by omega) hbad hsub hcol4 (by omega)
  · -- König Case 3: B4 ∪ (A4 \ {a0, b0}) meets ALL of W → clique (1 color) + {a0, w1} + {b0, w2} + W'' = n - 1 colors!
    let C6 := B4 ∪ ((A4.erase a0).erase b0)
    have hC6_sub : C6 ⊆ VM M := by
      rw [hVM_eq]; exact Finset.union_subset_union (Finset.Subset.refl _) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hC6_meet : ∀ x ∈ C6, ∀ w ∈ W, (x ∩ w).Nonempty := by
      intro x hx w hw; rcases Finset.mem_union.mp hx with hxB | hxA
      · exact hB4_meetW x hxB w hw
      · exact hall x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hxA))
          (Finset.mem_erase.mp (Finset.erase_subset _ _ hxA)).1 (Finset.mem_erase.mp hxA).1 w hw
    have hcol3 : ColK (C6 ∪ ({a0, w1} ∪ {b0, w2})) 3 :=
      colK_union (colK_of_pairwise_disj (hclique_of_meetW C6 hC6_sub hC6_meet))
        (colK_union (colK_of_pair hda0w1) (colK_of_pair hdb0w2))
    let W'' := (W.erase w1).erase w2
    have hw2' : w2 ∈ W.erase w1 := Finset.mem_erase.mpr ⟨hw12.symm, hw2⟩
    have hW''c : W''.card = n - 4 := by rw [Finset.card_erase_of_mem hw2', Finset.card_erase_of_mem hw1, hWc]; omega
    have hsub : S0 ⊆ (C6 ∪ ({a0, w1} ∪ {b0, w2})) ∪ W'' := by
      intro z hz; by_cases hza : z = a0; subst hza; simp
      by_cases hzb : z = b0; subst hzb; simp
      by_cases hV : z ∈ VM M
      · rw [hVM_eq] at hV; rcases Finset.mem_union.mp hV with hB | hA
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hA⟩⟩)))
      · by_cases h1 : z = w1; subst h1; simp
        by_cases h2 : z = w2; subst h2; simp
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩)
    exact not_colK_of_union (by omega) hbad hsub hcol3 (by omega)

private lemma not_match4_mtri2 {n : ℕ}
    (hn : 13 ≤ n) (S0 : Finset (Finset (Fin n)))
    (hcap : CapK S0 (n - 1))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (M : Finset (Finset (Fin n) × Finset (Fin n)))
    (hM : IsMatch S0 M) (_hM4 : M.card = 4)
    (hVMsub : VM M ⊆ S0) (hVMc : (VM M).card = 8)
    (hWc : (S0 \ VM M).card = n - 2)
    (hW_meet : ∀ x ∈ S0 \ VM M, ∀ y ∈ S0 \ VM M, x ≠ y → (x ∩ y).Nonempty)
    (M_tri : Finset (Finset (Fin n) × Finset (Fin n)))
    (hMtri_sub : M_tri ⊆ M)
    (hMtri_uniq : ∀ p ∈ M_tri, ∃ w ∈ S0 \ VM M, Disjoint p.1 w ∧ Disjoint p.2 w ∧
      ∀ w' ∈ S0 \ VM M, w' ≠ w → (p.1 ∩ w').Nonempty ∧ (p.2 ∩ w').Nonempty)
    (hMtri_same : ∀ p ∈ M_tri, ∀ q ∈ M_tri, ∀ wp ∈ S0 \ VM M, ∀ wq ∈ S0 \ VM M,
      Disjoint p.1 wp → Disjoint p.2 wp → Disjoint q.1 wq → Disjoint q.2 wq → wp = wq)
    (bOf aOf : Finset (Fin n) × Finset (Fin n) → Finset (Fin n))
    (hbOf_W : ∀ p ∈ M \ M_tri, ∀ w ∈ S0 \ VM M, (bOf p ∩ w).Nonempty)
    (hab_disj : ∀ p ∈ M \ M_tri, Disjoint (aOf p) (bOf p))
    (hab_pair : ∀ p ∈ M \ M_tri, ({aOf p, bOf p} : Finset _) = {p.1, p.2})
    (hclique_of_meetW : ∀ C ⊆ VM M, (∀ x ∈ C, ∀ w ∈ S0 \ VM M, (x ∩ w).Nonempty) →
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y)
    (h2 : M_tri.card = 2) (hMB_card : (M \ M_tri).card = 4 - M_tri.card) : False := by
  classical
  let W := S0 \ VM M
  let M_B := M \ M_tri
  have hWc' : W.card = n - 2 := hWc
  have hMB_c : M_B.card = 4 - M_tri.card := hMB_card
  obtain ⟨p1, p2, _hp12, hMteq⟩ := Finset.card_eq_two.mp h2
  obtain ⟨p3, p4, _hp34, hMBeq⟩ := Finset.card_eq_two.mp (by omega : M_B.card = 2)
  have hp1T : p1 ∈ M_tri := hMteq ▸ Finset.mem_insert_self p1 {p2}
  have hp2T : p2 ∈ M_tri := hMteq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
  have hp3B : p3 ∈ M_B := hMBeq ▸ Finset.mem_insert_self p3 {p4}
  have hp4B : p4 ∈ M_B := hMBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p4)
  have hp1M : p1 ∈ M := hMtri_sub hp1T
  have hp2M : p2 ∈ M := hMtri_sub hp2T
  have hp3M : p3 ∈ M := (Finset.mem_sdiff.mp hp3B).1
  have hp4M : p4 ∈ M := (Finset.mem_sdiff.mp hp4B).1
  obtain ⟨w0, hw0, hdp11, hdp12, hall1⟩ := hMtri_uniq p1 hp1T
  obtain ⟨w0', hw0', hdp21, hdp22, hall2⟩ := hMtri_uniq p2 hp2T
  have hw0eq : w0' = w0 := hMtri_same p2 hp2T p1 hp1T w0' hw0' w0 hw0 hdp21 hdp22 hdp11 hdp12
  rw [hw0eq] at hw0' hdp21 hdp22 hall2
  let a3 := aOf p3; let b3 := bOf p3; let a4 := aOf p4; let b4 := bOf p4
  let W' := W.erase w0
  have hW'c : W'.card = n - 3 := by rw [Finset.card_erase_of_mem hw0, hWc]; omega
  have hMeq4 : M = {p1, p2, p3, p4} := by
    have h := Finset.union_sdiff_of_subset hMtri_sub; rw [show M \ M_tri = {p3, p4} from hMBeq, hMteq] at h
    rw [← h]; ext r; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hVM_eq : VM M = {p1.1, p1.2, p2.1, p2.2, b3, b4, a3, a4} := by
    ext z; simp only [mem_VM_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr, hzr⟩
      rw [hMeq4] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr | hr | hr | hr
      · rw [hr] at hzr; rcases hzr with rfl | rfl <;> simp
      · rw [hr] at hzr; rcases hzr with rfl | rfl <;> simp
      · rw [hr] at hzr
        have : z ∈ ({a3, b3} : Finset _) := by rw [hab_pair p3 hp3B]; simp [hzr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · rw [hr] at hzr
        have : z ∈ ({a4, b4} : Finset _) := by rw [hab_pair p4 hp4B]; simp [hzr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨p1, hp1M, Or.inl rfl⟩
      · exact ⟨p1, hp1M, Or.inr rfl⟩
      · exact ⟨p2, hp2M, Or.inl rfl⟩
      · exact ⟨p2, hp2M, Or.inr rfl⟩
      · have : b3 ∈ ({p3.1, p3.2} : Finset _) := by rw [← hab_pair p3 hp3B]; simp [b3]
        exact ⟨p3, hp3M, by simpa using this⟩
      · have : b4 ∈ ({p4.1, p4.2} : Finset _) := by rw [← hab_pair p4 hp4B]; simp [b4]
        exact ⟨p4, hp4M, by simpa using this⟩
      · have : a3 ∈ ({p3.1, p3.2} : Finset _) := by rw [← hab_pair p3 hp3B]; simp [a3]
        exact ⟨p3, hp3M, by simpa using this⟩
      · have : a4 ∈ ({p4.1, p4.2} : Finset _) := by rw [← hab_pair p4 hp4B]; simp [a4]
        exact ⟨p4, hp4M, by simpa using this⟩
  have hnd8 : [p1.1, p1.2, p2.1, p2.2, b3, b4, a3, a4].Nodup :=
    nodup_of_toFinset_card _ (by rw [show [p1.1, p1.2, p2.1, p2.2, b3, b4, a3, a4].toFinset = VM M from by rw [hVM_eq]; ext z; simp]; exact hVMc)
  have hdb34 : Disjoint b3 b4 := by
    have hb34ne : b3 ≠ b4 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd8
      exact hnd8.2.2.2.2.1.1
    exact hclique_of_meetW {b3, b4} (by rw [hVM_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp)
      (fun x hx w hw => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exact hbOf_W p3 hp3B w hw; exact hbOf_W p4 hp4B w hw)
      b3 (by simp) b4 (by simp) hb34ne
  let S7 : Finset (Finset (Fin n)) := {w0, p1.1, p1.2, p2.1, p2.2, b3, b4}
  have hw0V : w0 ∉ VM M := (Finset.mem_sdiff.mp hw0).2
  have hS7_meet : ∀ x ∈ S7, ∀ w ∈ W', (x ∩ w).Nonempty := by
    intro x hx w hw; obtain ⟨hww0, hwW⟩ := Finset.mem_erase.mp hw
    simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hW_meet _ hw0 w hwW hww0.symm
    · exact (hall1 w hwW hww0).1
    · exact (hall1 w hwW hww0).2
    · exact (hall2 w hwW hww0).1
    · exact (hall2 w hwW hww0).2
    · exact hbOf_W p3 hp3B w hwW
    · exact hbOf_W p4 hp4B w hwW
  have hS7_sub : S7 ⊆ S0 := by
    intro z hz; simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp hw0).1
    · exact hVMsub (hVM_eq ▸ by simp)
    · exact hVMsub (hVM_eq ▸ by simp)
    · exact hVMsub (hVM_eq ▸ by simp)
    · exact hVMsub (hVM_eq ▸ by simp)
    · exact hVMsub (hVM_eq ▸ by simp)
    · exact hVMsub (hVM_eq ▸ by simp)
  have hS7_disjW' : Disjoint S7 W' := Finset.disjoint_left.mpr fun x hxS hxW => by
    simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_erase.mp hxW).1 rfl
    · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (hVM_eq ▸ by simp)
    · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (hVM_eq ▸ by simp)
    · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (hVM_eq ▸ by simp)
    · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (hVM_eq ▸ by simp)
    · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (hVM_eq ▸ by simp)
    · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (hVM_eq ▸ by simp)
  have hS7c : S7.card = 7 := by
    have hsub : S7 = insert w0 ((VM M \ {a3, a4})) := by
      have hnd9 : [w0, p1.1, p1.2, p2.1, p2.2, b3, b4, a3, a4].Nodup :=
        List.nodup_cons.mpr ⟨by intro h; exact hw0V (by rw [hVM_eq]; simpa using h), hnd8⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd9
      ext z; simp only [S7, hVM_eq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨by simp, by simp [hnd9.2.1.2.2.2.2.2.1, hnd9.2.1.2.2.2.2.2.2]⟩
        · exact Or.inr ⟨by simp, by simp [hnd9.2.2.1.2.2.2.2.1, hnd9.2.2.1.2.2.2.2.2]⟩
        · exact Or.inr ⟨by simp, by simp [hnd9.2.2.2.1.2.2.2.1, hnd9.2.2.2.1.2.2.2.2]⟩
        · exact Or.inr ⟨by simp, by simp [hnd9.2.2.2.2.1.2.2.1, hnd9.2.2.2.2.1.2.2.2]⟩
        · exact Or.inr ⟨by simp, by simp [hnd9.2.2.2.2.2.1.2.1, hnd9.2.2.2.2.2.1.2.2]⟩
        · exact Or.inr ⟨by simp, by simp [hnd9.2.2.2.2.2.2.1.1, hnd9.2.2.2.2.2.2.1.2]⟩
      · rintro (rfl | ⟨hz1, hz2⟩)
        · simp
        · rcases hz1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hz2 ⊢
    have ha34ne : a3 ≠ a4 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd8
      exact hnd8.2.2.2.2.2.2.1
    rw [hsub, Finset.card_insert_of_notMem (fun h => hw0V (Finset.sdiff_subset h)),
        Finset.card_sdiff_of_subset (by rw [hVM_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp),
        hVMc, Finset.card_pair ha34ne]
  -- Helper when one of a3, a4 meets ALL of W'!
  have hmiss_one : ∀ (u v : Finset (Fin n)), ({u, v} : Finset _) = {a3, a4} →
      u ∉ S7 → v ∉ S7 → u ≠ v → u ∈ VM M → v ∈ VM M → (∀ w ∈ W', (u ∩ w).Nonempty) → False := by
    intro u v huv huS7 hvS7 huvne huV hvV huW'
    let S8 := insert u S7
    have hS8c : S8.card = 8 := by rw [Finset.card_insert_of_notMem huS7, hS7c]
    have hS8_meet : ∀ x ∈ S8, ∀ w ∈ W', (x ∩ w).Nonempty := fun x hx w hw => by
      rcases Finset.mem_insert.mp hx with rfl | hx7; exact huW' w hw; exact hS7_meet x hx7 w hw
    by_cases hvW' : ∃ w1 ∈ W', Disjoint v w1
    · obtain ⟨w1, hw1, hdvw1⟩ := hvW'
      have hcap8 : CapK S8 2 := capK_of_missing_clique' (r' := 2) hcap
        (Finset.insert_subset (hVMsub huV) hS7_sub) ((Finset.erase_subset w0 W).trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun x hxS hxW => by
          rcases Finset.mem_insert.mp hxS with rfl | hx7
          · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 huV
          · exact Finset.disjoint_left.mp hS7_disjW' hx7 hxW)
        (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W ha) b (Finset.erase_subset w0 W hb) hab)
        hS8_meet (by change (n - 1) - W'.card ≤ 2; omega)
      have hcol4 : ColK (S8 ∪ {v, w1}) 4 := colK_union (colK_8_of_alpha_le_2 hS8c hcap8) (colK_of_pair hdvw1)
      have hW''c : (W'.erase w1).card = n - 4 := by rw [Finset.card_erase_of_mem hw1, hW'c]; omega
      have hsub : S0 ⊆ (S8 ∪ {v, w1}) ∪ W'.erase w1 := by
        intro z hz; by_cases hzv : z = v; subst hzv; simp
        by_cases hzu : z = u; subst hzu; simp [S8]
        by_cases hV : z ∈ VM M
        · rw [hVM_eq] at hV
          have huv' : z ≠ a3 ∧ z ≠ a4 := by
            have := Finset.ext_iff.mp huv z; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact ⟨fun h => (this.mpr (Or.inl h)).elim hzu hzv, fun h => (this.mpr (Or.inr h)).elim hzu hzv⟩
          rcases Finset.mem_insert.mp hV with rfl | h1
          · simp [S8, S7]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [S8, S7]
            · simp [S8, S7]
            · simp [S8, S7]
            · simp [S8, S7]
            · simp [S8, S7]
            · exact (huv'.1 rfl).elim
            · exact (huv'.2 rfl).elim
        · by_cases h0' : z = w0; subst h0'; simp [S8, S7]
          by_cases h1' : z = w1; subst h1'; simp
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h1', Finset.mem_erase.mpr ⟨h0', Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩)
      exact not_colK_of_union (by omega) hbad hsub hcol4 (by omega)
    · push Not at hvW'
      let S9 := insert v S8
      have hv_notS8 : v ∉ S8 := by simp [S8, huvne.symm, hvS7]
      have hS9c : S9.card = 9 := by rw [Finset.card_insert_of_notMem hv_notS8, hS8c]
      have hcap9 : CapK S9 2 := capK_of_missing_clique' (r' := 2) hcap
        (Finset.insert_subset (hVMsub hvV) (Finset.insert_subset (hVMsub huV) hS7_sub))
        ((Finset.erase_subset w0 W).trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun x hxS hxW => by
          rcases Finset.mem_insert.mp hxS with rfl | hx8
          · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 hvV
          · rcases Finset.mem_insert.mp hx8 with rfl | hx7
            · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 huV
            · exact Finset.disjoint_left.mp hS7_disjW' hx7 hxW)
        (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W ha) b (Finset.erase_subset w0 W hb) hab)
        (fun x hx w hw => by
          rcases Finset.mem_insert.mp hx with rfl | hx8
          · exact inter_nonempty_of_not_disj (hvW' w hw)
          · exact hS8_meet x hx8 w hw)
        (by change (n - 1) - W'.card ≤ 2; omega)
      have hcol3 := colK_9_of_alpha_le_2 hS9c hcap9
      have hsub : S0 ⊆ S9 ∪ W' := by
        intro z hz; by_cases hzv : z = v; subst hzv; simp [S9]
        by_cases hzu : z = u; subst hzu; simp [S9, S8]
        by_cases hV : z ∈ VM M
        · rw [hVM_eq] at hV
          have huv' : z ≠ a3 ∧ z ≠ a4 := by
            have := Finset.ext_iff.mp huv z; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact ⟨fun h => (this.mpr (Or.inl h)).elim hzu hzv, fun h => (this.mpr (Or.inr h)).elim hzu hzv⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hV
          rcases hV with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [S9, S8, S7]
          · simp [S9, S8, S7]
          · simp [S9, S8, S7]
          · simp [S9, S8, S7]
          · simp [S9, S8, S7]
          · simp [S9, S8, S7]
          · exact (huv'.1 rfl).elim
          · exact (huv'.2 rfl).elim
        · by_cases h0' : z = w0; subst h0'; simp [S9, S8, S7]
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h0', Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩)
      exact not_colK_of_union (by omega) hbad hsub hcol3 (by omega)
  have ha3_notS7 : a3 ∉ S7 := by
    have hnd9 : [w0, p1.1, p1.2, p2.1, p2.2, b3, b4, a3, a4].Nodup :=
      List.nodup_cons.mpr ⟨fun h => hw0V (by rw [hVM_eq]; simpa using h), hnd8⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd9
    simp [S7, Ne.symm hnd9.1.2.2.2.2.2.2.1, Ne.symm hnd9.2.1.2.2.2.2.2.1, Ne.symm hnd9.2.2.1.2.2.2.2.1,
      Ne.symm hnd9.2.2.2.1.2.2.2.1, Ne.symm hnd9.2.2.2.2.1.2.2.1, Ne.symm hnd9.2.2.2.2.2.1.2.1, Ne.symm hnd9.2.2.2.2.2.2.1.1]
  have ha4_notS7 : a4 ∉ S7 := by
    have hnd9 : [w0, p1.1, p1.2, p2.1, p2.2, b3, b4, a3, a4].Nodup :=
      List.nodup_cons.mpr ⟨fun h => hw0V (by rw [hVM_eq]; simpa using h), hnd8⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd9
    simp [S7, Ne.symm hnd9.1.2.2.2.2.2.2.2, Ne.symm hnd9.2.1.2.2.2.2.2.2, Ne.symm hnd9.2.2.1.2.2.2.2.2,
      Ne.symm hnd9.2.2.2.1.2.2.2.2, Ne.symm hnd9.2.2.2.2.1.2.2.2, Ne.symm hnd9.2.2.2.2.2.1.2.2, Ne.symm hnd9.2.2.2.2.2.2.1.2]
  have ha34ne : a3 ≠ a4 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd8
    exact hnd8.2.2.2.2.2.2.1
  by_cases ha3W' : ∃ w1 ∈ W', Disjoint a3 w1
  · by_cases ha4W' : ∃ w2 ∈ W', Disjoint a4 w2
    · obtain ⟨w1, hw1, hda3w1⟩ := ha3W'
      obtain ⟨w2, hw2, hda4w2⟩ := ha4W'
      by_cases h2m : ∃ u1 ∈ W', ∃ u2 ∈ W', u1 ≠ u2 ∧ Disjoint a3 u1 ∧ Disjoint a4 u2
      · obtain ⟨u1, hu1, u2, hu2, hu12, hdu1, hdu2⟩ := h2m
        let T : Finset (Finset (Fin n)) := {w0, p1.1, p1.2} ∪ ({p2.1, p2.2} ∪ ({b3, b4} ∪ ({a3, u1} ∪ {a4, u2})))
        have hcol5 : ColK T 5 :=
          colK_union (colK_of_triple hdp11.symm hdp12.symm (hM.2.1 p1 hp1M).2)
            (colK_union (colK_of_pair (hM.2.1 p2 hp2M).2)
              (colK_union (colK_of_pair hdb34) (colK_union (colK_of_pair hdu1) (colK_of_pair hdu2))))
        let W3 := (W'.erase u1).erase u2
        have hu2' : u2 ∈ W'.erase u1 := Finset.mem_erase.mpr ⟨hu12.symm, hu2⟩
        have hW3c : W3.card = n - 5 := by rw [Finset.card_erase_of_mem hu2', Finset.card_erase_of_mem hu1, hW'c]; omega
        have hsub : S0 ⊆ T ∪ W3 := by
          intro z hz; by_cases hV : z ∈ VM M
          · rw [hVM_eq] at hV; simp only [Finset.mem_insert, Finset.mem_singleton] at hV
            rcases hV with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [T]
          · by_cases h0' : z = w0; subst h0'; simp [T]
            by_cases h1' : z = u1; subst h1'; simp [T]
            by_cases h2' : z = u2; subst h2'; simp [T]
            exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', Finset.mem_erase.mpr ⟨h0', Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩⟩)
        exact not_colK_of_union (by omega) hbad hsub hcol5 (by omega)
      · -- Both a3 and a4 ONLY hit the same unique w1 ∈ W'!
        have hw12eq : w1 = w2 := by by_contra hne; exact h2m ⟨w1, hw1, w2, hw2, hne, hda3w1, hda4w2⟩
        rw [← hw12eq] at hda4w2
        have ha3_only : ∀ w ∈ W'.erase w1, (a3 ∩ w).Nonempty := fun w hw =>
          inter_nonempty_of_not_disj fun hd => h2m ⟨w, (Finset.mem_erase.mp hw).2, w1, hw1, (Finset.mem_erase.mp hw).1, hd, hda4w2⟩
        have ha4_only : ∀ w ∈ W'.erase w1, (a4 ∩ w).Nonempty := fun w hw =>
          inter_nonempty_of_not_disj fun hd => h2m ⟨w1, hw1, w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1.symm, hda3w1, hd⟩
        let T10 : Finset (Finset (Fin n)) := {w0, p1.1, p1.2, p2.1, p2.2, b3, b4, a3, a4, w1}
        have hT10_eq' : T10 = insert w1 (insert w0 (VM M)) := by
          rw [hVM_eq]; ext z; simp only [T10, Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
        have hw1W : w1 ∈ W := (Finset.mem_erase.mp hw1).2
        have hw1w0 : w1 ≠ w0 := (Finset.mem_erase.mp hw1).1
        have hw1V : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1W).2
        have hT10c : T10.card = 10 := by
          rw [hT10_eq', Finset.card_insert_of_notMem (by simp [hw1w0, hw1V]), Finset.card_insert_of_notMem hw0V, hVMc]
        let W'' := W'.erase w1
        have hW''c : W''.card = n - 4 := by rw [Finset.card_erase_of_mem hw1, hW'c]; omega
        have hcap10 : CapK T10 3 := capK_of_missing_clique' (r' := 3) hcap
          (by rw [hT10_eq']; exact Finset.insert_subset (Finset.mem_sdiff.mp hw1W).1 (Finset.insert_subset (Finset.mem_sdiff.mp hw0).1 hVMsub))
          (((Finset.erase_subset w1 W').trans (Finset.erase_subset w0 W)).trans Finset.sdiff_subset)
          (Finset.disjoint_left.mpr fun x hxT hxW => by
            rw [hT10_eq'] at hxT
            rcases Finset.mem_insert.mp hxT with rfl | hx1
            · exact (Finset.mem_erase.mp hxW).1 rfl
            · rcases Finset.mem_insert.mp hx1 with rfl | hxV
              · exact (Finset.mem_erase.mp (Finset.erase_subset w1 W' hxW)).1 rfl
              · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W (Finset.erase_subset w1 W' hxW))).2 hxV)
          (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W (Finset.erase_subset w1 W' ha))
            b (Finset.erase_subset w0 W (Finset.erase_subset w1 W' hb)) hab)
          (fun x hx w hw => by
            have hwW' := Finset.erase_subset w1 W' hw
            have hww1 := (Finset.mem_erase.mp hw).1
            have hwW := (Finset.mem_erase.mp hwW').2
            simp only [T10, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hS7_meet _ (by simp [S7]) w hwW'
            · exact hS7_meet p1.1 (by simp [S7]) w hwW'
            · exact hS7_meet p1.2 (by simp [S7]) w hwW'
            · exact hS7_meet p2.1 (by simp [S7]) w hwW'
            · exact hS7_meet p2.2 (by simp [S7]) w hwW'
            · exact hS7_meet b3 (by simp [S7]) w hwW'
            · exact hS7_meet b4 (by simp [S7]) w hwW'
            · exact ha3_only w hw
            · exact ha4_only w hw
            · exact hW_meet _ hw1W w hwW hww1.symm)
          (by change (n - 1) - W''.card ≤ 3; omega)
        have hcap7 : CapK S7 2 := capK_of_missing_clique' (r' := 2) hcap hS7_sub
          ((Finset.erase_subset w0 W).trans Finset.sdiff_subset) hS7_disjW'
          (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W ha) b (Finset.erase_subset w0 W hb) hab)
          hS7_meet (by change (n - 1) - W'.card ≤ 2; omega)
        have hcol4 := colK_10_case_mtri2 w0 p1.1 p1.2 p2.1 p2.2 b3 b4 a3 a4 w1 T10 rfl hT10c hcap10 hcap7
          hdp11.symm hdp12.symm (hM.2.1 p1 hp1M).2 hdp21.symm hdp22.symm (hM.2.1 p2 hp2M).2
          hdb34 (hab_disj p3 hp3B) (hab_disj p4 hp4B) hda3w1.symm hda4w2.symm
        have hsub : S0 ⊆ T10 ∪ W'' := by
          intro z hz; by_cases hV : z ∈ VM M; exact Finset.mem_union_left _ (hT10_eq' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hV))
          by_cases h0' : z = w0; rw [h0']; exact Finset.mem_union_left _ (hT10_eq' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w0 _))
          by_cases h1' : z = w1; rw [h1']; exact Finset.mem_union_left _ (hT10_eq' ▸ Finset.mem_insert_self w1 _)
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h1', Finset.mem_erase.mpr ⟨h0', Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩)
        exact not_colK_of_union (by omega) hbad hsub hcol4 (by omega)
    · push Not at ha4W'
      exact hmiss_one a4 a3 (Finset.pair_comm _ _) ha4_notS7 ha3_notS7 ha34ne.symm (hVM_eq ▸ by simp) (hVM_eq ▸ by simp)
        (fun w hw => inter_nonempty_of_not_disj (ha4W' w hw))
  · push Not at ha3W'
    exact hmiss_one a3 a4 rfl ha3_notS7 ha4_notS7 ha34ne (hVM_eq ▸ by simp) (hVM_eq ▸ by simp)
      (fun w hw => inter_nonempty_of_not_disj (ha3W' w hw))

private lemma not_match4_mtri1 {n : ℕ}
    (hn : 13 ≤ n) (S0 : Finset (Finset (Fin n)))
    (hcap : CapK S0 (n - 1))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (M : Finset (Finset (Fin n) × Finset (Fin n)))
    (hM : IsMatch S0 M) (_hM4 : M.card = 4)
    (hVMsub : VM M ⊆ S0) (hVMc : (VM M).card = 8)
    (hWc : (S0 \ VM M).card = n - 2)
    (hW_meet : ∀ x ∈ S0 \ VM M, ∀ y ∈ S0 \ VM M, x ≠ y → (x ∩ y).Nonempty)
    (M_tri : Finset (Finset (Fin n) × Finset (Fin n)))
    (hMtri_sub : M_tri ⊆ M)
    (hMtri_uniq : ∀ p ∈ M_tri, ∃ w ∈ S0 \ VM M, Disjoint p.1 w ∧ Disjoint p.2 w ∧
      ∀ w' ∈ S0 \ VM M, w' ≠ w → (p.1 ∩ w').Nonempty ∧ (p.2 ∩ w').Nonempty)
    (_hMtri_same : ∀ p ∈ M_tri, ∀ q ∈ M_tri, ∀ wp ∈ S0 \ VM M, ∀ wq ∈ S0 \ VM M,
      Disjoint p.1 wp → Disjoint p.2 wp → Disjoint q.1 wq → Disjoint q.2 wq → wp = wq)
    (bOf aOf : Finset (Fin n) × Finset (Fin n) → Finset (Fin n))
    (hbOf_W : ∀ p ∈ M \ M_tri, ∀ w ∈ S0 \ VM M, (bOf p ∩ w).Nonempty)
    (hab_disj : ∀ p ∈ M \ M_tri, Disjoint (aOf p) (bOf p))
    (hab_pair : ∀ p ∈ M \ M_tri, ({aOf p, bOf p} : Finset _) = {p.1, p.2})
    (hclique_of_meetW : ∀ C ⊆ VM M, (∀ x ∈ C, ∀ w ∈ S0 \ VM M, (x ∩ w).Nonempty) →
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y)
    (hMtri_le4 : M_tri.card ≤ 4) (hMB_card : (M \ M_tri).card = 4 - M_tri.card) (h4 : M_tri.card ≠ 4) (h3 : M_tri.card ≠ 3) (h0 : M_tri.card ≠ 0) (h2 : M_tri.card ≠ 2) : False := by
  classical
  let W := S0 \ VM M
  let M_B := M \ M_tri
  have hWc' : W.card = n - 2 := hWc
  have hMB_c : M_B.card = 4 - M_tri.card := hMB_card
  have h1 : M_tri.card = 1 := by omega
  obtain ⟨p1, hMteq⟩ := Finset.card_eq_one.mp h1
  obtain ⟨p2, p3, p4, _hp23, _hp24, _hp34, hMBeq⟩ := Finset.card_eq_three.mp (by omega : M_B.card = 3)
  have hp1T : p1 ∈ M_tri := hMteq ▸ Finset.mem_singleton_self p1
  have hp2B : p2 ∈ M_B := hMBeq ▸ Finset.mem_insert_self p2 {p3, p4}
  have hp3B : p3 ∈ M_B := hMBeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p3 {p4})
  have hp4B : p4 ∈ M_B := hMBeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p4))
  have hp1M : p1 ∈ M := hMtri_sub hp1T
  have hp2M : p2 ∈ M := (Finset.mem_sdiff.mp hp2B).1
  have hp3M : p3 ∈ M := (Finset.mem_sdiff.mp hp3B).1
  have hp4M : p4 ∈ M := (Finset.mem_sdiff.mp hp4B).1
  obtain ⟨w0, hw0, hdp11, hdp12, hall1⟩ := hMtri_uniq p1 hp1T
  let a2 := aOf p2; let b2 := bOf p2
  let a3 := aOf p3; let b3 := bOf p3
  let a4 := aOf p4; let b4 := bOf p4
  let W' := W.erase w0
  have hW'c : W'.card = n - 3 := by rw [Finset.card_erase_of_mem hw0, hWc]; omega
  have hw0V : w0 ∉ VM M := (Finset.mem_sdiff.mp hw0).2
  have hMeq4 : M = {p1, p2, p3, p4} := by
    have h := Finset.union_sdiff_of_subset hMtri_sub; rw [show M \ M_tri = {p2, p3, p4} from hMBeq, hMteq] at h
    rw [← h]; ext r; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hVM_eq : VM M = {p1.1, p1.2, b2, b3, b4, a2, a3, a4} := by
    ext z; simp only [mem_VM_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr, hzr⟩
      rw [hMeq4] at hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr | hr | hr | hr
      · rw [hr] at hzr; rcases hzr with rfl | rfl <;> simp
      · rw [hr] at hzr
        have : z ∈ ({a2, b2} : Finset _) := by rw [hab_pair p2 hp2B]; simp [hzr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · rw [hr] at hzr
        have : z ∈ ({a3, b3} : Finset _) := by rw [hab_pair p3 hp3B]; simp [hzr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> simp
      · rw [hr] at hzr
        have : z ∈ ({a4, b4} : Finset _) := by rw [hab_pair p4 hp4B]; simp [hzr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨p1, hp1M, Or.inl rfl⟩
      · exact ⟨p1, hp1M, Or.inr rfl⟩
      · have : b2 ∈ ({p2.1, p2.2} : Finset _) := by rw [← hab_pair p2 hp2B]; simp [b2]
        exact ⟨p2, hp2M, by simpa using this⟩
      · have : b3 ∈ ({p3.1, p3.2} : Finset _) := by rw [← hab_pair p3 hp3B]; simp [b3]
        exact ⟨p3, hp3M, by simpa using this⟩
      · have : b4 ∈ ({p4.1, p4.2} : Finset _) := by rw [← hab_pair p4 hp4B]; simp [b4]
        exact ⟨p4, hp4M, by simpa using this⟩
      · have : a2 ∈ ({p2.1, p2.2} : Finset _) := by rw [← hab_pair p2 hp2B]; simp [a2]
        exact ⟨p2, hp2M, by simpa using this⟩
      · have : a3 ∈ ({p3.1, p3.2} : Finset _) := by rw [← hab_pair p3 hp3B]; simp [a3]
        exact ⟨p3, hp3M, by simpa using this⟩
      · have : a4 ∈ ({p4.1, p4.2} : Finset _) := by rw [← hab_pair p4 hp4B]; simp [a4]
        exact ⟨p4, hp4M, by simpa using this⟩
  have hnd8 : [p1.1, p1.2, b2, b3, b4, a2, a3, a4].Nodup :=
    nodup_of_toFinset_card _ (by rw [show [p1.1, p1.2, b2, b3, b4, a2, a3, a4].toFinset = VM M from by rw [hVM_eq]; ext z; simp]; exact hVMc)
  have hB3_disj : ∀ x ∈ ({b2, b3, b4} : Finset _), ∀ y ∈ ({b2, b3, b4} : Finset _), x ≠ y → Disjoint x y :=
    hclique_of_meetW {b2, b3, b4} (by rw [hVM_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp)
      (fun x hx w hw => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl; exact hbOf_W p2 hp2B w hw; exact hbOf_W p3 hp3B w hw; exact hbOf_W p4 hp4B w hw)
  have hnd8' := hnd8
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd8'
  have hdb23 : Disjoint b2 b3 := hB3_disj b2 (by simp) b3 (by simp) hnd8'.2.2.1.1
  have hdb24 : Disjoint b2 b4 := hB3_disj b2 (by simp) b4 (by simp) hnd8'.2.2.1.2.1
  have hdb34 : Disjoint b3 b4 := hB3_disj b3 (by simp) b4 (by simp) hnd8'.2.2.2.1.1
  -- Helper: NO 2-matching from {a2, a3, a4} to W'!
  have hno2m : ∀ (u v r : Finset (Fin n)), ({u, v, r} : Finset _) = {a2, a3, a4} →
      ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → Disjoint u w1 → Disjoint v w2 → False := by
    intro u v r huvr w1 hw1 w2 hw2 hw12 hdu hdv
    let T : Finset (Finset (Fin n)) := {w0, p1.1, p1.2} ∪ ({b2, b3, b4} ∪ ({u, w1} ∪ ({v, w2} ∪ {r})))
    have hcol5 : ColK T 5 :=
      colK_union (colK_of_triple hdp11.symm hdp12.symm (hM.2.1 p1 hp1M).2)
        (colK_union (colK_of_triple hdb23 hdb24 hdb34)
          (colK_union (colK_of_pair hdu) (colK_union (colK_of_pair hdv) (colK_singleton r))))
    let W3 := (W'.erase w1).erase w2
    have hw2' : w2 ∈ W'.erase w1 := Finset.mem_erase.mpr ⟨hw12.symm, hw2⟩
    have hW3c : W3.card = n - 5 := by rw [Finset.card_erase_of_mem hw2', Finset.card_erase_of_mem hw1, hW'c]; omega
    have hsub : S0 ⊆ T ∪ W3 := by
      intro z hz; by_cases hV : z ∈ VM M
      · rw [hVM_eq] at hV; simp only [Finset.mem_insert, Finset.mem_singleton] at hV
        have h3 := Finset.ext_iff.mp huvr z; simp only [Finset.mem_insert, Finset.mem_singleton] at h3
        rcases hV with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [T]
        · simp [T]
        · simp [T]
        · simp [T]
        · simp [T]
        · rcases h3.mpr (Or.inl rfl) with rfl | rfl | rfl <;> simp [T]
        · rcases h3.mpr (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> simp [T]
        · rcases h3.mpr (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> simp [T]
      · by_cases h0' : z = w0; subst h0'; simp [T]
        by_cases h1' : z = w1; subst h1'; simp [T]
        by_cases h2' : z = w2; subst h2'; simp [T]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', Finset.mem_erase.mpr ⟨h0', Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩⟩)
    exact not_colK_of_union (by omega) hbad hsub hcol5 (by omega)
  -- Helper Case 1A: if TWO of {a2, a3, a4} meet ALL of W' (leaving at most one a_rem hitting W'), ColK 3 + 1!
  have hcase1A : ∀ (a_rem : Finset (Fin n)), a_rem ∈ ({a2, a3, a4} : Finset _) →
      (∀ x ∈ ({a2, a3, a4} : Finset _), x ≠ a_rem → ∀ w ∈ W', (x ∩ w).Nonempty) → False := by
    intro a_rem harem hall_rem
    have haremV : a_rem ∈ VM M := by
      rw [hVM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton] at harem ⊢
      rcases harem with rfl | rfl | rfl <;> simp
    let S8 := insert w0 ((VM M).erase a_rem)
    have hS8c : S8.card = 8 := by
      rw [Finset.card_insert_of_notMem (fun h => hw0V (Finset.erase_subset _ _ h)), Finset.card_erase_of_mem haremV, hVMc]
    have hS8_meet : ∀ x ∈ S8, ∀ w ∈ W', (x ∩ w).Nonempty := by
      intro x hx w hw; obtain ⟨hww0, hwW⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hx with rfl | hxV
      · exact hW_meet _ hw0 w hwW hww0.symm
      · obtain ⟨hxne, hxVM⟩ := Finset.mem_erase.mp hxV
        rw [hVM_eq] at hxVM; simp only [Finset.mem_insert, Finset.mem_singleton] at hxVM
        rcases hxVM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hall1 w hwW hww0).1
        · exact (hall1 w hwW hww0).2
        · exact hbOf_W p2 hp2B w hwW
        · exact hbOf_W p3 hp3B w hwW
        · exact hbOf_W p4 hp4B w hwW
        · exact hall_rem a2 (by simp) hxne w hw
        · exact hall_rem a3 (by simp) hxne w hw
        · exact hall_rem a4 (by simp) hxne w hw
    by_cases hhit : ∃ w1 ∈ W', Disjoint a_rem w1
    · obtain ⟨w1, hw1, hdw1⟩ := hhit
      have hcap8 : CapK S8 2 := capK_of_missing_clique' (r' := 2) hcap
        (Finset.insert_subset (Finset.mem_sdiff.mp hw0).1 ((Finset.erase_subset _ _).trans hVMsub))
        ((Finset.erase_subset w0 W).trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun x hxS hxW => by
          rcases Finset.mem_insert.mp hxS with rfl | hxV
          · exact (Finset.mem_erase.mp hxW).1 rfl
          · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (Finset.erase_subset _ _ hxV))
        (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W ha) b (Finset.erase_subset w0 W hb) hab)
        hS8_meet (by change (n - 1) - W'.card ≤ 2; omega)
      have hcol4 : ColK (S8 ∪ {a_rem, w1}) 4 := colK_union (colK_8_of_alpha_le_2 hS8c hcap8) (colK_of_pair hdw1)
      have hW''c : (W'.erase w1).card = n - 4 := by rw [Finset.card_erase_of_mem hw1, hW'c]; omega
      have hsub : S0 ⊆ (S8 ∪ {a_rem, w1}) ∪ W'.erase w1 := by
        intro z hz; by_cases hza : z = a_rem; subst hza; simp
        by_cases hV : z ∈ VM M; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hV⟩)))
        by_cases h0' : z = w0; subst h0'; simp [S8]
        by_cases h1' : z = w1; subst h1'; simp
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h1', Finset.mem_erase.mpr ⟨h0', Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩)
      exact not_colK_of_union (by omega) hbad hsub hcol4 (by omega)
    · push Not at hhit
      let S9 := insert a_rem S8
      have hnotS8 : a_rem ∉ S8 := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hw0V (h1 ▸ haremV)
        · exact (Finset.mem_erase.mp h2).1 rfl
      have hS9c : S9.card = 9 := by rw [Finset.card_insert_of_notMem hnotS8, hS8c]
      have hcap9 : CapK S9 2 := capK_of_missing_clique' (r' := 2) hcap
        (Finset.insert_subset (hVMsub haremV) (Finset.insert_subset (Finset.mem_sdiff.mp hw0).1 ((Finset.erase_subset _ _).trans hVMsub)))
        ((Finset.erase_subset w0 W).trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun x hxS hxW => by
          rcases Finset.mem_insert.mp hxS with rfl | hx8
          · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 haremV
          · rcases Finset.mem_insert.mp hx8 with rfl | hxV
            · exact (Finset.mem_erase.mp hxW).1 rfl
            · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (Finset.erase_subset _ _ hxV))
        (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W ha) b (Finset.erase_subset w0 W hb) hab)
        (fun x hx w hw => by
          rcases Finset.mem_insert.mp hx with rfl | hx8
          · exact inter_nonempty_of_not_disj (hhit w hw)
          · exact hS8_meet x hx8 w hw)
        (by change (n - 1) - W'.card ≤ 2; omega)
      have hcol3 := colK_9_of_alpha_le_2 hS9c hcap9
      have hsub : S0 ⊆ S9 ∪ W' := by
        intro z hz; by_cases hza : z = a_rem; subst hza; simp [S9]
        by_cases hV : z ∈ VM M; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hV⟩)))
        by_cases h0' : z = w0; subst h0'; simp [S9, S8]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h0', Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩)
      exact not_colK_of_union (by omega) hbad hsub hcol3 (by omega)
  -- Helper Case 1B: two distinct edges (q2, q3) of M_B both hit w1 ∈ W', third edge is q4!
  have hcase1B : ∀ (q2 q3 q4 : Finset (Fin n) × Finset (Fin n)),
      ({q2, q3, q4} : Finset _) = {p2, p3, p4} →
      q2 ∈ M_B → q3 ∈ M_B → q4 ∈ M_B →
      ∀ w1 ∈ W', Disjoint (aOf q2) w1 → Disjoint (aOf q3) w1 → False := by
    intro q2 q3 q4 hqeq hq2B hq3B hq4B w1 hw1 hdq2w1 hdq3w1
    have hAeq : ({aOf q2, aOf q3, aOf q4} : Finset _) = {a2, a3, a4} := by
      simpa [a2, a3, a4] using congrArg (Finset.image aOf) hqeq
    have hBeq : ({bOf q2, bOf q3, bOf q4} : Finset _) = {b2, b3, b4} := by
      simpa [b2, b3, b4] using congrArg (Finset.image bOf) hqeq
    -- All of aOf q2, aOf q3, aOf q4 meet ALL of W'.erase w1 (else 2-matching!)
    have ha_all : ∀ w ∈ W'.erase w1, (aOf q2 ∩ w).Nonempty ∧ (aOf q3 ∩ w).Nonempty ∧ (aOf q4 ∩ w).Nonempty := by
      intro w hw; obtain ⟨hww1, hwW'⟩ := Finset.mem_erase.mp hw
      refine ⟨?_, ?_, ?_⟩
      · exact inter_nonempty_of_not_disj fun hd => hno2m (aOf q2) (aOf q3) (aOf q4) hAeq w hwW' w1 hw1 hww1 hd hdq3w1
      · exact inter_nonempty_of_not_disj fun hd => hno2m (aOf q2) (aOf q3) (aOf q4) hAeq w1 hw1 w hwW' hww1.symm hdq2w1 hd
      · exact inter_nonempty_of_not_disj fun hd => hno2m (aOf q2) (aOf q4) (aOf q3) ((triple_swap23 _ _ _).trans hAeq) w1 hw1 w hwW' hww1.symm hdq2w1 hd
    let T10 : Finset (Finset (Fin n)) := {w0, p1.1, p1.2, bOf q2, bOf q3, bOf q4, aOf q2, aOf q3, aOf q4, w1}
    have hT10_eq' : T10 = insert w1 (insert w0 (VM M)) := by
      rw [hVM_eq]; ext z
      have hA' := Finset.ext_iff.mp hAeq z; have hB' := Finset.ext_iff.mp hBeq z
      simp only [T10, Finset.mem_insert, Finset.mem_singleton] at hA' hB' ⊢
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · simp
        · simp
        · simp
        · rcases hB'.mp (Or.inl rfl) with h | h | h <;> simp [h]
        · rcases hB'.mp (Or.inr (Or.inl rfl)) with h | h | h <;> simp [h]
        · rcases hB'.mp (Or.inr (Or.inr rfl)) with h | h | h <;> simp [h]
        · rcases hA'.mp (Or.inl rfl) with h | h | h <;> simp [h]
        · rcases hA'.mp (Or.inr (Or.inl rfl)) with h | h | h <;> simp [h]
        · rcases hA'.mp (Or.inr (Or.inr rfl)) with h | h | h <;> simp [h]
        · simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · simp
        · simp
        · simp
        · simp
        · rcases hB'.mpr (Or.inl rfl) with h | h | h <;> simp [h]
        · rcases hB'.mpr (Or.inr (Or.inl rfl)) with h | h | h <;> simp [h]
        · rcases hB'.mpr (Or.inr (Or.inr rfl)) with h | h | h <;> simp [h]
        · rcases hA'.mpr (Or.inl rfl) with h | h | h <;> simp [h]
        · rcases hA'.mpr (Or.inr (Or.inl rfl)) with h | h | h <;> simp [h]
        · rcases hA'.mpr (Or.inr (Or.inr rfl)) with h | h | h <;> simp [h]
    have hw1W : w1 ∈ W := (Finset.mem_erase.mp hw1).2
    have hw1w0 : w1 ≠ w0 := (Finset.mem_erase.mp hw1).1
    have hw1V : w1 ∉ VM M := (Finset.mem_sdiff.mp hw1W).2
    have hT10c : T10.card = 10 := by
      rw [hT10_eq', Finset.card_insert_of_notMem (by simp [hw1w0, hw1V]), Finset.card_insert_of_notMem hw0V, hVMc]
    let W'' := W'.erase w1
    have hW''c : W''.card = n - 4 := by rw [Finset.card_erase_of_mem hw1, hW'c]; omega
    have hcap10 : CapK T10 3 := capK_of_missing_clique' (r' := 3) hcap
      (by rw [hT10_eq']; exact Finset.insert_subset (Finset.mem_sdiff.mp hw1W).1 (Finset.insert_subset (Finset.mem_sdiff.mp hw0).1 hVMsub))
      (((Finset.erase_subset w1 W').trans (Finset.erase_subset w0 W)).trans Finset.sdiff_subset)
      (Finset.disjoint_left.mpr fun x hxT hxW => by
        rw [hT10_eq'] at hxT
        rcases Finset.mem_insert.mp hxT with rfl | hx1
        · exact (Finset.mem_erase.mp hxW).1 rfl
        · rcases Finset.mem_insert.mp hx1 with rfl | hxV
          · exact (Finset.mem_erase.mp (Finset.erase_subset w1 W' hxW)).1 rfl
          · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W (Finset.erase_subset w1 W' hxW))).2 hxV)
      (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W (Finset.erase_subset w1 W' ha))
        b (Finset.erase_subset w0 W (Finset.erase_subset w1 W' hb)) hab)
      (fun x hx w hw => by
        have hwW' := Finset.erase_subset w1 W' hw
        have hww1 := (Finset.mem_erase.mp hw).1
        have hww0 := (Finset.mem_erase.mp hwW').1
        have hwW := (Finset.mem_erase.mp hwW').2
        simp only [T10, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hW_meet _ hw0 w hwW hww0.symm
        · exact (hall1 w hwW hww0).1
        · exact (hall1 w hwW hww0).2
        · exact hbOf_W q2 hq2B w hwW
        · exact hbOf_W q3 hq3B w hwW
        · exact hbOf_W q4 hq4B w hwW
        · exact (ha_all w hw).1
        · exact (ha_all w hw).2.1
        · exact (ha_all w hw).2.2
        · exact hW_meet _ hw1W w hwW hww1.symm)
      (by change (n - 1) - W''.card ≤ 3; omega)
    have hnd10 : [w0, p1.1, p1.2, bOf q2, bOf q3, bOf q4, aOf q2, aOf q3, aOf q4, w1].Nodup :=
      nodup_of_toFinset_card _ (by rw [show [w0, p1.1, p1.2, bOf q2, bOf q3, bOf q4, aOf q2, aOf q3, aOf q4, w1].toFinset = T10 from by ext z; simp [T10]]; exact hT10c)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd10
    have hqb23 : Disjoint (bOf q2) (bOf q3) :=
      hB3_disj (bOf q2) (hBeq ▸ by simp) (bOf q3) (hBeq ▸ by simp) hnd10.2.2.2.1.1
    have hqb24 : Disjoint (bOf q2) (bOf q4) :=
      hB3_disj (bOf q2) (hBeq ▸ by simp) (bOf q4) (hBeq ▸ by simp) hnd10.2.2.2.1.2.1
    have hqb34 : Disjoint (bOf q3) (bOf q4) :=
      hB3_disj (bOf q3) (hBeq ▸ by simp) (bOf q4) (hBeq ▸ by simp) hnd10.2.2.2.2.1.1
    have hmw1_all : ∀ v ∈ ({w0, p1.1, p1.2, bOf q2, bOf q3, bOf q4} : Finset _), (w1 ∩ v).Nonempty := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hW_meet w1 hw1W _ hw0 hw1w0
      · rw [Finset.inter_comm]; exact (hall1 w1 hw1W hw1w0).1
      · rw [Finset.inter_comm]; exact (hall1 w1 hw1W hw1w0).2
      · rw [Finset.inter_comm]; exact hbOf_W q2 hq2B w1 hw1W
      · rw [Finset.inter_comm]; exact hbOf_W q3 hq3B w1 hw1W
      · rw [Finset.inter_comm]; exact hbOf_W q4 hq4B w1 hw1W
    have hcol4 := colK_10_case_mtri1 w0 p1.1 p1.2 (bOf q2) (bOf q3) (bOf q4) (aOf q2) (aOf q3) (aOf q4) w1
      T10 rfl hT10c hcap10 hdp11.symm hdp12.symm (hM.2.1 p1 hp1M).2 hqb23 hqb24 hqb34
      (hab_disj q2 hq2B) (hab_disj q3 hq3B) (hab_disj q4 hq4B) hdq2w1.symm hdq3w1.symm hmw1_all
    have hsub : S0 ⊆ T10 ∪ W'' := by
      intro z hz; by_cases hV : z ∈ VM M; exact Finset.mem_union_left _ (hT10_eq' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hV))
      by_cases h0' : z = w0; rw [h0']; exact Finset.mem_union_left _ (hT10_eq' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self w0 _))
      by_cases h1' : z = w1; rw [h1']; exact Finset.mem_union_left _ (hT10_eq' ▸ Finset.mem_insert_self w1 _)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h1', Finset.mem_erase.mpr ⟨h0', Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩)
    exact not_colK_of_union (by omega) hbad hsub hcol4 (by omega)
  -- Dispatch on which of a2, a3, a4 have a disjoint neighbor in W'!
  by_cases ha2W : ∃ w ∈ W', Disjoint a2 w
  · by_cases ha3W : ∃ w ∈ W', Disjoint a3 w
    · obtain ⟨w1, hw1, hd1⟩ := ha2W; obtain ⟨w2, hw2, hd2⟩ := ha3W
      have heq : w1 = w2 := by by_contra hne; exact hno2m a2 a3 a4 rfl w1 hw1 w2 hw2 hne hd1 hd2
      rw [← heq] at hd2; exact hcase1B p2 p3 p4 rfl hp2B hp3B hp4B w1 hw1 hd1 hd2
    · by_cases ha4W : ∃ w ∈ W', Disjoint a4 w
      · obtain ⟨w1, hw1, hd1⟩ := ha2W; obtain ⟨w2, hw2, hd2⟩ := ha4W
        have heq : w1 = w2 := by by_contra hne; exact hno2m a2 a4 a3 (triple_swap23 _ _ _) w1 hw1 w2 hw2 hne hd1 hd2
        rw [← heq] at hd2; exact hcase1B p2 p4 p3 (triple_swap23 _ _ _) hp2B hp4B hp3B w1 hw1 hd1 hd2
      · push Not at ha3W ha4W
        exact hcase1A a2 (by simp) fun x hx hne w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (hne rfl).elim
          · exact inter_nonempty_of_not_disj (ha3W w hw)
          · exact inter_nonempty_of_not_disj (ha4W w hw)
  · by_cases ha3W : ∃ w ∈ W', Disjoint a3 w
    · by_cases ha4W : ∃ w ∈ W', Disjoint a4 w
      · obtain ⟨w1, hw1, hd1⟩ := ha3W; obtain ⟨w2, hw2, hd2⟩ := ha4W
        have heq : w1 = w2 := by by_contra hne; exact hno2m a3 a4 a2 (triple_rot1 _ _ _) w1 hw1 w2 hw2 hne hd1 hd2
        rw [← heq] at hd2; exact hcase1B p3 p4 p2 (triple_rot1 _ _ _) hp3B hp4B hp2B w1 hw1 hd1 hd2
      · push Not at ha2W ha4W
        exact hcase1A a3 (by simp) fun x hx hne w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact inter_nonempty_of_not_disj (ha2W w hw)
          · exact (hne rfl).elim
          · exact inter_nonempty_of_not_disj (ha4W w hw)
    · push Not at ha2W ha3W
      exact hcase1A a4 (by simp) fun x hx hne w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact inter_nonempty_of_not_disj (ha2W w hw)
        · exact inter_nonempty_of_not_disj (ha3W w hw)
        · exact (hne rfl).elim

/-- **Theorem 1 (`not_matching_card_4`) — Exact Sharp Elimination of `ν(H[S0]) = 4` (ALL `n ≥ 13`)**:
No pure-`L_3` subcore `S0` with `n + 6 ≤ |S0| ≤ 2*|M| + (n - 2)`, `CapK S0 (n - 1)`, `¬ col S0`
can have maximum matching size `|M| = 4`! Upgrades EVERY `S0` leaf unconditionally from `4 ≤ |M|` to `5 ≤ |M|`! -/
private theorem not_matching_card_4 {n : ℕ} (hn : 13 ≤ n)
    (S0 : Finset (Finset (Fin n)))
    (hS0_ge : n + 6 ≤ S0.card) (hS0_le : S0.card ≤ 2 * 4 + (n - 2))
    (hcap : CapK S0 (n - 1))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (M : Finset (Finset (Fin n) × Finset (Fin n)))
    (hM : IsMatch S0 M) (hmax : ∀ M', IsMatch S0 M' → M'.card ≤ M.card)
    (hM4 : M.card = 4) : False := by
  classical
  have hS0c : S0.card = n + 6 := by omega
  have hVMsub : VM M ⊆ S0 := VM_sub hM
  have hVMc : (VM M).card = 8 := by rw [VM_card hM, hM4]
  let W := S0 \ VM M
  have hWc : W.card = n - 2 := by rw [Finset.card_sdiff_of_subset hVMsub, hS0c, hVMc]; omega
  -- W is pairwise intersecting by maximality of M
  have hW_meet : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (x ∩ y).Nonempty := by
    intro x hx y hy hxy
    by_contra hnm
    have hxS := (Finset.mem_sdiff.mp hx).1; have hxV := (Finset.mem_sdiff.mp hx).2
    have hyS := (Finset.mem_sdiff.mp hy).1; have hyV := (Finset.mem_sdiff.mp hy).2
    have hM' : IsMatch S0 (insert (x, y) M) := by
      refine ⟨Finset.insert_subset (Finset.mem_product.mpr ⟨hxS, hyS⟩) hM.1, ?_, ?_⟩
      · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨hxy, disj_of_not_meet hnm⟩
        · exact hM.2.1 p hp'
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hp' <;> rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact (hpq rfl).elim
        · exact ⟨fun h => hxV (mem_VM_iff.mpr ⟨q, hq', Or.inl h⟩),
                 fun h => hxV (mem_VM_iff.mpr ⟨q, hq', Or.inr h⟩),
                 fun h => hyV (mem_VM_iff.mpr ⟨q, hq', Or.inl h⟩),
                 fun h => hyV (mem_VM_iff.mpr ⟨q, hq', Or.inr h⟩)⟩
        · exact ⟨fun h => hxV (mem_VM_iff.mpr ⟨p, hp', Or.inl h.symm⟩),
                 fun h => hyV (mem_VM_iff.mpr ⟨p, hp', Or.inl h.symm⟩),
                 fun h => hxV (mem_VM_iff.mpr ⟨p, hp', Or.inr h.symm⟩),
                 fun h => hyV (mem_VM_iff.mpr ⟨p, hp', Or.inr h.symm⟩)⟩
        · exact hM.2.2 p hp' q hq' hpq
    have hnot : (x, y) ∉ M := fun h => hxV (mem_VM_iff.mpr ⟨(x, y), h, Or.inl rfl⟩)
    have hle := hmax (insert (x, y) M) hM'
    rw [Finset.card_insert_of_notMem hnot] at hle; omega
  -- Helper: no edge p ∈ M can have p.1 hitting w1 ∈ W and p.2 hitting w2 ∈ W with w1 ≠ w2
  have hno_aug : ∀ p ∈ M, ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → Disjoint p.1 w1 → Disjoint p.2 w2 → False := by
    intro p hp w1 hw1 w2 hw2 hw12 hd1 hd2
    have hw1S := (Finset.mem_sdiff.mp hw1).1; have hw1V := (Finset.mem_sdiff.mp hw1).2
    have hw2S := (Finset.mem_sdiff.mp hw2).1; have hw2V := (Finset.mem_sdiff.mp hw2).2
    have hp1S := (Finset.mem_product.mp (hM.1 hp)).1
    have hp2S := (Finset.mem_product.mp (hM.1 hp)).2
    have hp1w1 : p.1 ≠ w1 := fun h => hw1V (h ▸ mem_VM_iff.mpr ⟨p, hp, Or.inl rfl⟩)
    have hp2w2 : p.2 ≠ w2 := fun h => hw2V (h ▸ mem_VM_iff.mpr ⟨p, hp, Or.inr rfl⟩)
    let M' := insert (p.1, w1) (insert (p.2, w2) (M.erase p))
    have hM' : IsMatch S0 M' := by
      refine ⟨?_, ?_, ?_⟩
      · intro r hr; simp only [M', Finset.mem_insert, Finset.mem_erase] at hr
        rcases hr with rfl | rfl | ⟨_, hrM⟩
        · exact Finset.mem_product.mpr ⟨hp1S, hw1S⟩
        · exact Finset.mem_product.mpr ⟨hp2S, hw2S⟩
        · exact hM.1 hrM
      · intro r hr; simp only [M', Finset.mem_insert, Finset.mem_erase] at hr
        rcases hr with rfl | rfl | ⟨_, hrM⟩
        · exact ⟨hp1w1, hd1⟩
        · exact ⟨hp2w2, hd2⟩
        · exact hM.2.1 r hrM
      · intro r hr s hs hrs; simp only [M', Finset.mem_insert, Finset.mem_erase] at hr hs
        rcases hr with rfl | rfl | ⟨hrp, hrM⟩ <;> rcases hs with rfl | rfl | ⟨hsp, hsM⟩
        · exact (hrs rfl).elim
        · dsimp only
          exact ⟨(hM.2.1 p hp).1, fun h => hw2V (h ▸ mem_VM_iff.mpr ⟨p, hp, Or.inl rfl⟩),
                 fun h => hw1V (h.symm ▸ mem_VM_iff.mpr ⟨p, hp, Or.inr rfl⟩), hw12⟩
        · dsimp only; have hps := hM.2.2 p hp s hsM hsp.symm
          exact ⟨hps.1, hps.2.1, fun h => hw1V (h ▸ mem_VM_iff.mpr ⟨s, hsM, Or.inl rfl⟩),
                 fun h => hw1V (h ▸ mem_VM_iff.mpr ⟨s, hsM, Or.inr rfl⟩)⟩
        · dsimp only
          exact ⟨(hM.2.1 p hp).1.symm, fun h => hw1V (h ▸ mem_VM_iff.mpr ⟨p, hp, Or.inr rfl⟩),
                 fun h => hw2V (h.symm ▸ mem_VM_iff.mpr ⟨p, hp, Or.inl rfl⟩), hw12.symm⟩
        · exact (hrs rfl).elim
        · dsimp only; have hps := hM.2.2 p hp s hsM hsp.symm
          exact ⟨hps.2.2.1, hps.2.2.2, fun h => hw2V (h ▸ mem_VM_iff.mpr ⟨s, hsM, Or.inl rfl⟩),
                 fun h => hw2V (h ▸ mem_VM_iff.mpr ⟨s, hsM, Or.inr rfl⟩)⟩
        · dsimp only; have hrp' := hM.2.2 r hrM p hp hrp
          exact ⟨hrp'.1, fun h => hw1V (h.symm ▸ mem_VM_iff.mpr ⟨r, hrM, Or.inl rfl⟩),
                 hrp'.2.2.1, fun h => hw1V (h.symm ▸ mem_VM_iff.mpr ⟨r, hrM, Or.inr rfl⟩)⟩
        · dsimp only; have hrp' := hM.2.2 r hrM p hp hrp
          exact ⟨hrp'.2.1, fun h => hw2V (h.symm ▸ mem_VM_iff.mpr ⟨r, hrM, Or.inl rfl⟩),
                 hrp'.2.2.2, fun h => hw2V (h.symm ▸ mem_VM_iff.mpr ⟨r, hrM, Or.inr rfl⟩)⟩
        · exact hM.2.2 r hrM s hsM hrs
    have hnot1 : (p.2, w2) ∉ M.erase p := fun h => hw2V (mem_VM_iff.mpr ⟨(p.2, w2), (Finset.mem_erase.mp h).2, Or.inr rfl⟩)
    have hnot2 : (p.1, w1) ∉ insert (p.2, w2) (M.erase p) := by
      simp only [Finset.mem_insert, Prod.mk.injEq, not_or]
      exact ⟨fun h => (hM.2.1 p hp).1 h.1, fun h => hw1V (mem_VM_iff.mpr ⟨(p.1, w1), (Finset.mem_erase.mp h).2, Or.inr rfl⟩)⟩
    have hle := hmax M' hM'
    have hcard' : M'.card = M.card + 1 := by
      simp only [M', Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1]
      have := Finset.card_erase_add_one hp; omega
    omega
  -- Partition M into M_tri (both endpoints hit W) and M_B (at least one endpoint meets all of W)
  let M_tri := M.filter fun p => (∃ w ∈ W, Disjoint p.1 w) ∧ (∃ w ∈ W, Disjoint p.2 w)
  let M_B := M \ M_tri
  have hMtri_uniq : ∀ p ∈ M_tri, ∃ w ∈ W, Disjoint p.1 w ∧ Disjoint p.2 w ∧
      ∀ w' ∈ W, w' ≠ w → (p.1 ∩ w').Nonempty ∧ (p.2 ∩ w').Nonempty := by
    intro p hp
    obtain ⟨hpM, ⟨w1, hw1, hd1⟩, ⟨w2, hw2, hd2⟩⟩ := Finset.mem_filter.mp hp
    have heq : w1 = w2 := by by_contra hne; exact hno_aug p hpM w1 hw1 w2 hw2 hne hd1 hd2
    subst heq
    refine ⟨w1, hw1, hd1, hd2, fun w' hw' hne => ⟨?_, ?_⟩⟩
    · exact inter_nonempty_of_not_disj fun hd => hno_aug p hpM w' hw' w1 hw1 hne hd hd2
    · exact inter_nonempty_of_not_disj fun hd => hno_aug p hpM w1 hw1 w' hw' hne.symm hd1 hd
  -- All edges in M_tri share the SAME unique w0 ∈ W!
  have hMtri_same : ∀ p ∈ M_tri, ∀ q ∈ M_tri, ∀ wp ∈ W, ∀ wq ∈ W,
      Disjoint p.1 wp → Disjoint p.2 wp → Disjoint q.1 wq → Disjoint q.2 wq → wp = wq := by
    intro p hp q hq wp hwp wq hwq hdp1 hdp2 hdq1 hdq2
    by_contra hne
    have hpM := (Finset.mem_filter.mp hp).1
    have hqM := (Finset.mem_filter.mp hq).1
    have hpq : p ≠ q := fun h => by
      subst h; exact hno_aug p hpM wp hwp wq hwq hne hdp1 hdq2
    let Mrem := (M.erase p).erase q
    have hq_er : q ∈ M.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hqM⟩
    have hMrem_c : Mrem.card = 2 := by
      rw [Finset.card_erase_of_mem hq_er, Finset.card_erase_of_mem hpM, hM4]
    have hMrem_m : IsMatch S0 Mrem :=
      ⟨((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hM.1,
       fun r hr => hM.2.1 r (Finset.erase_subset _ _ (Finset.erase_subset _ _ hr)),
       fun r hr s hs => hM.2.2 r (Finset.erase_subset _ _ (Finset.erase_subset _ _ hr))
         s (Finset.erase_subset _ _ (Finset.erase_subset _ _ hs))⟩
    have hcol_Mrem : ColK (VM Mrem) 2 := by
      have hc := colK_of_matching (T := VM Mrem) (M := Mrem)
        ⟨fun r hr => Finset.mem_product.mpr ⟨mem_VM_iff.mpr ⟨r, hr, Or.inl rfl⟩, mem_VM_iff.mpr ⟨r, hr, Or.inr rfl⟩⟩,
         hMrem_m.2.1, hMrem_m.2.2⟩
      rw [VM_card hMrem_m, hMrem_c] at hc; exact colK_of_le hc (by omega)
    let T10 := {wp, p.1, p.2} ∪ ({wq, q.1, q.2} ∪ VM Mrem)
    have hcol4 : ColK T10 4 :=
      colK_union (colK_of_triple hdp1.symm hdp2.symm (hM.2.1 p hpM).2)
        (colK_union (colK_of_triple hdq1.symm hdq2.symm (hM.2.1 q hqM).2) hcol_Mrem)
    let W2 := (W.erase wp).erase wq
    have hwq_er : wq ∈ W.erase wp := Finset.mem_erase.mpr ⟨Ne.symm hne, hwq⟩
    have hW2c : W2.card = n - 4 := by rw [Finset.card_erase_of_mem hwq_er, Finset.card_erase_of_mem hwp, hWc]; omega
    have hsub : S0 ⊆ T10 ∪ W2 := by
      intro z hz
      by_cases hzV : z ∈ VM M
      · obtain ⟨r, hrM, hzr⟩ := mem_VM_iff.mp hzV
        by_cases hrp : r = p
        · subst hrp; rcases hzr with rfl | rfl <;> simp [T10]
        by_cases hrq : r = q
        · subst hrq; rcases hzr with rfl | rfl <;> simp [T10]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (mem_VM_iff.mpr ⟨r, Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hrp, hrM⟩⟩, hzr⟩)))
      · have hzW : z ∈ W := Finset.mem_sdiff.mpr ⟨hz, hzV⟩
        by_cases h1 : z = wp; subst h1; simp [T10]
        by_cases h2 : z = wq; subst h2; simp [T10]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hzW⟩⟩)
    exact not_colK_of_union (by omega) hbad hsub hcol4 (by omega)
  -- For each p ∈ M_B, choose endpoint bOf p meeting ALL of W and partner aOf p!
  have hMB_end : ∀ p ∈ M_B, (∀ w ∈ W, (p.1 ∩ w).Nonempty) ∨ (∀ w ∈ W, (p.2 ∩ w).Nonempty) := by
    intro p hp
    have hnot : ¬ ((∃ w ∈ W, Disjoint p.1 w) ∧ (∃ w ∈ W, Disjoint p.2 w)) := fun h =>
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)
    rcases not_and_or.mp hnot with h1 | h2
    · left; intro w hw; exact inter_nonempty_of_not_disj fun hd => h1 ⟨w, hw, hd⟩
    · right; intro w hw; exact inter_nonempty_of_not_disj fun hd => h2 ⟨w, hw, hd⟩
  let bOf (p : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) :=
    if ∀ w ∈ W, (p.1 ∩ w).Nonempty then p.1 else p.2
  let aOf (p : Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) :=
    if ∀ w ∈ W, (p.1 ∩ w).Nonempty then p.2 else p.1
  have hbOf_W : ∀ p ∈ M_B, ∀ w ∈ W, (bOf p ∩ w).Nonempty := fun p hp => by
    dsimp only [bOf]; split_ifs with h
    · exact h
    · exact (hMB_end p hp).resolve_left h
  have hab_disj : ∀ p ∈ M_B, Disjoint (aOf p) (bOf p) := fun p hp => by
    have hd := (hM.2.1 p (Finset.mem_sdiff.mp hp).1).2
    dsimp only [aOf, bOf]; split_ifs; exact hd.symm; exact hd
  have hab_pair : ∀ p ∈ M_B, ({aOf p, bOf p} : Finset _) = {p.1, p.2} := fun p _ => by
    dsimp only [aOf, bOf]; split_ifs; exact Finset.pair_comm p.2 p.1; rfl
  -- Any set of elements of S0 \ W that all meet ALL of W is pairwise disjoint (a clique in H)!
  have hclique_of_meetW : ∀ C ⊆ VM M, (∀ x ∈ C, ∀ w ∈ W, (x ∩ w).Nonempty) →
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint x y := by
    intro C hC hCW x hx y hy hxy
    by_contra hnd
    have hxy_m := inter_nonempty_of_not_disj hnd
    have hxW : x ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (hC hx)
    have hyW : y ∉ W := fun h => (Finset.mem_sdiff.mp h).2 (hC hy)
    have hcard_n : (insert x (insert y W)).card = n := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxW]), Finset.card_insert_of_notMem hyW, hWc]; omega
    have hle := hcap (insert x (insert y W)) (Finset.insert_subset (hVMsub (hC hx))
      (Finset.insert_subset (hVMsub (hC hy)) Finset.sdiff_subset)) (by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
      · exact (huv rfl).elim
      · rcases Finset.mem_insert.mp hv1 with rfl | hvW
        · exact hxy_m
        · exact hCW _ hx v hvW
      · rcases Finset.mem_insert.mp hu1 with rfl | huW
        · rw [Finset.inter_comm]; exact hxy_m
        · rw [Finset.inter_comm]; exact hCW _ hx u huW
      · rcases Finset.mem_insert.mp hu1 with rfl | huW <;> rcases Finset.mem_insert.mp hv1 with rfl | hvW
        · exact (huv rfl).elim
        · exact hCW _ hy v hvW
        · rw [Finset.inter_comm]; exact hCW _ hy u huW
        · exact hW_meet u huW v hvW huv)
    omega
  have hMtri_sub : M_tri ⊆ M := Finset.filter_subset _ _
  have hMtri_le4 : M_tri.card ≤ 4 := (Finset.card_le_card hMtri_sub).trans (le_of_eq hM4)
  have hMB_card : M_B.card = 4 - M_tri.card := by rw [Finset.card_sdiff_of_subset hMtri_sub, hM4]
  -- Dispatch on M_tri.card ∈ {4, 3, 2, 1, 0}!
  by_cases h4 : M_tri.card = 4
  · obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < M_tri.card)
    obtain ⟨w0, hw0, hdp01, hdp02, _⟩ := hMtri_uniq p0 hp0
    have hMtri_eq : M_tri = M := Finset.eq_of_subset_of_card_le hMtri_sub (by omega)
    let W' := W.erase w0
    have hW'c : W'.card = n - 3 := by rw [Finset.card_erase_of_mem hw0, hWc]; omega
    let S9 := insert w0 (VM M)
    have hw0V : w0 ∉ VM M := (Finset.mem_sdiff.mp hw0).2
    have hS9c : S9.card = 9 := by rw [Finset.card_insert_of_notMem hw0V, hVMc]
    have hS9_meet : ∀ x ∈ S9, ∀ w ∈ W', (x ∩ w).Nonempty := by
      intro x hx w hw
      obtain ⟨hww0, hwW⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hx with rfl | hxV
      · exact hW_meet _ hw0 w hwW hww0.symm
      · obtain ⟨p, hpM, hxp⟩ := mem_VM_iff.mp hxV
        have hpT : p ∈ M_tri := by rw [hMtri_eq]; exact hpM
        obtain ⟨wp, hwp, hd1, hd2, hall⟩ := hMtri_uniq p hpT
        have hpeq : wp = w0 := hMtri_same p hpT p0 hp0 wp hwp w0 hw0 hd1 hd2 hdp01 hdp02
        subst hpeq
        rcases hxp with rfl | rfl
        · exact (hall w hwW hww0).1
        · exact (hall w hwW hww0).2
    have hcap9 : CapK S9 2 := capK_of_missing_clique' (r' := 2) hcap
      (Finset.insert_subset (Finset.mem_sdiff.mp hw0).1 hVMsub)
      ((Finset.erase_subset w0 W).trans Finset.sdiff_subset)
      (Finset.disjoint_left.mpr fun x hxS hxW => by
        rcases Finset.mem_insert.mp hxS with rfl | hxV
        · exact (Finset.mem_erase.mp hxW).1 rfl
        · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 hxV)
      (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W ha) b (Finset.erase_subset w0 W hb) hab)
      hS9_meet (by change (n - 1) - W'.card ≤ 2; omega)
    have hcol3 := colK_9_of_alpha_le_2 hS9c hcap9
    have hsub : S0 ⊆ S9 ∪ W' := by
      intro z hz; by_cases hV : z ∈ VM M; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hV)
      by_cases h0 : z = w0; rw [h0]; exact Finset.mem_union_left _ (Finset.mem_insert_self w0 _)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h0, Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩)
    exact not_colK_of_union (by omega) hbad hsub hcol3 (by omega)
  by_cases h3 : M_tri.card = 3
  · obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < M_tri.card)
    obtain ⟨w0, hw0, hdp01, hdp02, _⟩ := hMtri_uniq p0 hp0
    obtain ⟨p4, hp4eq⟩ := Finset.card_eq_one.mp (by omega : M_B.card = 1)
    have hp4B : p4 ∈ M_B := hp4eq ▸ Finset.mem_singleton_self p4
    have hp4M : p4 ∈ M := (Finset.mem_sdiff.mp hp4B).1
    let a4 := aOf p4; let b4 := bOf p4
    let W' := W.erase w0
    have hW'c : W'.card = n - 3 := by rw [Finset.card_erase_of_mem hw0, hWc]; omega
    have hw0V : w0 ∉ VM M := (Finset.mem_sdiff.mp hw0).2
    have ha4V : a4 ∈ VM M := by
      have : a4 ∈ ({a4, b4} : Finset _) := by simp
      rw [hab_pair p4 hp4B] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact mem_VM_iff.mpr ⟨p4, hp4M, this⟩
    let S8 := insert w0 ((VM M).erase a4)
    have hw0_not : w0 ∉ (VM M).erase a4 := fun h => hw0V (Finset.erase_subset _ _ h)
    have hS8c : S8.card = 8 := by rw [Finset.card_insert_of_notMem hw0_not, Finset.card_erase_of_mem ha4V, hVMc]
    have hS8_meet : ∀ x ∈ S8, ∀ w ∈ W', (x ∩ w).Nonempty := by
      intro x hx w hw
      obtain ⟨hww0, hwW⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_insert.mp hx with rfl | hxV
      · exact hW_meet _ hw0 w hwW hww0.symm
      · obtain ⟨hxa4, hxVM⟩ := Finset.mem_erase.mp hxV
        obtain ⟨p, hpM, hxp⟩ := mem_VM_iff.mp hxVM
        by_cases hpp4 : p = p4
        · rw [hpp4] at hxp
          have hx_in : x ∈ ({a4, b4} : Finset _) := by
            rw [hab_pair p4 hp4B]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hxp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
          have hxb4 : x = b4 := hx_in.resolve_left hxa4
          rw [hxb4]; exact hbOf_W p4 hp4B w hwW
        · have hpT : p ∈ M_tri := by
            by_contra hnt; have : p ∈ M_B := Finset.mem_sdiff.mpr ⟨hpM, hnt⟩
            rw [hp4eq, Finset.mem_singleton] at this; exact hpp4 this
          obtain ⟨wp, hwp, hd1, hd2, hall⟩ := hMtri_uniq p hpT
          have hpeq : wp = w0 := hMtri_same p hpT p0 hp0 wp hwp w0 hw0 hd1 hd2 hdp01 hdp02
          subst hpeq
          rcases hxp with rfl | rfl
          · exact (hall w hwW hww0).1
          · exact (hall w hwW hww0).2
    by_cases ha4W : ∃ w1 ∈ W', Disjoint a4 w1
    · obtain ⟨w1, hw1, hda4w1⟩ := ha4W
      have hcap8 : CapK S8 2 := capK_of_missing_clique' (r' := 2) hcap
        (Finset.insert_subset (Finset.mem_sdiff.mp hw0).1 ((Finset.erase_subset _ _).trans hVMsub))
        ((Finset.erase_subset w0 W).trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun x hxS hxW => by
          rcases Finset.mem_insert.mp hxS with rfl | hxV
          · exact (Finset.mem_erase.mp hxW).1 rfl
          · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (Finset.erase_subset _ _ hxV))
        (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W ha) b (Finset.erase_subset w0 W hb) hab)
        hS8_meet (by change (n - 1) - W'.card ≤ 2; omega)
      have hcol3 := colK_8_of_alpha_le_2 hS8c hcap8
      have hcol4 : ColK (S8 ∪ {a4, w1}) 4 := colK_union hcol3 (colK_of_pair hda4w1)
      have hW''c : (W'.erase w1).card = n - 4 := by rw [Finset.card_erase_of_mem hw1, hW'c]; omega
      have hsub : S0 ⊆ (S8 ∪ {a4, w1}) ∪ W'.erase w1 := by
        intro z hz; by_cases hza : z = a4; subst hza; simp
        by_cases hV : z ∈ VM M; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hV⟩)))
        by_cases h0 : z = w0; subst h0; simp [S8]
        by_cases h1 : z = w1; subst h1; simp
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩⟩)
      exact not_colK_of_union (by omega) hbad hsub hcol4 (by omega)
    · push Not at ha4W
      let S9 := insert a4 S8
      have ha4_notS8 : a4 ∉ S8 := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact hw0V (h1 ▸ ha4V)
        · exact (Finset.mem_erase.mp h2).1 rfl
      have hS9c : S9.card = 9 := by rw [Finset.card_insert_of_notMem ha4_notS8, hS8c]
      have hcap9 : CapK S9 2 := capK_of_missing_clique' (r' := 2) hcap
        (Finset.insert_subset (hVMsub ha4V) (Finset.insert_subset (Finset.mem_sdiff.mp hw0).1 ((Finset.erase_subset _ _).trans hVMsub)))
        ((Finset.erase_subset w0 W).trans Finset.sdiff_subset)
        (Finset.disjoint_left.mpr fun x hxS hxW => by
          rcases Finset.mem_insert.mp hxS with rfl | hx8
          · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 ha4V
          · rcases Finset.mem_insert.mp hx8 with rfl | hxV
            · exact (Finset.mem_erase.mp hxW).1 rfl
            · exact (Finset.mem_sdiff.mp (Finset.erase_subset w0 W hxW)).2 (Finset.erase_subset _ _ hxV))
        (fun a ha b hb hab => hW_meet a (Finset.erase_subset w0 W ha) b (Finset.erase_subset w0 W hb) hab)
        (fun x hx w hw => by
          rcases Finset.mem_insert.mp hx with rfl | hx8
          · exact inter_nonempty_of_not_disj (ha4W w hw)
          · exact hS8_meet x hx8 w hw)
        (by change (n - 1) - W'.card ≤ 2; omega)
      have hcol3 := colK_9_of_alpha_le_2 hS9c hcap9
      have hsub : S0 ⊆ S9 ∪ W' := by
        intro z hz; by_cases hza : z = a4; subst hza; simp [S9]
        by_cases hV : z ∈ VM M; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hV⟩)))
        by_cases h0 : z = w0; subst h0; simp [S9, S8]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h0, Finset.mem_sdiff.mpr ⟨hz, hV⟩⟩)
      exact not_colK_of_union (by omega) hbad hsub hcol3 (by omega)
  by_cases h0 : M_tri.card = 0
  · exact not_match4_mtri0 hn S0 hcap hbad M hM hM4 hVMsub hVMc hWc hW_meet M_tri hMtri_sub hMtri_uniq hMtri_same bOf aOf hbOf_W hab_disj hab_pair hclique_of_meetW h0
  by_cases h2 : M_tri.card = 2
  · exact not_match4_mtri2 hn S0 hcap hbad M hM hM4 hVMsub hVMc hWc hW_meet M_tri hMtri_sub hMtri_uniq hMtri_same bOf aOf hbOf_W hab_disj hab_pair hclique_of_meetW h2 hMB_card
  · exact not_match4_mtri1 hn S0 hcap hbad M hM hM4 hVMsub hVMc hWc hW_meet M_tri hMtri_sub hMtri_uniq hMtri_same bOf aOf hbOf_W hab_disj hab_pair hclique_of_meetW hMtri_le4 hMB_card h4 h3 h0 h2

/-- **Theorem 2 (`not_precolor_at_S0`) — Precolored-Disjoint-Family + Exact-Peel + Alon-Tarsi Obstruction**:
For ANY pairwise-disjoint family `K ⊆ S0` (precolored `0 : Fin n`), if `(S0 \ K) \ P` peels greedily and `P`
admits an Alon-Tarsi orientation (`EE(A) ≠ EO(A)`) with `fK`-adjusted budgets, then `S0` is properly `n`-colorable! -/
private theorem not_precolor_at_S0 {n : ℕ} (hn : 2 ≤ n)
    (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (K P : Finset (Finset (Fin n)))
    (A : Finset (Finset (Fin n) × Finset (Fin n)))
    (_hKS0 : K ⊆ S0)
    (hKdisj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint a b)
    (hPsub : P ⊆ S0 \ K)
    (hAsub : A ⊆ P ×ˢ P)
    (hAcov : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A)
    (hEE_EO :
      let fc {α} (T : Finset α) p := (T.filter p).card
      let F := A.powerset.filter fun H => ∀ v ∈ P, fc H (·.1 = v) = fc H (·.2 = v)
      fc F (Even ·.card) ≠ fc F (Odd ·.card))
    (hout :
      let mt (x y : Finset (Fin n)) := (x ∩ y).Nonempty
      let fc {α} (T : Finset α) p := (T.filter p).card
      let fK e := if ∃ b ∈ K, mt e b then 1 else 0
      ∀ e ∈ P, fc A (·.1 = e) + fK e < n)
    (hpeel :
      let mt (x y : Finset (Fin n)) := (x ∩ y).Nonempty
      let fc {α} (T : Finset α) p := (T.filter p).card
      let fK e := if ∃ b ∈ K, mt e b then 1 else 0
      ∀ S ⊆ (S0 \ K) \ P, S.Nonempty → ∃ e ∈ S, fc ((P ∪ S).erase e) (mt e) + fK e < n) :
    False := by
  classical
  have hEE_EO' :
      (let F := A.powerset.filter fun H => ∀ v ∈ P, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card
       (F.filter (Even ·.card)).card ≠ (F.filter (Odd ·.card)).card) := by
    have hF : (A.powerset.filter fun H => ∀ v ∈ P, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card) =
        (A.powerset.filter fun H => ∀ v ∈ P,
          (@Finset.filter _ (·.1 = v) (fun _ => Classical.propDecidable _) H).card =
          (@Finset.filter _ (·.2 = v) (fun _ => Classical.propDecidable _) H).card) := by
      apply Finset.filter_congr; intro H _
      constructor <;> intro h v hv <;> convert h v hv
    dsimp only at hEE_EO ⊢
    rw [hF]; convert hEE_EO
  let zeroC : Fin n := ⟨0, by omega⟩
  let lists (e : Finset (Fin n)) : Finset (Fin n) :=
    if ∃ b ∈ K, (e ∩ b).Nonempty then Finset.univ.erase zeroC else Finset.univ
  have hlist : ∀ e ∈ P, (A.filter fun f => f.1 = e).card < (lists e).card := by
    intro e he
    have ho : (A.filter fun f => f.1 = e).card + (if ∃ b ∈ K, (e ∩ b).Nonempty then 1 else 0) < n := by
      convert hout e he
    dsimp only [lists]
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [if_pos h] at ho; omega
    · rw [Finset.card_univ, Fintype.card_fin]
      rw [if_neg h] at ho; omega
  obtain ⟨cP, hcPL, hcPprop⟩ := alon_tarsi_list_coloring (by omega) P A hAsub hAcov hEE_EO' lists hlist
  have hcPK : ∀ e ∈ P, ∀ b ∈ K, (e ∩ b).Nonempty → cP e ≠ zeroC := by
    intro e he b hb hm
    have hmem := hcPL e he
    dsimp only [lists] at hmem; rw [if_pos ⟨b, hb, hm⟩] at hmem
    exact (Finset.mem_erase.mp hmem).1
  -- Peel (S0 \ K) \ P onto P!
  have hind : ∀ k : ℕ, ∀ S ⊆ (S0 \ K) \ P, S.card = k →
      ∃ c' : Finset (Fin n) → Fin n,
        (∀ x ∈ P ∪ S, ∀ y ∈ P ∪ S, x ≠ y → (x ∩ y).Nonempty → c' x ≠ c' y) ∧
        (∀ x ∈ P ∪ S, ∀ b ∈ K, (x ∩ b).Nonempty → c' x ≠ zeroC) := by
    intro k
    induction k with
    | zero =>
      intro S _ hSc
      have hSe : S = ∅ := Finset.card_eq_zero.mp hSc
      subst hSe; rw [Finset.union_empty]
      exact ⟨cP, hcPprop, hcPK⟩
    | succ k ih =>
      intro S hS hSc
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, heS, hdeg_raw⟩ := hpeel S hS hSne
      have hdeg : (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
          (if ∃ b ∈ K, (e ∩ b).Nonempty then 1 else 0) < n := by
        dsimp only at hdeg_raw; convert hdeg_raw
      have he_notP : e ∉ P := (Finset.mem_sdiff.mp (hS heS)).2
      have hSe_sub : S.erase e ⊆ (S0 \ K) \ P := (Finset.erase_subset e S).trans hS
      have hSe_c : (S.erase e).card = k := by rw [Finset.card_erase_of_mem heS, hSc]; omega
      obtain ⟨c', hc'_p, hc'_K⟩ := ih (S.erase e) hSe_sub hSe_c
      have hU_eq : (P ∪ S).erase e = P ∪ S.erase e := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hne, h1 | h2⟩; exact Or.inl h1; exact Or.inr ⟨hne, h2⟩
        · rintro (h1 | ⟨hne, h2⟩); exact ⟨fun h => he_notP (h ▸ h1), Or.inl h1⟩; exact ⟨hne, Or.inr h2⟩
      let F : Finset (Fin n) :=
        (((P ∪ S.erase e).filter fun f => (e ∩ f).Nonempty).image c') ∪
        (if ∃ b ∈ K, (e ∩ b).Nonempty then {zeroC} else ∅)
      have hFcard : F.card < n := by
        have h1 := Finset.card_union_le
          (((P ∪ S.erase e).filter fun f => (e ∩ f).Nonempty).image c')
          (if ∃ b ∈ K, (e ∩ b).Nonempty then ({zeroC} : Finset (Fin n)) else ∅)
        have h2 : (((P ∪ S.erase e).filter fun f => (e ∩ f).Nonempty).image c').card ≤
            (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card := by
          rw [hU_eq]; exact Finset.card_image_le
        have h3 : (if ∃ b ∈ K, (e ∩ b).Nonempty then ({zeroC} : Finset (Fin n)) else ∅).card =
            if ∃ b ∈ K, (e ∩ b).Nonempty then 1 else 0 := by split_ifs <;> simp
        dsimp only [F]; omega
      have hfree : 0 < (Finset.univ \ F).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨ce, hce⟩ := Finset.card_pos.mp hfree
      have hce_notF : ce ∉ F := (Finset.mem_sdiff.mp hce).2
      refine ⟨fun x => if x = e then ce else c' x, ?_, ?_⟩
      · intro x hx y hy hxy hmeet heq; dsimp only at heq
        by_cases hxe : x = e <;> by_cases hye : y = e
        · exact hxy (hxe.trans hye.symm)
        · have hy' : y ∈ P ∪ S.erase e := hU_eq ▸ Finset.mem_erase.mpr ⟨hye, hy⟩
          rw [if_pos hxe, if_neg hye] at heq; subst hxe
          exact hce_notF (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy', hmeet⟩, heq.symm⟩))
        · have hx' : x ∈ P ∪ S.erase e := hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩
          rw [if_neg hxe, if_pos hye] at heq; subst hye
          exact hce_notF (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx', by rw [Finset.inter_comm]; exact hmeet⟩, heq⟩))
        · rw [if_neg hxe, if_neg hye] at heq
          exact hc'_p x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩) y (hU_eq ▸ Finset.mem_erase.mpr ⟨hye, hy⟩) hxy hmeet heq
      · intro x hx b hb hmeet heq; dsimp only at heq
        by_cases hxe : x = e
        · rw [if_pos hxe] at heq; subst hxe
          exact hce_notF (Finset.mem_union_right _ (by rw [if_pos ⟨b, hb, hmeet⟩]; exact Finset.mem_singleton.mpr heq))
        · rw [if_neg hxe] at heq
          exact hc'_K x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩) b hb hmeet heq
  obtain ⟨cRest, hcR_p, hcR_K⟩ := hind ((S0 \ K) \ P).card ((S0 \ K) \ P) (Finset.Subset.refl _) rfl
  rw [Finset.union_sdiff_of_subset hPsub] at hcR_p hcR_K
  apply hbad
  refine ⟨fun x => if x ∈ K then zeroC else cRest x, ?_⟩
  intro x hx y hy hxy hmeet heq; dsimp only at heq
  by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
  · exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (hKdisj x hxK y hyK hxy))
  · rw [if_pos hxK, if_neg hyK] at heq
    exact hcR_K y (Finset.mem_sdiff.mpr ⟨hy, hyK⟩) x hxK (by rw [Finset.inter_comm]; exact hmeet) heq.symm
  · rw [if_neg hxK, if_pos hyK] at heq
    exact hcR_K x (Finset.mem_sdiff.mpr ⟨hx, hxK⟩) y hyK hmeet heq
  · rw [if_neg hxK, if_neg hyK] at heq
    exact hcR_p x (Finset.mem_sdiff.mpr ⟨hx, hxK⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyK⟩) hxy hmeet heq

end E19TargetAS0Wave9


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L hn_min
  rintro ⟨S0, _hS0L3, hS0_ge6, hcap, hbad, hdisj⟩
  exfalso
  rcases hdisj with ⟨M, hM, hmax, hM4, hMle2⟩ | ⟨K, P, A, hKS0, hKdisj, hPsub, hAsub, hAcov, hEE_EO, hout, hpeel⟩
  · exact E19TargetAS0Wave9.not_matching_card_4 (by omega) S0 hS0_ge6 (by omega) hcap hbad M hM hmax hM4
  · exact E19TargetAS0Wave9.not_precolor_at_S0 (by omega) S0 hbad K P A hKS0 hKdisj hPsub hAsub hAcov hEE_EO hout hpeel
