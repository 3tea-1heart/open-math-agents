import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (A1H3.H3.H2 S0 Wave 15):
Unconditionally eliminates `n = 14`, `|S0| = n + 15`, and all `|S0| ≤ 4*n / 3` via `not_S0_w15`,
and proves 14-Class Disjoint-Family Precoloring + Unbounded Hall SDR + Component-Local Alon-Tarsi + Full ERT. -/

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

namespace E19ERTWave15

/-- Cut-based connectedness of the intersection graph on a finite family of blocks `G`. -/
def Conn {n : ℕ} (G : Finset (Finset (Fin n))) : Prop :=
  ∀ X ⊆ G, X.Nonempty → (G \ X).Nonempty →
    ∃ x ∈ X, ∃ y ∈ G \ X, (x ∩ y).Nonempty

/-- `k`-step BFS reachability from a seed set `B` inside `G`. -/
def reachS {n : ℕ} (G B : Finset (Finset (Fin n))) : ℕ → Finset (Finset (Fin n))
  | 0 => B
  | k + 1 =>
    let R := reachS G B k
    R ∪ G.filter fun u => ∃ v ∈ R, (u ∩ v).Nonempty

private lemma reachS_sub {n : ℕ} {G B : Finset (Finset (Fin n))} (hBG : B ⊆ G) :
    ∀ k, reachS G B k ⊆ G
  | 0 => hBG
  | k + 1 => Finset.union_subset (reachS_sub hBG k) (Finset.filter_subset _ _)

private lemma reachS_mono {n : ℕ} {G B : Finset (Finset (Fin n))} :
    ∀ k, reachS G B k ⊆ reachS G B (k + 1)
  | _ => Finset.subset_union_left

private lemma reachS_base_sub {n : ℕ} {G B : Finset (Finset (Fin n))} :
    ∀ k, B ⊆ reachS G B k
  | 0 => Finset.Subset.rfl
  | k + 1 => (reachS_base_sub k).trans (reachS_mono k)

private lemma reachS_step_mem {n : ℕ} {G B : Finset (Finset (Fin n))} {u v : Finset (Fin n)}
    {k : ℕ} (hu : u ∈ G) (hv : v ∈ reachS G B k) (hmeet : (u ∩ v).Nonempty) :
    u ∈ reachS G B (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, v, hv, hmeet⟩)

private lemma reachS_card_full {n : ℕ} {G B : Finset (Finset (Fin n))}
    (hBG : B ⊆ G) (hBne : B.Nonempty) (hconn : Conn G) : reachS G B G.card = G := by
  have hgrow : ∀ k, reachS G B k = G ∨ k + 1 ≤ (reachS G B k).card := by
    intro k
    induction k with
    | zero => exact Or.inr (Finset.card_pos.mpr hBne)
    | succ k ih =>
      rcases ih with hfull | hge
      · left; exact Finset.Subset.antisymm (reachS_sub hBG (k + 1)) (hfull.symm.subset.trans (reachS_mono k))
      · by_cases heq : reachS G B k = G
        · left; exact Finset.Subset.antisymm (reachS_sub hBG (k + 1)) (heq.symm.subset.trans (reachS_mono k))
        · right
          have hsub := reachS_sub hBG k
          have hdiff : (G \ reachS G B k).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
            exact heq (Finset.Subset.antisymm hsub hempty)
          obtain ⟨b0, hb0⟩ := hBne
          obtain ⟨v, hvR, u, huD, hmeet⟩ :=
            hconn (reachS G B k) hsub ⟨b0, reachS_base_sub k hb0⟩ hdiff
          obtain ⟨huG, huNR⟩ := Finset.mem_sdiff.mp huD
          have huR1 : u ∈ reachS G B (k + 1) :=
            reachS_step_mem huG hvR (by rw [Finset.inter_comm]; exact hmeet)
          have hlt : (reachS G B k).card < (reachS G B (k + 1)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨reachS_mono k, fun h => huNR (h ▸ huR1)⟩)
          omega
  rcases hgrow G.card with hfull | hge
  · exact hfull
  · have hle := Finset.card_le_card (reachS_sub hBG G.card); omega

/-- Every connected graph `G` with a proper nonempty connected subgraph `B ⊂ G` has a vertex
`z ∈ G \ B` such that `Conn (G.erase z)` and `z` has a neighbor in `G.erase z`. -/
private lemma exists_noncut_outside {n : ℕ} {G B : Finset (Finset (Fin n))}
    (hBG : B ⊆ G) (hBne : B.Nonempty) (hBconn : Conn B) (hdiff : (G \ B).Nonempty) (hconn : Conn G) :
    ∃ z ∈ G \ B, Conn (G.erase z) ∧ ∃ w ∈ G.erase z, (z ∩ w).Nonempty := by
  have hex : ∀ u ∈ G, ∃ k, u ∈ reachS G B k := fun u hu =>
    ⟨G.card, (reachS_card_full hBG hBne hconn).symm ▸ hu⟩
  let dist (u : Finset (Fin n)) : ℕ := if h : u ∈ G then Nat.find (hex u h) else 0
  have hdist_mem : ∀ u (hu : u ∈ G), u ∈ reachS G B (dist u) := fun u hu => by
    dsimp only [dist]; rw [dif_pos hu]; exact Nat.find_spec (hex u hu)
  have hdist_min : ∀ u (hu : u ∈ G) k, u ∈ reachS G B k → dist u ≤ k := fun u hu k hk => by
    dsimp only [dist]; rw [dif_pos hu]; exact Nat.find_min' (hex u hu) hk
  have hdist_zero_iff : ∀ u ∈ G, dist u = 0 ↔ u ∈ B := fun u hu => by
    constructor
    · intro h0; have hm := hdist_mem u hu; rw [h0] at hm; exact hm
    · intro huB; exact Nat.eq_zero_of_le_zero (hdist_min u hu 0 huB)
  obtain ⟨z0, hz0⟩ := hdiff
  have hz0G : z0 ∈ G := (Finset.mem_sdiff.mp hz0).1
  obtain ⟨z, hzG, hz_max⟩ := Finset.exists_max_image G dist ⟨z0, hz0G⟩
  have hdz_pos : 0 < dist z := by
    have h0 := (Finset.mem_sdiff.mp hz0).2
    have hdz0 : 0 < dist z0 := by
      by_contra hle; exact h0 ((hdist_zero_iff z0 hz0G).mp (by omega))
    have := hz_max z0 hz0G; omega
  have hzNB : z ∉ B := fun hzB => by have := (hdist_zero_iff z hzG).mpr hzB; omega
  have hpred : ∀ u ∈ G, 0 < dist u → ∃ v ∈ G, dist v < dist u ∧ (u ∩ v).Nonempty := by
    intro u hu hpos
    have huR := hdist_mem u hu
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    rw [hm] at huR
    rcases Finset.mem_union.mp huR with hprev | hnew
    · have hle := hdist_min u hu m hprev; omega
    · obtain ⟨_, v, hvR, hmeet⟩ := Finset.mem_filter.mp hnew
      have hvG := reachS_sub hBG m hvR
      have hdv := hdist_min v hvG m hvR
      exact ⟨v, hvG, by omega, hmeet⟩
  obtain ⟨w, hwG, hdw_lt, hzw_meet⟩ := hpred z hzG hdz_pos
  have hw_ne_z : w ≠ z := fun h => by rw [h] at hdw_lt; omega
  refine ⟨z, Finset.mem_sdiff.mpr ⟨hzG, hzNB⟩, ?_, w, Finset.mem_erase.mpr ⟨hw_ne_z, hwG⟩, hzw_meet⟩
  have hB_er : B ⊆ G.erase z := fun u hu => Finset.mem_erase.mpr ⟨fun h => hzNB (h ▸ hu), hBG hu⟩
  have hreach_er : ∀ k, ∀ u ∈ G.erase z, dist u ≤ k → u ∈ reachS (G.erase z) B k := by
    intro k
    induction k with
    | zero =>
      intro u hu hd0
      have huG := (Finset.mem_erase.mp hu).2
      exact (hdist_zero_iff u huG).mp (by omega)
    | succ k ih =>
      intro u hu hle
      by_cases hdu0 : dist u = 0
      · exact reachS_mono k (ih u hu (by omega))
      · obtain ⟨v, hvG, hdv_lt, huv⟩ := hpred u (Finset.mem_erase.mp hu).2 (by omega)
        have hv_ne_z : v ≠ z := fun h => by
          have := hz_max u (Finset.mem_erase.mp hu).2; rw [h] at hdv_lt; omega
        have hvE : v ∈ G.erase z := Finset.mem_erase.mpr ⟨hv_ne_z, hvG⟩
        exact reachS_step_mem hu (ih v hvE (by omega)) huv
  intro X hXsub hXne hDne
  by_cases hBX : B ⊆ X
  · by_contra hno; push Not at hno
    have hstep : ∀ k, reachS (G.erase z) B k ⊆ X := by
      intro k
      induction k with
      | zero => exact hBX
      | succ k ih =>
        intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact ih h1
        · obtain ⟨huE, v, hvR, huv⟩ := Finset.mem_filter.mp h2
          by_contra huNX
          exact huv.ne_empty (by rw [Finset.inter_comm]; exact hno v (ih hvR) u (Finset.mem_sdiff.mpr ⟨huE, huNX⟩))
    obtain ⟨d, hdD⟩ := hDne
    have hdE : d ∈ G.erase z := (Finset.mem_sdiff.mp hdD).1
    have hdX : d ∈ X := hstep (dist d) (hreach_er (dist d) d hdE le_rfl)
    exact (Finset.mem_sdiff.mp hdD).2 hdX
  · by_cases hBD : B ⊆ (G.erase z) \ X
    · by_contra hno; push Not at hno
      have hstep : ∀ k, reachS (G.erase z) B k ⊆ (G.erase z) \ X := by
        intro k
        induction k with
        | zero => exact hBD
        | succ k ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact ih h1
          · obtain ⟨huE, v, hvR, huv⟩ := Finset.mem_filter.mp h2
            by_contra huND
            have huX : u ∈ X := by
              by_contra huNX; exact huND (Finset.mem_sdiff.mpr ⟨huE, huNX⟩)
            exact huv.ne_empty (hno u huX v (ih hvR))
      obtain ⟨x, hxX⟩ := hXne
      have hxE : x ∈ G.erase z := hXsub hxX
      have hxD : x ∈ (G.erase z) \ X := hstep (dist x) (hreach_er (dist x) x hxE le_rfl)
      exact (Finset.mem_sdiff.mp hxD).2 hxX
    · have hBX_ne : (B ∩ X).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hBD; intro b hb
        refine Finset.mem_sdiff.mpr ⟨hB_er hb, fun hbX => ?_⟩
        have : b ∈ B ∩ X := Finset.mem_inter.mpr ⟨hb, hbX⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      have hBD_ne : (B \ (B ∩ X)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hBX (hempty.trans Finset.inter_subset_right)
      obtain ⟨x, hx, y, hy, hm⟩ := hBconn (B ∩ X) Finset.inter_subset_left hBX_ne hBD_ne
      obtain ⟨hyB, hyN⟩ := Finset.mem_sdiff.mp hy
      have hyNX : y ∉ X := fun hyX => hyN (Finset.mem_inter.mpr ⟨hyB, hyX⟩)
      exact ⟨x, (Finset.mem_inter.mp hx).2, y, Finset.mem_sdiff.mpr ⟨hB_er hyB, hyNX⟩, hm⟩

/-- **Reverse-BFS Peel onto Connected Degree-Choosable Subgraph**:
If `Conn C`, `B ⊆ C` is nonempty and connected, `∀ u ∈ C, deg_C(u) ≤ |L u|`, and `B` is
`L'`-list-colorable for every `L'` satisfying `∀ u ∈ B, deg_B(u) ≤ |L' u|`, then `C` is `L`-list-colorable. -/
theorem peel_connected_onto_subgraph {n : ℕ}
    {C B : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hBC : B ⊆ C) (hBne : B.Nonempty) (hBconn : Conn B) (hCconn : Conn C)
    (hle : ∀ u ∈ C, ((C.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card)
    (hBcol : ∀ L' : Finset (Fin n) → Finset (Fin n),
      (∀ u ∈ B, ((B.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L' u).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ u ∈ B, c u ∈ L' u) ∧
        (∀ u ∈ B, ∀ v ∈ B, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v)) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ C, c u ∈ L u) ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  have hind : ∀ m : ℕ, ∀ G : Finset (Finset (Fin n)), ∀ LG : Finset (Fin n) → Finset (Fin n),
      (G \ B).card = m → B ⊆ G → Conn G →
      (∀ u ∈ G, ((G.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (LG u).card) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ u ∈ G, c u ∈ LG u) ∧
        (∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
    intro m
    induction m with
    | zero =>
      intro G LG hm hBG _ hleG
      have hGB : G = B := by
        have hs : G \ B = ∅ := Finset.card_eq_zero.mp hm
        exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hs) hBG
      subst hGB; exact hBcol LG hleG
    | succ m ih =>
      intro G LG hm hBG hGconn hleG
      have hdiff : (G \ B).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨z, hzD, hconn_er, w, hwE, hzw⟩ := exists_noncut_outside hBG hBne hBconn hdiff hGconn
      obtain ⟨hzG, hzNB⟩ := Finset.mem_sdiff.mp hzD
      have hdz_pos : 0 < ((G.erase z).filter fun v => (z ∩ v).Nonempty).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwE, hzw⟩⟩
      obtain ⟨cz, hcz⟩ := Finset.card_pos.mp (lt_of_lt_of_le hdz_pos (hleG z hzG))
      let LG' (u : Finset (Fin n)) : Finset (Fin n) :=
        if (u ∩ z).Nonempty then (LG u).erase cz else LG u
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
          exact ⟨fun ⟨⟨hvu, _, hvG⟩, huv⟩ => ⟨⟨hvu, hvG⟩, huv⟩,
                 fun ⟨⟨hvu, hvG⟩, huv⟩ => ⟨⟨hvu, fun hvz => hmeet (hvz ▸ huv), hvG⟩, huv⟩⟩
      have hL'_card : ∀ u, (LG u).card ≤ (LG' u).card + (if (u ∩ z).Nonempty then 1 else 0) := fun u => by
        dsimp only [LG']
        by_cases hmeet : (u ∩ z).Nonempty
        · rw [if_pos hmeet, if_pos hmeet]
          by_cases hc : cz ∈ LG u
          · have := Finset.card_erase_add_one hc; omega
          · rw [Finset.erase_eq_of_notMem hc]; omega
        · rw [if_neg hmeet, if_neg hmeet]; omega
      have hBG' : B ⊆ G.erase z := fun u hu => Finset.mem_erase.mpr ⟨fun h => hzNB (h ▸ hu), hBG hu⟩
      have hsd_eq : (G.erase z) \ B = (G \ B).erase z := by
        ext u; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard' : ((G.erase z) \ B).card = m := by
        rw [hsd_eq]; have := Finset.card_erase_add_one hzD; omega
      have hle' : ∀ u ∈ G.erase z, (((G.erase z).erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (LG' u).card := fun u hu => by
        have h1 := hdeg_step u hu; have h2 := hL'_card u; have h3 := hleG u (Finset.mem_erase.mp hu).2; omega
      obtain ⟨c', hc'L, hc'p⟩ := ih (G.erase z) LG' hcard' hBG' hconn_er hle'
      refine ⟨fun u => if u = z then cz else c' u, ?_, ?_⟩
      · intro u hu; dsimp only
        by_cases huz : u = z
        · subst huz; rw [if_pos rfl]; exact hcz
        · rw [if_neg huz]
          have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
          dsimp only [LG'] at hc; split_ifs at hc
          · exact Finset.erase_subset _ _ hc
          · exact hc
      · intro u hu v hv huv hmeet heq; dsimp only at heq
        by_cases huz : u = z <;> by_cases hvz : v = z
        · exact huv (huz.trans hvz.symm)
        · subst huz; rw [if_pos rfl, if_neg hvz] at heq
          have hc := hc'L v (Finset.mem_erase.mpr ⟨hvz, hv⟩)
          dsimp only [LG'] at hc
          rw [if_pos (by rw [Finset.inter_comm]; exact hmeet)] at hc
          exact (Finset.mem_erase.mp hc).1 heq.symm
        · subst hvz; rw [if_neg huz, if_pos rfl] at heq
          have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
          dsimp only [LG'] at hc
          rw [if_pos hmeet] at hc
          exact (Finset.mem_erase.mp hc).1 heq
        · rw [if_neg huz, if_neg hvz] at heq
          exact hc'p u (Finset.mem_erase.mpr ⟨huz, hu⟩) v (Finset.mem_erase.mpr ⟨hvz, hv⟩) huv hmeet heq
  exact hind (C \ B).card C L rfl hBC hCconn hle

/-- Connected graph with `deg_G(u) ≤ |L u|` everywhere and strict slack `deg_G(y) < |L y|` at `y ∈ G`
is `L`-list-colorable. -/
theorem connected_one_slack_list_color {n : ℕ}
    {G : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)} {y : Finset (Fin n)}
    (hy : y ∈ G) (hconn : Conn G)
    (hle : ∀ u ∈ G, ((G.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card)
    (hlt : ((G.erase y).filter fun v => (y ∩ v).Nonempty).card < (L y).card) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ G, c u ∈ L u) ∧
      (∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  have hind : ∀ m : ℕ, ∀ H : Finset (Finset (Fin n)), ∀ LH : Finset (Fin n) → Finset (Fin n),
      H.card = m → y ∈ H → Conn H →
      (∀ u ∈ H, ((H.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (LH u).card) →
      ((H.erase y).filter fun v => (y ∩ v).Nonempty).card < (LH y).card →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ u ∈ H, c u ∈ LH u) ∧
        (∀ u ∈ H, ∀ v ∈ H, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
    intro m
    induction m with
    | zero => intro H _ h0 hyH; have := Finset.card_pos.mpr ⟨y, hyH⟩; omega
    | succ m ih =>
      intro H LH hm hyH hHconn hleH hltH
      by_cases hm0 : m = 0
      · subst hm0
        have hH1 : H = {y} := by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hm
          rw [hu] at hyH; rw [Finset.mem_singleton.mp hyH]; exact hu
        obtain ⟨cy, hcy⟩ := Finset.card_pos.mp (by omega : 0 < (LH y).card)
        refine ⟨fun _ => cy, ?_, ?_⟩
        · intro u hu; rw [hH1, Finset.mem_singleton] at hu; subst hu; exact hcy
        · intro u hu v hv huv; rw [hH1, Finset.mem_singleton] at hu hv; exact (huv (hu.trans hv.symm)).elim
      · have hdiff : (H \ {y}).Nonempty := by
          have hs : (H \ {y}).card + ({y} : Finset _).card = H.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hyH)
          rw [Finset.card_singleton] at hs
          exact Finset.card_pos.mp (by omega)
        have h1conn : Conn ({y} : Finset (Finset (Fin n))) := by
          intro X hXs hXne hDne
          obtain ⟨a, ha⟩ := hXne; obtain ⟨b, hb⟩ := hDne
          have ha1 : a = y := Finset.mem_singleton.mp (hXs ha)
          have hb1 : b = y := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hb).1
          exact ((Finset.mem_sdiff.mp hb).2 (hb1 ▸ ha1 ▸ ha)).elim
        obtain ⟨z, hzD, hconn_er, w, hwE, hzw⟩ :=
          exists_noncut_outside (Finset.singleton_subset_iff.mpr hyH) ⟨y, Finset.mem_singleton_self y⟩ h1conn hdiff hHconn
        obtain ⟨hzH, hzNy⟩ := Finset.mem_sdiff.mp hzD
        have hzy : z ≠ y := fun h => hzNy (Finset.mem_singleton.mpr h)
        have hdz_pos : 0 < ((H.erase z).filter fun v => (z ∩ v).Nonempty).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwE, hzw⟩⟩
        obtain ⟨cz, hcz⟩ := Finset.card_pos.mp (lt_of_lt_of_le hdz_pos (hleH z hzH))
        let LH' (u : Finset (Fin n)) : Finset (Fin n) :=
          if (u ∩ z).Nonempty then (LH u).erase cz else LH u
        have hdeg_step : ∀ u ∈ H.erase z,
            (((H.erase z).erase u).filter fun v => (u ∩ v).Nonempty).card +
              (if (u ∩ z).Nonempty then 1 else 0) =
            ((H.erase u).filter fun v => (u ∩ v).Nonempty).card := by
          intro u hu
          have huz : u ≠ z := (Finset.mem_erase.mp hu).1
          have hzEu : z ∈ H.erase u := Finset.mem_erase.mpr ⟨huz.symm, hzH⟩
          by_cases hmeet : (u ∩ z).Nonempty
          · rw [if_pos hmeet]
            have hmem : z ∈ (H.erase u).filter fun v => (u ∩ v).Nonempty := Finset.mem_filter.mpr ⟨hzEu, hmeet⟩
            have heq : ((H.erase z).erase u).filter (fun v => (u ∩ v).Nonempty) =
                ((H.erase u).filter fun v => (u ∩ v).Nonempty).erase z := by
              ext v; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [heq]; exact Finset.card_erase_add_one hmem
          · rw [if_neg hmeet, Nat.add_zero]
            congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨hvu, _, hvH⟩, huv⟩ => ⟨⟨hvu, hvH⟩, huv⟩,
                   fun ⟨⟨hvu, hvH⟩, huv⟩ => ⟨⟨hvu, fun hvz => hmeet (hvz ▸ huv), hvH⟩, huv⟩⟩
        have hL'_card : ∀ u, (LH u).card ≤ (LH' u).card + (if (u ∩ z).Nonempty then 1 else 0) := fun u => by
          dsimp only [LH']; by_cases hmeet : (u ∩ z).Nonempty
          · rw [if_pos hmeet, if_pos hmeet]
            by_cases hc : cz ∈ LH u
            · have := Finset.card_erase_add_one hc; omega
            · rw [Finset.erase_eq_of_notMem hc]; omega
          · rw [if_neg hmeet, if_neg hmeet]; omega
        have hyE : y ∈ H.erase z := Finset.mem_erase.mpr ⟨hzy.symm, hyH⟩
        have hcard_er : (H.erase z).card = m := by have := Finset.card_erase_add_one hzH; omega
        have hle' : ∀ u ∈ H.erase z, (((H.erase z).erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (LH' u).card := fun u hu => by
          have h1 := hdeg_step u hu; have h2 := hL'_card u; have h3 := hleH u (Finset.mem_erase.mp hu).2; omega
        have hlt' : (((H.erase z).erase y).filter fun v => (y ∩ v).Nonempty).card < (LH' y).card := by
          have h1 := hdeg_step y hyE; have h2 := hL'_card y; omega
        obtain ⟨c', hc'L, hc'p⟩ := ih (H.erase z) LH' hcard_er hyE hconn_er hle' hlt'
        refine ⟨fun u => if u = z then cz else c' u, ?_, ?_⟩
        · intro u hu; dsimp only
          by_cases huz : u = z
          · subst huz; rw [if_pos rfl]; exact hcz
          · rw [if_neg huz]; have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
            dsimp only [LH'] at hc; split_ifs at hc; exact Finset.erase_subset _ _ hc; exact hc
        · intro u hu v hv huv hmeet heq; dsimp only at heq
          by_cases huz : u = z <;> by_cases hvz : v = z
          · exact huv (huz.trans hvz.symm)
          · subst huz; rw [if_pos rfl, if_neg hvz] at heq
            have hc := hc'L v (Finset.mem_erase.mpr ⟨hvz, hv⟩)
            dsimp only [LH'] at hc; rw [if_pos (by rw [Finset.inter_comm]; exact hmeet)] at hc
            exact (Finset.mem_erase.mp hc).1 heq.symm
          · subst hvz; rw [if_neg huz, if_pos rfl] at heq
            have hc := hc'L u (Finset.mem_erase.mpr ⟨huz, hu⟩)
            dsimp only [LH'] at hc; rw [if_pos hmeet] at hc
            exact (Finset.mem_erase.mp hc).1 heq
          · rw [if_neg huz, if_neg hvz] at heq
            exact hc'p u (Finset.mem_erase.mpr ⟨huz, hu⟩) v (Finset.mem_erase.mpr ⟨hvz, hv⟩) huv hmeet heq
  exact hind G.card G L rfl hy hconn hle hlt

/-- **Different-List Non-Cut Edge Theorem**. -/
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
  obtain ⟨c', hc'L, hc'p⟩ := connected_one_slack_list_color hyE hconn hle' hlt'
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

/-- **2-Connected Cherry Theorem**. -/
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
    obtain ⟨c', hc'L, hc'p⟩ := connected_one_slack_list_color hvG' hconn_uw hle' hlt'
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
  · have hdw_pos : 0 < ((G.erase w).filter fun t => (w ∩ t).Nonempty).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvw, hv⟩, by rw [Finset.inter_comm]; exact hmvw⟩⟩
    obtain ⟨cw, hcw⟩ := Finset.card_pos.mp (lt_of_lt_of_le hdw_pos (hle w hw))
    by_cases hcwv : cw ∈ L v
    · have hcwu : cw ∉ L u := fun h => hcommon ⟨cw, Finset.mem_inter.mpr ⟨h, hcw⟩⟩
      exact degree_list_color_of_diff_list_noncut hle hv hu huv.symm (by rw [Finset.inter_comm]; exact hmuv) hcwv hcwu hconn_v
    · have hconn_w : Conn (G.erase w) := by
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

private lemma mod_succ_ne {i m : ℕ} (hi : i < m) (hm : 2 ≤ m) : (i + 1) % m ≠ i := by
  by_cases h : i + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

private lemma mod_pred_ne {i m : ℕ} (hi : i < m) (hm : 2 ≤ m) : (i + m - 1) % m ≠ i := by
  by_cases h : i = 0
  · subst h; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have : i + m - 1 = (i - 1) + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_succ_ne_pred {i m : ℕ} (hi : i < m) (hm : 3 ≤ m) :
    (i + 1) % m ≠ (i + m - 1) % m := by
  by_cases h0 : i = 0
  · subst h0; rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have hp : (i + m - 1) % m = i - 1 := by
      have : i + m - 1 = (i - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    by_cases h1 : i + 1 < m
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have : i + 1 = m := by omega
      rw [this, Nat.mod_self]; omega

private lemma mod_pred_succ {i m : ℕ} (hi : i < m) (hm : 2 ≤ m) :
    ((i + m - 1) % m + 1) % m = i := by
  by_cases h0 : i = 0
  · subst h0; rw [Nat.zero_add]
    have h1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : m - 1 + 1 = m := by omega
    rw [h2, Nat.mod_self]
  · have hp : (i + m - 1) % m = i - 1 := by
      have : i + m - 1 = (i - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    have : i - 1 + 1 = i := by omega
    rw [this, Nat.mod_eq_of_lt hi]

private lemma mod_off_pos {j ix m : ℕ} (hj : j < m) (hix : ix < m) (hne : j ≠ ix) :
    1 ≤ (j + m - ix) % m := by
  by_cases h : ix < j
  · have : j + m - ix = (j - ix) + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_add_ne_self {ix k m : ℕ} (hix : ix < m) (hk1 : 1 ≤ k) (hkm : k < m) :
    (ix + k) % m ≠ ix := by
  by_cases h : ix + k < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : ix + k = (ix + k - m) + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_even_succ_parity {i m : ℕ} (hi : i < m) (heven : m % 2 = 0) :
    ((i + 1) % m) % 2 ≠ i % 2 := by
  by_cases h : i + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

/-- **Cyclic Ordering of Connected 2-Regular Graphs**:
Every connected 2-regular graph `B` (`3 ≤ B.card`) admits a cyclic enumeration `p : List _`
covering `B` without duplicates where adjacent blocks in `B` are cyclic neighbors in `p`. -/
private theorem conn_two_reg_cycle {n : ℕ} {B : Finset (Finset (Fin n))}
    (hBconn : Conn B) (h3 : 3 ≤ B.card)
    (h2reg : ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2) :
    ∃ p : List (Finset (Fin n)), p.Nodup ∧ p.toFinset = B ∧ p.length = B.card ∧
      ∀ i : ℕ, (hi : i < p.length) →
        (p[i] ∩ p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega))).Nonempty := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hrB⟩ := hBne
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [h2reg r hrB]; omega : 0 < ((B.erase r).filter fun y => (r ∩ y).Nonempty).card)
  obtain ⟨hx0E, hrx0⟩ := Finset.mem_filter.mp hx0
  obtain ⟨hx0ne, hx0B⟩ := Finset.mem_erase.mp hx0E
  let isPath (p : List (Finset (Fin n))) : Prop :=
    2 ≤ p.length ∧ p.Nodup ∧ (∀ u ∈ p, u ∈ B) ∧
    ∀ i : ℕ, (hi : i + 1 < p.length) → (p[i] ∩ p[i + 1]).Nonempty
  have hp0 : isPath [r, x0] := by
    refine ⟨by simp, by simp [hx0ne.symm], ?_, ?_⟩
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl; exact hrB; exact hx0B
    · intro i hi; simp only [List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simpa using hrx0
  have hext : ∀ m : ℕ, ∀ p : List (Finset (Fin n)), isPath p → B.card - p.length ≤ m →
      ∃ q : List (Finset (Fin n)), isPath q ∧ 3 ≤ q.length ∧
        ∀ hi : 0 < q.length, (q[q.length - 1]'(by omega) ∩ q[0]'hi).Nonempty := by
    intro m
    induction m with
    | zero =>
      intro p hp hm
      have hlen : p.length = B.card := by
        have hsub : p.toFinset ⊆ B := fun u hu => hp.2.2.1 u (List.mem_toFinset.mp hu)
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hp.2.1] at hc; omega
      have hto : p.toFinset = B := Finset.eq_of_subset_of_card_le
        (fun u hu => hp.2.2.1 u (List.mem_toFinset.mp hu))
        (by rw [List.toFinset_card_of_nodup hp.2.1, hlen])
      let last := p[p.length - 1]'(by have := hp.1; omega)
      let prev := p[p.length - 2]'(by have := hp.1; omega)
      have hlastB : last ∈ B := hp.2.2.1 last (List.getElem_mem _)
      have hprev_last : (prev ∩ last).Nonempty := by
        have := hp.2.2.2 (p.length - 2) (by have := hp.1; omega)
        have heq : p.length - 2 + 1 = p.length - 1 := by have := hp.1; omega
        simpa [prev, last, heq] using this
      have hprev_ne : prev ≠ last := fun h => by
        have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨p.length - 2, by have := hp.1; omega⟩)
          (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) h
        have := congrArg Fin.val hnd; dsimp only at this; have := hp.1; omega
      have hNcard : (((B.erase last).filter fun y => (last ∩ y).Nonempty).erase prev).card = 1 := by
        have hpm : prev ∈ (B.erase last).filter fun y => (last ∩ y).Nonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hprev_ne, hp.2.2.1 prev (List.getElem_mem _)⟩,
            by rw [Finset.inter_comm]; exact hprev_last⟩
        have h1 := Finset.card_erase_add_one hpm
        rw [h2reg last hlastB] at h1; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (((B.erase last).filter fun y => (last ∩ y).Nonempty).erase prev).card)
      obtain ⟨hw_ne_prev, hwF⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwE, hlast_w⟩ := Finset.mem_filter.mp hwF
      obtain ⟨hw_ne_last, hwB⟩ := Finset.mem_erase.mp hwE
      have hwp : w ∈ p := List.mem_toFinset.mp (hto.symm ▸ hwB)
      obtain ⟨j, hj, hpw⟩ := List.getElem_of_mem hwp
      have hj0 : j = 0 := by
        by_contra hjne0
        have hj_lt : j < p.length - 2 := by
          by_contra hge
          have h1 : j = p.length - 2 ∨ j = p.length - 1 := by omega
          rcases h1 with rfl | rfl
          · exact hw_ne_prev hpw.symm
          · exact hw_ne_last hpw.symm
        have h3n : ({p[j - 1]'(by omega), p[j + 1]'(by omega), last} : Finset _) ⊆
            (B.erase w).filter fun y => (w ∩ y).Nonempty := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp.2.2.1 _ (List.getElem_mem _)⟩, ?_⟩
            · intro heq
              have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j, hj⟩) (heq.trans hpw.symm)
              have := congrArg Fin.val hnd; dsimp only at this; omega
            · rw [← hpw, Finset.inter_comm]
              have hstep := hp.2.2.2 (j - 1) (by omega)
              have hidx : j - 1 + 1 = j := by omega
              simpa [hidx] using hstep
          · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp.2.2.1 _ (List.getElem_mem _)⟩, ?_⟩
            · intro heq
              have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨j, hj⟩) (heq.trans hpw.symm)
              have := congrArg Fin.val hnd; dsimp only at this; omega
            · rw [← hpw]; exact hp.2.2.2 j (by omega)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne_last.symm, hlastB⟩, by rw [Finset.inter_comm]; exact hlast_w⟩
        have hne12 : p[j - 1]'(by omega) ≠ p[j + 1]'(by omega) := fun heq => by
          have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) heq
          have := congrArg Fin.val hnd; dsimp only at this; omega
        have hne13 : p[j - 1]'(by omega) ≠ last := fun heq => by
          have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) heq
          have := congrArg Fin.val hnd; dsimp only at this; omega
        have hne23 : p[j + 1]'(by omega) ≠ last := fun heq => by
          have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) heq
          have := congrArg Fin.val hnd; dsimp only at this; omega
        have hcard3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), last} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
              Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
        have hle := Finset.card_le_card h3n
        rw [hcard3, h2reg w hwB] at hle; omega
      subst hj0
      refine ⟨p, hp, by omega, fun _ => ?_⟩
      simpa [last, hpw] using hlast_w
    | succ m ih =>
      intro p hp hm
      let last := p[p.length - 1]'(by have := hp.1; omega)
      let prev := p[p.length - 2]'(by have := hp.1; omega)
      have hlastB : last ∈ B := hp.2.2.1 last (List.getElem_mem _)
      have hprev_last : (prev ∩ last).Nonempty := by
        have := hp.2.2.2 (p.length - 2) (by have := hp.1; omega)
        have heq : p.length - 2 + 1 = p.length - 1 := by have := hp.1; omega
        simpa [prev, last, heq] using this
      have hprev_ne : prev ≠ last := fun h => by
        have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨p.length - 2, by have := hp.1; omega⟩)
          (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) h
        have := congrArg Fin.val hnd; dsimp only at this; have := hp.1; omega
      have hNcard : (((B.erase last).filter fun y => (last ∩ y).Nonempty).erase prev).card = 1 := by
        have hpm : prev ∈ (B.erase last).filter fun y => (last ∩ y).Nonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hprev_ne, hp.2.2.1 prev (List.getElem_mem _)⟩,
            by rw [Finset.inter_comm]; exact hprev_last⟩
        have h1 := Finset.card_erase_add_one hpm
        rw [h2reg last hlastB] at h1; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (((B.erase last).filter fun y => (last ∩ y).Nonempty).erase prev).card)
      obtain ⟨hw_ne_prev, hwF⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwE, hlast_w⟩ := Finset.mem_filter.mp hwF
      obtain ⟨hw_ne_last, hwB⟩ := Finset.mem_erase.mp hwE
      by_cases hwp : w ∈ p
      · obtain ⟨j, hj, hpw⟩ := List.getElem_of_mem hwp
        have hj0 : j = 0 := by
          by_contra hjne0
          have hj_lt : j < p.length - 2 := by
            by_contra hge
            have h1 : j = p.length - 2 ∨ j = p.length - 1 := by omega
            rcases h1 with rfl | rfl
            · exact hw_ne_prev hpw.symm
            · exact hw_ne_last hpw.symm
          have h3n : ({p[j - 1]'(by omega), p[j + 1]'(by omega), last} : Finset _) ⊆
              (B.erase w).filter fun y => (w ∩ y).Nonempty := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp.2.2.1 _ (List.getElem_mem _)⟩, ?_⟩
              · intro heq
                have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j, hj⟩) (heq.trans hpw.symm)
                have := congrArg Fin.val hnd; dsimp only at this; omega
              · rw [← hpw, Finset.inter_comm]
                have hstep := hp.2.2.2 (j - 1) (by omega)
                have hidx : j - 1 + 1 = j := by omega
                simpa [hidx] using hstep
            · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp.2.2.1 _ (List.getElem_mem _)⟩, ?_⟩
              · intro heq
                have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨j, hj⟩) (heq.trans hpw.symm)
                have := congrArg Fin.val hnd; dsimp only at this; omega
              · rw [← hpw]; exact hp.2.2.2 j (by omega)
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw_ne_last.symm, hlastB⟩, by rw [Finset.inter_comm]; exact hlast_w⟩
          have hne12 : p[j - 1]'(by omega) ≠ p[j + 1]'(by omega) := fun heq => by
            have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) heq
            have := congrArg Fin.val hnd; dsimp only at this; omega
          have hne13 : p[j - 1]'(by omega) ≠ last := fun heq => by
            have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j - 1, by omega⟩) (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) heq
            have := congrArg Fin.val hnd; dsimp only at this; omega
          have hne23 : p[j + 1]'(by omega) ≠ last := fun heq => by
            have hnd := (List.nodup_iff_injective_getElem.mp hp.2.1) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨p.length - 1, by have := hp.1; omega⟩) heq
            have := congrArg Fin.val hnd; dsimp only at this; omega
          have hcard3 : ({p[j - 1]'(by omega), p[j + 1]'(by omega), last} : Finset _).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
                Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
          have hle := Finset.card_le_card h3n
          rw [hcard3, h2reg w hwB] at hle; omega
        subst hj0
        have hp3 : 3 ≤ p.length := by
          by_contra hlt
          have hp2 : p.length = 2 := by have := hp.1; omega
          have hprev0 : prev = p[0]'hj := by dsimp only [prev]; congr 1; omega
          exact hw_ne_prev (hpw.symm.trans hprev0.symm)
        refine ⟨p, hp, hp3, fun _ => ?_⟩
        simpa [last, hpw] using hlast_w
      · have hp' : isPath (p ++ [w]) := by
          refine ⟨by simp; have := hp.1; omega, ?_, ?_, ?_⟩
          · rw [List.nodup_append]; exact ⟨hp.2.1, List.nodup_singleton w, fun a ha b hb => by simp at hb; subst hb; exact fun h => hwp (h ▸ ha)⟩
          · intro u hu; simp only [List.mem_append, List.mem_singleton] at hu
            rcases hu with h1 | rfl; exact hp.2.2.1 u h1; exact hwB
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i + 1 < p.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hp.2.2.2 i hlt
            · have hi_eq : i = p.length - 1 := by omega
              subst hi_eq
              rw [List.getElem_append_left (by have := hp.1; omega)]
              have hidx : p.length - 1 + 1 = p.length := by have := hp.1; omega
              have hr : (p ++ [w])[p.length - 1 + 1]'(by simp; have := hp.1; omega) = w := by
                rw [List.getElem_append_right (by omega)]; simp [hidx]
              rw [hr]; exact hlast_w
        have hlen' : (p ++ [w]).length = p.length + 1 := by simp
        have hsub' : (p ++ [w]).toFinset ⊆ B := fun u hu => hp'.2.2.1 u (List.mem_toFinset.mp hu)
        have hcle := Finset.card_le_card hsub'
        rw [List.toFinset_card_of_nodup hp'.2.1, hlen'] at hcle
        exact ih (p ++ [w]) hp' (by omega)
  obtain ⟨q, hq, hq3, hwrap⟩ := hext B.card [r, x0] hp0 (by omega)
  have hqsub : q.toFinset ⊆ B := fun u hu => hq.2.2.1 u (List.mem_toFinset.mp hu)
  have hcyc : ∀ i : ℕ, (hi : i < q.length) →
      (q[i] ∩ q[(i + 1) % q.length]'(Nat.mod_lt _ (by omega))).Nonempty := by
    intro i hi
    by_cases hlast : i + 1 < q.length
    · have hmod : (i + 1) % q.length = i + 1 := Nat.mod_eq_of_lt hlast
      simpa [hmod] using hq.2.2.2 i hlast
    · have hi_eq : i = q.length - 1 := by omega
      subst hi_eq
      have hmod : (q.length - 1 + 1) % q.length = 0 := by
        have : q.length - 1 + 1 = q.length := by omega
        rw [this, Nat.mod_self]
      simpa [hmod] using hwrap (by omega)
  have hqeq : q.toFinset = B := by
    by_contra hne
    have hdiff : (B \ q.toFinset).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.Subset.antisymm hqsub hempty)
    have hqne : q.toFinset.Nonempty := ⟨q[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
    obtain ⟨u, huQ, y, hyD, huy⟩ := hBconn q.toFinset hqsub hqne hdiff
    obtain ⟨hyB, hyNQ⟩ := Finset.mem_sdiff.mp hyD
    obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem (List.mem_toFinset.mp huQ)
    let j1 := (i + 1) % q.length
    let j2 := (i + q.length - 1) % q.length
    have hj1 : j1 < q.length := Nat.mod_lt _ (by omega)
    have hj2 : j2 < q.length := Nat.mod_lt _ (by omega)
    have hj1_ne_i : j1 ≠ i := mod_succ_ne hi (by omega)
    have hj2_ne_i : j2 ≠ i := mod_pred_ne hi (by omega)
    have hj1_ne_j2 : j1 ≠ j2 := mod_succ_ne_pred hi hq3
    have hne1 : q[j1]'hj1 ≠ u := fun h => hj1_ne_i (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq.2.1) (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨i, hi⟩) (h.trans hqi.symm)))
    have hne2 : q[j2]'hj2 ≠ u := fun h => hj2_ne_i (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq.2.1) (a₁ := ⟨j2, hj2⟩) (a₂ := ⟨i, hi⟩) (h.trans hqi.symm)))
    have hne12 : q[j1]'hj1 ≠ q[j2]'hj2 := fun h => hj1_ne_j2 (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq.2.1) (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨j2, hj2⟩) h))
    have hne_y1 : y ≠ q[j1]'hj1 := fun h => hyNQ (h ▸ List.mem_toFinset.mpr (List.getElem_mem _))
    have hne_y2 : y ≠ q[j2]'hj2 := fun h => hyNQ (h ▸ List.mem_toFinset.mpr (List.getElem_mem _))
    have hne_yu : y ≠ u := fun h => hyNQ (h ▸ huQ)
    have hm1 : (u ∩ q[j1]'hj1).Nonempty := by rw [← hqi]; exact hcyc i hi
    have hm2 : (u ∩ q[j2]'hj2).Nonempty := by
      have hstep := hcyc j2 hj2
      have hmod : (j2 + 1) % q.length = i := mod_pred_succ hi (by omega)
      rw [← hqi, Finset.inter_comm]
      simpa [hmod] using hstep
    have h3n : ({q[j1]'hj1, q[j2]'hj2, y} : Finset _) ⊆ (B.erase u).filter fun z => (u ∩ z).Nonempty := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1, hq.2.2.1 _ (List.getElem_mem _)⟩, hm1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2, hq.2.2.1 _ (List.getElem_mem _)⟩, hm2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_yu, hyB⟩, huy⟩
    have hcard3 : ({q[j1]'hj1, q[j2]'hj2, y} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne_y1.symm]),
          Finset.card_insert_of_notMem (by simp [hne_y2.symm]), Finset.card_singleton]
    have hle := Finset.card_le_card h3n
    rw [hcard3, h2reg u (hqsub huQ)] at hle; omega
  refine ⟨q, hq.2.1, hqeq, ?_, hcyc⟩
  rw [← hqeq, List.toFinset_card_of_nodup hq.2.1]

/-- **Even-Cycle 2-Choosability**:
Every connected 2-regular graph `B` of even size `4 ≤ B.card` with `2 ≤ |L x|` for all `x ∈ B`
is `L`-list-colorable. -/
theorem even_cycle_degree_list_color {n : ℕ}
    {B : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hBconn : Conn B) (heven : Even B.card) (h4 : 4 ≤ B.card)
    (h2reg : ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2)
    (hle : ∀ x ∈ B, 2 ≤ (L x).card) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ B, c u ∈ L u) ∧
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  obtain ⟨q, hq_nd, hq_to, hq_len, hq_cyc⟩ := conn_two_reg_cycle hBconn (by omega) h2reg
  have hm4 : 4 ≤ q.length := by omega
  have hq_pos : 0 < q.length := by omega
  have hq_ge2 : 2 ≤ q.length := by omega
  have hq_ge3 : 3 ≤ q.length := by omega
  have hadj_cyc : ∀ i j : ℕ, (hi : i < q.length) → (hj : j < q.length) → i ≠ j →
      (q[i] ∩ q[j]).Nonempty → j = (i + 1) % q.length ∨ i = (j + 1) % q.length := by
    intro i j hi hj hij hmeet
    by_contra hnot; push Not at hnot
    let j1 := (i + 1) % q.length
    let j2 := (i + q.length - 1) % q.length
    have hj1 : j1 < q.length := Nat.mod_lt _ hq_pos
    have hj2 : j2 < q.length := Nat.mod_lt _ hq_pos
    have hne_j_j1 : j ≠ j1 := hnot.1
    have hne_j_j2 : j ≠ j2 := by
      intro h; apply hnot.2
      have h1 : (j2 + 1) % q.length = i := mod_pred_succ hi hq_ge2
      rw [h, h1]
    have hj1_ne_i : j1 ≠ i := mod_succ_ne hi hq_ge2
    have hj2_ne_i : j2 ≠ i := mod_pred_ne hi hq_ge2
    have hj1_ne_j2 : j1 ≠ j2 := mod_succ_ne_pred hi hq_ge3
    have inj := List.nodup_iff_injective_getElem.mp hq_nd
    have hne1 : q[j1]'hj1 ≠ q[i]'hi := fun h => hj1_ne_i (congrArg Fin.val (inj (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨i, hi⟩) h))
    have hne2 : q[j2]'hj2 ≠ q[i]'hi := fun h => hj2_ne_i (congrArg Fin.val (inj (a₁ := ⟨j2, hj2⟩) (a₂ := ⟨i, hi⟩) h))
    have hne3 : q[j]'hj ≠ q[i]'hi := fun h => hij.symm (congrArg Fin.val (inj (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩) h))
    have hne12 : q[j1]'hj1 ≠ q[j2]'hj2 := fun h => hj1_ne_j2 (congrArg Fin.val (inj (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨j2, hj2⟩) h))
    have hne13 : q[j1]'hj1 ≠ q[j]'hj := fun h => hne_j_j1.symm (congrArg Fin.val (inj (a₁ := ⟨j1, hj1⟩) (a₂ := ⟨j, hj⟩) h))
    have hne23 : q[j2]'hj2 ≠ q[j]'hj := fun h => hne_j_j2.symm (congrArg Fin.val (inj (a₁ := ⟨j2, hj2⟩) (a₂ := ⟨j, hj⟩) h))
    have hqmem : ∀ k (hk : k < q.length), q[k]'hk ∈ B := fun k hk => hq_to ▸ List.mem_toFinset.mpr (List.getElem_mem hk)
    have hm1 : (q[i]'hi ∩ q[j1]'hj1).Nonempty := hq_cyc i hi
    have hm2 : (q[i]'hi ∩ q[j2]'hj2).Nonempty := by
      have hstep := hq_cyc j2 hj2
      have hmod : (j2 + 1) % q.length = i := mod_pred_succ hi hq_ge2
      rw [Finset.inter_comm]; simpa [hmod] using hstep
    have h3n : ({q[j1]'hj1, q[j2]'hj2, q[j]'hj} : Finset _) ⊆ (B.erase (q[i]'hi)).filter fun z => (q[i]'hi ∩ z).Nonempty := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne1, hqmem j1 hj1⟩, hm1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne2, hqmem j2 hj2⟩, hm2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne3, hqmem j hj⟩, hmeet⟩
    have hcard3 : ({q[j1]'hj1, q[j2]'hj2, q[j]'hj} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    have hc := Finset.card_le_card h3n
    rw [hcard3, h2reg _ (hqmem i hi)] at hc; omega
  by_cases hdiff : ∃ i : ℕ, ∃ hi : i < q.length,
      L (q[i]'hi) ≠ L (q[(i + 1) % q.length]'(Nat.mod_lt _ hq_pos))
  · obtain ⟨i0, hi0, hneL⟩ := hdiff
    let j0 := (i0 + 1) % q.length
    have hj0 : j0 < q.length := Nat.mod_lt _ hq_pos
    have hex_c : ∃ x y : Finset (Fin n), ∃ ix iy : ℕ, ∃ hix : ix < q.length, ∃ hiy : iy < q.length,
        x = q[ix]'hix ∧ y = q[iy]'hiy ∧ ix ≠ iy ∧ (x ∩ y).Nonempty ∧
        (L x \ L y).Nonempty := by
      by_cases h1 : (L (q[i0]'hi0) \ L (q[j0]'hj0)).Nonempty
      · exact ⟨q[i0]'hi0, q[j0]'hj0, i0, j0, hi0, hj0, rfl, rfl, (mod_succ_ne hi0 hq_ge2).symm, hq_cyc i0 hi0, h1⟩
      · have hsub1 : L (q[i0]'hi0) ⊆ L (q[j0]'hj0) :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp h1)
        have h2 : (L (q[j0]'hj0) \ L (q[i0]'hi0)).Nonempty := by
          by_contra hempty
          have hsub2 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
          exact hneL (Finset.Subset.antisymm hsub1 hsub2)
        exact ⟨q[j0]'hj0, q[i0]'hi0, j0, i0, hj0, hi0, rfl, rfl, mod_succ_ne hi0 hq_ge2,
          by rw [Finset.inter_comm]; exact hq_cyc i0 hi0, h2⟩
    obtain ⟨x, y, ix, iy, hix, hiy, rfl, rfl, hixy, hxy_meet, cx, hcxD⟩ := hex_c
    obtain ⟨hcx, hcy⟩ := Finset.mem_sdiff.mp hcxD
    have hxB : q[ix]'hix ∈ B := hq_to ▸ List.mem_toFinset.mpr (List.getElem_mem hix)
    have hyB : q[iy]'hiy ∈ B := hq_to ▸ List.mem_toFinset.mpr (List.getElem_mem hiy)
    have hxy_ne : q[ix]'hix ≠ q[iy]'hiy := fun h => hixy (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd) (a₁ := ⟨ix, hix⟩) (a₂ := ⟨iy, hiy⟩) h))
    have hconn_er : Conn (B.erase (q[ix]'hix)) := by
      intro X hXsub hXne hDne
      have hidx_step : ∀ k : ℕ, k + 1 < q.length →
          (q[(ix + k) % q.length]'(Nat.mod_lt _ hq_pos) ∩
           q[(ix + k + 1) % q.length]'(Nat.mod_lt _ hq_pos)).Nonempty := by
        intro k _
        have hmod : ((ix + k) % q.length + 1) % q.length = (ix + k + 1) % q.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simpa [hmod] using hq_cyc ((ix + k) % q.length) (Nat.mod_lt _ hq_pos)
      have hex_k : ∀ u ∈ B.erase (q[ix]'hix), ∃ k : ℕ, 1 ≤ k ∧ k < q.length ∧
          u = q[(ix + k) % q.length]'(Nat.mod_lt _ hq_pos) := by
        intro u hu
        obtain ⟨hune, huB⟩ := Finset.mem_erase.mp hu
        have huQ : u ∈ q := List.mem_toFinset.mp (by rw [hq_to]; exact huB)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huQ
        have hjx : j ≠ ix := fun h => hune (by subst h; rfl)
        let k := (j + q.length - ix) % q.length
        refine ⟨k, mod_off_pos hj hix hjx, Nat.mod_lt _ hq_pos, ?_⟩
        · congr 1
          dsimp only [k]
          have h1 : ix + (j + q.length - ix) = j + q.length := by omega
          have hmod : (ix + (j + q.length - ix) % q.length) % q.length = j := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          exact hmod.symm
      by_contra hno; push Not at hno
      have hmem_er : ∀ k : ℕ, 1 ≤ k → k < q.length →
          q[(ix + k) % q.length]'(Nat.mod_lt _ hq_pos) ∈ B.erase (q[ix]'hix) := by
        intro k hk1 hkm
        refine Finset.mem_erase.mpr ⟨?_, by rw [← hq_to]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
        intro heq
        have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
          (a₁ := ⟨(ix + k) % q.length, Nat.mod_lt _ hq_pos⟩) (a₂ := ⟨ix, hix⟩) heq)
        exact mod_add_ne_self hix hk1 hkm hidx
      have hconst : ∀ k : ℕ, 1 ≤ k → k < q.length →
          (q[(ix + k) % q.length]'(Nat.mod_lt _ hq_pos) ∈ X ↔
           q[(ix + 1) % q.length]'(Nat.mod_lt _ hq_pos) ∈ X) := by
        intro k hk1 hkm
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; rfl
          · have hprev := ih (by omega) (by omega)
            have hstep := hidx_step k (by omega)
            have h1 := hmem_er k (by omega) (by omega)
            have h2 := hmem_er (k + 1) (by omega) hkm
            constructor
            · intro h2X; rw [← hprev]; by_contra h1NX
              exact hstep.ne_empty (by rw [Finset.inter_comm]; exact hno _ h2X _ (Finset.mem_sdiff.mpr ⟨h1, h1NX⟩))
            · intro h1X; rw [← hprev] at h1X; by_contra h2NX
              exact hstep.ne_empty (hno _ h1X _ (Finset.mem_sdiff.mpr ⟨h2, h2NX⟩))
      obtain ⟨x0, hx0X⟩ := hXne; obtain ⟨d0, hd0D⟩ := hDne
      obtain ⟨kx, hkx1, hkxm, rfl⟩ := hex_k x0 (hXsub hx0X)
      obtain ⟨kd, hkd1, hkdm, rfl⟩ := hex_k d0 (Finset.mem_sdiff.mp hd0D).1
      have h1 := (hconst kx hkx1 hkxm).mp hx0X
      have h2 := (hconst kd hkd1 hkdm).mpr h1
      exact (Finset.mem_sdiff.mp hd0D).2 h2
    have hdeg_le : ∀ u ∈ B, ((B.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card := fun u hu => by
      rw [h2reg u hu]; exact hle u hu
    exact degree_list_color_of_diff_list_noncut hdeg_le hxB hyB hxy_ne hxy_meet hcx hcy hconn_er
  · push Not at hdiff
    have hall_eq : ∀ i : ℕ, (hi : i < q.length) → L (q[i]'hi) = L (q[0]'hq_pos) := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        have hstep := hdiff i (by omega)
        have hmod : (i + 1) % q.length = i + 1 := Nat.mod_eq_of_lt hi
        have hstep' : L (q[i]'(by omega)) = L (q[i + 1]'hi) := by simpa [hmod] using hstep
        exact hstep'.symm.trans (ih (by omega))
    have hL0_ge2 : 2 ≤ (L (q[0]'hq_pos)).card := hle _ (by rw [← hq_to]; exact List.mem_toFinset.mpr (List.getElem_mem _))
    obtain ⟨c0, hc0, c1, hc1, hc01⟩ := Finset.one_lt_card.mp (by omega : 1 < (L (q[0]'hq_pos)).card)
    have hidx_of : ∀ u ∈ B, ∃ i : ℕ, ∃ hi : i < q.length, q[i]'hi = u := fun u hu =>
      List.getElem_of_mem (List.mem_toFinset.mp (by rw [hq_to]; exact hu))
    let c (u : Finset (Fin n)) : Fin n :=
      if h : u ∈ B then
        if (hidx_of u h).choose % 2 = 0 then c0 else c1
      else c0
    have hc_idx : ∀ i (hi : i < q.length), c (q[i]'hi) = if i % 2 = 0 then c0 else c1 := by
      intro i hi
      have hmem : q[i]'hi ∈ B := by rw [← hq_to]; exact List.mem_toFinset.mpr (List.getElem_mem hi)
      dsimp only [c]; rw [dif_pos hmem]
      have heq : (hidx_of (q[i]'hi) hmem).choose = i := by
        have hspec := (hidx_of (q[i]'hi) hmem).choose_spec
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd)
          (a₁ := ⟨(hidx_of (q[i]'hi) hmem).choose, hspec.choose⟩) (a₂ := ⟨i, hi⟩) hspec.choose_spec)
      rw [heq]
    refine ⟨c, ?_, ?_⟩
    · intro u hu
      obtain ⟨i, hi, rfl⟩ := hidx_of u hu
      rw [hc_idx i hi, hall_eq i hi]
      split_ifs <;> assumption
    · intro u hu v hv huv hmeet
      obtain ⟨i, hi, rfl⟩ := hidx_of u hu
      obtain ⟨j, hj, rfl⟩ := hidx_of v hv
      have hij : i ≠ j := fun h => huv (by subst h; rfl)
      rw [hc_idx i hi, hc_idx j hj]
      have hmod2 : q.length % 2 = 0 := by rw [hq_len]; exact Nat.even_iff.mp heven
      rcases hadj_cyc i j hi hj hij hmeet with rfl | rfl
      · have hpar : ((i + 1) % q.length) % 2 ≠ i % 2 := mod_even_succ_parity hi hmod2
        split_ifs with h1 h2
        · exfalso; exact hpar (h2.trans h1.symm)
        · exact hc01
        · exact hc01.symm
        · exfalso; omega
      · have hpar : ((j + 1) % q.length) % 2 ≠ j % 2 := mod_even_succ_parity hj hmod2
        split_ifs with h1 h2
        · exfalso; exact hpar (h1.trans h2.symm)
        · exact hc01
        · exact hc01.symm
        · exfalso; omega

/-- Hall's Marriage Theorem SDR coloring on any subset `C`: if every `S ⊆ C` has
`S.card ≤ (S.biUnion L).card`, then `C` has an injective `L`-list-coloring (hence proper!). -/
theorem hall_indep_cover_list_color {n : ℕ} (hn : 0 < n)
    {C : Finset (Finset (Fin n))}
    {L : Finset (Fin n) → Finset (Fin n)}
    (F : Finset (Finset (Finset (Fin n))))
    (hcov : C ⊆ F.biUnion id)
    (hind : ∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty)
    (hhall : ∀ S ⊆ F, S.card ≤ (S.biUnion fun I => Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ L v).card) :
    ∃ cC : Finset (Fin n) → Fin n,
      (∀ u ∈ C, cC u ∈ L u) ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → cC u ≠ cC v) := by
  classical
  let avail (I : Finset (Finset (Fin n))) : Finset (Fin n) :=
    Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ L v
  have hsub : ∀ s : Finset F, s.card ≤ (s.biUnion fun I : F => avail I.1).card := by
    intro s
    have h1 : (s.image Subtype.val).card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have h2 : (s.image Subtype.val).biUnion avail = s.biUnion fun I : F => avail I.1 := by
      ext x; simp
    rw [← h1, ← h2]
    exact hhall (s.image Subtype.val) (fun I hI => by obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hI; exact J.2)
  obtain ⟨f, hfinj, hfl⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun I : F => avail I.1)).mp hsub
  refine ⟨fun u => if h : ∃ I ∈ F, u ∈ I then f ⟨h.choose, h.choose_spec.1⟩ else ⟨0, hn⟩, ?_, ?_⟩
  · intro u hu
    have hex : ∃ I ∈ F, u ∈ I := by
      obtain ⟨I, hIF, huI⟩ := Finset.mem_biUnion.mp (hcov hu)
      exact ⟨I, hIF, huI⟩
    dsimp only; rw [dif_pos hex]
    have hm := hfl ⟨hex.choose, hex.choose_spec.1⟩
    exact (Finset.mem_filter.mp hm).2 u hex.choose_spec.2
  · intro u hu v hv huv hmt heq
    have hexu : ∃ I ∈ F, u ∈ I := by
      obtain ⟨I, hIF, huI⟩ := Finset.mem_biUnion.mp (hcov hu); exact ⟨I, hIF, huI⟩
    have hexv : ∃ I ∈ F, v ∈ I := by
      obtain ⟨I, hIF, hvI⟩ := Finset.mem_biUnion.mp (hcov hv); exact ⟨I, hIF, hvI⟩
    dsimp only at heq; rw [dif_pos hexu, dif_pos hexv] at heq
    have hIeq : hexu.choose = hexv.choose := congrArg Subtype.val (hfinj heq)
    have hvI : v ∈ hexu.choose := hIeq ▸ hexv.choose_spec.2
    exact hind hexu.choose hexu.choose_spec.1 u hexu.choose_spec.2 v hvI huv hmt

theorem multi_component_pair_hall_ert_list_color {n : ℕ} (hn : 0 < n)
    {R : Finset (Finset (Fin n))} {L : Finset (Fin n) → Finset (Fin n)}
    (hcomp : ∀ C ⊆ R, C.Nonempty → Conn C → (∀ x ∈ C, ∀ y ∈ R \ C, Disjoint x y) →
      (∃ F : Finset (Finset (Finset (Fin n))), C ⊆ F.biUnion id ∧
        (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
        ∀ S ⊆ F, S.card ≤ (S.biUnion fun I => Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ L v).card) ∨
      ((∀ u ∈ C, ((C.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card) ∧
        ((∃ y ∈ C, ((C.erase y).filter fun v => (y ∩ v).Nonempty).card < (L y).card) ∨
         (∃ x ∈ C, ∃ y ∈ C, (x ∩ y).Nonempty ∧ (L x \ L y).Nonempty ∧ Conn (C.erase x)) ∨
         (∃ B ⊆ C, B.Nonempty ∧ Conn B ∧
           ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ Disjoint u w ∧
             Conn ((B.erase u).erase w) ∧ Conn (B.erase v)) ∨
         (∃ B ⊆ C, 4 ≤ B.card ∧ Even B.card ∧ Conn B ∧
           ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2))) ∨
      (∃ cC : Finset (Fin n) → Fin n,
        (∀ u ∈ C, cC u ∈ L u) ∧
        (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → cC u ≠ cC v))) :
    ∃ c : Finset (Fin n) → Fin n,
      (∀ u ∈ R, c u ∈ L u) ∧
      (∀ u ∈ R, ∀ v ∈ R, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
  have hind : ∀ m : ℕ, ∀ G : Finset (Finset (Fin n)), G.card ≤ m →
      (∀ C ⊆ G, C.Nonempty → Conn C → (∀ x ∈ C, ∀ y ∈ G \ C, Disjoint x y) →
        (∃ F : Finset (Finset (Finset (Fin n))), C ⊆ F.biUnion id ∧
          (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
          ∀ S ⊆ F, S.card ≤ (S.biUnion fun I => Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ L v).card) ∨
        ((∀ u ∈ C, ((C.erase u).filter fun v => (u ∩ v).Nonempty).card ≤ (L u).card) ∧
          ((∃ y ∈ C, ((C.erase y).filter fun v => (y ∩ v).Nonempty).card < (L y).card) ∨
           (∃ x ∈ C, ∃ y ∈ C, (x ∩ y).Nonempty ∧ (L x \ L y).Nonempty ∧ Conn (C.erase x)) ∨
           (∃ B ⊆ C, B.Nonempty ∧ Conn B ∧
             ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ Disjoint u w ∧
               Conn ((B.erase u).erase w) ∧ Conn (B.erase v)) ∨
           (∃ B ⊆ C, 4 ≤ B.card ∧ Even B.card ∧ Conn B ∧
             ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2))) ∨
        (∃ cC : Finset (Fin n) → Fin n,
          (∀ u ∈ C, cC u ∈ L u) ∧
          (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → cC u ≠ cC v))) →
      ∃ c : Finset (Fin n) → Fin n,
        (∀ u ∈ G, c u ∈ L u) ∧
        (∀ u ∈ G, ∀ v ∈ G, u ≠ v → (u ∩ v).Nonempty → c u ≠ c v) := by
    intro m
    induction m with
    | zero =>
      intro G hm _
      have hG0 : G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
      subst hG0
      exact ⟨fun _ => ⟨0, hn⟩, fun u hu => (Finset.notMem_empty u hu).elim,
        fun u hu => (Finset.notMem_empty u hu).elim⟩
    | succ m ih =>
      intro G hm hcompG
      by_cases hG0 : G = ∅
      · subst hG0
        exact ⟨fun _ => ⟨0, hn⟩, fun u hu => (Finset.notMem_empty u hu).elim,
          fun u hu => (Finset.notMem_empty u hu).elim⟩
      · obtain ⟨r, hrG⟩ := Finset.nonempty_iff_ne_empty.mpr hG0
        let C := reachS G {r} G.card
        have hCsub : C ⊆ G := reachS_sub (Finset.singleton_subset_iff.mpr hrG) G.card
        have hrC : r ∈ C := reachS_base_sub G.card (Finset.mem_singleton_self r)
        have hCne : C.Nonempty := ⟨r, hrC⟩
        have hCfix : reachS G {r} (G.card + 1) = C := by
          have hstep : ∀ k, reachS G {r} (k + 1) = reachS G {r} k →
              ∀ t, reachS G {r} (k + t) = reachS G {r} k := by
            intro k hk t
            induction t with
            | zero => rfl
            | succ t iht =>
              have h1 : reachS G {r} (k + (t + 1)) =
                  reachS G {r} (k + t) ∪ G.filter fun u => ∃ v ∈ reachS G {r} (k + t), (u ∩ v).Nonempty := rfl
              rw [h1, iht]; exact hk
          have hex : ∃ k ≤ G.card, reachS G {r} (k + 1) = reachS G {r} k := by
            by_contra hno; push Not at hno
            have hgrow : ∀ k ≤ G.card + 1, k + 1 ≤ (reachS G {r} k).card := by
              intro k hk
              induction k with
              | zero => simp [reachS]
              | succ k ihk =>
                have hne := hno k (by omega)
                have hlt : (reachS G {r} k).card < (reachS G {r} (k + 1)).card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨reachS_mono k, fun h => hne h.symm⟩)
                have := ihk (by omega); omega
            have h1 := hgrow G.card (by omega)
            have h2 := Finset.card_le_card (reachS_sub (Finset.singleton_subset_iff.mpr hrG) G.card)
            omega
          obtain ⟨k, hk, hfix⟩ := hex
          have h1 := hstep k hfix (G.card + 1 - k)
          have h2 := hstep k hfix (G.card - k)
          have ha : k + (G.card + 1 - k) = G.card + 1 := by omega
          have hb : k + (G.card - k) = G.card := by omega
          rw [ha] at h1; rw [hb] at h2; exact h1.trans h2.symm
        have hCsep : ∀ x ∈ C, ∀ y ∈ G \ C, Disjoint x y := by
          intro x hx y hy
          obtain ⟨hyG, hyNC⟩ := Finset.mem_sdiff.mp hy
          refine Finset.disjoint_iff_inter_eq_empty.mpr ?_
          by_contra hne
          have hmt : (y ∩ x).Nonempty := by rw [Finset.inter_comm]; exact Finset.nonempty_iff_ne_empty.mpr hne
          exact hyNC (hCfix ▸ reachS_step_mem hyG hx hmt)
        have hCconn : Conn C := by
          intro X hXsub hXne hDne
          have hreach_C : ∀ k, ∀ u ∈ reachS G {r} k, u ∈ reachS C {r} k := by
            intro k
            induction k with
            | zero => intro u hu; exact hu
            | succ k ih =>
              intro u hu
              rcases Finset.mem_union.mp hu with h1 | h2
              · exact reachS_mono k (ih u h1)
              · obtain ⟨huG, v, hvR, huv⟩ := Finset.mem_filter.mp h2
                have huC : u ∈ C := by
                  by_contra huNC
                  have hvC : v ∈ C := by
                    have hstep : ∀ t, reachS G {r} t ⊆ C := by
                      intro t
                      by_cases ht : t ≤ G.card
                      · have : ∀ a b, a ≤ b → reachS G {r} a ⊆ reachS G {r} b := fun a b hab => by
                          induction hab with
                          | refl => exact Finset.Subset.rfl
                          | step _ ihs => exact ihs.trans (reachS_mono _)
                        exact this t G.card ht
                      · have hfix_all : ∀ s, reachS G {r} (G.card + s) = C := by
                          intro s
                          induction s with
                          | zero => rfl
                          | succ s ihs =>
                            have h1 : reachS G {r} (G.card + (s + 1)) =
                                reachS G {r} (G.card + s) ∪ G.filter fun w => ∃ z ∈ reachS G {r} (G.card + s), (w ∩ z).Nonempty := rfl
                            rw [h1, ihs]; exact hCfix
                        have heq : t = G.card + (t - G.card) := by omega
                        rw [heq, hfix_all]
                    exact hstep k hvR
                  have hdisj := hCsep v hvC u (Finset.mem_sdiff.mpr ⟨huG, huNC⟩)
                  exact huv.ne_empty (by rw [Finset.inter_comm]; exact Finset.disjoint_iff_inter_eq_empty.mp hdisj)
                exact reachS_step_mem huC (ih v hvR) huv
          have hcross : ∀ A D : Finset (Finset (Fin n)), A ⊆ C → D = C \ A → r ∈ A → D.Nonempty →
              ∃ a ∈ A, ∃ b ∈ D, (a ∩ b).Nonempty := by
            intro A D hA hD hrA hDne'
            by_contra hno; push Not at hno
            have hstep : ∀ k, reachS C {r} k ⊆ A := by
              intro k
              induction k with
              | zero => exact Finset.singleton_subset_iff.mpr hrA
              | succ k ih =>
                intro u hu
                rcases Finset.mem_union.mp hu with h1 | h2
                · exact ih h1
                · obtain ⟨huC, v, hvR, huv⟩ := Finset.mem_filter.mp h2
                  by_contra huNA
                  have huD : u ∈ D := by rw [hD]; exact Finset.mem_sdiff.mpr ⟨huC, huNA⟩
                  exact huv.ne_empty (by rw [Finset.inter_comm]; exact hno v (ih hvR) u huD)
            obtain ⟨d, hdD⟩ := hDne'
            have hdC : d ∈ C := by rw [hD] at hdD; exact (Finset.mem_sdiff.mp hdD).1
            have hdA : d ∈ A := hstep G.card (hreach_C G.card d hdC)
            rw [hD] at hdD; exact (Finset.mem_sdiff.mp hdD).2 hdA
          by_cases hrX : r ∈ X
          · exact hcross X (C \ X) hXsub rfl hrX hDne
          · have hrD : r ∈ C \ X := Finset.mem_sdiff.mpr ⟨hrC, hrX⟩
            have hXeq : X = C \ (C \ X) := by
              ext u; simp only [Finset.mem_sdiff]
              exact ⟨fun h => ⟨hXsub h, fun ⟨_, hn⟩ => hn h⟩, fun ⟨hu, hn⟩ => by by_contra h; exact hn ⟨hu, h⟩⟩
            obtain ⟨d, hdD, x, hxX, hm⟩ := hcross (C \ X) X Finset.sdiff_subset hXeq hrD hXne
            exact ⟨x, hxX, d, hdD, by rw [Finset.inter_comm]; exact hm⟩
        have hcC_ex : ∃ cC : Finset (Fin n) → Fin n,
            (∀ u ∈ C, cC u ∈ L u) ∧
            (∀ u ∈ C, ∀ v ∈ C, u ≠ v → (u ∩ v).Nonempty → cC u ≠ cC v) := by
          rcases hcompG C hCsub hCne hCconn hCsep with ⟨F, hcovF, hindF, hhallF⟩ | ⟨hleC, hert⟩ | hdirect
          · exact hall_indep_cover_list_color hn F hcovF hindF hhallF
          · rcases hert with
              ⟨y, hyC, hlt⟩ | ⟨x, hxC, y, hyC, hxy_mt, hdiffL, hconn_x⟩ |
              ⟨B, hBC, hBne, hBconn, u, huB, v, hvB, w, hwB, hmuv, hmvw, hduw, hconn_uw, hconn_v⟩ |
              ⟨B, hBC, hB4, hBeven, hBconn, hB2reg⟩
            · exact connected_one_slack_list_color hyC hCconn hleC hlt
            · obtain ⟨cx, hcxD⟩ := hdiffL
              obtain ⟨hcx, hcy⟩ := Finset.mem_sdiff.mp hcxD
              have hxy_ne : x ≠ y := fun h => hcy (h ▸ hcx)
              exact degree_list_color_of_diff_list_noncut hleC hxC hyC hxy_ne hxy_mt hcx hcy hconn_x
            · refine peel_connected_onto_subgraph hBC hBne hBconn hCconn hleC fun L' hleB => ?_
              have huw : u ≠ w := fun h => by
                have hne : u.Nonempty := hmuv.mono Finset.inter_subset_left
                exact hne.ne_empty (by simpa [h] using Finset.disjoint_iff_inter_eq_empty.mp hduw)
              have huv : u ≠ v := fun h => by
                rw [h] at hduw; exact hmvw.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hduw)
              have hvw : v ≠ w := fun h => by
                rw [← h] at hduw; exact hmuv.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hduw)
              exact degree_list_color_of_cherry_2conn hleB huB hvB hwB huv hvw huw hmuv hmvw hduw hconn_uw hconn_v
            · refine peel_connected_onto_subgraph hBC (Finset.card_pos.mp (by omega)) hBconn hCconn hleC fun L' hleB => ?_
              exact even_cycle_degree_list_color hBconn hBeven hB4 hB2reg (fun x hx => by
                have := hleB x hx; rw [hB2reg x hx] at this; exact this)
          · exact hdirect
        obtain ⟨cC, hcCL, hcCp⟩ := hcC_ex
        let G' := G \ C
        have hG'card : G'.card ≤ m := by
          dsimp only [G']
          have hadd := Finset.card_sdiff_add_card_eq_card hCsub
          have hpos := Finset.card_pos.mpr hCne
          omega
        obtain ⟨cRest, hcRL, hcRp⟩ := ih G' hG'card (by
          intro D hDG' hDne hDconn hDsep
          refine hcompG D (hDG'.trans Finset.sdiff_subset) hDne hDconn fun x hx y hy => ?_
          obtain ⟨hyG, hyND⟩ := Finset.mem_sdiff.mp hy
          by_cases hyC : y ∈ C
          · exact (hCsep y hyC x (hDG' hx)).symm
          · exact hDsep x hx y (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyG, hyC⟩, hyND⟩))
        refine ⟨fun u => if u ∈ C then cC u else cRest u, ?_, ?_⟩
        · intro u hu; dsimp only
          by_cases huC : u ∈ C
          · rw [if_pos huC]; exact hcCL u huC
          · rw [if_neg huC]; exact hcRL u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)
        · intro u hu v hv huv hmeet; dsimp only
          by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
          · rw [if_pos huC, if_pos hvC]; exact hcCp u huC v hvC huv hmeet
          · exfalso; exact hmeet.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (hCsep u huC v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)))
          · exfalso; exact hmeet.ne_empty (by rw [Finset.inter_comm]; exact Finset.disjoint_iff_inter_eq_empty.mp (hCsep v hvC u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)))
          · rw [if_neg huC, if_neg hvC]; exact hcRp u (Finset.mem_sdiff.mpr ⟨hu, huC⟩) v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩) huv hmeet
  exact hind R.card R le_rfl hcomp

end E19ERTWave15

namespace E19TargetAE0Wave15

open Finset E19AlonTarsi E19ERTWave15
open scoped Classical

/-- Compact connectedness predicate matching `X ≠ ∅` notation. -/
def ConnNe {n : ℕ} (G : Finset (Finset (Fin n))) : Prop :=
  ∀ X ⊆ G, X ≠ ∅ → G \ X ≠ ∅ → ∃ x ∈ X, ∃ y ∈ G \ X, (x ∩ y).Nonempty

private lemma conn_iff_connNe {n : ℕ} {G : Finset (Finset (Fin n))} : Conn G ↔ ConnNe G := by
  constructor
  · intro h X hX hXne hDne
    exact h X hX (Finset.nonempty_iff_ne_empty.mpr hXne) (Finset.nonempty_iff_ne_empty.mpr hDne)
  · intro h X hX hXne hDne
    exact h X hX (Finset.nonempty_iff_ne_empty.mp hXne) (Finset.nonempty_iff_ne_empty.mp hDne)

/-- Peel `W \ P` onto an already-colored core `P ⊆ W`, avoiding exact `c(U0)` palettes. -/
private theorem peel_W_onto_P {n : ℕ}
    (U0 P W : Finset (Finset (Fin n))) (hPW : P ⊆ W)
    (c c0 : Finset (Fin n) → Fin n)
    (hc0_p : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (x ∩ y).Nonempty → c0 x ≠ c0 y)
    (hc0_U0 : ∀ e ∈ P, ∀ a ∈ U0, (e ∩ a).Nonempty → c0 e ≠ c a)
    (hpeel : ∀ S ⊆ W \ P, S ≠ ∅ →
      ∃ e ∈ S, (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
        ((U0.filter fun a => (e ∩ a).Nonempty).image c).card < n) :
    ∃ cW : Finset (Fin n) → Fin n,
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → (x ∩ y).Nonempty → cW x ≠ cW y) ∧
      (∀ e ∈ W, ∀ a ∈ U0, (e ∩ a).Nonempty → cW e ≠ c a) := by
  classical
  have hind : ∀ k : ℕ, ∀ S ⊆ W \ P, S.card = k →
      ∃ cS : Finset (Fin n) → Fin n,
        (∀ x ∈ P ∪ S, ∀ y ∈ P ∪ S, x ≠ y → (x ∩ y).Nonempty → cS x ≠ cS y) ∧
        (∀ e ∈ P ∪ S, ∀ a ∈ U0, (e ∩ a).Nonempty → cS e ≠ c a) := by
    intro k
    induction k with
    | zero =>
      intro S _ hk
      have hSe : S = ∅ := Finset.card_eq_zero.mp hk
      subst hSe; rw [Finset.union_empty]; exact ⟨c0, hc0_p, hc0_U0⟩
    | succ k ih =>
      intro S hSsub hScard
      obtain ⟨e, heS, hlt⟩ := hpeel S hSsub (Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)))
      have heNP : e ∉ P := (Finset.mem_sdiff.mp (hSsub heS)).2
      have hSer_sub : S.erase e ⊆ W \ P := (Finset.erase_subset _ _).trans hSsub
      have hSer_card : (S.erase e).card = k := by have := Finset.card_erase_add_one heS; omega
      obtain ⟨c', hc'_p, hc'_U0⟩ := ih (S.erase e) hSer_sub hSer_card
      have hU_eq : (P ∪ S).erase e = P ∪ S.erase e := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun ⟨hxe, h⟩ => h.elim (fun hg => Or.inl hg) (fun hs => Or.inr ⟨hxe, hs⟩),
               fun h => h.elim (fun hg => ⟨fun h' => heNP (h' ▸ hg), Or.inl hg⟩)
                 (fun ⟨hxe, hs⟩ => ⟨hxe, Or.inr hs⟩)⟩
      let F : Finset (Fin n) :=
        (((P ∪ S.erase e).filter fun f => (e ∩ f).Nonempty).image c') ∪
        ((U0.filter fun a => (e ∩ a).Nonempty).image c)
      have hFcard : F.card ≤ (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
          ((U0.filter fun a => (e ∩ a).Nonempty).image c).card := by
        rw [hU_eq]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
      have hfree_pos : 0 < (Finset.univ \ F).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨ce, hce⟩ := Finset.card_pos.mp hfree_pos
      have hce_notF : ce ∉ F := (Finset.mem_sdiff.mp hce).2
      refine ⟨fun x => if x = e then ce else c' x, ?_, ?_⟩
      · intro x hx y hy hxy hmeet heq; dsimp only at heq
        by_cases hxe : x = e <;> by_cases hye : y = e
        · exact hxy (hxe.trans hye.symm)
        · have hy' : y ∈ P ∪ S.erase e := hU_eq ▸ Finset.mem_erase.mpr ⟨hye, hy⟩
          rw [if_pos hxe, if_neg hye] at heq; subst hxe
          exact hce_notF (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy', hmeet⟩, heq.symm⟩))
        · have hx' : x ∈ P ∪ S.erase e := hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩
          rw [if_neg hxe, if_pos hye] at heq; subst hye
          exact hce_notF (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx', by rw [Finset.inter_comm]; exact hmeet⟩, heq⟩))
        · rw [if_neg hxe, if_neg hye] at heq
          exact hc'_p x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩)
            y (hU_eq ▸ Finset.mem_erase.mpr ⟨hye, hy⟩) hxy hmeet heq
      · intro x hx a ha hmeet heq; dsimp only at heq
        by_cases hxe : x = e
        · subst hxe; rw [if_pos rfl] at heq
          exact hce_notF (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hmeet⟩, heq.symm⟩))
        · rw [if_neg hxe] at heq
          exact hc'_U0 x (hU_eq ▸ Finset.mem_erase.mpr ⟨hxe, hx⟩) a ha hmeet heq
  obtain ⟨cW, h1, h2⟩ := hind (W \ P).card (W \ P) Subset.rfl rfl
  rw [Finset.union_sdiff_of_subset hPW] at h1 h2
  exact ⟨cW, h1, h2⟩

/-- Color `Q ⊆ W` via Alon-Tarsi (`EE(A) ≠ EO(A)`), avoiding `c(U0)` and `G_prev`. -/
private theorem color_Q_avoiding {n : ℕ} (hn : 0 < n)
    (U0 G_prev Q : Finset (Finset (Fin n)))
    (c c_prev : Finset (Fin n) → Fin n)
    (A : Finset (Finset (Fin n) × Finset (Fin n)))
    (hAsub : A ⊆ Q ×ˢ Q)
    (hAcov : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A)
    (hEE_EO :
      ((A.powerset.filter fun H => ∀ v ∈ Q, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Even ·.card)).card ≠
      ((A.powerset.filter fun H => ∀ v ∈ Q, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Odd ·.card)).card)
    (hout : ∀ e ∈ Q,
      (A.filter (·.1 = e)).card +
      (G_prev.filter fun f => (e ∩ f).Nonempty).card +
      ((U0.filter fun a => (e ∩ a).Nonempty).image c).card < n) :
    ∃ cQ : Finset (Fin n) → Fin n,
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → (x ∩ y).Nonempty → cQ x ≠ cQ y) ∧
      (∀ e ∈ Q, ∀ f ∈ G_prev, (e ∩ f).Nonempty → cQ e ≠ c_prev f) ∧
      (∀ e ∈ Q, ∀ a ∈ U0, (e ∩ a).Nonempty → cQ e ≠ c a) := by
  classical
  let lists (e : Finset (Fin n)) : Finset (Fin n) :=
    Finset.univ \
      (((U0.filter fun a => (e ∩ a).Nonempty).image c) ∪
       (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
  have hlist : ∀ e ∈ Q, (A.filter (·.1 = e)).card < (lists e).card := by
    intro e he
    have hu := Finset.card_union_le
      ((U0.filter fun a => (e ∩ a).Nonempty).image c)
      ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
    have hP : ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).card ≤
        (G_prev.filter fun f => (e ∩ f).Nonempty).card := Finset.card_image_le
    have hlc : (lists e).card = n -
        (((U0.filter fun a => (e ∩ a).Nonempty).image c) ∪
         (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).card := by
      dsimp only [lists]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have ho := hout e he; omega
  obtain ⟨cQ, hcQL, hcQprop⟩ := alon_tarsi_list_coloring hn Q A hAsub hAcov hEE_EO lists hlist
  refine ⟨cQ, hcQprop, ?_, ?_⟩
  · intro e he f hf hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcQL e he)).2
    exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hmeet⟩, heq.symm⟩))
  · intro e he a ha hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcQL e he)).2
    exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hmeet⟩, heq.symm⟩))

/-- Color `R ⊆ W` via Q-Deficit Quad-Cover Independent-Set Hall SDR OR Full Multi-Component ERT
Degree-Choosability, avoiding `c(U0)` and `G_prev`. -/
private theorem color_R_avoiding {n : ℕ} (hn : 0 < n)
    (U0 G_prev R : Finset (Finset (Fin n)))
    (c c_prev : Finset (Fin n) → Fin n)
    (hcomp : ∀ K, K ⊆ R ∧ K ≠ ∅ ∧ ConnNe K ∧ (∀ x ∈ K, ∀ y ∈ R \ K, ¬ (x ∩ y).Nonempty) →
      (∃ F : Finset (Finset (Finset (Fin n))), K ⊆ F.biUnion id ∧
        (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
        ∀ S ⊆ F, S.card + (G_prev.filter fun q => ∃ I ∈ S, ∃ v ∈ I, (v ∩ q).Nonempty).card ≤
          (S.biUnion fun I => Finset.univ \ I.biUnion fun v =>
            (U0.filter fun a => (v ∩ a).Nonempty).image c).card) ∨
      (∃ AK ⊆ K ×ˢ K,
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ AK ∨ (y, x) ∈ AK) ∧
        ((AK.powerset.filter fun H => ∀ v ∈ K, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Even ·.card)).card ≠
        ((AK.powerset.filter fun H => ∀ v ∈ K, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Odd ·.card)).card ∧
        ∀ e ∈ K, (AK.filter (·.1 = e)).card + (G_prev.filter fun f => (e ∩ f).Nonempty).card +
          ((U0.filter fun a => (e ∩ a).Nonempty).image c).card < n) ∨
      ((∀ e ∈ K, ((K.erase e).filter fun f => (e ∩ f).Nonempty).card +
        (G_prev.filter fun f => (e ∩ f).Nonempty).card +
        ((U0.filter fun a => (e ∩ a).Nonempty).image c).card ≤ n) ∧
       ((∃ y ∈ K, ((K.erase y).filter fun f => (y ∩ f).Nonempty).card +
          (G_prev.filter fun f => (y ∩ f).Nonempty).card +
          ((U0.filter fun a => (y ∩ a).Nonempty).image c).card < n) ∨
        (G_prev = ∅ ∧ ∃ x ∈ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧
          ((U0.filter fun a => (y ∩ a).Nonempty).image c \
           (U0.filter fun a => (x ∩ a).Nonempty).image c) ≠ ∅ ∧ ConnNe (K.erase x)) ∨
        (∃ B ⊆ K, ConnNe B ∧
          ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ ¬ (u ∩ w).Nonempty ∧
            ConnNe ((B.erase u).erase w) ∧ ConnNe (B.erase v)) ∨
        (∃ B ⊆ K, 4 ≤ B.card ∧ Even B.card ∧ ConnNe B ∧
          ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2)))) :
    ∃ cR : Finset (Fin n) → Fin n,
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → (x ∩ y).Nonempty → cR x ≠ cR y) ∧
      (∀ e ∈ R, ∀ f ∈ G_prev, (e ∩ f).Nonempty → cR e ≠ c_prev f) ∧
      (∀ e ∈ R, ∀ a ∈ U0, (e ∩ a).Nonempty → cR e ≠ c a) := by
  classical
  let lists (e : Finset (Fin n)) : Finset (Fin n) :=
    Finset.univ \
      (((U0.filter fun a => (e ∩ a).Nonempty).image c) ∪
       (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
  have hlist_card : ∀ e, n - ((G_prev.filter fun f => (e ∩ f).Nonempty).card +
      ((U0.filter fun a => (e ∩ a).Nonempty).image c).card) ≤ (lists e).card := by
    intro e
    have hu := Finset.card_union_le
      ((U0.filter fun a => (e ∩ a).Nonempty).image c)
      ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev)
    have hP : ((G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).card ≤
        (G_prev.filter fun f => (e ∩ f).Nonempty).card := Finset.card_image_le
    have hlc : (lists e).card = n -
        (((U0.filter fun a => (e ∩ a).Nonempty).image c) ∪
         (G_prev.filter fun f => (e ∩ f).Nonempty).image c_prev).card := by
      dsimp only [lists]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨cR, hcRL, hcRprop⟩ := multi_component_pair_hall_ert_list_color hn (R := R) (L := lists) (by
    intro K hKR hKne hKconn hKsep
    have hKarg : K ⊆ R ∧ K ≠ ∅ ∧ ConnNe K ∧ ∀ x ∈ K, ∀ y ∈ R \ K, ¬ (x ∩ y).Nonempty :=
      ⟨hKR, Finset.nonempty_iff_ne_empty.mp hKne, conn_iff_connNe.mp hKconn,
        fun x hx y hy hm => hm.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp (hKsep x hx y hy))⟩
    rcases hcomp K hKarg with ⟨F, hcovF, hindF, hhallF⟩ | ⟨AK, hAKsub, hAKcov, hAKEE, hAKout⟩ | ⟨hdegK, hert⟩
    · left
      refine ⟨F, hcovF, hindF, fun S hSF => ?_⟩
      let Qhit := G_prev.filter fun q => ∃ I ∈ S, ∃ v ∈ I, (v ∩ q).Nonempty
      let Bad := Qhit.image c_prev
      let Base := S.biUnion fun I => Finset.univ \ I.biUnion fun v => (U0.filter fun a => (v ∩ a).Nonempty).image c
      have hsub : Base \ Bad ⊆ S.biUnion fun I => Finset.univ.filter fun γ => ∀ v ∈ I, γ ∈ lists v := by
        intro γ hγ
        obtain ⟨hγBase, hγNotBad⟩ := Finset.mem_sdiff.mp hγ
        obtain ⟨I, hIS, hγI⟩ := Finset.mem_biUnion.mp hγBase
        obtain ⟨_, hγNotForb⟩ := Finset.mem_sdiff.mp hγI
        refine Finset.mem_biUnion.mpr ⟨I, hIS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hvI => ?_⟩⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with hforb | hprev
        · exact hγNotForb (Finset.mem_biUnion.mpr ⟨v, hvI, hforb⟩)
        · obtain ⟨q, hqF, hcq⟩ := Finset.mem_image.mp hprev
          obtain ⟨hqG, hvq⟩ := Finset.mem_filter.mp hqF
          exact hγNotBad (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqG, I, hIS, v, hvI, hvq⟩, hcq⟩)
      have hcard_le := Finset.card_le_card hsub
      have hsdiff := Finset.le_card_sdiff Bad Base
      have hbad_le : Bad.card ≤ Qhit.card := Finset.card_image_le
      have hh : S.card + Qhit.card ≤ Base.card := hhallF S hSF
      omega
    · right; right
      exact alon_tarsi_list_coloring hn K AK hAKsub hAKcov hAKEE lists (fun e he => by
        have ho := hAKout e he; have hl := hlist_card e; omega)
    · right; left
      refine ⟨fun e he => by have hd := hdegK e he; have hl := hlist_card e; omega, ?_⟩
      rcases hert with
        ⟨y, hyK, hlt⟩ | ⟨hGp0, x, hxK, y, hyK, hmt, hdiff, hconn_x⟩ |
        ⟨B, hBK, hBcn, u, hu, v, hv, w, hw, huv, hvw, huw, hcuw, hcv⟩ |
        ⟨B, hBK, hB4, hBev, hBcn, hB2⟩
      · left; refine ⟨y, hyK, ?_⟩; have hl := hlist_card y; omega
      · right; left
        obtain ⟨cx, hcx⟩ := Finset.nonempty_iff_ne_empty.mpr hdiff
        obtain ⟨hcx_y, hcx_nx⟩ := Finset.mem_sdiff.mp hcx
        refine ⟨x, hxK, y, hyK, hmt, ⟨cx, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩, conn_iff_connNe.mpr hconn_x⟩
        · dsimp only [lists]; rw [hGp0]; simp [Finset.mem_sdiff, hcx_nx]
        · dsimp only [lists]; rw [hGp0]; simp [Finset.mem_sdiff, hcx_y]
      · right; right; left
        exact ⟨B, hBK, ⟨u, hu⟩, conn_iff_connNe.mpr hBcn,
          u, hu, v, hv, w, hw, huv, hvw,
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp huw),
          conn_iff_connNe.mpr hcuw, conn_iff_connNe.mpr hcv⟩
      · right; right; right
        exact ⟨B, hBK, hB4, hBev, conn_iff_connNe.mpr hBcn, hB2⟩)
  refine ⟨cR, hcRprop, ?_, ?_⟩
  · intro e he f hf hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcRL e he)).2
    exact hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hmeet⟩, heq.symm⟩))
  · intro e he a ha hmeet heq
    have hnot := (Finset.mem_sdiff.mp (hcRL e he)).2
    exact hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hmeet⟩, heq.symm⟩))

/-- Master Wave 15 Target A `E*` coloring theorem:
12-Color Extended `U0 ⊆ L` (`≤ 12` colors outside `L3`) + Exact-`c` Peel of `(L \ U0) \ P`
+ Bidirectional Q-Deficit Unbounded Independent-Set Cover Hall SDR + Component-Local Alon-Tarsi
+ Bidirectional Full Multi-Component ERT + Alon-Tarsi. -/
theorem color_of_ext12_c3_bidir_hall_localat_ert {n : ℕ} (hn : 0 < n)
    (L : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (U0 P Q : Finset (Finset (Fin n)))
    (_hU0L : U0 ⊆ L)
    (hc_p : ∀ a ∈ U0, ∀ d ∈ U0, a ≠ d → (a ∩ d).Nonempty → c a ≠ c d)
    (hPW : P ⊆ L \ U0) (_hQP : Q ⊆ P)
    (hpeel : ∀ S ⊆ (L \ U0) \ P, S ≠ ∅ →
      ∃ e ∈ S, (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
        ((U0.filter fun a => (e ∩ a).Nonempty).image c).card < n)
    (hcore :
      let C (e : Finset (Fin n)) := (U0.filter fun a => (e ∩ a).Nonempty).image c
      let R := P \ Q
      let cp (K : Finset (Finset (Fin n))) :=
        K ⊆ R ∧ K ≠ ∅ ∧ ConnNe K ∧ ∀ x ∈ K, ∀ y ∈ R \ K, ¬ (x ∩ y).Nonempty
      let ng (K : Finset (Finset (Fin n))) :=
        (∃ B ⊆ K, ConnNe B ∧
          ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ ¬ (u ∩ w).Nonempty ∧
            ConnNe ((B.erase u).erase w) ∧ ConnNe (B.erase v)) ∨
        (∃ B ⊆ K, 4 ≤ B.card ∧ Even B.card ∧ ConnNe B ∧
          ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2)
      let sl (T K : Finset (Finset (Fin n))) :=
        ∃ y ∈ K, ((K.erase y).filter fun f => (y ∩ f).Nonempty).card +
          (T.filter fun f => (y ∩ f).Nonempty).card + (C y).card < n
      let aT (B T : Finset (Finset (Fin n))) :=
        ∃ A ⊆ B ×ˢ B,
          (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧
          ((A.powerset.filter fun H => ∀ v ∈ B, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Even ·.card)).card ≠
          ((A.powerset.filter fun H => ∀ v ∈ B, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Odd ·.card)).card ∧
          ∀ e ∈ B, (A.filter (·.1 = e)).card + (T.filter fun f => (e ∩ f).Nonempty).card + (C e).card < n
      let eO (T K : Finset (Finset (Fin n))) :=
        ∀ e ∈ K, ((K.erase e).filter fun f => (e ∩ f).Nonempty).card +
          (T.filter fun f => (e ∩ f).Nonempty).card + (C e).card ≤ n
      let hl (T K : Finset (Finset (Fin n))) :=
        ∃ F : Finset (Finset (Finset (Fin n))), K ⊆ F.biUnion id ∧
          (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
          ∀ S ⊆ F, S.card + (T.filter fun q => ∃ I ∈ S, ∃ v ∈ I, (v ∩ q).Nonempty).card ≤
            (S.biUnion fun I => Finset.univ \ I.biUnion fun v => C v).card
      (aT Q ∅ ∧ ∀ K, cp K → hl Q K ∨ aT K Q ∨ (eO Q K ∧ (sl Q K ∨ ng K))) ∨
      ((∀ K, cp K → hl ∅ K ∨ aT K ∅ ∨
        (eO ∅ K ∧ (sl ∅ K ∨ ng K ∨
          ∃ x ∈ K, ∃ y ∈ K, (x ∩ y).Nonempty ∧ C y \ C x ≠ ∅ ∧ ConnNe (K.erase x)))) ∧ aT Q R)) :
    ∃ col : L → Fin n, ∀ X Y : L, X ≠ Y → (X.1 ∩ Y.1).Nonempty → col X ≠ col Y := by
  classical
  let W := L \ U0
  let R := P \ Q
  have hc0_ex : ∃ c0 : Finset (Fin n) → Fin n,
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (x ∩ y).Nonempty → c0 x ≠ c0 y) ∧
      (∀ e ∈ P, ∀ a ∈ U0, (e ∩ a).Nonempty → c0 e ≠ c a) := by
    rcases hcore with ⟨⟨AQ, hAQsub, hAQcov, hAQEE, ha0⟩, hK1⟩ | ⟨hK2, ⟨AQ, hAQsub, hAQcov, hAQEE, haR⟩⟩
    · obtain ⟨cQ, hcQp, _, hcQU⟩ :=
        color_Q_avoiding hn U0 ∅ Q c (fun _ => ⟨0, hn⟩) AQ hAQsub hAQcov hAQEE ha0
      obtain ⟨cR, hcRp, hcRQ, hcRU⟩ :=
        color_R_avoiding hn U0 Q R c cQ (by
          intro K hKarg
          rcases hK1 K hKarg with hhall | hlocAT | ⟨hdegK, hert⟩
          · left; exact hhall
          · right; left; exact hlocAT
          · right; right
            refine ⟨hdegK, ?_⟩
            rcases hert with hsl | hng
            · left; exact hsl
            · rcases hng with hch | hev
              · right; right; left; exact hch
              · right; right; right; exact hev)
      refine ⟨fun e => if e ∈ Q then cQ e else cR e, ?_, ?_⟩
      · intro x hx y hy hxy hmeet; dsimp only
        by_cases hxQ : x ∈ Q <;> by_cases hyQ : y ∈ Q
        · rw [if_pos hxQ, if_pos hyQ]; exact hcQp x hxQ y hyQ hxy hmeet
        · rw [if_pos hxQ, if_neg hyQ]
          exact (hcRQ y (Finset.mem_sdiff.mpr ⟨hy, hyQ⟩) x hxQ (by rw [Finset.inter_comm]; exact hmeet)).symm
        · rw [if_neg hxQ, if_pos hyQ]
          exact hcRQ x (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩) y hyQ hmeet
        · rw [if_neg hxQ, if_neg hyQ]
          exact hcRp x (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyQ⟩) hxy hmeet
      · intro e he a ha hmeet; dsimp only
        by_cases heQ' : e ∈ Q
        · rw [if_pos heQ']; exact hcQU e heQ' a ha hmeet
        · rw [if_neg heQ']; exact hcRU e (Finset.mem_sdiff.mpr ⟨he, heQ'⟩) a ha hmeet
    · obtain ⟨cR, hcRp, _, hcRU⟩ :=
        color_R_avoiding hn U0 ∅ R c (fun _ => ⟨0, hn⟩) (by
          intro K hKarg
          rcases hK2 K hKarg with hhall | hlocAT | ⟨hdegK, hert⟩
          · left; exact hhall
          · right; left; exact hlocAT
          · right; right
            refine ⟨hdegK, ?_⟩
            rcases hert with hsl | hng | hdl
            · left; exact hsl
            · rcases hng with hch | hev
              · right; right; left; exact hch
              · right; right; right; exact hev
            · right; left; exact ⟨rfl, hdl⟩)
      obtain ⟨cQ, hcQp, hcQR, hcQU⟩ :=
        color_Q_avoiding hn U0 R Q c cR AQ hAQsub hAQcov hAQEE haR
      refine ⟨fun e => if e ∈ Q then cQ e else cR e, ?_, ?_⟩
      · intro x hx y hy hxy hmeet; dsimp only
        by_cases hxQ : x ∈ Q <;> by_cases hyQ : y ∈ Q
        · rw [if_pos hxQ, if_pos hyQ]; exact hcQp x hxQ y hyQ hxy hmeet
        · rw [if_pos hxQ, if_neg hyQ]
          exact hcQR x hxQ y (Finset.mem_sdiff.mpr ⟨hy, hyQ⟩) hmeet
        · rw [if_neg hxQ, if_pos hyQ]
          exact (hcQR y hyQ x (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩) (by rw [Finset.inter_comm]; exact hmeet)).symm
        · rw [if_neg hxQ, if_neg hyQ]
          exact hcRp x (Finset.mem_sdiff.mpr ⟨hx, hxQ⟩) y (Finset.mem_sdiff.mpr ⟨hy, hyQ⟩) hxy hmeet
      · intro e he a ha hmeet; dsimp only
        by_cases heQ' : e ∈ Q
        · rw [if_pos heQ']; exact hcQU e heQ' a ha hmeet
        · rw [if_neg heQ']; exact hcRU e (Finset.mem_sdiff.mpr ⟨he, heQ'⟩) a ha hmeet
  obtain ⟨c0, hc0_p, hc0_U0⟩ := hc0_ex
  obtain ⟨cW, hcWp, hcWU⟩ := peel_W_onto_P U0 P W hPW c c0 hc0_p hc0_U0 hpeel
  refine ⟨fun X => if X.1 ∈ U0 then c X.1 else cW X.1, fun X Y hXY hmeet => ?_⟩
  have hne : X.1 ≠ Y.1 := fun h => hXY (Subtype.ext h)
  dsimp only
  by_cases hxU : X.1 ∈ U0 <;> by_cases hyU : Y.1 ∈ U0
  · rw [if_pos hxU, if_pos hyU]; exact hc_p X.1 hxU Y.1 hyU hne hmeet
  · rw [if_pos hxU, if_neg hyU]
    have hyW : Y.1 ∈ W := Finset.mem_sdiff.mpr ⟨Y.2, hyU⟩
    exact (hcWU Y.1 hyW X.1 hxU (by rw [Finset.inter_comm]; exact hmeet)).symm
  · rw [if_neg hxU, if_pos hyU]
    have hxW : X.1 ∈ W := Finset.mem_sdiff.mpr ⟨X.2, hxU⟩
    exact hcWU X.1 hxW Y.1 hyU hmeet
  · rw [if_neg hxU, if_neg hyU]
    have hxW : X.1 ∈ W := Finset.mem_sdiff.mpr ⟨X.2, hxU⟩
    have hyW : Y.1 ∈ W := Finset.mem_sdiff.mpr ⟨Y.2, hyU⟩
    exact hcWp X.1 hxW Y.1 hyW hne hmeet

end E19TargetAE0Wave15


namespace E19GallaiS0Wave15

def IsMatch {α : Type*} (G : Finset α) (adj : α → α → Prop) (m : α → α) : Prop :=
  (∀ x, m (m x) = x) ∧
  (∀ x, m x ≠ x → x ∈ G ∧ m x ∈ G ∧ adj x (m x))

def cov {α : Type*} [DecidableEq α] (G : Finset α) (m : α → α) : Finset α := G.filter fun x => m x ≠ x

lemma isMatch_id {α : Type*} (G : Finset α) (adj : α → α → Prop) : IsMatch G adj id :=
  ⟨fun _ => rfl, fun _ h => (h rfl).elim⟩

lemma isMatch_inj {α : Type*} {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    Function.Injective m := fun _ _ h => by
  have := congrArg m h; rwa [hm.1, hm.1] at this

section Matchings

variable {α : Type*} [DecidableEq α]

lemma isMatch_mem_cov_iff {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) {x : α} :
    x ∈ cov G m ↔ m x ≠ x := by
  simp only [cov, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => (hm.2 x h).1

lemma isMatch_swap_pair {G : Finset α} {adj : α → α → Prop} (hadj_symm : ∀ x y, adj x y → adj y x)
    {m : α → α} (hm : IsMatch G adj m) {u v : α} (hu : u ∈ G) (hv : v ∈ G) (huv : u ≠ v)
    (hmu : m u = u) (hmv : m v = v) (hadj : adj u v) :
    let m' := fun x => if x = u then v else if x = v then u else m x
    IsMatch G adj m' ∧ cov G m' = insert u (insert v (cov G m)) := by
  intro m'
  have hne : ∀ x, m x = u → x = u := fun x hx => by
    have := congrArg m hx; rw [hm.1, hmu] at this; exact this
  have hnev : ∀ x, m x = v → x = v := fun x hx => by
    have := congrArg m hx; rw [hm.1, hmv] at this; exact this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x; dsimp only [m']
    by_cases hxu : x = u
    · subst hxu; simp [huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp
      · rw [if_neg hxu, if_neg hxv]
        have h1 : m x ≠ u := fun h => hxu (hne x h)
        have h2 : m x ≠ v := fun h => hxv (hnev x h)
        rw [if_neg h1, if_neg h2, hm.1]
  · intro x hx; dsimp only [m'] at hx ⊢
    by_cases hxu : x = u
    · subst hxu; rw [if_pos rfl]; exact ⟨hu, hv, hadj⟩
    · by_cases hxv : x = v
      · subst hxv; rw [if_neg huv.symm, if_pos rfl]; exact ⟨hv, hu, hadj_symm _ _ hadj⟩
      · rw [if_neg hxu, if_neg hxv] at hx ⊢; exact hm.2 x hx
  · ext x; simp only [cov, Finset.mem_filter, Finset.mem_insert, m']
    by_cases hxu : x = u
    · subst hxu; simp [hu, huv.symm]
    · by_cases hxv : x = v
      · subst hxv; simp [hv, huv, hxu]
      · simp [hxu, hxv]

lemma isMatch_erase_edge {G : Finset α} {adj : α → α → Prop}
    {m : α → α} (hm : IsMatch G adj m) {a : α} :
    let m' := fun x => if x = a ∨ x = m a then x else m x
    IsMatch (G.erase a) adj m' ∧
      (m a ≠ a → cov (G.erase a) m' = ((cov G m).erase a).erase (m a)) ∧
      (m a = a → cov (G.erase a) m' = cov G m) := by
  intro m'
  have hne : ∀ x, m x = a ↔ x = m a := fun x =>
    ⟨fun h => by rw [← h, hm.1], fun h => by rw [h, hm.1]⟩
  have hne2 : ∀ x, m x = m a ↔ x = a := fun x =>
    ⟨fun h => isMatch_inj hm h, fun h => by rw [h]⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x; dsimp only [m']
    by_cases h : x = a ∨ x = m a
    · rw [if_pos h, if_pos h]
    · rw [if_neg h]
      have h' : ¬(m x = a ∨ m x = m a) := by
        rintro (h1 | h2)
        · exact h (Or.inr ((hne x).mp h1))
        · exact h (Or.inl ((hne2 x).mp h2))
      rw [if_neg h', hm.1]
  · intro x hx; dsimp only [m'] at hx ⊢
    by_cases h : x = a ∨ x = m a
    · rw [if_pos h] at hx; exact (hx rfl).elim
    · rw [if_neg h] at hx ⊢
      push Not at h
      have hmx : m x ≠ a := fun he => h.2 ((hne x).mp he)
      obtain ⟨hxG, hmxG, hadj⟩ := hm.2 x hx
      exact ⟨Finset.mem_erase.mpr ⟨h.1, hxG⟩, Finset.mem_erase.mpr ⟨hmx, hmxG⟩, hadj⟩
  · intro hma
    ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase, m']
    by_cases hxa : x = a
    · subst hxa; simp
    · by_cases hxma : x = m a
      · subst hxma; simp
      · simp [hxa, hxma]
  · intro hma
    ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase, m']
    by_cases hxa : x = a
    · subst hxa; simp [hma]
    · simp [hxa, hma]

lemma cov_card_even {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    Even (cov G m).card := by
  have hind : ∀ k : ℕ, ∀ S : Finset α, S.card ≤ k →
      (∀ x ∈ S, m x ∈ S ∧ m x ≠ x) → Even S.card := by
    intro k
    induction k with
    | zero =>
      intro S hS _
      have h0 : S.card = 0 := Nat.eq_zero_of_le_zero hS
      rw [h0]; exact ⟨0, rfl⟩
    | succ k ih =>
      intro S hS hcl
      by_cases hSe : S = ∅
      · subst hSe; simp
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
        have hma : m a ∈ S := (hcl a ha).1
        have hne : m a ≠ a := (hcl a ha).2
        let S' := (S.erase a).erase (m a)
        have hS'card : S'.card + 2 = S.card := by
          have h1 : m a ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hma⟩
          have h2 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one h1
          have h3 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
          omega
        have hcl' : ∀ x ∈ S', m x ∈ S' ∧ m x ≠ x := by
          intro x hx
          obtain ⟨hxma, h2⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxa, hxS⟩ := Finset.mem_erase.mp h2
          refine ⟨Finset.mem_erase.mpr ⟨fun he => hxa (isMatch_inj hm he),
            Finset.mem_erase.mpr ⟨fun he => hxma (by rw [← he, hm.1]), (hcl x hxS).1⟩⟩, (hcl x hxS).2⟩
        have hev := ih S' (by omega) hcl'
        rw [← hS'card]
        exact hev.add ⟨1, rfl⟩
  refine hind (cov G m).card (cov G m) le_rfl fun x hx => ?_
  have hne : m x ≠ x := (Finset.mem_filter.mp hx).2
  have hmxne : m (m x) ≠ m x := by rw [hm.1]; exact hne.symm
  exact ⟨Finset.mem_filter.mpr ⟨(hm.2 x hne).2.1, hmxne⟩, hne⟩

def altSeq (m1 m2 : α → α) (y : α) : ℕ → α
  | 0 => y
  | k + 1 => if k % 2 = 0 then m1 (altSeq m1 m2 y k) else m2 (altSeq m1 m2 y k)

/-- Alternating-path swap lemma between two matchings `m1, m2` on `G` starting from `y ∈ G` with `m2 y = y`. -/
lemma alt_path_swap {G : Finset α} {adj : α → α → Prop}
    {m1 m2 : α → α} (hm1 : IsMatch G adj m1) (hm2 : IsMatch G adj m2)
    {y : α} (hyG : y ∈ G) (hm2y : m2 y = y) :
    ∃ (P : Finset α) (z : α),
      P ⊆ G ∧ y ∈ P ∧ z ∈ P ∧
      (∀ x ∈ P, m1 x ∈ P ∧ m2 x ∈ P) ∧
      (let m1' := fun x => if x ∈ P then m2 x else m1 x
       let m2' := fun x => if x ∈ P then m1 x else m2 x
       IsMatch G adj m1' ∧ IsMatch G adj m2' ∧
       ((m1 z = z ∧ (∀ x ∈ P, m1 x = x → x = z) ∧ (cov G m1').card = (cov G m1).card ∧ m1' y = y ∧
         (cov G m2').card = (cov G m2).card ∧ m2' z = z ∧
         (∀ w ∈ G, w ∉ P → m1' w = m1 w ∧ m2' w = m2 w)) ∨
        (m2 z = z ∧ z ≠ y ∧ (cov G m2').card = (cov G m2).card + 2 ∧
         (cov G m1').card + 2 = (cov G m1).card))) := by
  classical
  let s := altSeq m1 m2 y
  have hs_step_even : ∀ k, k % 2 = 0 → s (k + 1) = m1 (s k) := fun k hk => by
    simp only [s, altSeq, if_pos hk]
  have hs_step_odd : ∀ k, k % 2 = 1 → s (k + 1) = m2 (s k) := fun k hk => by
    have hne : k % 2 ≠ 0 := by omega
    simp only [s, altSeq, if_neg hne]
  have hs_mem : ∀ k, s k ∈ G := by
    intro k
    induction k with
    | zero => exact hyG
    | succ k ih =>
      by_cases hk : k % 2 = 0
      · rw [hs_step_even k hk]
        by_cases h : m1 (s k) = s k
        · rw [h]; exact ih
        · exact (hm1.2 (s k) h).2.1
      · have hk1 : k % 2 = 1 := by omega
        rw [hs_step_odd k hk1]
        by_cases h : m2 (s k) = s k
        · rw [h]; exact ih
        · exact (hm2.2 (s k) h).2.1
  have hs_inj : ∀ t, (∀ k < t, s (k + 1) ≠ s k) →
      ∀ i ≤ t, ∀ j ≤ t, i < j → s i ≠ s j := by
    intro t hne
    have hbyj : ∀ j ≤ t, ∀ i < j, s i ≠ s j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hjt i hij heq
        by_cases hi0 : i = 0
        · subst hi0
          have hj1 : 1 ≤ j := by omega
          by_cases hjp : (j - 1) % 2 = 0
          · have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            have h0 : s 0 = y := rfl
            rw [h0, hsj] at heq
            have hjm : s (j - 1) = m1 y := by
              have := congrArg m1 heq; rw [hm1.1] at this; exact this.symm
            have hs1 : s 1 = m1 y := hs_step_even 0 (by omega)
            rw [← hs1] at hjm
            by_cases hj1eq : j - 1 = 0
            · have : j = 1 := by omega
              subst this; exact hne 0 (by omega) heq.symm
            · have hjgt : 1 < j - 1 := by omega
              exact ih (j - 1) (by omega) (by omega) 1 hjgt hjm.symm
          · have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            have h0 : s 0 = y := rfl
            rw [h0, hsj] at heq
            have hjm : s (j - 1) = y := by
              have := congrArg m2 heq; rw [hm2.1, hm2y] at this; exact this.symm
            have hjm_eq : s j = s (j - 1) := by rw [hsj, ← heq, hjm]
            exact hne (j - 1) (by omega) (by
              have h1 : (j - 1) + 1 = j := by omega
              rwa [h1])
        · have hi1 : 1 ≤ i := by omega
          have hj1 : 1 ≤ j := by omega
          by_cases hip : (i - 1) % 2 = 0 <;> by_cases hjp : (j - 1) % 2 = 0
          · have hsi : s i = m1 (s (i - 1)) := by
              have h1 : i = (i - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (i - 1) hip
            have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            rw [hsi, hsj] at heq
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) (isMatch_inj hm1 heq)
          · have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsi1 : s (i + 1) = m2 (s i) := hs_step_odd i (by omega)
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            have hnext : s (i + 1) = s (j - 1) := by rw [hsi1, heq, hsj, hm2.1]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : j = i + 1 := by omega
              subst this; exact hne i (by omega) heq.symm
          · have hip1 : (i - 1) % 2 = 1 := by omega
            have hsi1 : s (i + 1) = m1 (s i) := hs_step_even i (by omega)
            have hsj : s j = m1 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_even (j - 1) hjp
            have hnext : s (i + 1) = s (j - 1) := by rw [hsi1, heq, hsj, hm1.1]
            by_cases hlt : i + 1 < j - 1
            · exact ih (j - 1) (by omega) (by omega) (i + 1) hlt hnext
            · have : j = i + 1 := by omega
              subst this; exact hne i (by omega) heq.symm
          · have hip1 : (i - 1) % 2 = 1 := by omega
            have hjp1 : (j - 1) % 2 = 1 := by omega
            have hsi : s i = m2 (s (i - 1)) := by
              have h1 : i = (i - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (i - 1) hip1
            have hsj : s j = m2 (s (j - 1)) := by
              have h1 : j = (j - 1) + 1 := by omega
              rw [h1]; exact hs_step_odd (j - 1) hjp1
            rw [hsi, hsj] at heq
            exact ih (j - 1) (by omega) (by omega) (i - 1) (by omega) (isMatch_inj hm2 heq)
    exact fun i _ j hj hij => hbyj j hj i hij
  have hex_stop : ∃ t, s (t + 1) = s t := by
    by_contra hall; push Not at hall
    have hinj : Set.InjOn s (Finset.range (G.card + 1) : Set ℕ) := by
      intro i hi j hj heq
      have hi' : i ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj' : j ≤ G.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hs_inj G.card (fun k _ => hall k) i hi' j hj' hlt heq
      · exact hs_inj G.card (fun k _ => hall k) j hj' i hi' hgt heq.symm
    have hcard : ((Finset.range (G.card + 1)).image s).card = G.card + 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub : (Finset.range (G.card + 1)).image s ⊆ G := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_mem k
    have := Finset.card_le_card hsub; omega
  let t := Nat.find hex_stop
  have ht_eq : s (t + 1) = s t := Nat.find_spec hex_stop
  have ht_min : ∀ k < t, s (k + 1) ≠ s k := fun k hk => Nat.find_min hex_stop hk
  let P := (Finset.range (t + 1)).image s
  have hPsub : P ⊆ G := fun x hx => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hs_mem k
  have hyP : y ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hzP : s t ∈ P := Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
  have hPcl : ∀ x ∈ P, m1 x ∈ P ∧ m2 x ∈ P := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    constructor
    · by_cases hkp : k % 2 = 0
      · by_cases hkeq : k = t
        · rw [hkeq]
          have : m1 (s t) = s t := by rw [← hs_step_even t (hkeq ▸ hkp), ht_eq]
          rw [this]; exact hzP
        · rw [← hs_step_even k hkp]
          exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hkm : (k - 1) % 2 = 0 := by omega
        have h1 : s k = m1 (s (k - 1)) := by
          have hk1 : k = (k - 1) + 1 := by omega
          rw [hk1]; exact hs_step_even (k - 1) hkm
        rw [h1, hm1.1]
        exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · by_cases hk0 : k = 0
      · rw [hk0]; change m2 y ∈ P; rw [hm2y]; exact hyP
      · by_cases hkp : k % 2 = 1
        · by_cases hkeq : k = t
          · rw [hkeq]
            have : m2 (s t) = s t := by rw [← hs_step_odd t (hkeq ▸ hkp), ht_eq]
            rw [this]; exact hzP
          · rw [← hs_step_odd k hkp]
            exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
        · have hkm : (k - 1) % 2 = 1 := by omega
          have h1 : s k = m2 (s (k - 1)) := by
            have hk1 : k = (k - 1) + 1 := by omega
            rw [hk1]; exact hs_step_odd (k - 1) hkm
          rw [h1, hm2.1]
          exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
  let m1' := fun x => if x ∈ P then m2 x else m1 x
  let m2' := fun x => if x ∈ P then m1 x else m2 x
  have hcl_out : ∀ x, x ∉ P → m1 x ∉ P ∧ m2 x ∉ P := fun x hx =>
    ⟨fun h => hx (by have := (hPcl _ h).1; rwa [hm1.1] at this),
     fun h => hx (by have := (hPcl _ h).2; rwa [hm2.1] at this)⟩
  have hm1' : IsMatch G adj m1' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · dsimp only [m1']
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, if_pos (hPcl x hxP).2, hm2.1]
      · rw [if_neg hxP, if_neg (hcl_out x hxP).1, hm1.1]
    · dsimp only [m1'] at hx ⊢
      by_cases hxP : x ∈ P
      · rw [if_pos hxP] at hx ⊢; exact hm2.2 x hx
      · rw [if_neg hxP] at hx ⊢; exact hm1.2 x hx
  have hm2' : IsMatch G adj m2' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · dsimp only [m2']
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, if_pos (hPcl x hxP).1, hm1.1]
      · rw [if_neg hxP, if_neg (hcl_out x hxP).2, hm2.1]
    · dsimp only [m2'] at hx ⊢
      by_cases hxP : x ∈ P
      · rw [if_pos hxP] at hx ⊢; exact hm1.2 x hx
      · rw [if_neg hxP] at hx ⊢; exact hm2.2 x hx
  have hinjP : Set.InjOn s (Finset.range (t + 1) : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hs_inj t ht_min i hi' j hj' hlt heq
    · exact hs_inj t ht_min j hj' i hi' hgt heq.symm
  have hPcard : P.card = t + 1 := by
    rw [Finset.card_image_of_injOn hinjP, Finset.card_range]
  have hm1_on_P : ∀ k ≤ t, m1 (s k) = s k ↔ (k = t ∧ t % 2 = 0) := by
    intro k hkt
    constructor
    · intro heq
      by_cases hkp : k % 2 = 0
      · by_cases hkeq : k = t
        · exact ⟨hkeq, hkeq ▸ hkp⟩
        · exfalso; exact ht_min k (by omega) (by rw [hs_step_even k hkp, heq])
      · exfalso
        have hkm : (k - 1) % 2 = 0 := by omega
        have hk1 : s k = m1 (s (k - 1)) := by
          have : k = (k - 1) + 1 := by omega
          rw [this]; exact hs_step_even (k - 1) hkm
        have hprev : s (k - 1) = s k := by
          have := congrArg m1 hk1; rw [hm1.1, heq] at this; exact this.symm
        exact ht_min (k - 1) (by omega) (by
          have : (k - 1) + 1 = k := by omega
          rw [this]; exact hprev.symm)
    · rintro ⟨hkt, hte⟩; rw [hkt, ← hs_step_even t hte, ht_eq]
  have hm2_on_P : ∀ k ≤ t, m2 (s k) = s k ↔ (k = 0 ∨ (k = t ∧ t % 2 = 1)) := by
    intro k hkt
    constructor
    · intro heq
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · right
        by_cases hkp : k % 2 = 1
        · by_cases hkeq : k = t
          · exact ⟨hkeq, hkeq ▸ hkp⟩
          · exfalso; exact ht_min k (by omega) (by rw [hs_step_odd k hkp, heq])
        · exfalso
          have hkm : (k - 1) % 2 = 1 := by omega
          have hk1 : s k = m2 (s (k - 1)) := by
            have : k = (k - 1) + 1 := by omega
            rw [this]; exact hs_step_odd (k - 1) hkm
          have hprev : s (k - 1) = s k := by
            have := congrArg m2 hk1; rw [hm2.1, heq] at this; exact this.symm
          exact ht_min (k - 1) (by omega) (by
            have : (k - 1) + 1 = k := by omega
            rw [this]; exact hprev.symm)
    · rintro (rfl | ⟨hkt, hto⟩)
      · exact hm2y
      · rw [hkt, ← hs_step_odd t hto, ht_eq]
  have hcov_split : ∀ m : α → α, (cov G m).card = (P.filter fun x => m x ≠ x).card + ((G \ P).filter fun x => m x ≠ x).card := by
    intro m
    have hdisj : Disjoint (P.filter fun x => m x ≠ x) ((G \ P).filter fun x => m x ≠ x) :=
      Finset.disjoint_filter_filter Finset.disjoint_sdiff
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x; simp only [cov, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxG, hne⟩
      by_cases hxP : x ∈ P
      · exact Or.inl ⟨hxP, hne⟩
      · exact Or.inr ⟨⟨hxG, hxP⟩, hne⟩
    · rintro (⟨hxP, hne⟩ | ⟨⟨hxG, _⟩, hne⟩)
      · exact ⟨hPsub hxP, hne⟩
      · exact ⟨hxG, hne⟩
  have hout_m1' : ((G \ P).filter fun x => m1' x ≠ x) = ((G \ P).filter fun x => m1 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, m1']
    constructor <;> rintro ⟨⟨hxG, hxNP⟩, hne⟩ <;> simp [hxG, hxNP] at hne ⊢ <;> exact hne
  have hout_m2' : ((G \ P).filter fun x => m2' x ≠ x) = ((G \ P).filter fun x => m2 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, m2']
    constructor <;> rintro ⟨⟨hxG, hxNP⟩, hne⟩ <;> simp [hxG, hxNP] at hne ⊢ <;> exact hne
  have hin_m1' : (P.filter fun x => m1' x ≠ x) = (P.filter fun x => m2 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, m1']
    constructor <;> rintro ⟨hxP, hne⟩ <;> simp [hxP] at hne ⊢ <;> exact hne
  have hin_m2' : (P.filter fun x => m2' x ≠ x) = (P.filter fun x => m1 x ≠ x) := by
    ext x; simp only [Finset.mem_filter, m2']
    constructor <;> rintro ⟨hxP, hne⟩ <;> simp [hxP] at hne ⊢ <;> exact hne
  refine ⟨P, s t, hPsub, hyP, hzP, hPcl, hm1', hm2', ?_⟩
  by_cases hte : t % 2 = 0
  · left
    have hm1z : m1 (s t) = s t := (hm1_on_P t le_rfl).mpr ⟨rfl, hte⟩
    have hm1P_eq : P.filter (fun x => m1 x ≠ x) = P.erase (s t) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        refine ⟨fun he => hne (he ▸ hm1z), hxP⟩
      · rintro ⟨hxne, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        have ⟨hkt, _⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he
        exact hxne (by rw [hkt])
    have hm2P_eq : P.filter (fun x => m2 x ≠ x) = P.erase y := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        refine ⟨fun he => hne (he ▸ hm2y), hxP⟩
      · rintro ⟨hxne, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        rcases (hm2_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he with rfl | ⟨_, hto⟩
        · exact hxne rfl
        · omega
    have hc1 : (P.filter fun x => m1 x ≠ x).card = t := by
      rw [hm1P_eq, Finset.card_erase_of_mem hzP, hPcard]; omega
    have hc2 : (P.filter fun x => m2 x ≠ x).card = t := by
      rw [hm2P_eq, Finset.card_erase_of_mem hyP, hPcard]; omega
    refine ⟨hm1z, ?_, ?_, ?_, ?_, ?_, fun w _ hwNP => ⟨by simp [hwNP], by simp [hwNP]⟩⟩
    · intro x hxP hmx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
      have ⟨hkt, _⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp hmx
      rw [hkt]
    · rw [hcov_split m1', hcov_split m1, hin_m1', hout_m1', hc1, hc2]
    · dsimp only [m1']; rw [if_pos hyP]; exact hm2y
    · rw [hcov_split m2', hcov_split m2, hin_m2', hout_m2', hc1, hc2]
    · dsimp only [m2']; rw [if_pos hzP]; exact hm1z
  · right
    have hto : t % 2 = 1 := by omega
    have hm2z : m2 (s t) = s t := (hm2_on_P t le_rfl).mpr (Or.inr ⟨rfl, hto⟩)
    have hzy : s t ≠ y := (hs_inj t ht_min 0 (by omega) t le_rfl (by omega)).symm
    have hm1P_eq : P.filter (fun x => m1 x ≠ x) = P := by
      ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hxP he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
      have ⟨_, hte⟩ := (hm1_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he
      omega
    have hm2P_eq : P.filter (fun x => m2 x ≠ x) = (P.erase y).erase (s t) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxP, hne⟩
        exact ⟨fun he => hne (he ▸ hm2z), fun he => hne (he ▸ hm2y), hxP⟩
      · rintro ⟨hxz, hxy, hxP⟩
        refine ⟨hxP, fun he => ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
        rcases (hm2_on_P k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).mp he with rfl | ⟨rfl, _⟩
        · exact hxy rfl
        · exact hxz rfl
    have hc1 : (P.filter fun x => m1 x ≠ x).card = t + 1 := by rw [hm1P_eq, hPcard]
    have hc2 : (P.filter fun x => m2 x ≠ x).card = t - 1 := by
      have hz' : s t ∈ P.erase y := Finset.mem_erase.mpr ⟨hzy, hzP⟩
      rw [hm2P_eq, Finset.card_erase_of_mem hz', Finset.card_erase_of_mem hyP, hPcard]; omega
    have ht1 : 1 ≤ t := by omega
    refine ⟨hm2z, hzy, ?_, ?_⟩
    · rw [hcov_split m2', hcov_split m2, hin_m2', hout_m2', hc1, hc2]; omega
    · rw [hcov_split m1', hcov_split m1, hin_m1', hout_m1', hc1, hc2]; omega

/-- Maximum covered-vertex count (`2 * ν(G)`) of a matching on `(G, adj)`. -/
noncomputable def maxCov (G : Finset α) (adj : α → α → Prop) : ℕ :=
  sSup {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k}

lemma maxCov_le_card (G : Finset α) (adj : α → α → Prop) : maxCov G adj ≤ G.card := by
  apply csSup_le
  · exact ⟨0, id, isMatch_id G adj, by simp [cov]⟩
  · rintro k ⟨m, _, rfl⟩; exact Finset.card_filter_le _ _

lemma le_maxCov {G : Finset α} {adj : α → α → Prop} {m : α → α} (hm : IsMatch G adj m) :
    (cov G m).card ≤ maxCov G adj := by
  apply le_csSup
  · exact ⟨G.card, fun k ⟨_, _, hk⟩ => hk ▸ Finset.card_filter_le _ _⟩
  · exact ⟨m, hm, rfl⟩

lemma exists_maxMatch (G : Finset α) (adj : α → α → Prop) :
    ∃ m, IsMatch G adj m ∧ (cov G m).card = maxCov G adj := by
  have hne : {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k}.Nonempty :=
    ⟨0, id, isMatch_id G adj, by simp [cov]⟩
  have hbdd : BddAbove {k : ℕ | ∃ m, IsMatch G adj m ∧ (cov G m).card = k} :=
    ⟨G.card, fun k ⟨_, _, hk⟩ => hk ▸ Finset.card_filter_le _ _⟩
  exact Nat.sSup_mem hne hbdd

/-- The Gallai-Edmonds sets `D(G)`, `A(G)`, `C(G)`. -/
noncomputable def geD (G : Finset α) (adj : α → α → Prop) : Finset α :=
  G.filter fun v => ∃ m, IsMatch G adj m ∧ (cov G m).card = maxCov G adj ∧ m v = v

noncomputable def geA (G : Finset α) (adj : α → α → Prop) : Finset α :=
  (G \ geD G adj).filter fun a => ∃ y ∈ geD G adj, adj a y

noncomputable def geC (G : Finset α) (adj : α → α → Prop) : Finset α :=
  (G \ geD G adj) \ geA G adj

lemma maxCov_erase_of_not_mem_geD {G : Finset α} {adj : α → α → Prop}
    {a : α} (haG : a ∈ G) (haND : a ∉ geD G adj) :
    maxCov (G.erase a) adj + 2 = maxCov G adj := by
  obtain ⟨m, hm, hmcard⟩ := exists_maxMatch G adj
  have hma : m a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m, hm, hmcard, h⟩)
  obtain ⟨hm', hcov', _⟩ := isMatch_erase_edge hm (a := a)
  have hle1 : maxCov G adj - 2 ≤ maxCov (G.erase a) adj := by
    have h1 := le_maxCov hm'
    rw [hcov' hma] at h1
    have hma_in : m a ∈ (cov G m).erase a :=
      Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
    have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
    have h2 := Finset.card_erase_add_one hma_in
    have h3 := Finset.card_erase_add_one ha_in
    omega
  have hle2 : maxCov (G.erase a) adj + 2 ≤ maxCov G adj := by
    obtain ⟨m0, hm0, hm0card⟩ := exists_maxMatch (G.erase a) adj
    have hm0G : IsMatch G adj m0 :=
      ⟨hm0.1, fun x hx => let ⟨h1, h2, h3⟩ := hm0.2 x hx; ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3⟩⟩
    have hm0a : m0 a = a := by
      by_contra hne
      exact (Finset.mem_erase.mp (hm0.2 a hne).1).1 rfl
    have hcov_eq : cov G m0 = cov (G.erase a) m0 := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxG, hne⟩
        exact ⟨⟨fun he => hne (he ▸ hm0a), hxG⟩, hne⟩
      · rintro ⟨⟨_, hxG⟩, hne⟩; exact ⟨hxG, hne⟩
    have hlt : (cov G m0).card < maxCov G adj := by
      have hle := le_maxCov hm0G
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso; exact haND (Finset.mem_filter.mpr ⟨haG, m0, hm0G, heq, hm0a⟩)
    have hev1 := cov_card_even hm0G
    have hev2 := cov_card_even hm
    rw [hcov_eq, hm0card] at hlt hev1
    rw [hmcard] at hev2
    rcases hev1 with ⟨r1, hr1⟩; rcases hev2 with ⟨r2, hr2⟩; omega
  have hge2 : 2 ≤ maxCov G adj := by
    have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
    have hma_in : m a ∈ (cov G m).erase a :=
      Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
    have h2 := Finset.card_erase_add_one hma_in
    have h3 := Finset.card_erase_add_one ha_in
    omega
  omega

/-- **Lovász's 1975 Stability Lemma**: deleting any vertex `a ∈ A(G)` preserves `D(G)`! -/
lemma lovasz_stability {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {a : α} (haA : a ∈ geA G adj) :
    geD (G.erase a) adj = geD G adj ∧
    geA (G.erase a) adj = (geA G adj).erase a ∧
    geC (G.erase a) adj = geC G adj ∧
    maxCov (G.erase a) adj + 2 = maxCov G adj := by
  obtain ⟨haG_ND, y, hyD, hay⟩ := Finset.mem_filter.mp haA
  obtain ⟨haG, haND⟩ := Finset.mem_sdiff.mp haG_ND
  have hmc : maxCov (G.erase a) adj + 2 = maxCov G adj := maxCov_erase_of_not_mem_geD haG haND
  have hDeq : geD (G.erase a) adj = geD G adj := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxG', m1, hm1, hm1c, hm1x⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxa, hxG⟩ := Finset.mem_erase.mp hxG'
      by_contra hxND
      have hm1G : IsMatch G adj m1 :=
        ⟨hm1.1, fun u hu => let ⟨h1, h2, h3⟩ := hm1.2 u hu; ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, h3⟩⟩
      have hm1a : m1 a = a := by
        by_contra hne; exact (Finset.mem_erase.mp (hm1.2 a hne).1).1 rfl
      have hcov1 : cov G m1 = cov (G.erase a) m1 := by
        ext u; simp only [cov, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨huG, hne⟩; exact ⟨⟨fun he => hne (he ▸ hm1a), huG⟩, hne⟩
        · rintro ⟨⟨_, huG⟩, hne⟩; exact ⟨huG, hne⟩
      have hm1G_card : (cov G m1).card + 2 = maxCov G adj := by rw [hcov1, hm1c]; exact hmc
      obtain ⟨hyG, m2, hm2, hm2c, hm2y⟩ := Finset.mem_filter.mp hyD
      obtain ⟨P, z, hPG, hyP, hzP, _, hm1', hm2', hres⟩ := alt_path_swap hm1G hm2 hyG hm2y
      rcases hres with ⟨hm1z, _, hm1'c, hm1'y, hm2'c, hm2'z, hout⟩ | ⟨_, _, hm2'c, _⟩
      · by_cases hzx : z = x
        · subst hzx
          exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm2', hm2'c.trans hm2c, hm2'z⟩)
        · by_cases hza : z = a
          · subst hza
            exact haND (Finset.mem_filter.mpr ⟨haG, _, hm2', hm2'c.trans hm2c, hm2'z⟩)
          · have haNP : a ∉ P := by
              intro haP
              have hm2a : m2 a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m2, hm2, hm2c, h⟩)
              -- If a ∈ P, then m1' a = m2 a ≠ a, yet m1 a = a so a must be the unique m1-fixed point z of P!
              --Wait: let's prove `∀ u ∈ P, m1 u = u → u = z` directly from `hm2'z`!
              -- Even simpler: if a ∈ P, m2' a = m1 a = a, contradicting a ∉ D(G) since m2' is a max matching!
              have hm2'a : (if a ∈ P then m1 a else m2 a) = a := by rw [if_pos haP, hm1a]
              exact haND (Finset.mem_filter.mpr ⟨haG, _, hm2', hm2'c.trans hm2c, hm2'a⟩)
            have hxNP : x ∉ P := by
              intro hxP
              have hm2'x : (if x ∈ P then m1 x else m2 x) = x := by rw [if_pos hxP, hm1x]
              exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm2', hm2'c.trans hm2c, hm2'x⟩)
            have hm1'a : (if a ∈ P then m2 a else m1 a) = a := by rw [if_neg haNP, hm1a]
            have hm1'x : (if x ∈ P then m2 x else m1 x) = x := by rw [if_neg hxNP, hm1x]
            have hya : a ≠ y := fun h => haND (h ▸ hyD)
            obtain ⟨hm1'', hcov''⟩ := isMatch_swap_pair hadj_symm hm1' haG hyG hya hm1'a hm1'y hay
            have haNC : a ∉ cov G (fun u => if u ∈ P then m2 u else m1 u) := by
              rw [isMatch_mem_cov_iff hm1']; push Not; exact hm1'a
            have hyNC : y ∉ cov G (fun u => if u ∈ P then m2 u else m1 u) := by
              rw [isMatch_mem_cov_iff hm1']; push Not; exact hm1'y
            have hcard'' : (cov G (fun u => if u = a then y else if u = y then a else
                if u ∈ P then m2 u else m1 u)).card = maxCov G adj := by
              rw [hcov'', Finset.card_insert_of_notMem (by simp [hya, haNC]),
                  Finset.card_insert_of_notMem hyNC, hm1'c]
              exact hm1G_card
            have hxy : x ≠ y := fun h => hxND (h ▸ hyD)
            have hm1''x : (if x = a then y else if x = y then a else
                if x ∈ P then m2 x else m1 x) = x := by
              rw [if_neg hxa, if_neg hxy]; exact hm1'x
            exact hxND (Finset.mem_filter.mpr ⟨hxG, _, hm1'', hcard'', hm1''x⟩)
      · have hle := le_maxCov hm2'
        omega
    · intro hx
      obtain ⟨hxG, m, hm, hmc, hmx⟩ := Finset.mem_filter.mp hx
      have hxa : x ≠ a := fun h => haND (h ▸ hx)
      have hma : m a ≠ a := fun h => haND (Finset.mem_filter.mpr ⟨haG, m, hm, hmc, h⟩)
      obtain ⟨hm', hcov', _⟩ := isMatch_erase_edge hm (a := a)
      have hm'c : (cov (G.erase a) (fun x => if x = a ∨ x = m a then x else m x)).card = maxCov (G.erase a) adj := by
        rw [hcov' hma]
        have ha_in : a ∈ cov G m := (isMatch_mem_cov_iff hm).mpr hma
        have hma_in : m a ∈ (cov G m).erase a :=
          Finset.mem_erase.mpr ⟨hma, (isMatch_mem_cov_iff hm).mpr (by rw [hm.1]; exact hma.symm)⟩
        have h2 := Finset.card_erase_add_one hma_in
        have h3 := Finset.card_erase_add_one ha_in
        omega
      have hm'x : (if x = a ∨ x = m a then x else m x) = x := by
        by_cases h : x = a ∨ x = m a
        · rw [if_pos h]
        · rw [if_neg h, hmx]
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hxG⟩, _, hm', hm'c, hm'x⟩
  have hAeq : geA (G.erase a) adj = (geA G adj).erase a := by
    ext x; simp only [geA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hDeq]
    tauto
  have hCeq : geC (G.erase a) adj = geC G adj := by
    ext x; simp only [geC, Finset.mem_sdiff, Finset.mem_erase, hDeq, hAeq]
    constructor
    · rintro ⟨⟨⟨hxa, hxG⟩, hxND⟩, hxNA⟩
      exact ⟨⟨hxG, hxND⟩, fun h => hxNA ⟨hxa, h⟩⟩
    · rintro ⟨⟨hxG, hxND⟩, hxNA⟩
      refine ⟨⟨⟨fun he => hxNA (he ▸ haA), hxG⟩, hxND⟩, fun ⟨_, h⟩ => hxNA h⟩
  exact ⟨hDeq, hAeq, hCeq, hmc⟩

end Matchings

section GallaiEdmonds

variable {α : Type*} [DecidableEq α]

noncomputable def reachAdj (G : Finset α) (adj : α → α → Prop) (S : Finset α) : ℕ → Finset α
  | 0 => S
  | k + 1 =>
    let R := reachAdj G adj S k
    R ∪ G.filter fun u => ∃ v ∈ R, adj u v

lemma reachAdj_mono (G : Finset α) (adj : α → α → Prop) (S : Finset α) {i j : ℕ} (h : i ≤ j) :
    reachAdj G adj S i ⊆ reachAdj G adj S j := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma reachAdj_subset {G S : Finset α} {adj : α → α → Prop} (hSG : S ⊆ G) :
    ∀ k, reachAdj G adj S k ⊆ G
  | 0 => hSG
  | k + 1 => Finset.union_subset (reachAdj_subset hSG k) (Finset.filter_subset _ _)

lemma reachAdj_step_mem {G S : Finset α} {adj : α → α → Prop} {k : ℕ} {u v : α}
    (hu : u ∈ G) (hv : v ∈ reachAdj G adj S k) (huv : adj u v) :
    u ∈ reachAdj G adj S (k + 1) :=
  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, v, hv, huv⟩)

lemma reachAdj_fixpoint {G S : Finset α} {adj : α → α → Prop} (hSG : S ⊆ G) :
    reachAdj G adj S (G.card + 1) = reachAdj G adj S G.card := by
  have hex : ∃ k ≤ G.card, reachAdj G adj S (k + 1) = reachAdj G adj S k := by
    by_contra hall; push Not at hall
    have hlt : ∀ k ≤ G.card + 1, k ≤ (reachAdj G adj S k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hsub : reachAdj G adj S k ⊆ reachAdj G adj S (k + 1) := Finset.subset_union_left
        have hne : reachAdj G adj S k ≠ reachAdj G adj S (k + 1) := (hall k (by omega)).symm
        have hss : reachAdj G adj S k ⊂ reachAdj G adj S (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hcard := Finset.card_lt_card hss
        have hih := ih (by omega); omega
    have h1 := hlt (G.card + 1) le_rfl
    have h2 := Finset.card_le_card (reachAdj_subset (adj := adj) hSG (G.card + 1))
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hconst : ∀ t, reachAdj G adj S (k + t) = reachAdj G adj S k := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 : reachAdj G adj S (k + (t + 1)) =
          reachAdj G adj S (k + t) ∪ G.filter fun u => ∃ v ∈ reachAdj G adj S (k + t), adj u v := rfl
      rw [h1, ih]; exact hfix
  have h1 : G.card + 1 = k + (G.card + 1 - k) := by omega
  have h2 : G.card = k + (G.card - k) := by omega
  rw [h1, h2, hconst, hconst]

noncomputable def compOf (G : Finset α) (adj : α → α → Prop) (r : α) : Finset α :=
  reachAdj G adj {r} G.card

noncomputable def comps (G : Finset α) (adj : α → α → Prop) : Finset (Finset α) :=
  G.image (compOf G adj)

lemma mem_compOf_self {G : Finset α} {adj : α → α → Prop} {r : α} :
    r ∈ compOf G adj r :=
  reachAdj_mono G adj {r} (Nat.zero_le _) (Finset.mem_singleton_self r)

lemma compOf_subset {G : Finset α} {adj : α → α → Prop} {r : α} (hr : r ∈ G) :
    compOf G adj r ⊆ G :=
  reachAdj_subset (Finset.singleton_subset_iff.mpr hr) G.card

lemma compOf_closed {G : Finset α} {adj : α → α → Prop} {r : α} (hr : r ∈ G)
    {u v : α} (hu : u ∈ compOf G adj r) (hv : v ∈ G) (hvu : adj v u) :
    v ∈ compOf G adj r := by
  have h1 : v ∈ reachAdj G adj {r} (G.card + 1) := reachAdj_step_mem hv hu hvu
  rwa [reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hr)] at h1

lemma reachAdj_trans {G : Finset α} {adj : α → α → Prop}
    {r u v : α} (hu : u ∈ reachAdj G adj {r} k) (hv : v ∈ reachAdj G adj {u} j) :
    v ∈ reachAdj G adj {r} (k + j) := by
  induction j generalizing v with
  | zero =>
    have hvu : v = u := Finset.mem_singleton.mp hv
    subst hvu; simpa using hu
  | succ j ih =>
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact reachAdj_mono G adj {r} (by omega) (ih h1)
    · obtain ⟨hvG, w, hw, hvw⟩ := Finset.mem_filter.mp h2
      have hw' : w ∈ reachAdj G adj {r} (k + j) := ih hw
      have : k + (j + 1) = (k + j) + 1 := by omega
      rw [this]; exact reachAdj_step_mem hvG hw' hvw

lemma reachAdj_symm {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {r u : α} (hr : r ∈ G) (hu : u ∈ reachAdj G adj {r} k) :
    r ∈ reachAdj G adj {u} k := by
  induction k generalizing u with
  | zero =>
    have h : u = r := Finset.mem_singleton.mp hu
    subst h; exact Finset.mem_singleton_self _
  | succ k ih =>
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact reachAdj_mono G adj {u} (by omega) (ih h1)
    · obtain ⟨huG, w, hw, huw⟩ := Finset.mem_filter.mp h2
      have h1 : w ∈ reachAdj G adj {u} 1 :=
        reachAdj_step_mem (reachAdj_subset (Finset.singleton_subset_iff.mpr hr) k hw)
          (Finset.mem_singleton_self u) (hadj_symm u w huw)
      have h2 := ih hw
      have h3 := reachAdj_trans h1 h2
      have heq : 1 + k = k + 1 := by omega
      rwa [heq] at h3

lemma compOf_eq_of_mem {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {r u : α} (hr : r ∈ G) (hu : u ∈ compOf G adj r) :
    compOf G adj u = compOf G adj r := by
  have huG : u ∈ G := compOf_subset hr hu
  have hfix : ∀ a ∈ G, ∀ t, reachAdj G adj {a} (G.card + t) = compOf G adj a := by
    intro a ha t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h1 : reachAdj G adj {a} (G.card + (t + 1)) =
          reachAdj G adj {a} (G.card + t) ∪ G.filter fun x => ∃ y ∈ reachAdj G adj {a} (G.card + t), adj x y := rfl
      rw [h1, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr ha)
  ext x
  constructor
  · intro hx
    have h1 := reachAdj_trans hu hx
    rwa [hfix r hr G.card] at h1
  · intro hx
    have hr_in : r ∈ compOf G adj u := reachAdj_symm hadj_symm hr hu
    have h1 := reachAdj_trans hr_in hx
    rwa [hfix u huG G.card] at h1

lemma comps_partition {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) :
    (∀ K ∈ comps G adj, K ⊆ G ∧ K.Nonempty ∧ ∀ x ∈ K, ∀ y ∈ G \ K, ¬ adj x y) ∧
    (∀ K1 ∈ comps G adj, ∀ K2 ∈ comps G adj, K1 ≠ K2 → Disjoint K1 K2) ∧
    (comps G adj).biUnion id = G ∧
    ∑ K ∈ comps G adj, K.card = G.card := by
  have h1 : ∀ K ∈ comps G adj, K ⊆ G ∧ K.Nonempty ∧ ∀ x ∈ K, ∀ y ∈ G \ K, ¬ adj x y := by
    intro K hK
    obtain ⟨r, hrG, rfl⟩ := Finset.mem_image.mp hK
    refine ⟨compOf_subset hrG, ⟨r, mem_compOf_self⟩, fun x hx y hy hxy => ?_⟩
    obtain ⟨hyG, hyNK⟩ := Finset.mem_sdiff.mp hy
    exact hyNK (compOf_closed hrG hx hyG (hadj_symm x y hxy))
  have h2 : ∀ K1 ∈ comps G adj, ∀ K2 ∈ comps G adj, K1 ≠ K2 → Disjoint K1 K2 := by
    intro K1 hK1 K2 hK2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hK1
    obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hK2
    exact hne ((compOf_eq_of_mem hadj_symm hr1 hx1).symm.trans (compOf_eq_of_mem hadj_symm hr2 hx2))
  have h3 : (comps G adj).biUnion id = G := by
    ext x; simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨K, hK, hxK⟩; exact (h1 K hK).1 hxK
    · intro hxG; exact ⟨compOf G adj x, Finset.mem_image.mpr ⟨x, hxG, rfl⟩, mem_compOf_self⟩
  have h4 : ∑ K ∈ comps G adj, K.card = G.card := by
    conv_rhs => rw [← h3]
    rw [Finset.card_biUnion (t := id) (fun K1 hK1 K2 hK2 hne => h2 K1 hK1 K2 hK2 hne)]
    rfl
  exact ⟨h1, h2, h3, h4⟩

/-- Matching on a disjoint union `G = G1 ∪ G2` with no cross edges splits cleanly. -/
lemma maxCov_union_sep {G G1 G2 : Finset α} {adj : α → α → Prop}
    (hsub1 : G1 ⊆ G) (hsub2 : G2 ⊆ G) (hdisj : Disjoint G1 G2) (hun : G1 ∪ G2 = G)
    (hsep : ∀ x ∈ G1, ∀ y ∈ G2, ¬ adj x y) :
    maxCov G adj = maxCov G1 adj + maxCov G2 adj ∧
    (∀ m, IsMatch G adj m → (cov G m).card = maxCov G adj →
      (∃ m1, IsMatch G1 adj m1 ∧ (cov G1 m1).card = maxCov G1 adj ∧ ∀ x ∈ G1, m1 x = m x) ∧
      (∃ m2, IsMatch G2 adj m2 ∧ (cov G2 m2).card = maxCov G2 adj ∧ ∀ x ∈ G2, m2 x = m x)) := by
  have hcl : ∀ m, IsMatch G adj m → ∀ x ∈ G1, m x ≠ x → m x ∈ G1 := by
    intro m hm x hx1 hne
    have hmxG : m x ∈ G := (hm.2 x hne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with h | h2
    · exact h
    · exfalso; exact hsep x hx1 (m x) h2 (hm.2 x hne).2.2
  have hcl2 : ∀ m, IsMatch G adj m → ∀ x ∈ G2, m x ≠ x → m x ∈ G2 := by
    intro m hm x hx2 hne
    have hmxG : m x ∈ G := (hm.2 x hne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with h1 | h
    · exfalso
      have hm_back : m (m x) = x := hm.1 x
      have hmxne : m (m x) ≠ m x := by rw [hm_back]; exact hne.symm
      exact hsep (m x) h1 x hx2 (by have h := (hm.2 (m x) hmxne).2.2; rwa [hm_back] at h)
    · exact h
  have hrestrict : ∀ m, IsMatch G adj m →
      let m1 := fun x => if x ∈ G1 then m x else x
      let m2 := fun x => if x ∈ G2 then m x else x
      IsMatch G1 adj m1 ∧ IsMatch G2 adj m2 ∧
      (cov G m).card = (cov G1 m1).card + (cov G2 m2).card := by
    intro m hm
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x; dsimp only
      by_cases hx : x ∈ G1
      · rw [if_pos hx]
        by_cases hne : m x = x
        · rw [hne, if_pos hx, hne]
        · rw [if_pos (hcl m hm x hx hne), hm.1]
      · rw [if_neg hx, if_neg hx]
    · intro x hx; dsimp only at hx ⊢
      by_cases hx1 : x ∈ G1
      · rw [if_pos hx1] at hx ⊢; exact ⟨hx1, hcl m hm x hx1 hx, (hm.2 x hx).2.2⟩
      · rw [if_neg hx1] at hx; exact (hx rfl).elim
    · intro x; dsimp only
      by_cases hx : x ∈ G2
      · rw [if_pos hx]
        by_cases hne : m x = x
        · rw [hne, if_pos hx, hne]
        · rw [if_pos (hcl2 m hm x hx hne), hm.1]
      · rw [if_neg hx, if_neg hx]
    · intro x hx; dsimp only at hx ⊢
      by_cases hx2 : x ∈ G2
      · rw [if_pos hx2] at hx ⊢; exact ⟨hx2, hcl2 m hm x hx2 hx, (hm.2 x hx).2.2⟩
      · rw [if_neg hx2] at hx; exact (hx rfl).elim
    · have hc1 : cov G1 (fun x => if x ∈ G1 then m x else x) = G1.filter fun x => m x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      have hc2 : cov G2 (fun x => if x ∈ G2 then m x else x) = G2.filter fun x => m x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      rw [hc1, hc2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1; ext x; simp only [cov, Finset.mem_union, Finset.mem_filter, ← hun]
      tauto
  have hle1 : maxCov G adj ≤ maxCov G1 adj + maxCov G2 adj := by
    obtain ⟨m, hm, hmc⟩ := exists_maxMatch G adj
    obtain ⟨hm1, hm2, hadd⟩ := hrestrict m hm
    rw [← hmc, hadd]; exact Nat.add_le_add (le_maxCov hm1) (le_maxCov hm2)
  have hle2 : maxCov G1 adj + maxCov G2 adj ≤ maxCov G adj := by
    obtain ⟨m1, hm1, hm1c⟩ := exists_maxMatch G1 adj
    obtain ⟨m2, hm2, hm2c⟩ := exists_maxMatch G2 adj
    let m := fun x => if x ∈ G1 then m1 x else if x ∈ G2 then m2 x else x
    have hm : IsMatch G adj m := by
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only [m]
        by_cases hx1 : x ∈ G1
        · rw [if_pos hx1]
          by_cases hne : m1 x = x
          · rw [hne, if_pos hx1, hne]
          · rw [if_pos (hm1.2 x hne).2.1, hm1.1]
        · rw [if_neg hx1]
          by_cases hx2 : x ∈ G2
          · rw [if_pos hx2]
            by_cases hne : m2 x = x
            · rw [hne, if_neg hx1, if_pos hx2, hne]
            · have hm2G2 : m2 x ∈ G2 := (hm2.2 x hne).2.1
              have hm2N1 : m2 x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hm2G2
              rw [if_neg hm2N1, if_pos hm2G2, hm2.1]
          · rw [if_neg hx2, if_neg hx1, if_neg hx2]
      · dsimp only [m] at hx ⊢
        by_cases hx1 : x ∈ G1
        · rw [if_pos hx1] at hx ⊢
          obtain ⟨h1, h2, h3⟩ := hm1.2 x hx; exact ⟨hsub1 h1, hsub1 h2, h3⟩
        · rw [if_neg hx1] at hx ⊢
          by_cases hx2 : x ∈ G2
          · rw [if_pos hx2] at hx ⊢
            obtain ⟨h1, h2, h3⟩ := hm2.2 x hx; exact ⟨hsub2 h1, hsub2 h2, h3⟩
          · rw [if_neg hx2] at hx; exact (hx rfl).elim
    have hcov_eq : (cov G m).card = (cov G1 m1).card + (cov G2 m2).card := by
      have h1 : cov G m = cov G1 m1 ∪ cov G2 m2 := by
        ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hun, m]
        constructor
        · rintro ⟨hx1 | hx2, hne⟩
          · rw [if_pos hx1] at hne; exact Or.inl ⟨hx1, hne⟩
          · have hxN1 : x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hx2
            rw [if_neg hxN1, if_pos hx2] at hne; exact Or.inr ⟨hx2, hne⟩
        · rintro (⟨hx1, hne⟩ | ⟨hx2, hne⟩)
          · exact ⟨Or.inl hx1, by rw [if_pos hx1]; exact hne⟩
          · have hxN1 : x ∉ G1 := fun h => Finset.disjoint_left.mp hdisj h hx2
            exact ⟨Or.inr hx2, by rw [if_neg hxN1, if_pos hx2]; exact hne⟩
      rw [h1]; exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)
    have := le_maxCov hm; omega
  have heq : maxCov G adj = maxCov G1 adj + maxCov G2 adj := by omega
  refine ⟨heq, fun m hm hmc => ?_⟩
  obtain ⟨hm1, hm2, hadd⟩ := hrestrict m hm
  have h1 := le_maxCov hm1
  have h2 := le_maxCov hm2
  refine ⟨⟨_, hm1, by omega, fun x hx => by simp [hx]⟩, ⟨_, hm2, by omega, fun x hx => by simp [hx]⟩⟩

/-- In a connected graph `K` where EVERY vertex lies in `D(K)`, every max matching misses EXACTLY 1 vertex
(`maxCov K adj + 1 = K.card`, so `K.card` is odd!). -/
lemma factor_critical_of_all_geD {K : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (hKne : K.Nonempty) (hKconn : ∀ u ∈ K, ∀ v ∈ K, v ∈ compOf K adj u)
    (hallD : ∀ v ∈ K, v ∈ geD K adj) :
    maxCov K adj + 1 = K.card := by
  obtain ⟨r, hrK⟩ := hKne
  have hle1 : maxCov K adj + 1 ≤ K.card := by
    obtain ⟨_, m, hm, hmc, hmr⟩ := Finset.mem_filter.mp (hallD r hrK)
    have hrNC : r ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmr
    have hsub : cov K m ⊆ K.erase r := fun x hx =>
      Finset.mem_erase.mpr ⟨fun he => hrNC (he ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have := Finset.card_le_card hsub
    have := Finset.card_erase_add_one hrK
    omega
  by_contra hne
  have hlt : maxCov K adj + 2 ≤ K.card := by omega
  -- If maxCov + 2 <= K.card, every max matching misses >= 2 distinct vertices u, v in K.
  -- Choose (d, m, u, v) minimizing the BFS distance d with v ∈ reachAdj K adj {u} d!
  have hex_pair : ∃ d : ℕ, ∃ m u v, IsMatch K adj m ∧ (cov K m).card = maxCov K adj ∧
      u ∈ K ∧ v ∈ K ∧ u ≠ v ∧ m u = u ∧ m v = v ∧ v ∈ reachAdj K adj {u} d := by
    obtain ⟨m, hm, hmc⟩ := exists_maxMatch K adj
    have hunc : 2 ≤ (K \ cov K m).card := by
      have hsub : cov K m ⊆ K := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ cov K m).card)
    obtain ⟨huK, huNC⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvK, hvNC⟩ := Finset.mem_sdiff.mp hv
    have hmu : m u = u := by by_contra h; exact huNC ((isMatch_mem_cov_iff hm).mpr h)
    have hmv : m v = v := by by_contra h; exact hvNC ((isMatch_mem_cov_iff hm).mpr h)
    exact ⟨K.card, m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hKconn u huK v hvK⟩
  let d := Nat.find hex_pair
  obtain ⟨m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hv_reach⟩ := Nat.find_spec hex_pair
  have hd_min : ∀ d' < d, ¬ ∃ m' u' v', IsMatch K adj m' ∧ (cov K m').card = maxCov K adj ∧
      u' ∈ K ∧ v' ∈ K ∧ u' ≠ v' ∧ m' u' = u' ∧ m' v' = v' ∧ v' ∈ reachAdj K adj {u'} d' :=
    fun d' hd' => Nat.find_min hex_pair hd'
  have hv_reach' : v ∈ reachAdj K adj {u} d := hv_reach
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    rw [h0] at hv_reach'
    exact huv (Finset.mem_singleton.mp hv_reach').symm
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [hd_eq] at hv_reach'
  rcases Finset.mem_union.mp hv_reach' with hprev | hstep
  · exact hd_min (d - 1) (by omega) ⟨m, u, v, hm, hmc, huK, hvK, huv, hmu, hmv, hprev⟩
  · obtain ⟨_, w, hw_reach, hvw⟩ := Finset.mem_filter.mp hstep
    have hwK : w ∈ K := reachAdj_subset (Finset.singleton_subset_iff.mpr huK) (d - 1) hw_reach
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨hm', hcov'⟩ := isMatch_swap_pair hadj_symm hm huK hvK huv hmu hmv (hadj_symm v w hvw)
      have huNC : w ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmu
      have hvNC : v ∉ cov K m := by rw [isMatch_mem_cov_iff hm]; push Not; exact hmv
      have hle := le_maxCov hm'
      rw [hcov', Finset.card_insert_of_notMem (by simp [huv, huNC]),
          Finset.card_insert_of_notMem hvNC, hmc] at hle
      omega
    · by_cases hwv : w = v
      · subst hwv
        exact hd_min (d - 1) (by omega) ⟨m, u, w, hm, hmc, huK, hvK, huv, hmu, hmv, hw_reach⟩
      · have hmw : m w ≠ w := by
          intro hmw0
          exact hd_min (d - 1) (by omega) ⟨m, u, w, hm, hmc, huK, hwK, Ne.symm hwu, hmu, hmw0, hw_reach⟩
        obtain ⟨_, m2, hm2, hm2c, hm2w⟩ := Finset.mem_filter.mp (hallD w hwK)
        obtain ⟨P, z, hPK, hwP, hzP, _, hm1', hm2', hres⟩ := alt_path_swap hm hm2 hwK hm2w
        rcases hres with ⟨hmz, hm1_uniq, hm1'c, hm1'w, _, _, _⟩ | ⟨_, _, hm2'c, _⟩
        · have hv_reach_w : v ∈ reachAdj K adj {w} 1 :=
            reachAdj_step_mem hvK (Finset.mem_singleton_self w) hvw
          by_cases huP : u ∈ P
          · by_cases hvP : v ∈ P
            · exact huv ((hm1_uniq u huP hmu).trans (hm1_uniq v hvP hmv).symm)
            · have hd2 : 2 ≤ d := by
                by_contra hlt2
                have h0 : d - 1 = 0 := by omega
                rw [h0] at hw_reach; exact hwu (Finset.mem_singleton.mp hw_reach)
              have hm1'v : (if v ∈ P then m2 v else m v) = v := by rw [if_neg hvP, hmv]
              exact hd_min 1 (by omega) ⟨_, w, v, hm1', hm1'c.trans hmc, hwK, hvK, hwv, hm1'w, hm1'v, hv_reach_w⟩
          · have hm1'u : (if u ∈ P then m2 u else m u) = u := by rw [if_neg huP, hmu]
            exact hd_min (d - 1) (by omega) ⟨_, u, w, hm1', hm1'c.trans hmc, huK, hwK, Ne.symm hwu, hm1'u, hm1'w, hw_reach⟩
        · have hle := le_maxCov hm2'; omega

/-- **Gallai-Edmonds Structure Theorem** (proved via Lovász's 1975 Stability Lemma):
For any finite graph `(G, adj)` (with symmetric `adj`), letting `D = geD G adj`, `A = geA G adj`, `C = geC G adj`:
(1) `D, A, C` partition `G` and there are NO edges between `D` and `C`.
(2) Every component `K ∈ comps D adj` has odd cardinality (`maxCov K adj + 1 = K.card`, `Odd K.card`).
(3) `C` has even cardinality (`maxCov C adj = C.card`).
(4) `maxCov G adj + (comps D adj).card = D.card + C.card + 2 * A.card`
    (equivalently, `G.card - maxCov G adj = (comps D adj).card - A.card`).
(5) Tightness: in EVERY maximum matching `m` of `G`:
    - `∀ x ∈ C, m x ∈ C ∧ m x ≠ x`,
    - `∀ K ∈ comps D adj, ∀ z ∈ K, m z = z → ∀ x ∈ K, m x ∈ K`. -/
theorem gallai_edmonds {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) :
    let D := geD G adj
    let A := geA G adj
    let C := geC G adj
    (D ⊆ G ∧ A ⊆ G ∧ C ⊆ G ∧ Disjoint D A ∧ Disjoint D C ∧ Disjoint A C ∧ D ∪ A ∪ C = G) ∧
    (∀ x ∈ D, ∀ y ∈ C, ¬ adj x y) ∧
    (∀ K ∈ comps D adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
    (maxCov C adj = C.card ∧ Even C.card) ∧
    (maxCov G adj + (comps D adj).card = D.card + C.card + 2 * A.card) ∧
    (∀ m, IsMatch G adj m → (cov G m).card = maxCov G adj →
      (∀ x ∈ C, m x ∈ C ∧ m x ≠ x) ∧
      (∀ K ∈ comps D adj, ∀ z ∈ K, m z = z → ∀ x ∈ K, m x ∈ K)) := by
  have hbase : ∀ H : Finset α, geA H adj = ∅ →
      (∀ K ∈ comps (geD H adj) adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
      (maxCov (geC H adj) adj = (geC H adj).card ∧ Even (geC H adj).card) ∧
      (maxCov H adj + (comps (geD H adj) adj).card = (geD H adj).card + (geC H adj).card) := by
    intro H hA0
    let D := geD H adj
    let C := geC H adj
    have hDH : D ⊆ H := Finset.filter_subset _ _
    have hCH : C ⊆ H := Finset.sdiff_subset.trans Finset.sdiff_subset
    have hDC_disj : Disjoint D C := by
      rw [Finset.disjoint_left]; intro x hxD hxC
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hxD
    have hDC_un : D ∪ C = H := by
      ext x; simp only [Finset.mem_union, D, C, geC, hA0, Finset.sdiff_empty, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h, _⟩); exact hDH h; exact h
      · intro hx; by_cases h : x ∈ geD H adj; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    have hDC_sep : ∀ x ∈ D, ∀ y ∈ C, ¬ adj x y := by
      intro x hxD y hyC hxy
      have hyH : y ∈ H := hCH hyC
      have hyND : y ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hyC
      have hyA : y ∈ geA H adj :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyH, hyND⟩, x, hxD, hadj_symm x y hxy⟩
      rw [hA0] at hyA; exact Finset.notMem_empty y hyA
    obtain ⟨hsplit, hrest⟩ := maxCov_union_sep hDH hCH hDC_disj hDC_un hDC_sep
    have hC_perf : maxCov C adj = C.card ∧ Even C.card := by
      have hle := maxCov_le_card C adj
      obtain ⟨mC, hmC, hmCc⟩ := exists_maxMatch C adj
      have hallC : ∀ v ∈ C, mC v ≠ v := by
        intro v hvC hmv
        obtain ⟨mD, hmD, hmDc⟩ := exists_maxMatch D adj
        let mH := fun x => if x ∈ D then mD x else if x ∈ C then mC x else x
        have hmH : IsMatch H adj mH := by
          refine ⟨fun x => ?_, fun x hx => ?_⟩
          · dsimp only [mH]
            by_cases hxD : x ∈ D
            · rw [if_pos hxD]
              by_cases hne : mD x = x
              · rw [hne, if_pos hxD, hne]
              · rw [if_pos (hmD.2 x hne).2.1, hmD.1]
            · rw [if_neg hxD]
              by_cases hxC : x ∈ C
              · rw [if_pos hxC]
                by_cases hne : mC x = x
                · rw [hne, if_neg hxD, if_pos hxC, hne]
                · have h1 : mC x ∈ C := (hmC.2 x hne).2.1
                  have h2 : mC x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h h1
                  rw [if_neg h2, if_pos h1, hmC.1]
              · rw [if_neg hxC, if_neg hxD, if_neg hxC]
          · dsimp only [mH] at hx ⊢
            by_cases hxD : x ∈ D
            · rw [if_pos hxD] at hx ⊢
              obtain ⟨h1, h2, h3⟩ := hmD.2 x hx; exact ⟨hDH h1, hDH h2, h3⟩
            · rw [if_neg hxD] at hx ⊢
              by_cases hxC : x ∈ C
              · rw [if_pos hxC] at hx ⊢
                obtain ⟨h1, h2, h3⟩ := hmC.2 x hx; exact ⟨hCH h1, hCH h2, h3⟩
              · rw [if_neg hxC] at hx; exact (hx rfl).elim
        have hcovH : (cov H mH).card = maxCov H adj := by
          have h1 : cov H mH = cov D mD ∪ cov C mC := by
            ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hDC_un, mH]
            constructor
            · rintro ⟨hxD | hxC, hne⟩
              · rw [if_pos hxD] at hne; exact Or.inl ⟨hxD, hne⟩
              · have hxND : x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hxC
                rw [if_neg hxND, if_pos hxC] at hne; exact Or.inr ⟨hxC, hne⟩
            · rintro (⟨hxD, hne⟩ | ⟨hxC, hne⟩)
              · exact ⟨Or.inl hxD, by rw [if_pos hxD]; exact hne⟩
              · have hxND : x ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hxC
                exact ⟨Or.inr hxC, by rw [if_neg hxND, if_pos hxC]; exact hne⟩
          have hdisj_cov : Disjoint (cov D mD) (cov C mC) := Finset.disjoint_filter_filter hDC_disj
          rw [h1, Finset.card_union_of_disjoint hdisj_cov, hmDc, hmCc, hsplit]
        have hvND : v ∉ D := fun h => Finset.disjoint_left.mp hDC_disj h hvC
        have hmHv : mH v = v := by simp [mH, hvND, hvC, hmv]
        exact hvND (Finset.mem_filter.mpr ⟨hCH hvC, mH, hmH, hcovH, hmHv⟩)
      have hcov_eq : cov C mC = C := by
        ext x; simp only [cov, Finset.mem_filter, and_iff_left_iff_imp]; exact hallC x
      have heq : maxCov C adj = C.card := by rw [← hmCc, hcov_eq]
      exact ⟨heq, by rw [← heq, ← hmCc]; exact cov_card_even hmC⟩
    have hD_allD : ∀ v ∈ D, v ∈ geD D adj := by
      intro v hvD
      obtain ⟨_, mH, hmH, hmHc, hmHv⟩ := Finset.mem_filter.mp hvD
      obtain ⟨⟨mD, hmD, hmDc, hmDeq⟩, _⟩ := hrest mH hmH hmHc
      exact Finset.mem_filter.mpr ⟨hvD, mD, hmD, hmDc, by rw [hmDeq v hvD, hmHv]⟩
    obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
    have hK_fc : ∀ K ∈ comps D adj, maxCov K adj + 1 = K.card ∧ Odd K.card := by
      intro K hK
      obtain ⟨hKD, hKne, hKsep⟩ := hcp1 K hK
      have hKdisj : Disjoint K (D \ K) := Finset.disjoint_sdiff
      have hKun : K ∪ (D \ K) = D := Finset.union_sdiff_of_subset hKD
      obtain ⟨_, hKrest⟩ := maxCov_union_sep hKD Finset.sdiff_subset hKdisj hKun hKsep
      have hallK : ∀ v ∈ K, v ∈ geD K adj := by
        intro v hvK
        obtain ⟨_, mD, hmD, hmDc, hmDv⟩ := Finset.mem_filter.mp (hD_allD v (hKD hvK))
        obtain ⟨⟨mK, hmK, hmKc, hmKeq⟩, _⟩ := hKrest mD hmD hmDc
        exact Finset.mem_filter.mpr ⟨hvK, mK, hmK, hmKc, by rw [hmKeq v hvK, hmDv]⟩
      have hKconn : ∀ u ∈ K, ∀ v ∈ K, v ∈ compOf K adj u := by
        obtain ⟨r, hrD, rfl⟩ := Finset.mem_image.mp hK
        intro u hu v hv
        have heq_u : compOf D adj u = compOf D adj r := compOf_eq_of_mem hadj_symm hrD hu
        have hv_in : v ∈ compOf D adj u := by rw [heq_u]; exact hv
        have hstep : ∀ k, reachAdj D adj {u} k ⊆ reachAdj (compOf D adj r) adj {u} k := by
          intro k
          induction k with
          | zero => exact Subset.rfl
          | succ k ih =>
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact Finset.mem_union_left _ (ih h1)
            · obtain ⟨hxD, w, hw, hxw⟩ := Finset.mem_filter.mp h2
              have hwK : w ∈ compOf D adj r :=
                reachAdj_subset (Finset.singleton_subset_iff.mpr hu) k (ih hw)
              have hxK : x ∈ compOf D adj r := compOf_closed hrD hwK hxD hxw
              exact reachAdj_step_mem hxK (ih hw) hxw
        have h1 : v ∈ reachAdj (compOf D adj r) adj {u} D.card := hstep D.card hv_in
        have hfix : ∀ t, reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t) =
            compOf (compOf D adj r) adj u := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have h0 : reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + (t + 1)) =
                reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t) ∪
                (compOf D adj r).filter fun x => ∃ y ∈ reachAdj (compOf D adj r) adj {u} ((compOf D adj r).card + t), adj x y := rfl
            rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hu)
        have hle_c : (compOf D adj r).card ≤ D.card := Finset.card_le_card (compOf_subset hrD)
        have h2 : D.card = (compOf D adj r).card + (D.card - (compOf D adj r).card) := by omega
        rw [h2, hfix] at h1; exact h1
      have hfc := factor_critical_of_all_geD hadj_symm hKne hKconn hallK
      obtain ⟨mK, hmK, hmKc⟩ := exists_maxMatch K adj
      obtain ⟨t, ht⟩ := cov_card_even hmK
      exact ⟨hfc, ⟨t, by omega⟩⟩
    -- Sum maxCov over components of D:
    have hD_sum : ∀ S : Finset (Finset α), S ⊆ comps D adj →
        maxCov (S.biUnion id) adj = ∑ K ∈ S, maxCov K adj := by
      intro S
      induction S using Finset.induction with
      | empty =>
        intro _; simp only [Finset.biUnion_empty, Finset.sum_empty]
        exact Nat.eq_zero_of_le_zero (maxCov_le_card ∅ adj)
      | @insert K S hKNS ih =>
        intro hsub
        have hK_in : K ∈ comps D adj := hsub (Finset.mem_insert_self K S)
        have hS_sub : S ⊆ comps D adj := fun X hX => hsub (Finset.mem_insert_of_mem hX)
        have hun : K ∪ S.biUnion id = (insert K S).biUnion id := by simp
        have hdisj : Disjoint K (S.biUnion id) := by
          rw [Finset.disjoint_biUnion_right]
          intro X hX; exact hcp2 K hK_in X (hS_sub hX) (fun h => hKNS (h ▸ hX))
        have hsep : ∀ x ∈ K, ∀ y ∈ S.biUnion id, ¬ adj x y := by
          intro x hx y hy
          obtain ⟨X, hXS, hyX⟩ := Finset.mem_biUnion.mp hy
          have hyNK : y ∉ K := fun h => Finset.disjoint_left.mp hdisj h hy
          exact (hcp1 K hK_in).2.2 x hx y (Finset.mem_sdiff.mpr ⟨(hcp1 X (hS_sub hXS)).1 hyX, hyNK⟩)
        obtain ⟨hm_eq, _⟩ := maxCov_union_sep (hun ▸ Finset.subset_union_left)
          (hun ▸ Finset.subset_union_right) hdisj hun hsep
        rw [hm_eq, ih hS_sub, Finset.sum_insert hKNS]
    have hmaxD : maxCov D adj + (comps D adj).card = D.card := by
      have h1 := hD_sum (comps D adj) Subset.rfl
      rw [hcp3] at h1
      have h2 : ∑ K ∈ comps D adj, (maxCov K adj + 1) = ∑ K ∈ comps D adj, K.card :=
        Finset.sum_congr rfl fun K hK => (hK_fc K hK).1
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4, ← h1] at h2
      exact h2
    exact ⟨hK_fc, hC_perf, by dsimp only [D, C] at hsplit hC_perf hmaxD ⊢; omega⟩
  -- Induction on (geA G adj).card using Lovász Stability Lemma!
  have hind : ∀ k : ℕ, ∀ H : Finset α, (geA H adj).card = k →
      (∀ K ∈ comps (geD H adj) adj, maxCov K adj + 1 = K.card ∧ Odd K.card) ∧
      (maxCov (geC H adj) adj = (geC H adj).card ∧ Even (geC H adj).card) ∧
      (maxCov H adj + (comps (geD H adj) adj).card = (geD H adj).card + (geC H adj).card + 2 * (geA H adj).card) := by
    intro k
    induction k with
    | zero =>
      intro H hk
      have hA0 : geA H adj = ∅ := Finset.card_eq_zero.mp hk
      obtain ⟨h1, h2, h3⟩ := hbase H hA0
      exact ⟨h1, h2, by rw [hk]; omega⟩
    | succ k ih =>
      intro H hk
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < (geA H adj).card)
      obtain ⟨hDeq, hAeq, hCeq, hmc⟩ := lovasz_stability hadj_symm haA
      have hAcard : (geA (H.erase a) adj).card = k := by
        rw [hAeq]; have := Finset.card_erase_add_one haA; omega
      obtain ⟨h1, h2, h3⟩ := ih (H.erase a) hAcard
      rw [hDeq] at h1 h3
      rw [hCeq] at h2 h3
      rw [hAcard] at h3
      exact ⟨h1, h2, by omega⟩
  obtain ⟨hK_fc, hC_perf, hmc_eq⟩ := hind (geA G adj).card G rfl
  let D := geD G adj; let A := geA G adj; let C := geC G adj
  have hDG : D ⊆ G := Finset.filter_subset _ _
  have hAG : A ⊆ G := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hCG : C ⊆ G := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hDA : Disjoint D A := by
    rw [Finset.disjoint_left]; intro x hxD hxA
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA).1).2 hxD
  have hDC : Disjoint D C := by
    rw [Finset.disjoint_left]; intro x hxD hxC
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2 hxD
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro x hxA hxC
    exact (Finset.mem_sdiff.mp hxC).2 hxA
  have hun : D ∪ A ∪ C = G := by
    ext x; simp only [Finset.mem_union, C, geC, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨⟨h, _⟩, _⟩); exact hDG h; exact hAG h; exact h
    · intro hxG
      by_cases hxD : x ∈ D; exact Or.inl (Or.inl hxD)
      by_cases hxA : x ∈ A; exact Or.inl (Or.inr hxA)
      exact Or.inr ⟨⟨hxG, hxD⟩, hxA⟩
  have hDC_sep : ∀ x ∈ D, ∀ y ∈ C, ¬ adj x y := by
    intro x hxD y hyC hxy
    have hyG : y ∈ G := hCG hyC
    have hyND : y ∉ D := fun h => Finset.disjoint_left.mp hDC h hyC
    have hyNA : y ∉ A := fun h => Finset.disjoint_left.mp hAC h hyC
    exact hyNA (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyG, hyND⟩, x, hxD, hadj_symm x y hxy⟩)
  -- Prove tightness (5) for any maximum matching m of G!
  refine ⟨⟨hDG, hAG, hCG, hDA, hDC, hAC, hun⟩, hDC_sep, hK_fc, hC_perf, hmc_eq, ?_⟩
  intro m hm hmc
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
  -- Partition cov G m into A, C, and each K ∈ comps D adj!
  let toA (S : Finset α) := S.filter fun x => m x ∈ A ∧ m x ≠ x
  let inSelf (S : Finset α) := S.filter fun x => m x ∈ S ∧ m x ≠ x
  have htoA_inj : (toA (D ∪ C)).card ≤ A.card := by
    have hsub : (toA (D ∪ C)).image m ⊆ A := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2.1
    rw [← Finset.card_image_of_injective (toA (D ∪ C)) (isMatch_inj hm)]
    exact Finset.card_le_card hsub
  have htoA_split : (toA (D ∪ C)).card = (toA D).card + (toA C).card := by
    have h1 : toA (D ∪ C) = toA D ∪ toA C := by
      ext x; simp only [toA, Finset.mem_filter, Finset.mem_union]; tauto
    rw [h1, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hDC)]
  -- For any x ∈ K ∈ comps D adj with m x ≠ x, either m x ∈ K or m x ∈ A!
  have hK_cov_bound : ∀ K ∈ comps D adj,
      (K.filter fun x => m x ≠ x).card ≤ (inSelf K).card + (toA K).card ∧
      (inSelf K).card + 1 ≤ K.card := by
    intro K hK
    refine ⟨?_, ?_⟩
    · have hsub : (K.filter fun x => m x ≠ x) ⊆ inSelf K ∪ toA K := by
        intro x hx
        obtain ⟨hxK, hne⟩ := Finset.mem_filter.mp hx
        have hmxG : m x ∈ G := (hm.2 x hne).2.1
        rw [← hun] at hmxG
        rcases Finset.mem_union.mp hmxG with hDA' | hC'
        · rcases Finset.mem_union.mp hDA' with hD' | hA'
          · by_cases hmxK : m x ∈ K
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxK, hmxK, hne⟩)
            · exfalso
              exact (hcp1 K hK).2.2 x hxK (m x) (Finset.mem_sdiff.mpr ⟨hD', hmxK⟩) (hm.2 x hne).2.2
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxK, hA', hne⟩)
        · exfalso; exact hDC_sep x ((hcp1 K hK).1 hxK) (m x) hC' (hm.2 x hne).2.2
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    · -- inSelf K is an involution-closed subset of K without fixed points -> EVEN card, and Odd K.card!
      have hmK : IsMatch K adj (fun x => if x ∈ inSelf K then m x else x) := by
        refine ⟨fun x => ?_, fun x hx => ?_⟩
        · dsimp only
          by_cases h : x ∈ inSelf K
          · rw [if_pos h]
            obtain ⟨hxK, hmxK, hne⟩ := Finset.mem_filter.mp h
            have hmx_in : m x ∈ inSelf K :=
              Finset.mem_filter.mpr ⟨hmxK, by rw [hm.1]; exact hxK, by rw [hm.1]; exact hne.symm⟩
            rw [if_pos hmx_in, hm.1]
          · rw [if_neg h, if_neg h]
        · dsimp only at hx ⊢
          by_cases h : x ∈ inSelf K
          · rw [if_pos h] at hx ⊢
            obtain ⟨hxK, hmxK, hne⟩ := Finset.mem_filter.mp h
            exact ⟨hxK, hmxK, (hm.2 x hne).2.2⟩
          · rw [if_neg h] at hx; exact (hx rfl).elim
      have hcov_eq : cov K (fun x => if x ∈ inSelf K then m x else x) = inSelf K := by
        ext x; simp only [cov, Finset.mem_filter]
        constructor
        · rintro ⟨_, hne⟩
          by_contra hxN; rw [if_neg hxN] at hne; exact hne rfl
        · intro hx
          obtain ⟨hxK, _, hne⟩ := Finset.mem_filter.mp hx
          exact ⟨hxK, by rw [if_pos hx]; exact hne⟩
      have hev := cov_card_even hmK; rw [hcov_eq] at hev
      have hodd := (hK_fc K hK).2
      have hle := Finset.card_le_card (Finset.filter_subset _ K : inSelf K ⊆ K)
      rcases hev with ⟨r, hr⟩; rcases hodd with ⟨s, hs⟩
      dsimp only [inSelf] at hle hr ⊢; omega
  have hcov_parts : (cov G m).card =
      (A.filter fun x => m x ≠ x).card + (C.filter fun x => m x ≠ x).card +
      ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card := by
    have hD_eq : (D.filter fun x => m x ≠ x).card = ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card := by
      have h1 : (D.filter fun x => m x ≠ x) = (comps D adj).biUnion fun K => K.filter fun x => m x ≠ x := by
        ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hxD, hne⟩
          have hxU : x ∈ (comps D adj).biUnion id := hcp3.symm ▸ hxD
          obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxU
          exact ⟨K, hK, hxK, hne⟩
        · rintro ⟨K, hK, hxK, hne⟩
          exact ⟨(hcp1 K hK).1 hxK, hne⟩
      rw [h1, Finset.card_biUnion]
      intro K1 hK1 K2 hK2 hne
      exact Finset.disjoint_filter_filter (hcp2 K1 hK1 K2 hK2 hne)
    rw [← hD_eq]
    have h1 : cov G m = (A.filter fun x => m x ≠ x) ∪ (C.filter fun x => m x ≠ x) ∪ (D.filter fun x => m x ≠ x) := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, ← hun]; tauto
    rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact Finset.disjoint_filter_filter hAC
    · rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter_filter hDA.symm, Finset.disjoint_filter_filter hDC.symm⟩
  have htoA_D : ∑ K ∈ comps D adj, (toA K).card = (toA D).card := by
    have h1 : toA D = (comps D adj).biUnion toA := by
      ext x; simp only [toA, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hxD, h⟩
        have hxU : x ∈ (comps D adj).biUnion id := hcp3.symm ▸ hxD
        obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hxU
        exact ⟨K, hK, hxK, h⟩
      · rintro ⟨K, hK, hxK, h⟩
        exact ⟨(hcp1 K hK).1 hxK, h⟩
    rw [h1, Finset.card_biUnion]
    intro K1 hK1 K2 hK2 hne
    exact Finset.disjoint_filter_filter (hcp2 K1 hK1 K2 hK2 hne)
  have hsum_le : ∑ K ∈ comps D adj, (K.filter fun x => m x ≠ x).card ≤
      (∑ K ∈ comps D adj, (inSelf K).card) + (toA D).card := by
    rw [← htoA_D, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun K hK => (hK_cov_bound K hK).1
  have hinSelf_sum : (∑ K ∈ comps D adj, (inSelf K).card) + (comps D adj).card ≤ D.card := by
    have h1 : ∑ K ∈ comps D adj, ((inSelf K).card + 1) ≤ ∑ K ∈ comps D adj, K.card :=
      Finset.sum_le_sum fun K hK => (hK_cov_bound K hK).2
    rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4] at h1
  have hA_le : (A.filter fun x => m x ≠ x).card ≤ A.card := Finset.card_filter_le _ _
  have hC_le : (C.filter fun x => m x ≠ x).card ≤ C.card := Finset.card_filter_le _ _
  have hmc_eq' : (cov G m).card + (comps D adj).card = D.card + C.card + 2 * A.card := by
    rw [hmc]; exact hmc_eq
  -- Exact tightness!
  have htoA_C_zero : (toA C).card = 0 := by omega
  have hC_full : (C.filter fun x => m x ≠ x).card = C.card := by omega
  have hinSelf_eq : ∑ K ∈ comps D adj, (inSelf K).card + (comps D adj).card = D.card := by omega
  constructor
  · intro x hxC
    have hC_eq : C.filter (fun u => m u ≠ u) = C :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hxC' : x ∈ C := hxC
    have hx_in : x ∈ C.filter (fun u => m u ≠ u) := hC_eq.symm ▸ hxC'
    have hx_ne : m x ≠ x := (Finset.mem_filter.mp hx_in).2
    have hmxG : m x ∈ G := (hm.2 x hx_ne).2.1
    rw [← hun] at hmxG
    rcases Finset.mem_union.mp hmxG with hDA' | hC'
    · rcases Finset.mem_union.mp hDA' with hD' | hA'
      · exfalso; exact hDC_sep (m x) hD' x hxC (hadj_symm x (m x) (hm.2 x hx_ne).2.2)
      · exfalso
        have : x ∈ toA C := Finset.mem_filter.mpr ⟨hxC, hA', hx_ne⟩
        have := Finset.card_pos.mpr ⟨x, this⟩; omega
    · exact ⟨hC', hx_ne⟩
  · intro K hK z hzK hmz x hxK
    have hK_tight : (inSelf K).card + 1 = K.card := by
      by_contra hne
      have hlt : (inSelf K).card + 1 < K.card := lt_of_le_of_ne (hK_cov_bound K hK).2 hne
      have hstrict : ∑ X ∈ comps D adj, ((inSelf X).card + 1) < ∑ X ∈ comps D adj, X.card :=
        Finset.sum_lt_sum (fun X hX => (hK_cov_bound X hX).2) ⟨K, hK, hlt⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcp4] at hstrict
      omega
    have hzN : z ∉ inSelf K := fun h => (Finset.mem_filter.mp h).2.2 hmz
    have hsub : inSelf K ⊆ K.erase z := fun u hu =>
      Finset.mem_erase.mpr ⟨fun he => hzN (he ▸ hu), (Finset.mem_filter.mp hu).1⟩
    have hcard_er : (K.erase z).card = (inSelf K).card := by
      have := Finset.card_erase_add_one hzK; omega
    have heq : inSelf K = K.erase z := Finset.eq_of_subset_of_card_le hsub (by omega)
    by_cases hxz : x = z
    · rw [hxz, hmz]; exact hzK
    · have hx_in : x ∈ inSelf K := by rw [heq]; exact Finset.mem_erase.mpr ⟨hxz, hxK⟩
      exact (Finset.mem_filter.mp hx_in).2.1

/-- Every connected component `compOf G adj r` of `(G, adj)` has exactly 1 connected component inside itself. -/
lemma comps_compOf_card_one {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x) {r : α} (hrG : r ∈ G) :
    (comps (compOf G adj r) adj).card = 1 := by
  have hcomp_eq : ∀ u ∈ compOf G adj r, compOf (compOf G adj r) adj u = compOf G adj r := by
    intro u hu
    have heq_u : compOf G adj u = compOf G adj r := compOf_eq_of_mem hadj_symm hrG hu
    have hstep : ∀ s, reachAdj G adj {u} s ⊆ reachAdj (compOf G adj r) adj {u} s := by
      intro s
      induction s with
      | zero => exact Subset.rfl
      | succ s ih =>
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ (ih h1)
        · obtain ⟨hxG, w, hw, hxw⟩ := Finset.mem_filter.mp h2
          have hwK : w ∈ compOf G adj r :=
            reachAdj_subset (Finset.singleton_subset_iff.mpr hu) s (ih hw)
          exact reachAdj_step_mem (compOf_closed hrG hwK hxG hxw) (ih hw) hxw
    have hle_c : (compOf G adj r).card ≤ G.card := Finset.card_le_card (compOf_subset hrG)
    have hfix : ∀ t, reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t) =
        compOf (compOf G adj r) adj u := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have h0 : reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + (t + 1)) =
            reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t) ∪
            (compOf G adj r).filter fun x => ∃ y ∈ reachAdj (compOf G adj r) adj {u} ((compOf G adj r).card + t), adj x y := rfl
        rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hu)
    apply Finset.Subset.antisymm (compOf_subset hu)
    intro x hx
    have hx' : x ∈ compOf G adj u := by rw [heq_u]; exact hx
    have h1 := hstep G.card hx'
    have h2 : G.card = (compOf G adj r).card + (G.card - (compOf G adj r).card) := by omega
    rwa [h2, hfix] at h1
  have himg : comps (compOf G adj r) adj = {compOf G adj r} := by
    ext X; simp only [comps, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hcomp_eq u hu
    · rintro rfl; exact ⟨r, mem_compOf_self, hcomp_eq r mem_compOf_self⟩
  rw [himg, Finset.card_singleton]

lemma exists_adj_neighbor_of_comps_card_one {K : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    (h1 : (comps K adj).card = 1) (h2 : 2 ≤ K.card) {u : α} (huK : u ∈ K) :
    ∃ v ∈ K, adj u v := by
  by_contra hno; push Not at hno
  have hstep : ∀ s, reachAdj K adj {u} s = {u} := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      have h0 : reachAdj K adj {u} (s + 1) =
          reachAdj K adj {u} s ∪ K.filter fun x => ∃ y ∈ reachAdj K adj {u} s, adj x y := rfl
      rw [h0, ih]
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hxK, y, rfl, hxu⟩); rfl; exact (hno x hxK (hadj_symm x y hxu)).elim
      · intro h; exact Or.inl h
  have hcomp_u : compOf K adj u = {u} := hstep K.card
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one huK; omega : 0 < (K.erase u).card)
  obtain ⟨hvu, hvK⟩ := Finset.mem_erase.mp hv
  have hm1 : compOf K adj u ∈ comps K adj := Finset.mem_image_of_mem _ huK
  have hm2 : compOf K adj v ∈ comps K adj := Finset.mem_image_of_mem _ hvK
  have hne : compOf K adj u ≠ compOf K adj v := fun he => by
    have hv_in : v ∈ compOf K adj u := he.symm ▸ mem_compOf_self
    rw [hcomp_u] at hv_in; exact hvu (Finset.mem_singleton.mp hv_in)
  have hge2 := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne⟩
  omega

end GallaiEdmonds

section GallaiTheorem

/-- `Colorable adj G t` means `G` can be partitioned into `t` cliques of `(G, adj)`
(i.e. a proper `t`-coloring of the complement graph `¬ adj`). -/
def Colorable {α : Type*} (adj : α → α → Prop) (G : Finset α) (t : ℕ) : Prop :=
  ∃ c : α → ℕ, (∀ x ∈ G, c x < t) ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y

lemma colorable_mono {α : Type*} {adj : α → α → Prop} {G H : Finset α} {t : ℕ}
    (hGH : G ⊆ H) (hc : Colorable adj H t) : Colorable adj G t := by
  obtain ⟨c, hlt, hc⟩ := hc
  exact ⟨c, fun x hx => hlt x (hGH hx), fun x hx y hy => hc x (hGH hx) y (hGH hy)⟩

lemma colorable_of_le {α : Type*} {adj : α → α → Prop} {G : Finset α} {t1 t2 : ℕ}
    (hle : t1 ≤ t2) (hc : Colorable adj G t1) : Colorable adj G t2 := by
  obtain ⟨c, hlt, hc⟩ := hc
  exact ⟨c, fun x hx => lt_of_lt_of_le (hlt x hx) hle, hc⟩

lemma colorable_union {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G1 G2 : Finset α} {t1 t2 : ℕ}
    (h1 : Colorable adj G1 t1) (h2 : Colorable adj G2 t2) :
    Colorable adj (G1 ∪ G2) (t1 + t2) := by
  obtain ⟨c1, hlt1, hc1⟩ := h1
  obtain ⟨c2, hlt2, hc2⟩ := h2
  refine ⟨fun x => if x ∈ G1 then c1 x else t1 + c2 x, ?_, ?_⟩
  · intro x hx; dsimp only
    by_cases hx1 : x ∈ G1
    · rw [if_pos hx1]; have := hlt1 x hx1; omega
    · rw [if_neg hx1]; have := hlt2 x ((Finset.mem_union.mp hx).resolve_left hx1); omega
  · intro x hx y hy hxy hna heq; dsimp only at heq
    by_cases hx1 : x ∈ G1 <;> by_cases hy1 : y ∈ G1
    · rw [if_pos hx1, if_pos hy1] at heq; exact hc1 x hx1 y hy1 hxy hna heq
    · rw [if_pos hx1, if_neg hy1] at heq; have := hlt1 x hx1; omega
    · rw [if_neg hx1, if_pos hy1] at heq; have := hlt1 y hy1; omega
    · rw [if_neg hx1, if_neg hy1] at heq
      have hx2 : x ∈ G2 := (Finset.mem_union.mp hx).resolve_left hx1
      have hy2 : y ∈ G2 := (Finset.mem_union.mp hy).resolve_left hy1
      exact hc2 x hx2 y hy2 hxy hna (by omega)

lemma colorable_card_classes {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G : Finset α}
    {c : α → ℕ} (hc : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y) :
    Colorable adj G (G.image c).card := by
  let S := G.image c
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun x => if h : c x ∈ S then (e ⟨c x, h⟩).1 else 0, ?_, ?_⟩
  · intro x hx; dsimp only
    have hxS : c x ∈ S := Finset.mem_image_of_mem c hx
    rw [dif_pos hxS]; exact (e ⟨c x, hxS⟩).2
  · intro x hx y hy hxy hna heq; dsimp only at heq
    have hxS : c x ∈ S := Finset.mem_image_of_mem c hx
    have hyS : c y ∈ S := Finset.mem_image_of_mem c hy
    rw [dif_pos hxS, dif_pos hyS] at heq
    exact hc x hx y hy hxy hna (congrArg Subtype.val (e.injective (Fin.ext heq)))

/-- Build a coloring from a matching `m` on `U` using `U.card - (cov U m).card / 2` colors,
with at most `U.card - (cov U m).card` singleton color classes! -/
lemma match_coloring_with_singletons {α : Type*} [DecidableEq α] {adj : α → α → Prop}
    {U : Finset α} {m : α → α} (hmU : IsMatch U adj m) :
    ∃ f : α → ℕ,
      (∀ x ∈ U, f x < U.card - (cov U m).card / 2) ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ adj x y → f x ≠ f y) ∧
      ((Finset.range (U.card - (cov U m).card / 2)).filter fun j =>
        (U.filter fun x => f x = j).card = 1).card ≤ U.card - (cov U m).card := by
  have hind : ∀ n_step : ℕ, ∀ X : Finset α, X.card ≤ n_step → (∀ x ∈ X, m x ∈ X) →
      ∃ f : α → ℕ,
        (∀ x ∈ X, f x < X.card - (X.filter fun x => m x ≠ x).card / 2) ∧
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ adj x y → f x ≠ f y) ∧
        ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
          (X.filter fun x => f x = j).card = 1).card ≤ X.card - (X.filter fun x => m x ≠ x).card := by
    intro n_step
    induction n_step with
    | zero =>
      intro X hX _
      have h0 : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hX)
      subst h0
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
    | succ n_step ih =>
      intro X hX hclX
      by_cases hXe : X = ∅
      · subst hXe
        exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
          fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
      · obtain ⟨a, haX⟩ := Finset.nonempty_iff_ne_empty.mpr hXe
        by_cases hma : m a = a
        · let X' := X.erase a
          have hcl' : ∀ x ∈ X', m x ∈ X' := fun x hx =>
            Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hx).1 (by
              have := congrArg m he; rwa [hmU.1, hma] at this),
              hclX x (Finset.mem_of_mem_erase hx)⟩
          have hcov_eq : X'.filter (fun x => m x ≠ x) = X.filter (fun x => m x ≠ x) := by
            ext x; simp only [X', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨fun he => h (he ▸ hma), hx⟩, h⟩⟩
          have hcard' : X'.card + 1 = X.card := Finset.card_erase_add_one haX
          obtain ⟨f', hlt', hf', hs'⟩ := ih X' (by omega) hcl'
          have hcov_le : (X.filter fun x => m x ≠ x).card ≤ X'.card := by
            rw [← hcov_eq]; exact Finset.card_filter_le _ _
          let t' := X'.card - (X'.filter fun x => m x ≠ x).card / 2
          have ht_eq : X.card - (X.filter fun x => m x ≠ x).card / 2 = t' + 1 := by
            dsimp only [t']; rw [hcov_eq]; omega
          let f : α → ℕ := fun x => if x = a then t' else f' x
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx; dsimp only [f]
            by_cases hxa : x = a
            · rw [if_pos hxa]; omega
            · rw [if_neg hxa]; have := hlt' x (Finset.mem_erase.mpr ⟨hxa, hx⟩); dsimp only [t'] at ht_eq; omega
          · intro x hx y hy hxy hna heq; dsimp only [f] at heq
            by_cases hxa : x = a <;> by_cases hya : y = a
            · exact hxy (hxa.trans hya.symm)
            · rw [if_pos hxa, if_neg hya] at heq
              have := hlt' y (Finset.mem_erase.mpr ⟨hya, hy⟩); dsimp only [t'] at heq; omega
            · rw [if_neg hxa, if_pos hya] at heq
              have := hlt' x (Finset.mem_erase.mpr ⟨hxa, hx⟩); dsimp only [t'] at heq; omega
            · rw [if_neg hxa, if_neg hya] at heq
              exact hf' x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy hna heq
          · have hsub : ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
                (X.filter fun x => f x = j).card = 1) ⊆
                insert t' ((Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1) := by
              intro j hj
              obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
              have hjlt_all : j < t' + 1 := by rw [← ht_eq]; exact Finset.mem_range.mp hjR
              by_cases hjt : j = t'
              · rw [hjt]; exact Finset.mem_insert_self _ _
              · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
                have hfeq : X'.filter (fun x => f' x = j) = X.filter (fun x => f x = j) := by
                  ext x; simp only [X', Finset.mem_filter, Finset.mem_erase, f]
                  constructor
                  · rintro ⟨⟨hxa, hxX⟩, hfx⟩; exact ⟨hxX, by rw [if_neg hxa]; exact hfx⟩
                  · rintro ⟨hxX, hfx⟩
                    have hxa : x ≠ a := fun h => by subst h; rw [if_pos rfl] at hfx; exact hjt hfx.symm
                    rw [if_neg hxa] at hfx; exact ⟨⟨hxa, hxX⟩, hfx⟩
                rw [hfeq]; exact hj1
            have hle1 := Finset.card_le_card hsub
            have hle2 := Finset.card_insert_le t' ((Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1)
            dsimp only [t'] at hle1 hle2
            rw [hcov_eq] at hle1 hle2 hs'
            omega
        · let X' := (X.erase a).erase (m a)
          have hmaX : m a ∈ X := hclX a haX
          have hcl' : ∀ x ∈ X', m x ∈ X' := by
            intro x hx
            obtain ⟨hxma, h2⟩ := Finset.mem_erase.mp hx
            obtain ⟨hxa, hxX⟩ := Finset.mem_erase.mp h2
            exact Finset.mem_erase.mpr ⟨fun he => hxa (isMatch_inj hmU he),
              Finset.mem_erase.mpr ⟨fun he => hxma (by rw [← he, hmU.1]), hclX x hxX⟩⟩
          have hcard' : X'.card + 2 = X.card := by
            have h1 : m a ∈ X.erase a := Finset.mem_erase.mpr ⟨hma, hmaX⟩
            have h2 : X'.card + 1 = (X.erase a).card := Finset.card_erase_add_one h1
            have h3 : (X.erase a).card + 1 = X.card := Finset.card_erase_add_one haX
            omega
          have hcov_eq : (X'.filter fun x => m x ≠ x).card + 2 = (X.filter fun x => m x ≠ x).card := by
            have h1 : X'.filter (fun x => m x ≠ x) = ((X.filter fun x => m x ≠ x).erase a).erase (m a) := by
              ext x; simp only [X', Finset.mem_filter, Finset.mem_erase]; tauto
            have ha_in : a ∈ X.filter fun x => m x ≠ x := Finset.mem_filter.mpr ⟨haX, hma⟩
            have hma_in : m a ∈ (X.filter fun x => m x ≠ x).erase a :=
              Finset.mem_erase.mpr ⟨hma, Finset.mem_filter.mpr ⟨hmaX, by rw [hmU.1]; exact Ne.symm hma⟩⟩
            have h2 := Finset.card_erase_add_one hma_in
            have h3 := Finset.card_erase_add_one ha_in
            rw [h1]; omega
          obtain ⟨f', hlt', hf', hs'⟩ := ih X' (by omega) hcl'
          have hcov_le : (X'.filter fun x => m x ≠ x).card ≤ X'.card := Finset.card_filter_le _ _
          let t' := X'.card - (X'.filter fun x => m x ≠ x).card / 2
          have ht_eq : X.card - (X.filter fun x => m x ≠ x).card / 2 = t' + 1 := by
            dsimp only [t']; omega
          let f : α → ℕ := fun x => if x = a ∨ x = m a then t' else f' x
          refine ⟨f, ?_, ?_, ?_⟩
          · intro x hx; dsimp only [f]
            by_cases hxp : x = a ∨ x = m a
            · rw [if_pos hxp]; omega
            · rw [if_neg hxp]; push Not at hxp
              have := hlt' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
              dsimp only [t'] at ht_eq; omega
          · intro x hx y hy hxy hna heq; dsimp only [f] at heq
            by_cases hxp : x = a ∨ x = m a <;> by_cases hyp : y = a ∨ y = m a
            · rcases hxp with rfl | rfl <;> rcases hyp with rfl | rfl
              · exact hxy rfl
              · exact hna (hmU.2 x hma).2.2
              · have hne : m (m y) ≠ m y := by rw [hmU.1]; exact Ne.symm hma
                have hadj := (hmU.2 (m y) hne).2.2; rw [hmU.1] at hadj; exact hna hadj
              · exact hxy rfl
            · rw [if_pos hxp, if_neg hyp] at heq; push Not at hyp
              have := hlt' y (Finset.mem_erase.mpr ⟨hyp.2, Finset.mem_erase.mpr ⟨hyp.1, hy⟩⟩)
              dsimp only [t'] at heq; omega
            · rw [if_neg hxp, if_pos hyp] at heq; push Not at hxp
              have := hlt' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
              dsimp only [t'] at heq; omega
            · rw [if_neg hxp, if_neg hyp] at heq; push Not at hxp hyp
              exact hf' x (Finset.mem_erase.mpr ⟨hxp.2, Finset.mem_erase.mpr ⟨hxp.1, hx⟩⟩)
                y (Finset.mem_erase.mpr ⟨hyp.2, Finset.mem_erase.mpr ⟨hyp.1, hy⟩⟩) hxy hna heq
          · have ht'_ge2 : 2 ≤ (X.filter fun x => f x = t').card := by
              have ha_in : a ∈ X.filter fun x => f x = t' := Finset.mem_filter.mpr ⟨haX, by simp [f]⟩
              have hma_in : m a ∈ X.filter fun x => f x = t' := Finset.mem_filter.mpr ⟨hmaX, by simp [f]⟩
              exact Finset.one_lt_card.mpr ⟨a, ha_in, m a, hma_in, Ne.symm hma⟩
            have hsub : ((Finset.range (X.card - (X.filter fun x => m x ≠ x).card / 2)).filter fun j =>
                (X.filter fun x => f x = j).card = 1) ⊆
                (Finset.range t').filter fun j => (X'.filter fun x => f' x = j).card = 1 := by
              intro j hj
              obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
              have hjlt_all : j < t' + 1 := by rw [← ht_eq]; exact Finset.mem_range.mp hjR
              have hjt : j ≠ t' := fun h => by rw [h] at hj1; omega
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
              have hfeq : X'.filter (fun x => f' x = j) = X.filter (fun x => f x = j) := by
                ext x; simp only [X', Finset.mem_filter, Finset.mem_erase, f]
                constructor
                · rintro ⟨⟨hxma, hxa, hxX⟩, hfx⟩
                  have hnot : ¬(x = a ∨ x = m a) := by tauto
                  exact ⟨hxX, by rw [if_neg hnot]; exact hfx⟩
                · rintro ⟨hxX, hfx⟩
                  have hnot : ¬(x = a ∨ x = m a) := fun h => by rw [if_pos h] at hfx; exact hjt hfx.symm
                  rw [if_neg hnot] at hfx; push Not at hnot
                  exact ⟨⟨hnot.2, hnot.1, hxX⟩, hfx⟩
              rw [hfeq]; exact hj1
            have hle1 := Finset.card_le_card hsub
            dsimp only [t'] at hle1
            omega
  exact hind U.card U le_rfl (fun x hx => by by_cases h : m x = x; rw [h]; exact hx; exact (hmU.2 x h).2.1)

lemma colorable_of_match {α : Type*} [DecidableEq α] {adj : α → α → Prop} {G : Finset α} {m : α → α}
    (hm : IsMatch G adj m) :
    Colorable adj G (G.card - (cov G m).card / 2) := by
  obtain ⟨f, hlt, hf, _⟩ := match_coloring_with_singletons hm
  exact ⟨f, hlt, hf⟩

/-- **Gallai's 1963 Theorem**: If `G` is `k`-color-critical (`¬ Colorable adj G (k - 1)`,
`∀ v ∈ G, Colorable adj (G.erase v) (k - 1)`) and `G.card ≤ 2 * k - 2`, then `(G, adj)` is DISCONNECTED
(`2 ≤ (comps G adj).card`)! -/
theorem gallai_disconnected_complement {α : Type*} [DecidableEq α] {G : Finset α} {adj : α → α → Prop}
    (hadj_symm : ∀ x y, adj x y → adj y x)
    {k : ℕ} (hk : 1 ≤ k) (hcard : G.card ≤ 2 * k - 2)
    (hbad : ¬ Colorable adj G (k - 1))
    (hcrit : ∀ v ∈ G, Colorable adj (G.erase v) (k - 1)) :
    2 ≤ (comps G adj).card := by
  have hGne : G.Nonempty := by
    by_contra h
    have h0 : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    subst h0; exact hbad ⟨fun _ => 0, fun _ hx => (Finset.notMem_empty _ hx).elim,
      fun _ hx => (Finset.notMem_empty _ hx).elim⟩
  have hcol_k : Colorable adj G k := by
    obtain ⟨v0, hv0⟩ := hGne
    have h1 := hcrit v0 hv0
    have h2 : Colorable adj ({v0} : Finset α) 1 :=
      ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one,
        fun x hx y hy hxy _ => (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
    have hun : G.erase v0 ∪ {v0} = G := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases h : x = v0 <;> simp [h, hv0]
    have h3 := colorable_union h1 h2
    rw [hun] at h3
    exact colorable_of_le (by omega) h3
  let sCard (c : α → ℕ) : ℕ :=
    ((Finset.range k).filter fun j => (G.filter fun x => c x = j).card = 1).card
  have hex_s : ∃ s : ℕ, ∃ c : α → ℕ,
      (∀ x ∈ G, c x < k) ∧ (∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c x ≠ c y) ∧ sCard c = s := by
    obtain ⟨c, hlt, hc⟩ := hcol_k; exact ⟨sCard c, c, hlt, hc, rfl⟩
  let sMin := Nat.find hex_s
  obtain ⟨c, hclt, hc, hs_eq⟩ := Nat.find_spec hex_s
  have hs_min : ∀ c' : α → ℕ, (∀ x ∈ G, c' x < k) →
      (∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c' x ≠ c' y) → sMin ≤ sCard c' :=
    fun c' h1 h2 => Nat.find_min' hex_s ⟨c', h1, h2, rfl⟩
  let Cl (j : ℕ) : Finset α := G.filter fun x => c x = j
  have hCl_pos : ∀ j < k, 1 ≤ (Cl j).card := by
    intro j hjk
    by_contra h0
    have hnot : j ∉ G.image c := by
      intro hj; obtain ⟨x, hxG, hcx⟩ := Finset.mem_image.mp hj
      have hpos : 0 < (Cl j).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxG, hcx⟩⟩; omega
    have hsub : G.image c ⊆ (Finset.range k).erase j := fun i hi => by
      obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hi), Finset.mem_range.mpr (hclt x hxG)⟩
    have hle : (G.image c).card ≤ k - 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hjk), Finset.card_range] at h1
      exact h1
    exact hbad (colorable_of_le hle (colorable_card_classes hc))
  let J1 := (Finset.range k).filter fun j => (Cl j).card = 1
  let J2 := (Finset.range k).filter fun j => (Cl j).card = 2
  let J3 := (Finset.range k).filter fun j => 3 ≤ (Cl j).card
  let S := G.filter fun x => (Cl (c x)).card = 1
  let T := G.filter fun x => (Cl (c x)).card = 2
  let R := G.filter fun x => 3 ≤ (Cl (c x)).card
  have hJ_card : J1.card + J2.card + J3.card = k := by
    have hdisj12 : Disjoint J1 J2 := by rw [Finset.disjoint_left]; intro j h1 h2; simp [J1, J2] at h1 h2; omega
    have hdisj13 : Disjoint J1 J3 := by rw [Finset.disjoint_left]; intro j h1 h3; simp [J1, J3] at h1 h3; omega
    have hdisj23 : Disjoint J2 J3 := by rw [Finset.disjoint_left]; intro j h2 h3; simp [J2, J3] at h2 h3; omega
    have hun : J1 ∪ J2 ∪ J3 = Finset.range k := by
      ext j; simp only [J1, J2, J3, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hjk
        have hpos := hCl_pos j hjk
        by_cases h1 : (Cl j).card = 1; · exact Or.inl (Or.inl ⟨hjk, h1⟩)
        by_cases h2 : (Cl j).card = 2; · exact Or.inl (Or.inr ⟨hjk, h2⟩)
        exact Or.inr ⟨hjk, by omega⟩
    have := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12, Finset.card_range] at this
    exact this
  have hCl_disj : ∀ j1 j2, j1 ≠ j2 → Disjoint (Cl j1) (Cl j2) := fun j1 j2 hne => by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hS_card : S.card = J1.card := by
    have h1 : S = J1.biUnion Cl := by
      ext x; simp only [S, J1, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h1⟩; exact ⟨c x, ⟨hclt x hxG, h1⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc ∑ j ∈ J1, (Cl j).card = ∑ _j ∈ J1, 1 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = J1.card := by simp
  have hT_card : T.card = 2 * J2.card := by
    have h1 : T = J2.biUnion Cl := by
      ext x; simp only [T, J2, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h2⟩; exact ⟨c x, ⟨hclt x hxG, h2⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc ∑ j ∈ J2, (Cl j).card = ∑ _j ∈ J2, 2 := Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      _ = 2 * J2.card := by simp [mul_comm]
  have hR_ge : 3 * J3.card ≤ R.card := by
    have h1 : R = J3.biUnion Cl := by
      ext x; simp only [R, J3, Cl, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hxG, h3⟩; exact ⟨c x, ⟨hclt x hxG, h3⟩, hxG, rfl⟩
      · rintro ⟨j, ⟨_, hj⟩, hxG, rfl⟩; exact ⟨hxG, hj⟩
    rw [h1, Finset.card_biUnion (fun j1 _ j2 _ hne => hCl_disj j1 j2 hne)]
    calc 3 * J3.card = ∑ _j ∈ J3, 3 := by simp [mul_comm]
      _ ≤ ∑ j ∈ J3, (Cl j).card := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
  have hST_disj : Disjoint S T := by rw [Finset.disjoint_left]; intro x h1 h2; simp [S, T] at h1 h2; omega
  have hSR_disj : Disjoint S R := by rw [Finset.disjoint_left]; intro x h1 h3; simp [S, R] at h1 h3; omega
  have hTR_disj : Disjoint T R := by rw [Finset.disjoint_left]; intro x h2 h3; simp [T, R] at h2 h3; omega
  have hSTR_un : S ∪ T ∪ R = G := by
    ext x; simp only [S, T, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxG
      have hpos := hCl_pos (c x) (hclt x hxG)
      by_cases h1 : (Cl (c x)).card = 1; · exact Or.inl (Or.inl ⟨hxG, h1⟩)
      by_cases h2 : (Cl (c x)).card = 2; · exact Or.inl (Or.inr ⟨hxG, h2⟩)
      exact Or.inr ⟨hxG, by omega⟩
  have hG_sum : S.card + T.card + R.card = G.card := by
    rw [← hSTR_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSR_disj, hTR_disj⟩),
        Finset.card_union_of_disjoint hST_disj]
  have hS_ge2 : 2 ≤ S.card := by omega
  let H0 := S ∪ T
  have hH0_card : H0.card = S.card + T.card := Finset.card_union_of_disjoint hST_disj
  have hH0R_disj : Disjoint H0 R := Finset.disjoint_union_left.mpr ⟨hSR_disj, hTR_disj⟩
  have hH0R_un : H0 ∪ R = G := hSTR_un
  have hR_col : Colorable adj R J3.card := by
    have hsub : R.image c ⊆ J3 := by
      intro j hj; obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp hxR).1), (Finset.mem_filter.mp hxR).2⟩
    exact colorable_of_le (Finset.card_le_card hsub)
      (colorable_card_classes fun x hx y hy => hc x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
  have hT_partner : ∀ x ∈ T, ∃ y ∈ T, y ≠ x ∧ c y = c x ∧ adj x y := by
    intro x hxT
    obtain ⟨hxG, hc2⟩ := Finset.mem_filter.mp hxT
    have hxC : x ∈ Cl (c x) := Finset.mem_filter.mpr ⟨hxG, rfl⟩
    have her : ((Cl (c x)).erase x).card = 1 := by
      have := Finset.card_erase_add_one hxC; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((Cl (c x)).erase x).card)
    obtain ⟨hyx, hyC⟩ := Finset.mem_erase.mp hy
    obtain ⟨hyG, hcy⟩ := Finset.mem_filter.mp hyC
    have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hyG, by rw [hcy]; exact hc2⟩
    have hadj : adj x y := by
      by_contra hna; exact hc x hxG y hyG hyx.symm hna hcy.symm
    exact ⟨y, hyT, hyx, hcy, hadj⟩
  have hT_uniq : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, y ≠ x → c y = c x → z ≠ x → c z = c x → y = z := by
    intro x hxT y hyT z hzT hyx hcy hzx hcz
    obtain ⟨hxG, hc2⟩ := Finset.mem_filter.mp hxT
    have hxC : x ∈ Cl (c x) := Finset.mem_filter.mpr ⟨hxG, rfl⟩
    have hy_in : y ∈ (Cl (c x)).erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyT).1, hcy⟩⟩
    have hz_in : z ∈ (Cl (c x)).erase x := Finset.mem_erase.mpr ⟨hzx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzT).1, hcz⟩⟩
    have hcard_er : ((Cl (c x)).erase x).card + 1 = (Cl (c x)).card := Finset.card_erase_add_one hxC
    exact Finset.card_le_one.mp (by omega : ((Cl (c x)).erase x).card ≤ 1) y hy_in z hz_in
  let m0 : α → α := fun x => if h : x ∈ T then (hT_partner x h).choose else x
  have hm0 : IsMatch H0 adj m0 ∧ cov H0 m0 = T := by
    have hm0_spec : ∀ x (hx : x ∈ T), m0 x ∈ T ∧ m0 x ≠ x ∧ c (m0 x) = c x ∧ adj x (m0 x) := by
      intro x hx; dsimp only [m0]; rw [dif_pos hx]; exact (hT_partner x hx).choose_spec
    refine ⟨⟨fun x => ?_, fun x hx => ?_⟩, ?_⟩
    · by_cases hxT : x ∈ T
      · obtain ⟨hyT, hyx, hcy, _⟩ := hm0_spec x hxT
        obtain ⟨hzT, hzy, hcz, _⟩ := hm0_spec (m0 x) hyT
        exact hT_uniq (m0 x) hyT (m0 (m0 x)) hzT x hxT hzy hcz hyx.symm hcy.symm
      · simp [m0, hxT]
    · by_cases hxT : x ∈ T
      · obtain ⟨hyT, _, _, hadj⟩ := hm0_spec x hxT
        exact ⟨Finset.mem_union_right _ hxT, Finset.mem_union_right _ hyT, hadj⟩
      · simp [m0, hxT] at hx
    · ext x; simp only [cov, Finset.mem_filter, H0, Finset.mem_union]
      constructor
      · rintro ⟨_, hne⟩
        by_contra hxNT; simp [m0, hxNT] at hne
      · intro hxT; exact ⟨Or.inr hxT, (hm0_spec x hxT).2.1⟩
  have hm0_max : (cov H0 m0).card = maxCov H0 adj := by
    apply le_antisymm (le_maxCov hm0.1)
    obtain ⟨m1, hm1, hm1c⟩ := exists_maxMatch H0 adj
    rw [← hm1c]
    by_contra hlt
    have hev0 := cov_card_even hm0.1
    have hev1 := cov_card_even hm1
    have hge2 : (cov H0 m0).card + 2 ≤ (cov H0 m1).card := by
      rcases hev0 with ⟨r0, hr0⟩; rcases hev1 with ⟨r1, hr1⟩; omega
    have hcol_G := colorable_union (colorable_of_match hm1) hR_col
    rw [hH0R_un] at hcol_G
    have hcov_le : (cov H0 m1).card ≤ H0.card := Finset.card_filter_le _ _
    rw [hm0.2] at hge2
    exact hbad (colorable_of_le (by omega) hcol_G)
  obtain ⟨⟨hDH0, hAH0, hCH0, hDA, hDC, hAC, hDAC_un⟩, hDC_sep, hK_fc, hC_perf, hmc_eq, htight⟩ :=
    gallai_edmonds (G := H0) hadj_symm
  let D := geD H0 adj; let A := geA H0 adj; let C := geC H0 adj
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := D) hadj_symm
  -- Key Step 1: NO adj-edges between D and R!
  have hDR_sep : ∀ z ∈ D, ∀ w ∈ R, ¬ adj z w := by
    intro z hzD w hwR hzw
    obtain ⟨hzH0, mz, hmz, hmzc, hmzz⟩ := Finset.mem_filter.mp hzD
    have hmz_cov_eq : (cov H0 mz).card = T.card := by rw [hmzc, ← hm0_max, hm0.2]
    have hmz' : IsMatch (H0.erase z) adj mz :=
      ⟨hmz.1, fun x hx => by
        obtain ⟨h1, h2, h3⟩ := hmz.2 x hx
        have hxz : x ≠ z := fun h => hx (h ▸ hmzz)
        have hmxz : mz x ≠ z := fun h => hxz (by have := congrArg mz h; rwa [hmz.1, hmzz] at this)
        exact ⟨Finset.mem_erase.mpr ⟨hxz, h1⟩, Finset.mem_erase.mpr ⟨hmxz, h2⟩, h3⟩⟩
    have hcov_er : cov (H0.erase z) mz = cov H0 mz := by
      ext x; simp only [cov, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun he => h2 (he ▸ hmzz), h1⟩, h2⟩⟩
    obtain ⟨fH, hfH_lt, hfH, hsH⟩ := match_coloring_with_singletons hmz'
    have hH0_er_card : (H0.erase z).card + 1 = H0.card := Finset.card_erase_add_one hzH0
    let tH := (H0.erase z).card - (cov (H0.erase z) mz).card / 2
    have htH_eq : tH + J3.card + 1 = k := by
      dsimp only [tH]; rw [hcov_er, hmz_cov_eq]; omega
    let eJ3 : J3 ≃ Fin J3.card := Fintype.equivFinOfCardEq (Fintype.card_coe J3)
    let c' : α → ℕ := fun x =>
      if x ∈ H0.erase z then fH x
      else if hxR : x ∈ R.erase w then
        tH + (eJ3 ⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩).1
      else tH + J3.card
    have hc'_lt : ∀ x ∈ G, c' x < k := by
      intro x _; dsimp only [c']
      by_cases hxH : x ∈ H0.erase z
      · rw [if_pos hxH]; have := hfH_lt x hxH; dsimp only [tH] at htH_eq; omega
      · rw [if_neg hxH]
        by_cases hxR : x ∈ R.erase w
        · rw [dif_pos hxR]; exact Nat.add_lt_of_lt_sub' (by
            have := (eJ3 ⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩).2; omega)
        · rw [dif_neg hxR]; omega
    have hc'_prop : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → ¬ adj x y → c' x ≠ c' y := by
      intro x hxG y hyG hxy hna heq; dsimp only [c'] at heq
      by_cases hxH : x ∈ H0.erase z <;> by_cases hyH : y ∈ H0.erase z
      · rw [if_pos hxH, if_pos hyH] at heq; exact hfH x hxH y hyH hxy hna heq
      · rw [if_pos hxH, if_neg hyH] at heq
        have hlt_x := hfH_lt x hxH; dsimp only [tH] at heq
        by_cases hyR : y ∈ R.erase w
        · rw [dif_pos hyR] at heq; omega
        · rw [dif_neg hyR] at heq; omega
      · rw [if_neg hxH, if_pos hyH] at heq
        have hlt_y := hfH_lt y hyH; dsimp only [tH] at heq
        by_cases hxR : x ∈ R.erase w
        · rw [dif_pos hxR] at heq; omega
        · rw [dif_neg hxR] at heq; omega
      · rw [if_neg hxH, if_neg hyH] at heq
        by_cases hxR : x ∈ R.erase w <;> by_cases hyR : y ∈ R.erase w
        · rw [dif_pos hxR, dif_pos hyR] at heq
          have hcx3 : c x ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩
          have hcy3 : c y ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).2⟩
          have hval : (eJ3 ⟨c x, hcx3⟩).1 = (eJ3 ⟨c y, hcy3⟩).1 := by omega
          exact hc x hxG y hyG hxy hna (congrArg Subtype.val (eJ3.injective (Fin.ext hval)))
        · rw [dif_pos hxR, dif_neg hyR] at heq
          have hcx3 : c x ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩
          have := (eJ3 ⟨c x, hcx3⟩).2; omega
        · rw [dif_neg hxR, dif_pos hyR] at heq
          have hcy3 : c y ∈ J3 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt y (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).1),
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyR)).2⟩
          have := (eJ3 ⟨c y, hcy3⟩).2; omega
        · have hxz_or_w : x = z ∨ x = w := by
            rw [← hH0R_un] at hxG
            rcases Finset.mem_union.mp hxG with hx0 | hx1
            · left; by_contra hne; exact hxH (Finset.mem_erase.mpr ⟨hne, hx0⟩)
            · right; by_contra hne; exact hxR (Finset.mem_erase.mpr ⟨hne, hx1⟩)
          have hyz_or_w : y = z ∨ y = w := by
            rw [← hH0R_un] at hyG
            rcases Finset.mem_union.mp hyG with hy0 | hy1
            · left; by_contra hne; exact hyH (Finset.mem_erase.mpr ⟨hne, hy0⟩)
            · right; by_contra hne; exact hyR (Finset.mem_erase.mpr ⟨hne, hy1⟩)
          rcases hxz_or_w with hxz | hxw <;> rcases hyz_or_w with hyz | hyw
          · exact hxy (hxz.trans hyz.symm)
          · rw [hxz, hyw] at hna; exact hna hzw
          · rw [hxw, hyz] at hna; exact hna (hadj_symm z w hzw)
          · exact hxy (hxw.trans hyw.symm)
    have hs_c' : sCard c' ≤ S.card - 1 := by
      have hsub : ((Finset.range k).filter fun j => (G.filter fun x => c' x = j).card = 1) ⊆
          (Finset.range tH).filter fun j => ((H0.erase z).filter fun x => fH x = j).card = 1 := by
        intro j hj
        obtain ⟨hjR, hj1⟩ := Finset.mem_filter.mp hj
        have hjk : j < k := Finset.mem_range.mp hjR
        by_cases hjlt : j < tH
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, ?_⟩
          have hfeq : (H0.erase z).filter (fun x => fH x = j) = G.filter (fun x => c' x = j) := by
            ext x; simp only [Finset.mem_filter, c']
            constructor
            · rintro ⟨hxH, hfx⟩
              exact ⟨hH0R_un ▸ Finset.mem_union_left _ (Finset.mem_of_mem_erase hxH), by rw [if_pos hxH]; exact hfx⟩
            · rintro ⟨_, hcx⟩
              have hxH : x ∈ H0.erase z := by
                by_contra hnot; rw [if_neg hnot] at hcx
                by_cases hxR : x ∈ R.erase w
                · rw [dif_pos hxR] at hcx; omega
                · rw [dif_neg hxR] at hcx; omega
              rw [if_pos hxH] at hcx; exact ⟨hxH, hcx⟩
          rw [hfeq]; exact hj1
        · exfalso
          by_cases hjmid : j < tH + J3.card
          · let idx : Fin J3.card := ⟨j - tH, by omega⟩
            let j3 : ℕ := (eJ3.symm idx).1
            have hj3_mem : j3 ∈ J3 := (eJ3.symm idx).2
            have hj3_ge3 : 3 ≤ (Cl j3).card := (Finset.mem_filter.mp hj3_mem).2
            have hsub_cl : (Cl j3).erase w ⊆ G.filter fun x => c' x = j := by
              intro x hx
              obtain ⟨hxw, hxC⟩ := Finset.mem_erase.mp hx
              obtain ⟨hxG, hcx⟩ := Finset.mem_filter.mp hxC
              have hxR : x ∈ R.erase w := Finset.mem_erase.mpr ⟨hxw, Finset.mem_filter.mpr ⟨hxG, by rw [hcx]; exact hj3_ge3⟩⟩
              have hxNH : x ∉ H0.erase z := fun h => Finset.disjoint_left.mp hH0R_disj (Finset.mem_of_mem_erase h) (Finset.mem_of_mem_erase hxR)
              refine Finset.mem_filter.mpr ⟨hxG, ?_⟩
              dsimp only [c']; rw [if_neg hxNH, dif_pos hxR]
              have heq_sub : (⟨c x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hclt x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).1),
                  (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxR)).2⟩⟩ : J3) = eJ3.symm idx := Subtype.ext hcx
              have hval : (eJ3 ⟨c x, _⟩).1 = idx.1 := congrArg Fin.val (by rw [heq_sub, Equiv.apply_symm_apply])
              rw [hval]; dsimp only [idx]; omega
            have hge2 : 2 ≤ ((Cl j3).erase w).card := by
              by_cases hwC : w ∈ Cl j3
              · have := Finset.card_erase_add_one hwC; omega
              · rw [Finset.erase_eq_of_notMem hwC]; omega
            have := Finset.card_le_card hsub_cl; omega
          · have hzw_ne : z ≠ w := fun h => Finset.disjoint_left.mp hH0R_disj hzH0 (h ▸ hwR)
            have hjtop : j = tH + J3.card := by omega
            have hz_in : z ∈ G.filter fun x => c' x = j := by
              refine Finset.mem_filter.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ hzH0, ?_⟩
              have hzNH : z ∉ H0.erase z := Finset.notMem_erase z H0
              have hzNR : z ∉ R.erase w := fun h => Finset.disjoint_left.mp hH0R_disj hzH0 (Finset.mem_of_mem_erase h)
              dsimp only [c']; rw [if_neg hzNH, dif_neg hzNR, hjtop]
            have hw_in : w ∈ G.filter fun x => c' x = j := by
              refine Finset.mem_filter.mpr ⟨hH0R_un ▸ Finset.mem_union_right _ hwR, ?_⟩
              have hwNH : w ∉ H0.erase z := fun h => Finset.disjoint_left.mp hH0R_disj (Finset.mem_of_mem_erase h) hwR
              have hwNR : w ∉ R.erase w := Finset.notMem_erase w R
              dsimp only [c']; rw [if_neg hwNH, dif_neg hwNR, hjtop]
            have := Finset.one_lt_card.mpr ⟨z, hz_in, w, hw_in, hzw_ne⟩; omega
      have h1 := Finset.card_le_card hsub
      have hsH' : ((Finset.range tH).filter fun j => ((H0.erase z).filter fun x => fH x = j).card = 1).card ≤
          (H0.erase z).card - T.card := by
        dsimp only [tH]; rw [← hmz_cov_eq, ← hcov_er]; exact hsH
      dsimp only [sCard]
      omega
    have hmin_le := hs_min c' hc'_lt hc'_prop
    have hsMin_eq : sMin = S.card := by
      dsimp only [sMin]; rw [← hs_eq, hS_card]
    omega
  -- Key Step 2: Chromatic lower bound on every K ∈ comps D adj!
  have hK_chi : ∀ K ∈ comps D adj, ∀ t, Colorable adj K t → K.card / 2 + 1 ≤ t := by
    intro K hK t hcolK
    obtain ⟨hKD, ⟨z, hzK⟩, _⟩ := hcp1 K hK
    have hzD : z ∈ D := hKD hzK
    obtain ⟨hzH0, mz, hmz, hmzc, hmzz⟩ := Finset.mem_filter.mp hzD
    have hmz_cov_eq : (cov H0 mz).card = T.card := by rw [hmzc, ← hm0_max, hm0.2]
    have hmzK : ∀ x ∈ K, mz x ∈ K := (htight mz hmz hmzc).2 K hK z hzK hmzz
    have hmz_out : IsMatch (H0 \ K) adj (fun x => if x ∈ H0 \ K then mz x else x) := by
      have hout_cl : ∀ x ∈ H0 \ K, mz x ∈ H0 \ K := by
        intro x hx
        obtain ⟨hxH0, hxNK⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_, fun hmxK => hxNK (by rw [← hmz.1 x]; exact hmzK (mz x) hmxK)⟩
        by_cases h : mz x = x
        · rw [h]; exact hxH0
        · exact (hmz.2 x h).2.1
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only
        by_cases h : x ∈ H0 \ K
        · rw [if_pos h, if_pos (hout_cl x h), hmz.1]
        · rw [if_neg h, if_neg h]
      · dsimp only at hx ⊢
        by_cases h : x ∈ H0 \ K
        · rw [if_pos h] at hx ⊢; exact ⟨h, hout_cl x h, (hmz.2 x hx).2.2⟩
        · rw [if_neg h] at hx; exact (hx rfl).elim
    have hcov_split : (cov H0 mz).card = (K.filter fun x => mz x ≠ x).card +
        (cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x)).card := by
      have h1 : cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x) = (H0 \ K).filter fun x => mz x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx] at h⟩, fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx]⟩⟩
      rw [h1, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
      congr 1; ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      have hKH0 : K ⊆ H0 := hKD.trans hDH0
      constructor
      · rintro ⟨hxH0, hne⟩
        by_cases hxK : x ∈ K; exact Or.inl ⟨hxK, hne⟩; exact Or.inr ⟨⟨hxH0, hxK⟩, hne⟩
      · rintro (⟨hxK, hne⟩ | ⟨⟨hxH0, _⟩, hne⟩); exact ⟨hKH0 hxK, hne⟩; exact ⟨hxH0, hne⟩
    have hK_cov_le : (K.filter fun x => mz x ≠ x).card ≤ K.card - 1 := by
      have hsub : K.filter (fun x => mz x ≠ x) ⊆ K.erase z := fun x hx =>
        Finset.mem_erase.mpr ⟨fun he => (Finset.mem_filter.mp hx).2 (he ▸ hmzz), (Finset.mem_filter.mp hx).1⟩
      have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hzK; omega
    have hcol_all := colorable_union hcolK (colorable_union (colorable_of_match hmz_out) hR_col)
    have hun_all : K ∪ ((H0 \ K) ∪ R) = G := by
      rw [← Finset.union_assoc, Finset.union_sdiff_of_subset (hKD.trans hDH0), hH0R_un]
    rw [hun_all] at hcol_all
    by_contra hlt
    have hKH0_card : (H0 \ K).card + K.card = H0.card := Finset.card_sdiff_add_card_eq_card (hKD.trans hDH0)
    have hoddK := (hK_fc K hK).2
    have hcov_out_le : (cov (H0 \ K) (fun x => if x ∈ H0 \ K then mz x else x)).card ≤ (H0 \ K).card :=
      Finset.card_filter_le _ _
    have hcov_out_ev := cov_card_even hmz_out
    rcases hoddK with ⟨s, hs⟩; rcases hcov_out_ev with ⟨r0, hr0⟩
    exact hbad (colorable_of_le (by omega) hcol_all)
  -- Key Step 3: Chromatic lower bound on `C ∪ R`!
  have hCR_chi : ∀ t, Colorable adj (C ∪ R) t → C.card / 2 + J3.card ≤ t := by
    intro t hcolCR
    have hm0C : ∀ x ∈ C, m0 x ∈ C ∧ m0 x ≠ x := (htight m0 hm0.1 hm0_max).1
    have hm0_out : IsMatch (H0 \ C) adj (fun x => if x ∈ H0 \ C then m0 x else x) := by
      have hout_cl : ∀ x ∈ H0 \ C, m0 x ∈ H0 \ C := by
        intro x hx
        obtain ⟨hxH0, hxNC⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_, fun hmxC => hxNC (by rw [← hm0.1.1 x]; exact (hm0C (m0 x) hmxC).1)⟩
        by_cases h : m0 x = x
        · rw [h]; exact hxH0
        · exact (hm0.1.2 x h).2.1
      refine ⟨fun x => ?_, fun x hx => ?_⟩
      · dsimp only
        by_cases h : x ∈ H0 \ C
        · rw [if_pos h, if_pos (hout_cl x h), hm0.1.1]
        · rw [if_neg h, if_neg h]
      · dsimp only at hx ⊢
        by_cases h : x ∈ H0 \ C
        · rw [if_pos h] at hx ⊢; exact ⟨h, hout_cl x h, (hm0.1.2 x hx).2.2⟩
        · rw [if_neg h] at hx; exact (hx rfl).elim
    have hcov_split : (cov H0 m0).card = C.card + (cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x)).card := by
      have h1 : cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x) = (H0 \ C).filter fun x => m0 x ≠ x := by
        ext x; simp only [cov, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx] at h⟩, fun ⟨hx, h⟩ => ⟨hx, by rwa [if_pos hx]⟩⟩
      have h2 : (C.filter fun x => m0 x ≠ x).card = C.card := by
        congr 1; ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact fun hx => (hm0C x hx).2
      rw [h1, ← h2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
      congr 1; ext x; simp only [cov, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxH0, hne⟩
        by_cases hxC : x ∈ C; exact Or.inl ⟨hxC, hne⟩; exact Or.inr ⟨⟨hxH0, hxC⟩, hne⟩
      · rintro (⟨hxC, hne⟩ | ⟨⟨hxH0, _⟩, hne⟩); exact ⟨hCH0 hxC, hne⟩; exact ⟨hxH0, hne⟩
    have hcol_all := colorable_union hcolCR (colorable_of_match hm0_out)
    have hun_all : (C ∪ R) ∪ (H0 \ C) = G := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, ← hH0R_un]
      by_cases hxC : x ∈ C
      · simp [hxC, hCH0 hxC]
      · simp [hxC]; tauto
    rw [hun_all] at hcol_all
    by_contra hlt
    have hCH0_card : (H0 \ C).card + C.card = H0.card := Finset.card_sdiff_add_card_eq_card hCH0
    have hevC := hC_perf.2
    have hcov_out_le : (cov (H0 \ C) (fun x => if x ∈ H0 \ C then m0 x else x)).card ≤ (H0 \ C).card :=
      Finset.card_filter_le _ _
    rcases hevC with ⟨rC, hrC⟩
    rw [hm0.2] at hcov_split
    exact hbad (colorable_of_le (by omega) hcol_all)
  -- Key Step 4: Join chromatic lower bound on `G \ A` gives `∀ t, Colorable adj (G \ A) t → k ≤ t`!
  have hGA_chi : ∀ t, Colorable adj (G \ A) t → k ≤ t := by
    intro t ⟨f, hflt, hf⟩
    have hK_sub : ∀ K ∈ comps D adj, K ⊆ G \ A := fun K hK x hx =>
      Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ (hDH0 ((hcp1 K hK).1 hx)),
        fun hxA => Finset.disjoint_left.mp hDA ((hcp1 K hK).1 hx) hxA⟩
    have hCR_sub : C ∪ R ⊆ G \ A := fun x hx => by
      rcases Finset.mem_union.mp hx with hxC | hxR
      · exact Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_left _ (hCH0 hxC),
          fun hxA => Finset.disjoint_left.mp hAC hxA hxC⟩
      · exact Finset.mem_sdiff.mpr ⟨hH0R_un ▸ Finset.mem_union_right _ hxR,
          fun hxA => Finset.disjoint_left.mp hH0R_disj (hAH0 hxA) hxR⟩
    have himg_K_disj : ∀ K1 ∈ comps D adj, ∀ K2 ∈ comps D adj, K1 ≠ K2 → Disjoint (K1.image f) (K2.image f) := by
      intro K1 hK1 K2 hK2 hne
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 K1 hK1 K2 hK2 hne) hx1 (h ▸ hy2)
      have hna : ¬ adj x y :=
        (hcp1 K1 hK1).2.2 x hx1 y (Finset.mem_sdiff.mpr ⟨(hcp1 K2 hK2).1 hy2,
          fun hy1 => Finset.disjoint_left.mp (hcp2 K1 hK1 K2 hK2 hne) hy1 hy2⟩)
      exact hf x (hK_sub K1 hK1 hx1) y (hK_sub K2 hK2 hy2) hxy hna hfy.symm
    have himg_K_CR_disj : ∀ K ∈ comps D adj, Disjoint (K.image f) ((C ∪ R).image f) := by
      intro K hK
      rw [Finset.disjoint_left]
      intro col hc1 hc2
      obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hyCR, hfy⟩ := Finset.mem_image.mp hc2
      have hxD : x ∈ D := (hcp1 K hK).1 hxK
      rcases Finset.mem_union.mp hyCR with hyC | hyR
      · have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hDC hxD (h ▸ hyC)
        exact hf x (hK_sub K hK hxK) y (hCR_sub hyCR) hxy (hDC_sep x hxD y hyC) hfy.symm
      · have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hH0R_disj (hDH0 hxD) (h ▸ hyR)
        exact hf x (hK_sub K hK hxK) y (hCR_sub hyCR) hxy (hDR_sep x hxD y hyR) hfy.symm
    have hdisj_union : Disjoint ((comps D adj).biUnion fun K => K.image f) ((C ∪ R).image f) := by
      rw [Finset.disjoint_biUnion_left]; exact himg_K_CR_disj
    have hall_sub : ((comps D adj).biUnion fun K => K.image f) ∪ (C ∪ R).image f ⊆ Finset.range t := by
      intro col hcol
      rcases Finset.mem_union.mp hcol with h1 | h2
      · obtain ⟨K, hK, hcolK⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hcolK
        exact Finset.mem_range.mpr (hflt x (hK_sub K hK hxK))
      · obtain ⟨x, hxCR, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_range.mpr (hflt x (hCR_sub hxCR))
    have hcard_le : (∑ K ∈ comps D adj, (K.image f).card) + ((C ∪ R).image f).card ≤ t := by
      rw [← Finset.card_biUnion himg_K_disj, ← Finset.card_union_of_disjoint hdisj_union]
      exact (Finset.card_le_card hall_sub).trans (by simp)
    have hK_ge : ∀ K ∈ comps D adj, K.card / 2 + 1 ≤ (K.image f).card := fun K hK =>
      hK_chi K hK _ (colorable_card_classes fun x hx y hy => hf x (hK_sub K hK hx) y (hK_sub K hK hy))
    have hCR_ge : C.card / 2 + J3.card ≤ ((C ∪ R).image f).card :=
      hCR_chi _ (colorable_card_classes fun x hx y hy => hf x (hCR_sub hx) y (hCR_sub hy))
    have hsum_K : 2 * (∑ K ∈ comps D adj, (K.card / 2 + 1)) = D.card + (comps D adj).card := by
      rw [Finset.mul_sum]
      have hterm : ∀ K ∈ comps D adj, 2 * (K.card / 2 + 1) = K.card + 1 := fun K hK => by
        obtain ⟨s, hs⟩ := (hK_fc K hK).2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hcp4, Finset.sum_const, smul_eq_mul, mul_one]
    have hDAC_card : D.card + A.card + C.card = H0.card := by
      rw [← hDAC_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
          Finset.card_union_of_disjoint hDA]
    have hsum_le := Finset.sum_le_sum hK_ge
    have hevC := hC_perf.2; rcases hevC with ⟨rC, hrC⟩
    have hmc_T : T.card + (comps D adj).card = D.card + C.card + 2 * A.card := by
      rw [← hm0.2, hm0_max]; exact hmc_eq
    omega
  -- Key Step 5: A MUST be empty!
  have hA_empty : A = ∅ := by
    by_contra hAne
    obtain ⟨a, haA⟩ := Finset.nonempty_iff_ne_empty.mpr hAne
    have haG : a ∈ G := hH0R_un ▸ Finset.mem_union_left _ (hAH0 haA)
    have hsub : G \ A ⊆ G.erase a := fun x hx =>
      Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp hx).2 (he ▸ haA), (Finset.mem_sdiff.mp hx).1⟩
    have hle := hGA_chi (k - 1) (colorable_mono hsub (hcrit a haG))
    omega
  have hDAC_card : D.card + A.card + C.card = H0.card := by
    rw [← hDAC_un, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDC, hAC⟩),
        Finset.card_union_of_disjoint hDA]
  have hmc_T : T.card + (comps D adj).card = D.card + C.card + 2 * A.card := by
    rw [← hm0.2, hm0_max]; exact hmc_eq
  have hcomps_ge2 : 2 ≤ (comps D adj).card := by rw [hA_empty, Finset.card_empty] at hDAC_card hmc_T; omega
  have hD_sep_G : ∀ x ∈ D, ∀ y ∈ G \ D, ¬ adj x y := by
    intro x hxD y hy
    obtain ⟨hyG, hyND⟩ := Finset.mem_sdiff.mp hy
    rw [← hH0R_un] at hyG
    rcases Finset.mem_union.mp hyG with hyH0 | hyR
    · have hDC_un : D ∪ C = H0 := by
        have h1 : D ∪ A ∪ C = H0 := hDAC_un
        rw [hA_empty, Finset.union_empty] at h1
        exact h1
      rw [← hDC_un] at hyH0
      exact hDC_sep x hxD y ((Finset.mem_union.mp hyH0).resolve_left hyND)
    · exact hDR_sep x hxD y hyR
  have hsub_comps : comps D adj ⊆ comps G adj := by
    intro K hK
    obtain ⟨r, hrD, rfl⟩ := Finset.mem_image.mp hK
    have hrG : r ∈ G := hH0R_un ▸ Finset.mem_union_left _ (hDH0 hrD)
    have heq : compOf G adj r = compOf D adj r := by
      have hreach_eq : ∀ s, reachAdj G adj {r} s ⊆ D := by
        intro s
        induction s with
        | zero => exact Finset.singleton_subset_iff.mpr hrD
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact ih h1
          · obtain ⟨huG, v, hv, huv⟩ := Finset.mem_filter.mp h2
            by_contra huND
            exact hD_sep_G v (ih hv) u (Finset.mem_sdiff.mpr ⟨huG, huND⟩) (hadj_symm u v huv)
      have hstep_DG : ∀ s, reachAdj D adj {r} s ⊆ reachAdj G adj {r} s := by
        intro s
        induction s with
        | zero => exact Subset.rfl
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ (ih h1)
          · obtain ⟨huD, v, hv, huv⟩ := Finset.mem_filter.mp h2
            exact reachAdj_step_mem (hH0R_un ▸ Finset.mem_union_left _ (hDH0 huD)) (ih hv) huv
      have hstep_GD : ∀ s, reachAdj G adj {r} s ⊆ reachAdj D adj {r} s := by
        intro s
        induction s with
        | zero => exact Subset.rfl
        | succ s ih =>
          intro u hu
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact Finset.mem_union_left _ (ih h1)
          · obtain ⟨huG, v, hv, huv⟩ := Finset.mem_filter.mp h2
            have huD : u ∈ D := hreach_eq (s + 1) (reachAdj_step_mem huG hv huv)
            exact reachAdj_step_mem huD (ih hv) huv
      have hDG_card : D.card ≤ G.card := Finset.card_le_card (hDH0.trans (hH0R_un ▸ Finset.subset_union_left))
      have hfixD : ∀ t, reachAdj D adj {r} (D.card + t) = compOf D adj r := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          have h0 : reachAdj D adj {r} (D.card + (t + 1)) =
              reachAdj D adj {r} (D.card + t) ∪ D.filter fun u => ∃ v ∈ reachAdj D adj {r} (D.card + t), adj u v := rfl
          rw [h0, ih]; exact reachAdj_fixpoint (Finset.singleton_subset_iff.mpr hrD)
      have hGeq : G.card = D.card + (G.card - D.card) := by omega
      apply Finset.Subset.antisymm
      · intro u hu; have := hstep_GD G.card hu; rwa [hGeq, hfixD] at this
      · intro u hu; exact reachAdj_mono G adj {r} hDG_card (hstep_DG D.card hu)
    rw [← heq]; exact Finset.mem_image_of_mem (compOf G adj) hrG
  exact hcomps_ge2.trans (Finset.card_le_card hsub_comps)

end GallaiTheorem

section LinearSpaceS0

/-- Linear-space ordered-pair budget: `∑_{a ∈ S0} |a| * (|a| - 1) ≤ n * (n - 1)`. -/
lemma linear_space_pair_sum {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1) :
    ∑ a ∈ S0, a.card * (a.card - 1) ≤ n * (n - 1) := by
  have hdisj : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → Disjoint a.offDiag b.offDiag := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hp1a, hp2a, hpne⟩ := Finset.mem_offDiag.mp hpa
    obtain ⟨hp1b, hp2b, _⟩ := Finset.mem_offDiag.mp hpb
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨p.1, Finset.mem_inter.mpr ⟨hp1a, hp1b⟩, p.2, Finset.mem_inter.mpr ⟨hp2a, hp2b⟩, hpne⟩
    have := hlin a ha b hb hab; omega
  have hsub : S0.biUnion Finset.offDiag ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro p hp; obtain ⟨_, _, hpa⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_offDiag.mp hpa).2.2⟩
  have hcard1 : (S0.biUnion Finset.offDiag).card = ∑ a ∈ S0, a.card * (a.card - 1) := by
    rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hcard2 : ((Finset.univ : Finset (Fin n)).offDiag).card = n * (n - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
  rw [← hcard1, ← hcard2]; exact Finset.card_le_card hsub

/-- Linear-space point-degree budget: blocks through `x` partition disjoint subsets outside `{x}`. -/
lemma linear_space_pt_deg_sum {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card) (x : Fin n) :
    ∑ a ∈ S0.filter (x ∈ ·), (a.card - 1) ≤ n - 1 ∧
    2 * (S0.filter (x ∈ ·)).card ≤ n - 1 := by
  let Fx := S0.filter (x ∈ ·)
  have hdisj : ∀ a ∈ Fx, ∀ b ∈ Fx, a ≠ b → Disjoint (a.erase x) (b.erase x) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro y hya hyb
    obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
    obtain ⟨_, hyb'⟩ := Finset.mem_erase.mp hyb
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩,
        y, Finset.mem_inter.mpr ⟨hya', hyb'⟩, hyx.symm⟩
    have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab; omega
  have hsub : Fx.biUnion (fun a => a.erase x) ⊆ (Finset.univ : Finset (Fin n)).erase x := by
    intro y hy; obtain ⟨_, _, hya⟩ := Finset.mem_biUnion.mp hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hya).1, Finset.mem_univ y⟩
  have h1 : (Fx.biUnion fun a => a.erase x).card = ∑ a ∈ Fx, (a.card - 1) := by
    rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2
  have h2 : ((Finset.univ : Finset (Fin n)).erase x).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ a ∈ Fx, (a.card - 1) ≤ n - 1 := by rw [← h1, ← h2]; exact Finset.card_le_card hsub
  have hge2 : 2 * Fx.card ≤ ∑ a ∈ Fx, (a.card - 1) := by
    calc 2 * Fx.card = ∑ _a ∈ Fx, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ Fx, (a.card - 1) := Finset.sum_le_sum fun a ha => by
        have := hge3 a (Finset.mem_filter.mp ha).1; omega
  exact ⟨hsum, hge2.trans hsum⟩

/-- Exact degree identity in a linear space: `dg S0 u = ∑ x ∈ u, (d_{S0}(x) - 1)`. -/
lemma linear_space_block_deg_eq_pt_sum {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    {u : Finset (Fin n)} (hu : u ∈ S0) :
    ((S0.erase u).filter fun a => (u ∩ a).Nonempty).card =
      ∑ x ∈ u, ((S0.filter (x ∈ ·)).card - 1) := by
  have hdisj : ∀ x ∈ u, ∀ y ∈ u, x ≠ y →
      Disjoint ((S0.erase u).filter (x ∈ ·)) ((S0.erase u).filter (y ∈ ·)) := by
    intro x hxu y hyu hxy
    rw [Finset.disjoint_left]; intro a hax hay
    obtain ⟨hau, hxa⟩ := Finset.mem_filter.mp hax
    obtain ⟨_, hya⟩ := Finset.mem_filter.mp hay
    obtain ⟨hane, haS0⟩ := Finset.mem_erase.mp hau
    have h2 : 2 ≤ (u ∩ a).card :=
      Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, hxa⟩, y, Finset.mem_inter.mpr ⟨hyu, hya⟩, hxy⟩
    have := hlin u hu a haS0 hane.symm; omega
  have hun : (S0.erase u).filter (fun a => (u ∩ a).Nonempty) = u.biUnion fun x => (S0.erase u).filter (x ∈ ·) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hau, x, hx⟩
      obtain ⟨hxu, hxa⟩ := Finset.mem_inter.mp hx
      exact ⟨x, hxu, hau, hxa⟩
    · rintro ⟨x, hxu, hau, hxa⟩
      exact ⟨hau, x, Finset.mem_inter.mpr ⟨hxu, hxa⟩⟩
  rw [hun, Finset.card_biUnion (fun x hx y hy hxy => hdisj x hx y hy hxy)]
  refine Finset.sum_congr rfl fun x hxu => ?_
  have heq : (S0.erase u).filter (x ∈ ·) = (S0.filter (x ∈ ·)).erase u := by
    ext a; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hxu⟩)]

/-- Linear-space degree bound by block size: `dg S0 u ≤ u.card * ((n - u.card) / 2)`. -/
lemma linear_space_block_deg_le_half {n : ℕ} {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card) {u : Finset (Fin n)} (hu : u ∈ S0) :
    ((S0.erase u).filter fun a => (u ∩ a).Nonempty).card ≤ u.card * ((n - u.card) / 2) := by
  rw [linear_space_block_deg_eq_pt_sum hlin hu]
  calc ∑ x ∈ u, ((S0.filter (x ∈ ·)).card - 1)
      ≤ ∑ _x ∈ u, ((n - u.card) / 2) := by
        refine Finset.sum_le_sum fun x hxu => ?_
        let Fx := (S0.erase u).filter (x ∈ ·)
        have hFx_card : Fx.card = (S0.filter (x ∈ ·)).card - 1 := by
          have heq : Fx = (S0.filter (x ∈ ·)).erase u := by
            ext a; simp only [Fx, Finset.mem_filter, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hxu⟩)]
        rw [← hFx_card]
        have hdisj : ∀ a ∈ Fx, ∀ b ∈ Fx, a ≠ b → Disjoint (a.erase x) (b.erase x) := by
          intro a ha b hb hab
          rw [Finset.disjoint_left]; intro y hya hyb
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          obtain ⟨_, hyb'⟩ := Finset.mem_erase.mp hyb
          have h2 : 2 ≤ (a ∩ b).card :=
            Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩,
              y, Finset.mem_inter.mpr ⟨hya', hyb'⟩, hyx.symm⟩
          have := hlin a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
            b (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1) hab; omega
        have hsub : Fx.biUnion (fun a => a.erase x) ⊆ (Finset.univ : Finset (Fin n)) \ u := by
          intro y hy
          obtain ⟨a, haFx, hya⟩ := Finset.mem_biUnion.mp hy
          obtain ⟨hyx, hya'⟩ := Finset.mem_erase.mp hya
          obtain ⟨hau, hxa⟩ := Finset.mem_filter.mp haFx
          obtain ⟨hane, haS0⟩ := Finset.mem_erase.mp hau
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyu => ?_⟩
          have h2 : 2 ≤ (u ∩ a).card :=
            Finset.one_lt_card.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, hxa⟩, y, Finset.mem_inter.mpr ⟨hyu, hya'⟩, hyx.symm⟩
          have := hlin u hu a haS0 hane.symm; omega
        have h1 : 2 * Fx.card ≤ (Fx.biUnion fun a => a.erase x).card := by
          rw [Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)]
          calc 2 * Fx.card = ∑ _a ∈ Fx, 2 := by simp [mul_comm]
            _ ≤ ∑ a ∈ Fx, (a.erase x).card := Finset.sum_le_sum fun a ha => by
              have h3 := hge3 a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2]; omega
        have h2 : ((Finset.univ : Finset (Fin n)) \ u).card = n - u.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ u), Finset.card_univ, Fintype.card_fin]
        have := Finset.card_le_card hsub; omega
    _ = u.card * ((n - u.card) / 2) := by simp

/-- If `p ∉ u` and `u` meets EVERY block of `T` (all passing through `p`) in a linear space, then `T.card ≤ u.card`. -/
lemma linear_space_nonmem_deg_le {n : ℕ} {S0 T : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hTS0 : T ⊆ S0) {u : Finset (Fin n)} (_huS0 : u ∈ S0) {p : Fin n} (hpu : p ∉ u)
    (hpT : ∀ a ∈ T, p ∈ a) (hmeet : ∀ a ∈ T, (u ∩ a).Nonempty) :
    T.card ≤ u.card := by
  let f : Finset (Fin n) → Fin n := fun a => if h : (u ∩ a).Nonempty then h.choose else p
  have hf_sub : T.image f ⊆ u := by
    intro y hy; obtain ⟨a, haT, rfl⟩ := Finset.mem_image.mp hy
    dsimp only [f]; rw [dif_pos (hmeet a haT)]
    exact (Finset.mem_inter.mp (hmeet a haT).choose_spec).1
  have hf_inj : Set.InjOn f (T : Set (Finset (Fin n))) := by
    intro a ha b hb heq
    have ha' : a ∈ T := ha; have hb' : b ∈ T := hb
    dsimp only [f] at heq
    rw [dif_pos (hmeet a ha'), dif_pos (hmeet b hb')] at heq
    by_contra hab
    let y := (hmeet a ha').choose
    have hyu : y ∈ u := (Finset.mem_inter.mp (hmeet a ha').choose_spec).1
    have hya : y ∈ a := (Finset.mem_inter.mp (hmeet a ha').choose_spec).2
    have hyb : y ∈ b := by
      have h2 := (Finset.mem_inter.mp (hmeet b hb').choose_spec).2
      rwa [← heq] at h2
    have hpy : p ≠ y := fun h => hpu (h ▸ hyu)
    have h2 : 2 ≤ (a ∩ b).card :=
      Finset.one_lt_card.mpr ⟨p, Finset.mem_inter.mpr ⟨hpT a ha', hpT b hb'⟩, y, Finset.mem_inter.mpr ⟨hya, hyb⟩, hpy⟩
    have := hlin a (hTS0 ha') b (hTS0 hb') hab; omega
  rw [← Finset.card_image_of_injOn hf_inj]
  exact Finset.card_le_card hf_sub



/-- **General Gallai 3-Piece Component-Stratified Decomposition**:
If `S0` is `(n+1)`-color-critical with `S0.card = n + k` (`2 ≤ k ≤ n`), then in the complement graph `H`
(`adj a b ↔ a ≠ b ∧ Disjoint a b`), letting `m` be the number of non-singleton components of `H`:
1. `1 ≤ m ≤ (k - 1) / 2`.
2. Every non-singleton component has size `≥ 5`.
3. `U_sg ⊆ S0` (singleton components) has `n - (k - 2 + m) ≤ U_sg.card` and every `u ∈ U_sg` meets every other block of `S0`.
4. `R_sm ⊆ S0` (all non-singleton components except one of maximal excess) is disjoint from `U_sg`, has `5 * (m - 1) ≤ R_sm.card`,
   and every `r ∈ R_sm` misses at most `(k + 3 - 2 * m) / 2` blocks of `S0`.
5. Every `r ∈ S0` misses at most `k + 1 - 2 * m` blocks of `S0`. -/
theorem comps_three_piece_of_crit_card {n k : ℕ} (hn1 : 1 ≤ n) (hk2 : 2 ≤ k) (_hkn : k ≤ n)
    {S0 : Finset (Finset (Fin n))}
    (hcardk : S0.card = n + k)
    (hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) :
    ∃ (m : ℕ) (U_sg R_sm : Finset (Finset (Fin n))),
      1 ≤ m ∧ m ≤ (k - 1) / 2 ∧
      U_sg ⊆ S0 ∧ R_sm ⊆ S0 ∧ Disjoint U_sg R_sm ∧
      n - (k - 2 + m) ≤ U_sg.card ∧
      5 * (m - 1) ≤ R_sm.card ∧
      (∀ u ∈ U_sg, ∀ a ∈ S0, a ≠ u → (u ∩ a).Nonempty) ∧
      (∀ r ∈ R_sm, ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ (k + 3 - 2 * m) / 2) ∧
      (∀ r ∈ S0, ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ k + 1 - 2 * m) := by
  let adj : Finset (Fin n) → Finset (Fin n) → Prop := fun a b => a ≠ b ∧ Disjoint a b
  have hadj_symm : ∀ x y, adj x y → adj y x := fun x y ⟨hne, hd⟩ => ⟨hne.symm, hd.symm⟩
  have hcol_iff : ∀ T : Finset (Finset (Fin n)),
      Colorable adj T n ↔
      ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y := by
    intro T; constructor
    · rintro ⟨c, hlt, hc⟩
      refine ⟨fun x => if h : x ∈ T then ⟨c x, hlt x h⟩ else ⟨0, by omega⟩, fun x hx y hy hxy hmt heq => ?_⟩
      dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
      have hna : ¬ adj x y := fun ⟨_, hd⟩ => hmt.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
      exact hc x hx y hy hxy hna (congrArg Fin.val heq)
    · rintro ⟨c, hc⟩
      refine ⟨fun x => (c x).1, fun x _ => (c x).2, fun x hx y hy hxy hna heq => ?_⟩
      have hmt : (x ∩ y).Nonempty := by
        by_contra h
        exact hna ⟨hxy, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)⟩
      exact hc x hx y hy hxy hmt (Fin.ext heq)
  have hS0_bad : ¬ Colorable adj S0 n := fun h => hbad ((hcol_iff S0).mp h)
  have hS0_crit : ∀ a ∈ S0, Colorable adj (S0.erase a) n := fun a ha => (hcol_iff _).mpr (hcrit a ha)
  obtain ⟨hcp1, hcp2, hcp3, hcp4⟩ := comps_partition (G := S0) hadj_symm
  have hex_chi : ∀ T : Finset (Finset (Fin n)), ∃ t, Colorable adj T t := fun T => by
    let e : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    exact ⟨T.card, fun x => if h : x ∈ T then (e ⟨x, h⟩).1 else 0,
      fun x hx => by dsimp only; rw [dif_pos hx]; exact (e ⟨x, hx⟩).2,
      fun x hx y hy hxy _ heq => by
        dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
        exact hxy (congrArg Subtype.val (e.injective (Fin.ext heq)))⟩
  let chi (T : Finset (Finset (Fin n))) : ℕ := Nat.find (hex_chi T)
  have hchi_col : ∀ T, Colorable adj T (chi T) := fun T => Nat.find_spec (hex_chi T)
  have hchi_min : ∀ T t, Colorable adj T t → chi T ≤ t := fun T _ ht => Nat.find_min' (hex_chi T) ht
  have hchi_pos : ∀ T, T.Nonempty → 1 ≤ chi T := by
    intro T ⟨x, hx⟩
    by_contra h0
    have hz : chi T = 0 := by omega
    obtain ⟨c, hlt, _⟩ := hchi_col T
    have := hlt x hx; omega
  have hchi_le_card : ∀ T, chi T ≤ T.card := by
    intro T; apply hchi_min
    let e : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    exact ⟨fun x => if h : x ∈ T then (e ⟨x, h⟩).1 else 0,
      fun x hx => by dsimp only; rw [dif_pos hx]; exact (e ⟨x, hx⟩).2,
      fun x hx y hy hxy _ heq => by
        dsimp only at heq; rw [dif_pos hx, dif_pos hy] at heq
        exact hxy (congrArg Subtype.val (e.injective (Fin.ext heq)))⟩
  have hF_col : ∀ F : Finset (Finset (Finset (Fin n))),
      Colorable adj (F.biUnion id) (∑ K ∈ F, chi K) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      simp only [Finset.biUnion_empty, Finset.sum_empty]
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert K F hKNF ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hKNF]
      exact colorable_union (hchi_col K) ih
  have hsum_chi_ge : n + 1 ≤ ∑ K ∈ comps S0 adj, chi K := by
    by_contra hlt
    have h1 := hF_col (comps S0 adj)
    rw [hcp3] at h1
    exact hS0_bad (colorable_of_le (by omega) h1)
  have hjoin_er : ∀ K ∈ comps S0 adj, ∀ v ∈ K,
      (∑ X ∈ (comps S0 adj).erase K, chi X) + chi (K.erase v) ≤ n := by
    intro K hK v hvK
    have hvS0 : v ∈ S0 := (hcp1 K hK).1 hvK
    obtain ⟨f, hflt, hf⟩ := hS0_crit v hvS0
    have hX_sub : ∀ X ∈ (comps S0 adj).erase K, X ⊆ S0.erase v := fun X hX x hx => by
      obtain ⟨hXK, hXc⟩ := Finset.mem_erase.mp hX
      exact Finset.mem_erase.mpr ⟨fun he => Finset.disjoint_left.mp (hcp2 X hXc K hK hXK) hx (he ▸ hvK), (hcp1 X hXc).1 hx⟩
    have hKer_sub : K.erase v ⊆ S0.erase v := Finset.erase_subset_erase v (hcp1 K hK).1
    have hdisj_XX : ∀ X1 ∈ (comps S0 adj).erase K, ∀ X2 ∈ (comps S0 adj).erase K, X1 ≠ X2 →
        Disjoint (X1.image f) (X2.image f) := by
      intro X1 hX1 X2 hX2 hne
      rw [Finset.disjoint_left]; intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      have hX1c := (Finset.mem_erase.mp hX1).2
      have hX2c := (Finset.mem_erase.mp hX2).2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 X1 hX1c X2 hX2c hne) hx1 (h ▸ hy2)
      have hna : ¬ adj x y := (hcp1 X1 hX1c).2.2 x hx1 y
        (Finset.mem_sdiff.mpr ⟨(hcp1 X2 hX2c).1 hy2, fun h => Finset.disjoint_left.mp (hcp2 X1 hX1c X2 hX2c hne) h hy2⟩)
      exact hf x (hX_sub X1 hX1 hx1) y (hX_sub X2 hX2 hy2) hxy hna hfy.symm
    have hdisj_XK : ∀ X ∈ (comps S0 adj).erase K, Disjoint (X.image f) ((K.erase v).image f) := by
      intro X hX
      rw [Finset.disjoint_left]; intro col hc1 hc2
      obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨y, hy2, hfy⟩ := Finset.mem_image.mp hc2
      obtain ⟨hXK, hXc⟩ := Finset.mem_erase.mp hX
      have hyK : y ∈ K := Finset.mem_of_mem_erase hy2
      have hxy : x ≠ y := fun h => Finset.disjoint_left.mp (hcp2 X hXc K hK hXK) hx1 (h ▸ hyK)
      have hna : ¬ adj x y := (hcp1 X hXc).2.2 x hx1 y
        (Finset.mem_sdiff.mpr ⟨(hcp1 K hK).1 hyK, fun h => Finset.disjoint_left.mp (hcp2 X hXc K hK hXK) h hyK⟩)
      exact hf x (hX_sub X hX hx1) y (hKer_sub hy2) hxy hna hfy.symm
    have hdisj_un : Disjoint (((comps S0 adj).erase K).biUnion fun X => X.image f) ((K.erase v).image f) := by
      rw [Finset.disjoint_biUnion_left]; exact hdisj_XK
    have hsub_rng : (((comps S0 adj).erase K).biUnion fun X => X.image f) ∪ (K.erase v).image f ⊆ Finset.range n := by
      intro col hcol
      rcases Finset.mem_union.mp hcol with h1 | h2
      · obtain ⟨X, hX, hcX⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hcX
        exact Finset.mem_range.mpr (hflt x (hX_sub X hX hxX))
      · obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp h2
        exact Finset.mem_range.mpr (hflt x (hKer_sub hxK))
    have hcard_le : (∑ X ∈ (comps S0 adj).erase K, (X.image f).card) + ((K.erase v).image f).card ≤ n := by
      rw [← Finset.card_biUnion hdisj_XX, ← Finset.card_union_of_disjoint hdisj_un]
      exact (Finset.card_le_card hsub_rng).trans (by simp)
    have hX_ge : ∀ X ∈ (comps S0 adj).erase K, chi X ≤ (X.image f).card := fun X hX =>
      hchi_min X _ (colorable_card_classes fun x hx y hy => hf x (hX_sub X hX hx) y (hX_sub X hX hy))
    have hK_ge : chi (K.erase v) ≤ ((K.erase v).image f).card :=
      hchi_min (K.erase v) _ (colorable_card_classes fun x hx y hy => hf x (hKer_sub hx) y (hKer_sub hy))
    have := Finset.sum_le_sum hX_ge; omega
  have hchi_er_add : ∀ K ∈ comps S0 adj, ∀ v ∈ K, chi K ≤ chi (K.erase v) + 1 := by
    intro K hK v hvK
    have h1 := hchi_col (K.erase v)
    have h2 : Colorable adj ({v} : Finset (Finset (Fin n))) 1 :=
      ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one,
        fun x hx y hy hxy _ => (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
    have hun : K.erase v ∪ {v} = K := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases h : x = v <;> simp [h, hvK]
    have h3 := colorable_union h1 h2; rw [hun] at h3
    exact hchi_min K _ h3
  have hsum_chi_eq : ∑ K ∈ comps S0 adj, chi K = n + 1 := by
    have hS0ne : S0.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v0, hv0⟩ := hS0ne
    let K0 := compOf S0 adj v0
    have hK0 : K0 ∈ comps S0 adj := Finset.mem_image_of_mem _ hv0
    have hv0K : v0 ∈ K0 := mem_compOf_self
    have h1 := hjoin_er K0 hK0 v0 hv0K
    have h2 := hchi_er_add K0 hK0 v0 hv0K
    have h3 := Finset.add_sum_erase (comps S0 adj) chi hK0
    omega
  have hK_crit : ∀ K ∈ comps S0 adj, ∀ v ∈ K, Colorable adj (K.erase v) (chi K - 1) := by
    intro K hK v hvK
    have h1 := hjoin_er K hK v hvK
    have h2 := Finset.add_sum_erase (comps S0 adj) chi hK
    exact colorable_of_le (by omega) (hchi_col (K.erase v))
  have hK_conn1 : ∀ K ∈ comps S0 adj, (comps K adj).card = 1 := by
    intro K hK
    obtain ⟨r, hrS0, rfl⟩ := Finset.mem_image.mp hK
    exact comps_compOf_card_one hadj_symm hrS0
  have hNT_bounds : ∀ K ∈ comps S0 adj, 2 ≤ K.card →
      2 ≤ K.card - chi K ∧ K.card ≤ 2 * (K.card - chi K) + 1 ∧ 5 ≤ K.card := by
    intro K hK hK2
    have hK_pos : 1 ≤ chi K := hchi_pos K (hcp1 K hK).2.1
    have hK_bad : ¬ Colorable adj K (chi K - 1) := fun h => by
      have := hchi_min K (chi K - 1) h; omega
    have hgallai : 2 * chi K - 1 ≤ K.card := by
      by_contra hlt
      have h2 := gallai_disconnected_complement hadj_symm hK_pos (by omega) hK_bad (hK_crit K hK)
      have h1 := hK_conn1 K hK
      omega
    have hle_chi := hchi_le_card K
    have hex_ge2 : 2 ≤ K.card - chi K := by
      by_contra hlt
      by_cases hex0 : K.card - chi K = 0
      · have hchi_eq : chi K = K.card := by omega
        obtain ⟨u, huK⟩ := (hcp1 K hK).2.1
        obtain ⟨v, hvK, huv⟩ := exists_adj_neighbor_of_comps_card_one hadj_symm (hK_conn1 K hK) hK2 huK
        have hcol_er : Colorable adj ((K.erase u).erase v) (K.card - 2) := by
          have h1 := hchi_le_card ((K.erase u).erase v)
          have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huv.1.symm, hvK⟩ : v ∈ K.erase u)
          have h3 := Finset.card_erase_add_one huK
          exact colorable_of_le (by omega) (hchi_col _)
        have hcol_uv : Colorable adj ({u, v} : Finset (Finset (Fin n))) 1 := by
          refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hna _ => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · have hy' : y = v := Finset.mem_singleton.mp ((Finset.mem_insert.mp hy).resolve_left hxy.symm)
            subst hy'; exact hna huv
          · have hx'' : x = v := Finset.mem_singleton.mp hx'; subst hx''
            have hy' : y = u := (Finset.mem_insert.mp hy).resolve_right (fun h => hxy (Finset.mem_singleton.mp h).symm)
            subst hy'; exact hna (hadj_symm _ _ huv)
        have hun : (K.erase u).erase v ∪ {u, v} = K := by
          ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [h1, h2, huK, hvK]
        have hcol := colorable_union hcol_er hcol_uv; rw [hun] at hcol
        exact hK_bad (colorable_of_le (by omega) hcol)
      · have hex1 : K.card - chi K = 1 := by omega
        by_cases hK2eq : K.card = 2
        · obtain ⟨v, hvK⟩ := (hcp1 K hK).2.1
          have hne_er : (K.erase v).Nonempty := Finset.card_pos.mp (by have := Finset.card_erase_add_one hvK; omega)
          have hpos_er := hchi_pos (K.erase v) hne_er
          have hle_er := hchi_min (K.erase v) (chi K - 1) (hK_crit K hK v hvK)
          omega
        · have hK3 : K.card = 3 := by omega
          have hchi2 : chi K = 2 := by omega
          obtain ⟨a, haK⟩ := (hcp1 K hK).2.1
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one haK; omega : 0 < (K.erase a).card)
          obtain ⟨hba, hbK⟩ := Finset.mem_erase.mp hb
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
            have h1 := Finset.card_erase_add_one hb; have h2 := Finset.card_erase_add_one haK; omega : 0 < ((K.erase a).erase b).card)
          obtain ⟨hcb, h2⟩ := Finset.mem_erase.mp hc
          obtain ⟨hca, hcK⟩ := Finset.mem_erase.mp h2
          have hKeq : K = {a, b, c} := by
            have hsub : ({a, b, c} : Finset _) ⊆ K := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
              · exact haK
              · rcases Finset.mem_insert.mp hx with rfl | hx
                · exact hbK
                · rw [Finset.mem_singleton.mp hx]; exact hcK
            have hcard3 : ({a, b, c} : Finset _).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
                  Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
            exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hnot_all : ¬(adj a b ∧ adj a c ∧ adj b c) := by
            rintro ⟨hab, hac, hbc⟩
            have hcol1 : Colorable adj K 1 := by
              refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hna _ => ?_⟩
              rw [hKeq] at hx hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact hxy rfl
              · exact hna hab
              · exact hna hac
              · exact hna (hadj_symm _ _ hab)
              · exact hxy rfl
              · exact hna hbc
              · exact hna (hadj_symm _ _ hac)
              · exact hna (hadj_symm _ _ hbc)
              · exact hxy rfl
            exact hK_bad (by rw [hchi2]; exact hcol1)
          have hkill_pair : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x ≠ y → x ≠ z → y ≠ z → ¬ adj x y → False := by
            intro x hx y hy z hz hxy hxz hyz hna
            obtain ⟨f, hflt, hf⟩ := hK_crit K hK z hz
            have hfx : f x < 1 := by have := hflt x (Finset.mem_erase.mpr ⟨hxz, hx⟩); omega
            have hfy : f y < 1 := by have := hflt y (Finset.mem_erase.mpr ⟨hyz, hy⟩); omega
            exact hf x (Finset.mem_erase.mpr ⟨hxz, hx⟩) y (Finset.mem_erase.mpr ⟨hyz, hy⟩) hxy hna (by omega)
          by_cases hab : adj a b
          · by_cases hac : adj a c
            · by_cases hbc : adj b c
              · exact hnot_all ⟨hab, hac, hbc⟩
              · exact hkill_pair b hbK c hcK a haK hcb.symm hba hca hbc
            · exact hkill_pair a haK c hcK b hbK hca.symm hba.symm hcb hac
          · exact hkill_pair a haK b hbK c hcK hba.symm hca.symm hcb.symm hab
    have hchi_ge3 : 3 ≤ chi K := by
      by_contra hlt
      by_cases hc1 : chi K = 1
      · obtain ⟨v, hvK⟩ := (hcp1 K hK).2.1
        have hne_er : (K.erase v).Nonempty := Finset.card_pos.mp (by have := Finset.card_erase_add_one hvK; omega)
        have hpos_er := hchi_pos (K.erase v) hne_er
        have hle_er := hchi_min (K.erase v) (chi K - 1) (hK_crit K hK v hvK)
        omega
      · have hc2 : chi K = 2 := by omega
        have hK4 : 4 ≤ K.card := by omega
        apply hK_bad
        rw [hc2]
        refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy hna _ => ?_⟩
        have hpos2 : 0 < ((K.erase x).erase y).card := by
          have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩ : y ∈ K.erase x)
          have h2 := Finset.card_erase_add_one hx
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos2
        obtain ⟨hzy, hz1⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzx, hzK⟩ := Finset.mem_erase.mp hz1
        obtain ⟨f, hflt, hf⟩ := hK_crit K hK z hzK
        have hfx : f x < 1 := by have := hflt x (Finset.mem_erase.mpr ⟨hzx.symm, hx⟩); omega
        have hfy : f y < 1 := by have := hflt y (Finset.mem_erase.mpr ⟨hzy.symm, hy⟩); omega
        exact hf x (Finset.mem_erase.mpr ⟨hzx.symm, hx⟩) y (Finset.mem_erase.mpr ⟨hzy.symm, hy⟩) hxy hna (by omega)
    exact ⟨hex_ge2, by omega, by omega⟩
  let NT := (comps S0 adj).filter fun K => 2 ≤ K.card
  let SG := (comps S0 adj).filter fun K => K.card = 1
  have hdisj_NT_SG : Disjoint NT SG := by
    rw [Finset.disjoint_left]; intro K h1 h2; simp [NT, SG] at h1 h2; omega
  have hun_NT_SG : NT ∪ SG = comps S0 adj := by
    ext K; simp only [NT, SG, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hK
      have hpos : 1 ≤ K.card := Finset.card_pos.mpr (hcp1 K hK).2.1
      by_cases h1 : K.card = 1; exact Or.inr ⟨hK, h1⟩; exact Or.inl ⟨hK, by omega⟩
  have hsum_exc : ∑ K ∈ comps S0 adj, (K.card - chi K) = k - 1 := by
    have h1 : (∑ K ∈ comps S0 adj, (K.card - chi K)) + ∑ K ∈ comps S0 adj, chi K =
        ∑ K ∈ comps S0 adj, K.card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun K _ => Nat.sub_add_cancel (hchi_le_card K)
    rw [hsum_chi_eq, hcp4, hcardk] at h1; omega
  have hSG_exc0 : ∑ K ∈ SG, (K.card - chi K) = 0 := by
    refine Finset.sum_eq_zero fun K hK => ?_
    obtain ⟨hKc, hK1⟩ := Finset.mem_filter.mp hK
    have h1 := hchi_pos K (hcp1 K hKc).2.1
    have h2 := hchi_le_card K
    omega
  have hNT_exc_eq : ∑ K ∈ NT, (K.card - chi K) = k - 1 := by
    rw [← hsum_exc, ← hun_NT_SG, Finset.sum_union hdisj_NT_SG, hSG_exc0, add_zero]
  have hNT_ne : NT.Nonempty := by
    by_contra h
    have h0 : NT = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [h0, Finset.sum_empty] at hNT_exc_eq; omega
  have hNT_card_ge1 : 1 ≤ NT.card := Finset.card_pos.mpr hNT_ne
  have hNT_card_le : NT.card ≤ (k - 1) / 2 := by
    have h1 : 2 * NT.card ≤ ∑ K ∈ NT, (K.card - chi K) := by
      calc 2 * NT.card = ∑ _K ∈ NT, 2 := by simp [mul_comm]
        _ ≤ ∑ K ∈ NT, (K.card - chi K) := Finset.sum_le_sum fun K hK =>
          (hNT_bounds K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2).1
    omega
  have hNT_sum_le : ∑ K ∈ NT, K.card ≤ 2 * (k - 1) + NT.card := by
    have h1 : ∑ K ∈ NT, K.card ≤ ∑ K ∈ NT, (2 * (K.card - chi K) + 1) :=
      Finset.sum_le_sum fun K hK => (hNT_bounds K (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK).2).2.1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one, hNT_exc_eq] at h1
    exact h1
  have hsum_SG : ∑ K ∈ SG, K.card = SG.card := by
    calc ∑ K ∈ SG, K.card = ∑ _K ∈ SG, 1 := Finset.sum_congr rfl fun K hK => (Finset.mem_filter.mp hK).2
      _ = SG.card := by simp
  have hSG_ge : n - (k - 2 + NT.card) ≤ SG.card := by
    have htot : (∑ K ∈ NT, K.card) + ∑ K ∈ SG, K.card = n + k := by
      rw [← Finset.sum_union hdisj_NT_SG, hun_NT_SG, hcp4, hcardk]
    omega
  -- Pick K_max ∈ NT maximizing (K.card - chi K)
  obtain ⟨Kmax, hKmax_in, hKmax_max⟩ := Finset.exists_max_image NT (fun K => K.card - chi K) hNT_ne
  let U_sg : Finset (Finset (Fin n)) := SG.biUnion id
  let R_sm : Finset (Finset (Fin n)) := (NT.erase Kmax).biUnion id
  have hUsg_sub : U_sg ⊆ S0 := by
    intro u hu; obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp hu
    exact (hcp1 K (Finset.mem_filter.mp hK).1).1 huK
  have hRsm_sub : R_sm ⊆ S0 := by
    intro r hr; obtain ⟨K, hK, hrK⟩ := Finset.mem_biUnion.mp hr
    exact (hcp1 K (Finset.mem_filter.mp (Finset.mem_of_mem_erase hK)).1).1 hrK
  have hdisj_UR : Disjoint U_sg R_sm := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨K1, hK1, hxK1⟩ := Finset.mem_biUnion.mp hx1
    obtain ⟨K2, hK2, hxK2⟩ := Finset.mem_biUnion.mp hx2
    have hK2NT : K2 ∈ NT := Finset.mem_of_mem_erase hK2
    have hne : K1 ≠ K2 := fun he => Finset.disjoint_left.mp hdisj_NT_SG hK2NT (he ▸ hK1)
    exact Finset.disjoint_left.mp (hcp2 K1 (Finset.mem_filter.mp hK1).1 K2 (Finset.mem_filter.mp hK2NT).1 hne) hxK1 hxK2
  have hUsg_card : U_sg.card = SG.card := by
    have hpw : (SG : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id := fun K1 h1 K2 h2 hne =>
      hcp2 K1 (Finset.mem_filter.mp h1).1 K2 (Finset.mem_filter.mp h2).1 hne
    rw [Finset.card_biUnion hpw]; exact hsum_SG
  have hRsm_card : 5 * (NT.card - 1) ≤ R_sm.card := by
    have hpw : ((NT.erase Kmax : Finset _) : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id :=
      fun K1 h1 K2 h2 hne =>
        hcp2 K1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).1
          K2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).1 hne
    rw [Finset.card_biUnion hpw]
    calc 5 * (NT.card - 1) = (NT.erase Kmax).card * 5 := by
          rw [Finset.card_erase_of_mem hKmax_in, mul_comm]
      _ = ∑ _K ∈ NT.erase Kmax, 5 := by simp
      _ ≤ ∑ K ∈ NT.erase Kmax, K.card := Finset.sum_le_sum fun K hK => by
          have hKNT := Finset.mem_of_mem_erase hK
          exact (hNT_bounds K (Finset.mem_filter.mp hKNT).1 (Finset.mem_filter.mp hKNT).2).2.2
  have hmiss_in_comp : ∀ K ∈ comps S0 adj, ∀ r ∈ K,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ K.card - chi K := by
    intro K hK r hrK
    have hsub : (S0.erase r).filter (fun a => ¬ (r ∩ a).Nonempty) ⊆
        (K.erase r).filter (fun a => ¬ (r ∩ a).Nonempty) := by
      intro a ha
      obtain ⟨har, hnm⟩ := Finset.mem_filter.mp ha
      obtain ⟨hane, haS0⟩ := Finset.mem_erase.mp har
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hane, ?_⟩, hnm⟩
      by_contra haNK
      have hna := (hcp1 K hK).2.2 r hrK a (Finset.mem_sdiff.mpr ⟨haS0, haNK⟩)
      exact hna ⟨hane.symm, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnm)⟩
    let H := (K.erase r).filter fun a => (r ∩ a).Nonempty
    have hH_ge : chi K - 1 ≤ H.card := by
      by_contra hlt
      obtain ⟨f, hflt, hf⟩ := hK_crit K hK r hrK
      have himg_lt : (H.image f).card < chi K - 1 := (Finset.card_image_le).trans_lt (by omega)
      have hfree_pos : 0 < ((Finset.range (chi K - 1)) \ H.image f).card := by
        have hsubr : H.image f ⊆ Finset.range (chi K - 1) := by
          intro c hc; obtain ⟨a, haH, rfl⟩ := Finset.mem_image.mp hc
          exact Finset.mem_range.mpr (hflt a (Finset.mem_filter.mp haH).1)
        rw [Finset.card_sdiff_of_subset hsubr, Finset.card_range]; omega
      obtain ⟨cr, hcr⟩ := Finset.card_pos.mp hfree_pos
      have hcr_lt : cr < chi K - 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hcr).1
      have hcr_not : cr ∉ H.image f := (Finset.mem_sdiff.mp hcr).2
      have hcol : Colorable adj K (chi K - 1) := by
        refine ⟨fun x => if x = r then cr else f x, fun x hx => ?_, fun x hx y hy hxy hna heq => ?_⟩
        · dsimp only
          by_cases hxr : x = r
          · rw [if_pos hxr]; exact hcr_lt
          · rw [if_neg hxr]; exact hflt x (Finset.mem_erase.mpr ⟨hxr, hx⟩)
        · dsimp only at heq
          have hmt : (x ∩ y).Nonempty := by
            by_contra hm
            exact hna ⟨hxy, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hm)⟩
          by_cases hxr : x = r <;> by_cases hyr : y = r
          · exact hxy (hxr.trans hyr.symm)
          · rw [if_pos hxr, if_neg hyr] at heq; subst hxr
            exact hcr_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyr, hy⟩, hmt⟩, heq.symm⟩)
          · rw [if_neg hxr, if_pos hyr] at heq; subst hyr
            exact hcr_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxr, hx⟩, by rw [Finset.inter_comm]; exact hmt⟩, heq⟩)
          · rw [if_neg hxr, if_neg hyr] at heq
            exact hf x (Finset.mem_erase.mpr ⟨hxr, hx⟩) y (Finset.mem_erase.mpr ⟨hyr, hy⟩) hxy hna heq
      have hle_min := hchi_min K (chi K - 1) hcol
      have hpos := hchi_pos K (hcp1 K hK).2.1
      omega
    have hdisj_MH : Disjoint ((K.erase r).filter fun a => ¬ (r ∩ a).Nonempty) H := by
      rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun_MH : ((K.erase r).filter fun a => ¬ (r ∩ a).Nonempty) ∪ H = K.erase r := by
      ext a; simp only [H, Finset.mem_union, Finset.mem_filter]; tauto
    have hpart_MH : ((K.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card + H.card = K.card - 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_MH, hun_MH, Finset.card_erase_of_mem hrK]
    have hle_sub := Finset.card_le_card hsub
    have hpos := hchi_pos K (hcp1 K hK).2.1
    have hchi_le := hchi_le_card K
    omega
  have hUsg_univ : ∀ u ∈ U_sg, ∀ a ∈ S0, a ≠ u → (u ∩ a).Nonempty := by
    intro u hu a haS0 hau
    obtain ⟨K, hK, huK⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hKc, hK1⟩ := Finset.mem_filter.mp hK
    have hm0 := hmiss_in_comp K hKc u huK
    have hpos := hchi_pos K (hcp1 K hKc).2.1
    rw [hK1] at hm0
    by_contra hnm
    have hpos : 0 < ((S0.erase u).filter fun b => ¬ (u ∩ b).Nonempty).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hau, haS0⟩, hnm⟩⟩
    omega
  have hRsm_miss : ∀ r ∈ R_sm,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ (k + 3 - 2 * NT.card) / 2 := by
    intro r hr
    obtain ⟨K, hK_er, hrK⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hK_ne_max, hK_NT⟩ := Finset.mem_erase.mp hK_er
    have hKc := (Finset.mem_filter.mp hK_NT).1
    have hK2 := (Finset.mem_filter.mp hK_NT).2
    have hK_le_max : K.card - chi K ≤ Kmax.card - chi Kmax := hKmax_max K hK_NT
    have hsum1 := Finset.add_sum_erase NT (fun X => X.card - chi X) hKmax_in
    have hsum2 := Finset.add_sum_erase (NT.erase Kmax) (fun X => X.card - chi X) hK_er
    have hrest_ge : 2 * (NT.card - 2) ≤ ∑ X ∈ (NT.erase Kmax).erase K, (X.card - chi X) := by
      have hcard_r : ((NT.erase Kmax).erase K).card = NT.card - 2 := by
        rw [Finset.card_erase_of_mem hK_er, Finset.card_erase_of_mem hKmax_in]; omega
      calc 2 * (NT.card - 2) = ∑ _X ∈ (NT.erase Kmax).erase K, 2 := by rw [Finset.sum_const, smul_eq_mul, hcard_r, mul_comm]
        _ ≤ ∑ X ∈ (NT.erase Kmax).erase K, (X.card - chi X) := Finset.sum_le_sum fun X hX => by
          have hXNT : X ∈ NT := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX)
          exact (hNT_bounds X (Finset.mem_filter.mp hXNT).1 (Finset.mem_filter.mp hXNT).2).1
    have h2e : 2 * (K.card - chi K) ≤ k + 3 - 2 * NT.card := by omega
    have hm := hmiss_in_comp K hKc r hrK
    omega
  have hall_miss : ∀ r ∈ S0,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ k + 1 - 2 * NT.card := by
    intro r hrS0
    let K := compOf S0 adj r
    have hKc : K ∈ comps S0 adj := Finset.mem_image_of_mem _ hrS0
    have hrK : r ∈ K := mem_compOf_self
    have hm := hmiss_in_comp K hKc r hrK
    by_cases hK2 : 2 ≤ K.card
    · have hK_NT : K ∈ NT := Finset.mem_filter.mpr ⟨hKc, hK2⟩
      have hsum1 := Finset.add_sum_erase NT (fun X => X.card - chi X) hK_NT
      have hrest_ge : 2 * (NT.card - 1) ≤ ∑ X ∈ NT.erase K, (X.card - chi X) := by
        have hcard_r : (NT.erase K).card = NT.card - 1 := Finset.card_erase_of_mem hK_NT
        calc 2 * (NT.card - 1) = ∑ _X ∈ NT.erase K, 2 := by rw [Finset.sum_const, smul_eq_mul, hcard_r, mul_comm]
          _ ≤ ∑ X ∈ NT.erase K, (X.card - chi X) := Finset.sum_le_sum fun X hX => by
            have hXNT : X ∈ NT := Finset.mem_of_mem_erase hX
            exact (hNT_bounds X (Finset.mem_filter.mp hXNT).1 (Finset.mem_filter.mp hXNT).2).1
      omega
    · have hpos := hchi_pos K (hcp1 K hKc).2.1
      have hcard1 : K.card = 1 := by have := Finset.card_pos.mpr (hcp1 K hKc).2.1; omega
      omega
  exact ⟨NT.card, U_sg, R_sm, hNT_card_ge1, hNT_card_le, hUsg_sub, hRsm_sub, hdisj_UR,
    by omega, hRsm_card, hUsg_univ, hRsm_miss, hall_miss⟩


/-- Pure-`ℤ` general concave-quadratic helper: if `0 < a` and `-a x^2 + b x + c` is strictly positive
at both endpoints `L ≤ R`, then it is strictly positive for all `L ≤ x ≤ R`. -/
private lemma concave_quad_neg_pos {a b c L R x : ℤ} (ha : 0 < a)
    (hxL : L ≤ x) (hxR : x ≤ R)
    (hL : 0 < -a * L * L + b * L + c) (hR : 0 < -a * R * R + b * R + c) :
    0 < -a * x * x + b * x + c := by
  by_cases hLR : L = R
  · have hxeq : x = L := le_antisymm (hLR ▸ hxR) hxL
    rw [hxeq]; exact hL
  · have hRL_pos : 0 < R - L := by omega
    have hident : (R - L) * (-a * x * x + b * x + c) =
        (R - x) * (-a * L * L + b * L + c) +
        (x - L) * (-a * R * R + b * R + c) +
        a * (R - L) * (x - L) * (R - x) := by ring
    have h1 : 0 ≤ (R - x) * (-a * L * L + b * L + c) := mul_nonneg (by omega) hL.le
    have h2 : 0 ≤ (x - L) * (-a * R * R + b * R + c) := mul_nonneg (by omega) hR.le
    have h3 : 0 ≤ a * (R - L) * (x - L) * (R - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg ha.le hRL_pos.le) (by omega)) (by omega)
    have hpos : 0 < (R - L) * (-a * x * x + b * x + c) := by
      rw [hident]
      by_cases hxLeq : x = L
      · have h1p : 0 < (R - x) * (-a * L * L + b * L + c) := mul_pos (by omega) hL
        linarith
      · have h2p : 0 < (x - L) * (-a * R * R + b * R + c) := mul_pos (by omega) hR
        linarith
    by_contra hle; push Not at hle
    exact absurd hpos (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hRL_pos.le hle))

private lemma boundB_e1 {d k : ℤ} (hd : 15 ≤ d) (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    0 < (2 * (3 * d) - 3 * k + 5 - 2 * d) * d * (d - 1) +
        (5 * k - 5) * (d - k + 1) * (d - k) + 12 * d - 2 * (3 * d) * (3 * d - 1) := by
  have h1 : 0 ≤ (5 * k - 5) * (d - k + 1) * (d - k) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have h2 : (d + 5) * d * (d - 1) ≤ (2 * (3 * d) - 3 * k + 5 - 2 * d) * d * (d - 1) := by
    have hdd : 0 ≤ d * (d - 1) := mul_nonneg (by omega) (by omega)
    nlinarith
  have h3 : (d + 5) * d * (d - 1) + 12 * d - 2 * (3 * d) * (3 * d - 1) =
      d * (d - 1) * (d - 13) := by ring
  have h4 : 0 < d * (d - 1) * (d - 13) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  linarith

private lemma boundB_e2 {d k : ℤ} (hd : 15 ≤ d) (hlo : 2 * d + 1 ≤ 3 * k) (hkd : k ≤ d) :
    0 < (2 * (3 * k) - 3 * k + 5 - 2 * d) * d * (d - 1) +
        (5 * k - 5) * (d - k + 1) * (d - k) + 12 * d - 2 * (3 * k) * (3 * k - 1) := by
  let r : ℤ := d - k
  let u : ℤ := d - 3 * r - 1
  have hr : 0 ≤ r := by dsimp only [r]; omega
  have hu : 0 ≤ u := by dsimp only [u, r]; omega
  have hdk : d = 3 * r + u + 1 := by dsimp only [u, r]; omega
  have hkr : k = 2 * r + u + 1 := by dsimp only [u, r]; omega
  have hid : (2 * (3 * k) - 3 * k + 5 - 2 * d) * d * (d - 1) +
      (5 * k - 5) * (d - k + 1) * (d - k) + 12 * d - 2 * (3 * k) * (3 * k - 1) =
      10 * r * r * r + 2 * (7 * u - 4) * r * r + 2 * (3 * u * u - 14 * u - 3) * r +
      u * (u - 12) * (u + 1) := by
    rw [hdk, hkr]; ring
  rw [hid]
  by_cases hu13 : 13 ≤ u
  · let t : ℤ := u - 13
    have ht : 0 ≤ t := by dsimp only [t]; omega
    have h1 : 0 ≤ 10 * r * r * r := by positivity
    have h2 : 0 ≤ 2 * (7 * u - 4) * r * r :=
      mul_nonneg (mul_nonneg (by omega) hr) hr
    have h3 : 0 ≤ 2 * (3 * u * u - 14 * u - 3) * r := by
      have huq : 3 * u * u - 14 * u - 3 = 3 * t * t + 64 * t + 322 := by dsimp only [t]; ring
      have hpos : 0 ≤ 3 * u * u - 14 * u - 3 := by rw [huq]; nlinarith
      exact mul_nonneg (by linarith) hr
    have h4 : 0 < u * (u - 12) * (u + 1) :=
      mul_pos (mul_pos (by omega) (by omega)) (by omega)
    linarith
  · have hu12 : u ≤ 12 := by omega
    have hru : 14 ≤ 3 * r + u := by omega
    interval_cases u <;> nlinarith [sq_nonneg r, sq_nonneg (r - 1), sq_nonneg (r - 2), sq_nonneg (r - 3)]

private lemma boundB_e3 {d k : ℤ} (_hd : 15 ≤ d) (hk15 : 15 ≤ k) (hhi : 3 * k ≤ 2 * d + 1) :
    0 < (2 * (2 * d + 1) - 3 * k + 5 - 2 * d) * d * (d - 1) +
        (5 * k - 5) * (d - k + 1) * (d - k) + 12 * d - 2 * (2 * d + 1) * (2 * d + 1 - 1) := by
  let w : ℤ := 2 * d + 1 - 3 * k
  have hw : 0 ≤ w := by dsimp only [w]; omega
  have h8 : 8 * ((2 * (2 * d + 1) - 3 * k + 5 - 2 * d) * d * (d - 1) +
      (5 * k - 5) * (d - k + 1) * (d - k) + 12 * d - 2 * (2 * d + 1) * (2 * d + 1 - 1)) =
      2 * w * w * w + 22 * (k - 1) * w * w + 2 * (19 * k * k - 34 * k + 11) * w +
      2 * (k - 1) * (5 * k * k - 18 * k + 1) := by
    dsimp only [w]; ring
  have h1 : 0 ≤ 2 * w * w * w := by positivity
  have h2 : 0 ≤ 22 * (k - 1) * w * w := mul_nonneg (mul_nonneg (by omega) hw) hw
  have h3 : 0 ≤ 2 * (19 * k * k - 34 * k + 11) * w := by
    have hq : 0 < 19 * k * k - 34 * k + 11 := by nlinarith
    exact mul_nonneg (by linarith) hw
  have h4 : 0 < 2 * (k - 1) * (5 * k * k - 18 * k + 1) := by
    have hq : 0 < 5 * k * k - 18 * k + 1 := by nlinarith
    exact mul_pos (by omega) hq
  linarith

private lemma boundB_pos {d n k : ℤ} (hd : 15 ≤ d) (hk15 : 15 ≤ k)
    (h2d : 2 * d + 1 ≤ n) (h3k : 3 * k ≤ n) (hn3d : n ≤ 3 * d) :
    0 < (2 * n - 3 * k + 5 - 2 * d) * d * (d - 1) +
        (5 * k - 5) * (d - k + 1) * (d - k) + 12 * d - 2 * n * (n - 1) := by
  let b : ℤ := 2 * d * (d - 1) + 2
  let c : ℤ := (-3 * k + 5 - 2 * d) * d * (d - 1) + (5 * k - 5) * (d - k + 1) * (d - k) + 12 * d
  have hrew : ∀ x : ℤ,
      (2 * x - 3 * k + 5 - 2 * d) * d * (d - 1) +
      (5 * k - 5) * (d - k + 1) * (d - k) + 12 * d - 2 * x * (x - 1) =
      -2 * x * x + b * x + c := fun x => by dsimp only [b, c]; ring
  rw [hrew n]
  have hkd : k ≤ d := by omega
  have hR : 0 < -2 * (3 * d) * (3 * d) + b * (3 * d) + c := by
    rw [← hrew (3 * d)]; exact boundB_e1 hd (by omega) hkd
  by_cases hcmp : 2 * d + 1 ≤ 3 * k
  · have hL : 0 < -2 * (3 * k) * (3 * k) + b * (3 * k) + c := by
      rw [← hrew (3 * k)]; exact boundB_e2 hd hcmp hkd
    exact concave_quad_neg_pos (by omega) h3k hn3d hL hR
  · have hL : 0 < -2 * (2 * d + 1) * (2 * d + 1) + b * (2 * d + 1) + c := by
      rw [← hrew (2 * d + 1)]; exact boundB_e3 hd hk15 (by omega)
    exact concave_quad_neg_pos (by omega) h2d hn3d hL hR

private lemma boundA_k2_pos {d n : ℤ} (hd : 8 ≤ d) (h3d : 3 * d ≤ n) (hsq : n ≤ (d - 1) * (d - 1)) :
    0 < (2 * n - 1 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
        (5 + 2 * d) * n * (n - d + 1) - 2 * n * (n - 1) * (d - 1) * (d - 1) := by
  let a : ℤ := 2 * d * d - 6 * d - 3
  let b : ℤ := (d - 1) * (2 * d * d * d - 4 * d * d + 2 * d - 7)
  let c : ℤ := -d * (d - 1) * (d - 1) * (d - 1) * (2 * d + 1)
  have hrew : ∀ x : ℤ,
      (2 * x - 1 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
      (5 + 2 * d) * x * (x - d + 1) - 2 * x * (x - 1) * (d - 1) * (d - 1) =
      -a * x * x + b * x + c := fun x => by dsimp only [a, b, c]; ring
  rw [hrew n]
  have ha : 0 < a := by dsimp only [a]; nlinarith
  have hL : 0 < -a * (3 * d) * (3 * d) + b * (3 * d) + c := by
    rw [← hrew (3 * d)]
    let t : ℤ := d - 8
    have ht : 0 ≤ t := by dsimp only [t]; omega
    have hid : (2 * (3 * d) - 1 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
        (5 + 2 * d) * (3 * d) * (3 * d - d + 1) - 2 * (3 * d) * (3 * d - 1) * (d - 1) * (d - 1) =
        d * (4 * t * t * t * t + 97 * t * t * t + 861 * t * t + 3343 * t + 4942) := by
      dsimp only [t]; ring
    rw [hid]
    apply mul_pos (by omega)
    have h1 : 0 ≤ 4 * t * t * t * t := by positivity
    have h2 : 0 ≤ 97 * t * t * t := by positivity
    have h3 : 0 ≤ 861 * t * t := by positivity
    linarith
  have hR : 0 < -a * ((d - 1) * (d - 1)) * ((d - 1) * (d - 1)) + b * ((d - 1) * (d - 1)) + c := by
    rw [← hrew ((d - 1) * (d - 1))]
    have hid : (2 * ((d - 1) * (d - 1)) - 1 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
        (5 + 2 * d) * ((d - 1) * (d - 1)) * ((d - 1) * (d - 1) - d + 1) -
        2 * ((d - 1) * (d - 1)) * ((d - 1) * (d - 1) - 1) * (d - 1) * (d - 1) =
        2 * (d - 1) * (d - 1) * (d - 1) * (d * d - d - 5) := by ring
    rw [hid]
    have h1 : 0 < 2 * (d - 1) * (d - 1) * (d - 1) :=
      mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have h2 : 0 < d * d - d - 5 := by nlinarith
    exact mul_pos h1 h2
  exact concave_quad_neg_pos ha h3d hsq hL hR

private lemma boundA_kn3_pos {d n : ℤ} (hd : 8 ≤ d) (hn45 : 45 ≤ n) (h3d : 3 * d ≤ n) :
    0 < 5 * n * n * n + (-6 * d * d + 13 * d - 16) * n * n +
        3 * (d - 1) * (d * d * d - 2 * d * d + d + 3) * n -
        3 * d * (d - 1) * (d - 1) * (d - 1) * (2 * d - 5) := by
  by_cases h5d : 5 * d ≤ n
  · have hid : 5 * (5 * n * n * n + (-6 * d * d + 13 * d - 16) * n * n +
        3 * (d - 1) * (d * d * d - 2 * d * d + d + 3) * n -
        3 * d * (d - 1) * (d - 1) * (d - 1) * (2 * d - 5)) =
        n * (5 * n - 3 * d * d + 5 * d) * (5 * n - 3 * d * d + 5 * d) +
        5 * (3 * d - 16) * n * n +
        (6 * d * d * d * d - 15 * d * d * d + 20 * d * d + 30 * d - 45) * n -
        15 * d * (d - 1) * (d - 1) * (d - 1) * (2 * d - 5) := by ring
    have hsq : 0 ≤ n * (5 * n - 3 * d * d + 5 * d) * (5 * n - 3 * d * d + 5 * d) := by
      have hsq2 : 0 ≤ (5 * n - 3 * d * d + 5 * d) * (5 * n - 3 * d * d + 5 * d) := mul_self_nonneg _
      nlinarith
    have hq2 : 0 ≤ 5 * (3 * d - 16) * n * n :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have hcoeff : 0 ≤ 6 * d * d * d * d - 15 * d * d * d + 20 * d * d + 30 * d - 45 := by
      let t : ℤ := d - 8
      have ht : 0 ≤ t := by dsimp only [t]; omega
      have hrew : 6 * d * d * d * d - 15 * d * d * d + 20 * d * d + 30 * d - 45 =
          6 * t * t * t * t + 177 * t * t * t + 1964 * t * t + 9758 * t + 18371 := by
        dsimp only [t]; ring
      rw [hrew]; positivity
    have hlin : (6 * d * d * d * d - 15 * d * d * d + 20 * d * d + 30 * d - 45) * (5 * d) ≤
        (6 * d * d * d * d - 15 * d * d * d + 20 * d * d + 30 * d - 45) * n :=
      mul_le_mul_of_nonneg_left h5d hcoeff
    have hdiff : (6 * d * d * d * d - 15 * d * d * d + 20 * d * d + 30 * d - 45) * (5 * d) -
        15 * d * (d - 1) * (d - 1) * (d - 1) * (2 * d - 5) =
        5 * d * (18 * d * d * d - 43 * d * d + 81 * d - 60) := by ring
    have hdpos : 0 < 5 * d * (18 * d * d * d - 43 * d * d + 81 * d - 60) := by
      apply mul_pos (by omega)
      let t : ℤ := d - 8
      have ht : 0 ≤ t := by dsimp only [t]; omega
      have hrew : 18 * d * d * d - 43 * d * d + 81 * d - 60 =
          18 * t * t * t + 389 * t * t + 2849 * t + 7052 := by dsimp only [t]; ring
      rw [hrew]; positivity
    linarith
  · have hd10 : 10 ≤ d := by omega
    by_cases hd10eq : d = 10
    · subst hd10eq
      have hn49 : n ≤ 49 := by omega
      interval_cases n <;> norm_num
    · have hd11 : 11 ≤ d := by omega
      let s : ℤ := n - 3 * d
      have hs0 : 0 ≤ s := by dsimp only [s]; omega
      have hs2d : s ≤ 2 * d := by dsimp only [s]; omega
      have hns : n = 3 * d + s := by dsimp only [s]; omega
      have hid : 5 * n * n * n + (-6 * d * d + 13 * d - 16) * n * n +
          3 * (d - 1) * (d * d * d - 2 * d * d + d + 3) * n -
          3 * d * (d - 1) * (d - 1) * (d - 1) * (2 * d - 5) =
          5 * s * s * s + 2 * (3 * d * d - 29 * d + 8) * s * (2 * d - s) +
          (3 * d * d * d * d - 57 * d * d * d + 338 * d * d - 122 * d - 9) * s +
          3 * d * (d * d * d * d - 16 * d * d * d + 72 * d * d - 25 * d - 14) := by
        rw [hns]; ring
      rw [hid]
      have h1 : 0 ≤ 5 * s * s * s := by positivity
      have h2 : 0 ≤ 2 * (3 * d * d - 29 * d + 8) * s * (2 * d - s) := by
        have hq : 0 < 3 * d * d - 29 * d + 8 := by nlinarith
        exact mul_nonneg (mul_nonneg (by linarith) hs0) (by omega)
      let t : ℤ := d - 11
      have ht : 0 ≤ t := by dsimp only [t]; omega
      have h3 : 0 ≤ (3 * d * d * d * d - 57 * d * d * d + 338 * d * d - 122 * d - 9) * s := by
        have hrew : 3 * d * d * d * d - 57 * d * d * d + 338 * d * d - 122 * d - 9 =
            3 * t * t * t * t + 75 * t * t * t + 635 * t * t + 2595 * t + 7603 := by
          dsimp only [t]; ring
        have hpos : 0 ≤ 3 * d * d * d * d - 57 * d * d * d + 338 * d * d - 122 * d - 9 := by
          rw [hrew]; positivity
        exact mul_nonneg hpos hs0
      have h4 : 0 < 3 * d * (d * d * d * d - 16 * d * d * d + 72 * d * d - 25 * d - 14) := by
        apply mul_pos (by omega)
        have hrew : d * d * d * d - 16 * d * d * d + 72 * d * d - 25 * d - 14 =
            t * t * t * t + 28 * t * t * t + 270 * t * t + 1075 * t + 1768 := by
          dsimp only [t]; ring
        rw [hrew]; positivity
      linarith

private lemma boundA_pos {d n k : ℤ} (hd : 8 ≤ d) (hk15 : 15 ≤ k) (h3k : 3 * k ≤ n)
    (h3d : 3 * d ≤ n) (hsq : n ≤ (d - 1) * (d - 1)) :
    0 < (2 * n - 3 * k + 5 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
        (5 * k - 5 + 2 * d) * n * (n - d + 1) - 2 * n * (n - 1) * (d - 1) * (d - 1) := by
  have hn45 : 45 ≤ n := by omega
  have hF2 := boundA_k2_pos hd h3d hsq
  have hP13 := boundA_kn3_pos hd hn45 h3d
  have hconv : (n - 6) * (3 * ((2 * n - 3 * k + 5 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
      (5 * k - 5 + 2 * d) * n * (n - d + 1) - 2 * n * (n - 1) * (d - 1) * (d - 1))) =
      (3 * k - 6) * (5 * n * n * n + (-6 * d * d + 13 * d - 16) * n * n +
        3 * (d - 1) * (d * d * d - 2 * d * d + d + 3) * n -
        3 * d * (d - 1) * (d - 1) * (d - 1) * (2 * d - 5)) +
      (n - 3 * k) * (3 * ((2 * n - 1 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
        (5 + 2 * d) * n * (n - d + 1) - 2 * n * (n - 1) * (d - 1) * (d - 1))) := by ring
  have h1 : 0 < (3 * k - 6) * (5 * n * n * n + (-6 * d * d + 13 * d - 16) * n * n +
      3 * (d - 1) * (d * d * d - 2 * d * d + d + 3) * n -
      3 * d * (d - 1) * (d - 1) * (d - 1) * (2 * d - 5)) := mul_pos (by omega) hP13
  have h2 : 0 ≤ (n - 3 * k) * (3 * ((2 * n - 1 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
      (5 + 2 * d) * n * (n - d + 1) - 2 * n * (n - 1) * (d - 1) * (d - 1))) :=
    mul_nonneg (by omega) (by linarith)
  have hprod : 0 < (n - 6) * (3 * ((2 * n - 3 * k + 5 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
      (5 * k - 5 + 2 * d) * n * (n - d + 1) - 2 * n * (n - 1) * (d - 1) * (d - 1))) := by
    linarith
  by_contra hle; push Not at hle
  have hnp : (n - 6) * (3 * ((2 * n - 3 * k + 5 - 2 * d) * d * (d - 1) * (d - 1) * (d - 1) +
      (5 * k - 5 + 2 * d) * n * (n - d + 1) - 2 * n * (n - 1) * (d - 1) * (d - 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by omega) (by linarith)
  linarith

/-- Incidence double-counting lemma: `∑ a ∈ S0, a.card = ∑ x : Fin n, (S0.filter (x ∈ ·)).card`. -/
private lemma linear_space_inc_sum {n : ℕ} (S0 : Finset (Finset (Fin n))) :
    ∑ a ∈ S0, a.card = ∑ x : Fin n, (S0.filter (x ∈ ·)).card := by
  calc ∑ a ∈ S0, a.card
      = ∑ a ∈ S0, ∑ x : Fin n, if x ∈ a then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext x; simp
    _ = ∑ x : Fin n, ∑ a ∈ S0, if x ∈ a then 1 else 0 := Finset.sum_comm
    _ = ∑ x : Fin n, (S0.filter (x ∈ ·)).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]

/-- Unconditional elimination of `n = 14` whenever `29 ≤ S0.card` (`n + 15 ≤ S0.card`). -/
theorem not_S0_n14 {n : ℕ} (hn14 : n = 14) {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card)
    (hcard : 29 ≤ S0.card) : False := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun x => (S0.filter (x ∈ ·)).card) huniv_ne
  let d := (S0.filter (p ∈ ·)).card
  have h2d : 2 * d + 1 ≤ n := by
    have h1 := (linear_space_pt_deg_sum hlin hge3 p).2
    dsimp only [d]; omega
  have hinc_lb : 3 * S0.card ≤ ∑ a ∈ S0, a.card := by
    calc 3 * S0.card = ∑ _a ∈ S0, 3 := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ a ∈ S0, a.card := Finset.sum_le_sum fun a ha => hge3 a ha
  have hinc_ub : ∑ x : Fin n, (S0.filter (x ∈ ·)).card ≤ n * d := by
    calc ∑ x : Fin n, (S0.filter (x ∈ ·)).card
        ≤ ∑ _x : Fin n, d := Finset.sum_le_sum fun x _ => hp_max x (Finset.mem_univ x)
      _ = n * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have heq := linear_space_inc_sum S0
  subst hn14
  omega

/-- Common degree-and-Region-1 setup for `(n+1)`-critical `S0` of size `n + k`. -/
private lemma crit_deg_and_reg1 {n k : ℕ} (hn14 : 14 ≤ n) (hk2 : 2 ≤ k)
    {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card)
    (hcardk : S0.card = n + k)
    (hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) :
    (∀ a ∈ S0, n ≤ ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ∃ p : Fin n, let d := (S0.filter (p ∈ ·)).card
      (∀ x : Fin n, (S0.filter (x ∈ ·)).card ≤ d) ∧
      2 ≤ d ∧ 2 * d + 1 ≤ n ∧ n ≤ (d - 1) * (d - 1) := by
  have hS0_deg : ∀ a ∈ S0, n ≤ ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card := by
    intro a ha
    by_contra hlt
    obtain ⟨c, hc⟩ := hcrit a ha
    let used := ((S0.erase a).filter fun b => (a ∩ b).Nonempty).image c
    have hused_lt : used.card < n := (Finset.card_image_le).trans_lt (by omega)
    have hfree : 0 < (Finset.univ \ used).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨ca, hca⟩ := Finset.card_pos.mp hfree
    have hca_not : ca ∉ used := (Finset.mem_sdiff.mp hca).2
    apply hbad
    refine ⟨fun x => if x = a then ca else c x, fun x hx y hy hxy hmt heq => ?_⟩
    dsimp only at heq
    by_cases hxa : x = a <;> by_cases hya : y = a
    · exact hxy (hxa.trans hya.symm)
    · rw [if_pos hxa, if_neg hya] at heq; subst hxa
      exact hca_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hya, hy⟩, hmt⟩, heq.symm⟩)
    · rw [if_neg hxa, if_pos hya] at heq; subst hya
      exact hca_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hx⟩, by rw [Finset.inter_comm]; exact hmt⟩, heq⟩)
    · rw [if_neg hxa, if_neg hya] at heq
      exact hc x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy hmt heq
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun x => (S0.filter (x ∈ ·)).card) huniv_ne
  let d := (S0.filter (p ∈ ·)).card
  have hdp_le : ∀ x : Fin n, (S0.filter (x ∈ ·)).card ≤ d := fun x => hp_max x (Finset.mem_univ x)
  have h2d_le : 2 * d + 1 ≤ n := by
    have h1 := (linear_space_pt_deg_sum hlin hge3 p).2
    dsimp only [d]; omega
  have ha_mul_d : ∀ a ∈ S0, n ≤ a.card * (d - 1) := by
    intro a ha
    have h1 := linear_space_block_deg_eq_pt_sum hlin ha
    have h2 : ∑ x ∈ a, ((S0.filter (x ∈ ·)).card - 1) ≤ ∑ _x ∈ a, (d - 1) :=
      Finset.sum_le_sum fun x _ => Nat.sub_le_sub_right (hdp_le x) 1
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 := hS0_deg a ha
    omega
  have hd_ge2 : 2 ≤ d := by
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by omega : 0 < S0.card)
    have h1 := ha_mul_d a0 ha0
    by_contra hlt
    have hd1 : d - 1 = 0 := by omega
    rw [hd1, mul_zero] at h1; omega
  have hpair_cap : ∑ a ∈ S0, a.card * (a.card - 1) ≤ n * (n - 1) := linear_space_pair_sum hlin
  have hreg1 : n ≤ (d - 1) * (d - 1) := by
    by_contra hlt; push Not at hlt
    have hall_ge_d : ∀ a ∈ S0, d ≤ a.card := by
      intro a ha
      have h1 := ha_mul_d a ha
      by_contra hlt2
      have hle : a.card ≤ d - 1 := by omega
      have hmul : a.card * (d - 1) ≤ (d - 1) * (d - 1) := Nat.mul_le_mul_right _ hle
      omega
    have hsum_ge : (n + k) * n ≤ ∑ a ∈ S0, a.card * (a.card - 1) := by
      calc (n + k) * n = ∑ _a ∈ S0, n := by rw [Finset.sum_const, smul_eq_mul, hcardk]
        _ ≤ ∑ a ∈ S0, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
          have h1 := ha_mul_d a ha
          have h2 := hall_ge_d a ha
          have h3 : a.card * (d - 1) ≤ a.card * (a.card - 1) := Nat.mul_le_mul_left _ (by omega)
          omega
    have hgt : n * (n - 1) < (n + k) * n := by
      have h1 : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have h2 : n * n ≤ (n + k) * n := Nat.mul_le_mul_right n (by omega)
      omega
    omega
  exact ⟨hS0_deg, p, hdp_le, hd_ge2, h2d_le, hreg1⟩

private lemma boundB_nat_false {d n k u_off : ℕ}
    (hd15 : 15 ≤ d) (hk15 : 15 ≤ k) (h2d : 2 * d + 1 ≤ n) (h3k : 3 * k ≤ n) (hn3d : n ≤ 3 * d)
    (huo : 2 * u_off ≤ 3 * k - 5) (huod : u_off + d ≤ n)
    (hAB : (d - (k - 1)) * (d - k) ≤ d * (d - 1))
    (hcapB : (n - u_off - d) * (d * (d - 1)) + (k + u_off) * ((d - (k - 1)) * (d - k)) + 6 * d ≤
      n * (n - 1)) : False := by
  have hkd : k ≤ d := by omega
  have hcapB' : ((n : ℤ) - (u_off : ℤ) - (d : ℤ)) * ((d : ℤ) * ((d : ℤ) - 1)) +
      ((k : ℤ) + (u_off : ℤ)) * (((d : ℤ) - (k : ℤ) + 1) * ((d : ℤ) - (k : ℤ))) + 6 * (d : ℤ) ≤
      (n : ℤ) * ((n : ℤ) - 1) := by
    zify [show 1 ≤ n by omega, show 1 ≤ d by omega, show 1 ≤ k by omega,
          show k - 1 ≤ d by omega, show k ≤ d by omega,
          show u_off ≤ n by omega, show d ≤ n - u_off by omega] at hcapB
    have hdk1 : ((d : ℤ) - ((k : ℤ) - 1)) = (d : ℤ) - (k : ℤ) + 1 := by ring
    rw [hdk1] at hcapB; exact hcapB
  have hABz : ((d : ℤ) - (k : ℤ) + 1) * ((d : ℤ) - (k : ℤ)) ≤ (d : ℤ) * ((d : ℤ) - 1) := by
    zify [show 1 ≤ d by omega, show 1 ≤ k by omega, show k - 1 ≤ d by omega, show k ≤ d by omega] at hAB
    linarith
  have hgap : 0 ≤ (3 * (k : ℤ) - 5 - 2 * (u_off : ℤ)) *
      ((d : ℤ) * ((d : ℤ) - 1) - ((d : ℤ) - (k : ℤ) + 1) * ((d : ℤ) - (k : ℤ))) :=
    mul_nonneg (by omega) (by linarith)
  have hgt := boundB_pos (d := (d : ℤ)) (n := (n : ℤ)) (k := (k : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega)
  linarith

private lemma boundA_nat_false {d n k u_off : ℕ}
    (hd8 : 8 ≤ d) (hk15 : 15 ≤ k) (h3k : 3 * k ≤ n) (h3d : 3 * d ≤ n)
    (hreg1 : n ≤ (d - 1) * (d - 1)) (huo : 2 * u_off ≤ 3 * k - 5) (huod : u_off + d ≤ n)
    (hAB : n * (n - (d - 1)) ≤ d * (d - 1) * ((d - 1) * (d - 1)))
    (hcapA : (n - u_off - d) * (d * (d - 1) * ((d - 1) * (d - 1))) +
      (k + u_off + d) * (n * (n - (d - 1))) ≤ n * (n - 1) * ((d - 1) * (d - 1))) : False := by
  have hcapA' : ((n : ℤ) - (u_off : ℤ) - (d : ℤ)) * ((d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) - 1) * ((d : ℤ) - 1)) +
      ((k : ℤ) + (u_off : ℤ) + (d : ℤ)) * ((n : ℤ) * ((n : ℤ) - (d : ℤ) + 1)) ≤
      (n : ℤ) * ((n : ℤ) - 1) * ((d : ℤ) - 1) * ((d : ℤ) - 1) := by
    zify [show 1 ≤ n by omega, show 1 ≤ d by omega, show d - 1 ≤ n by omega,
          show u_off ≤ n by omega, show d ≤ n - u_off by omega] at hcapA
    have hnd : (n : ℤ) - ((d : ℤ) - 1) = (n : ℤ) - (d : ℤ) + 1 := by ring
    rw [hnd] at hcapA; linarith
  have hABz : (n : ℤ) * ((n : ℤ) - (d : ℤ) + 1) ≤ (d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) - 1) * ((d : ℤ) - 1) := by
    zify [show 1 ≤ d by omega, show d - 1 ≤ n by omega] at hAB
    have hnd : (n : ℤ) - ((d : ℤ) - 1) = (n : ℤ) - (d : ℤ) + 1 := by ring
    rw [hnd] at hAB; linarith
  have hgap : 0 ≤ (3 * (k : ℤ) - 5 - 2 * (u_off : ℤ)) *
      ((d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) - 1) * ((d : ℤ) - 1) - (n : ℤ) * ((n : ℤ) - (d : ℤ) + 1)) :=
    mul_nonneg (by omega) (by linarith)
  have hgt := boundA_pos (d := (d : ℤ)) (n := (n : ℤ)) (k := (k : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by
      zify [show 1 ≤ d by omega] at hreg1; exact hreg1)
  linarith

private lemma mul_sub_D1 {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) :
    a * (a - 1) * ((d - 1) * (d - 1)) = (a * (d - 1)) * (a * (d - 1) - (d - 1)) := by
  have hle : d - 1 ≤ a * (d - 1) := by
    calc d - 1 = 1 * (d - 1) := (Nat.one_mul _).symm
      _ ≤ a * (d - 1) := Nat.mul_le_mul_right _ ha
  zify [ha, hd, hle]
  ring

/-- **WAVE 15 LINEAR-FRACTION ELIMINATION**:
Unconditionally for ALL `n ≥ 14` and ALL `15 ≤ k` with `3 * k ≤ n`, NO `(n+1)`-critical
linear hypergraph `S0` of blocks of size `≥ 3` can have `S0.card = n + k`!
100% algebraic, zero finite tables! -/
theorem not_S0_card_le_four_thirds {n k : ℕ} (hn14 : 14 ≤ n) (hk15 : 15 ≤ k) (h3k : 3 * k ≤ n)
    {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card)
    (hcardk : S0.card = n + k)
    (hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) :
    False := by
  have hn45 : 45 ≤ n := by omega
  obtain ⟨hS0_deg, p, hdp_le, hd_ge2, h2d_le, hreg1⟩ :=
    crit_deg_and_reg1 hn14 (by omega) hlin hge3 hcardk hcrit hbad
  let d := (S0.filter (p ∈ ·)).card
  change n ≤ (d - 1) * (d - 1) at hreg1
  change 2 * d + 1 ≤ n at h2d_le
  change 2 ≤ d at hd_ge2
  have hd8 : 8 ≤ d := by
    by_contra hlt
    have hd7 : d - 1 ≤ 6 := by omega
    have hsq : (d - 1) * (d - 1) ≤ 6 * 6 := Nat.mul_le_mul hd7 hd7
    omega
  obtain ⟨m, U_sg, _R_sm, hm1, hm2, hUsg_S0, _, _, hUsg_ge, _, hUsg_univ, _, _⟩ :=
    comps_three_piece_of_crit_card (by omega) (by omega) (by omega) hcardk hcrit hbad
  let u_off := k - 2 + (k - 1) / 2
  have huo_le : 2 * u_off ≤ 3 * k - 5 := by dsimp only [u_off]; omega
  have huod_le : u_off + d ≤ n - 3 := by omega
  have hU_ge : n - u_off ≤ U_sg.card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hU_ge
  have hUS0 : U ⊆ S0 := hUsub.trans hUsg_S0
  let R := S0 \ U
  have hRcard : R.card = k + u_off := by
    have h1 := Finset.card_sdiff_add_card_eq_card hUS0
    dsimp only [R] at *; omega
  let U_in := U.filter (p ∈ ·)
  let U_out := U.filter (p ∉ ·)
  let R_in := R.filter (p ∈ ·)
  let R_out := R.filter (p ∉ ·)
  let sp := U_in.card
  let sr := R_in.card
  have hUd : Disjoint U_in U_out := by
    rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hUeq : U_in ∪ U_out = U := by
    ext a; simp only [U_in, U_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hRd : Disjoint R_in R_out := by
    rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hReq : R_in ∪ R_out = R := by
    ext a; simp only [R_in, R_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hU_part : U_in.card + U_out.card = n - u_off := by
    rw [← Finset.card_union_of_disjoint hUd, hUeq, hUcard]
  have hR_part : R_in.card + R_out.card = k + u_off := by
    rw [← Finset.card_union_of_disjoint hRd, hReq, hRcard]
  have hsp_sr : sp + sr = d := by
    have hdisj : Disjoint U_in R_in := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha2).1).2 (Finset.mem_filter.mp ha1).1
    have hun : U_in ∪ R_in = S0.filter (p ∈ ·) := by
      ext a; simp only [U_in, R_in, R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨hu, hp⟩ | ⟨⟨ha, _⟩, hp⟩)
        · exact ⟨hUS0 hu, hp⟩
        · exact ⟨ha, hp⟩
      · rintro ⟨ha, hp⟩
        by_cases hu : a ∈ U
        · exact Or.inl ⟨hu, hp⟩
        · exact Or.inr ⟨⟨ha, hu⟩, hp⟩
    dsimp only [sp, sr, d]; rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hUout_ge_d : ∀ u ∈ U_out, d ≤ u.card := by
    intro u hu
    obtain ⟨huU, hpnu⟩ := Finset.mem_filter.mp hu
    exact linear_space_nonmem_deg_le hlin (Finset.filter_subset _ _) (hUS0 huU) hpnu
      (fun a ha => (Finset.mem_filter.mp ha).2)
      (fun a ha => hUsg_univ u (hUsub huU) a (Finset.mem_filter.mp ha).1
        (fun he => hpnu (he ▸ (Finset.mem_filter.mp ha).2)))
  have hpair_cap : ∑ a ∈ S0, a.card * (a.card - 1) ≤ n * (n - 1) := linear_space_pair_sum hlin
  have hsum4 : ∑ a ∈ S0, a.card * (a.card - 1) =
      (∑ a ∈ U_in, a.card * (a.card - 1)) +
      (∑ a ∈ U_out, a.card * (a.card - 1)) +
      (∑ a ∈ R_in, a.card * (a.card - 1)) +
      (∑ a ∈ R_out, a.card * (a.card - 1)) := by
    have hUR : U ∪ R = S0 := Finset.union_sdiff_of_subset hUS0
    have hURd : Disjoint U R := Finset.disjoint_sdiff
    rw [← hUR, Finset.sum_union hURd, ← hUeq, Finset.sum_union hUd, ← hReq, Finset.sum_union hRd]
    omega
  by_cases hn3d : n ≤ 3 * d
  · -- Case 1: 2*d + 1 <= n <= 3*d, so 15 <= d and k <= d! Use Bound B!
    have hd15 : 15 ≤ d := by omega
    have hkd : k ≤ d := by omega
    have hRout_ge : ∀ r ∈ R_out, d - (k - 1) ≤ r.card := by
      intro r hr
      obtain ⟨hrR, hpnr⟩ := Finset.mem_filter.mp hr
      have hrS0 : r ∈ S0 := (Finset.mem_sdiff.mp hrR).1
      let Tp := S0.filter (p ∈ ·)
      let hit := Tp.filter fun a => (r ∩ a).Nonempty
      have hhit_le : hit.card ≤ r.card :=
        linear_space_nonmem_deg_le hlin ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hrS0 hpnr
          (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2)
          (fun a ha => (Finset.mem_filter.mp ha).2)
      have hmiss_sub : Tp.filter (fun a => ¬ (r ∩ a).Nonempty) ⊆
          (S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty := by
        intro a ha
        obtain ⟨haTp, hnm⟩ := Finset.mem_filter.mp ha
        obtain ⟨haS0, hpa⟩ := Finset.mem_filter.mp haTp
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hpnr (h ▸ hpa), haS0⟩, hnm⟩
      have hmiss_k1 : ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ k - 1 := by
        have hd1 : Disjoint ((S0.erase r).filter fun a => (r ∩ a).Nonempty)
            ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty) := by
          rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hu1 : ((S0.erase r).filter fun a => (r ∩ a).Nonempty) ∪
            ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty) = S0.erase r := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        have h1 : ((S0.erase r).filter fun a => (r ∩ a).Nonempty).card +
            ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card = (S0.erase r).card := by
          rw [← Finset.card_union_of_disjoint hd1, hu1]
        have h2 := hS0_deg r hrS0
        have h3 := Finset.card_erase_of_mem hrS0
        omega
      have hd2 : Disjoint hit (Tp.filter fun a => ¬ (r ∩ a).Nonempty) := by
        rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu2 : hit ∪ Tp.filter (fun a => ¬ (r ∩ a).Nonempty) = Tp := by
        ext a; simp only [hit, Finset.mem_union, Finset.mem_filter]; tauto
      have hpart : hit.card + (Tp.filter fun a => ¬ (r ∩ a).Nonempty).card = d := by
        rw [← Finset.card_union_of_disjoint hd2, hu2]
      have hle := Finset.card_le_card hmiss_sub
      omega
    have hsum_Uout : U_out.card * (d * (d - 1)) ≤ ∑ a ∈ U_out, a.card * (a.card - 1) := by
      calc U_out.card * (d * (d - 1)) = ∑ _a ∈ U_out, d * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ U_out, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul (hUout_ge_d a ha) (Nat.sub_le_sub_right (hUout_ge_d a ha) 1)
    have hsum_Rout : R_out.card * ((d - (k - 1)) * (d - k)) ≤ ∑ a ∈ R_out, a.card * (a.card - 1) := by
      calc R_out.card * ((d - (k - 1)) * (d - k))
          = ∑ _a ∈ R_out, (d - (k - 1)) * (d - k) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ R_out, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
            have h1 := hRout_ge a ha
            have h2 : d - k = (d - (k - 1)) - 1 := by omega
            rw [h2]; exact Nat.mul_le_mul h1 (Nat.sub_le_sub_right h1 1)
    have hsum_Uin : sp * 6 ≤ ∑ a ∈ U_in, a.card * (a.card - 1) := by
      calc sp * 6 = ∑ _a ∈ U_in, 3 * (3 - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ U_in, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul (hge3 a (hUS0 (Finset.mem_filter.mp ha).1))
              (Nat.sub_le_sub_right (hge3 a (hUS0 (Finset.mem_filter.mp ha).1)) 1)
    have hsum_Rin : sr * 6 ≤ ∑ a ∈ R_in, a.card * (a.card - 1) := by
      calc sr * 6 = ∑ _a ∈ R_in, 3 * (3 - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ R_in, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul (hge3 a (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1)
              (Nat.sub_le_sub_right (hge3 a (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1) 1)
    have hAB : (d - (k - 1)) * (d - k) ≤ d * (d - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hUout_eq : U_out.card = (n - u_off - d) + sr := by omega
    have hRout_eq : R_out.card + sr = k + u_off := by omega
    have hmono_sp : (n - u_off - d) * (d * (d - 1)) + (k + u_off) * ((d - (k - 1)) * (d - k)) ≤
        U_out.card * (d * (d - 1)) + R_out.card * ((d - (k - 1)) * (d - k)) := by
      rw [hUout_eq, ← hRout_eq, Nat.add_mul, Nat.add_mul]
      have hsr_mul : sr * ((d - (k - 1)) * (d - k)) ≤ sr * (d * (d - 1)) := Nat.mul_le_mul_left sr hAB
      omega
    have hcapB : (n - u_off - d) * (d * (d - 1)) + (k + u_off) * ((d - (k - 1)) * (d - k)) + 6 * d ≤
        n * (n - 1) := by omega
    exact boundB_nat_false hd15 hk15 h2d_le h3k hn3d huo_le (by omega) hAB hcapB
  · -- Case 2: 3*d < n <= (d - 1)^2, 8 <= d! Use Bound A!
    have h3d : 3 * d ≤ n := by omega
    have ha_mul_d : ∀ a ∈ S0, n ≤ a.card * (d - 1) := by
      intro a ha
      have h1 := linear_space_block_deg_eq_pt_sum hlin ha
      have h2 : ∑ x ∈ a, ((S0.filter (x ∈ ·)).card - 1) ≤ ∑ _x ∈ a, (d - 1) :=
        Finset.sum_le_sum fun x _ => Nat.sub_le_sub_right (hdp_le x) 1
      rw [Finset.sum_const, smul_eq_mul] at h2
      have h3 := hS0_deg a ha
      omega
    let D1 := (d - 1) * (d - 1)
    have hmul_other : ∀ a ∈ S0, n * (n - (d - 1)) ≤ a.card * (a.card - 1) * D1 := by
      intro a ha
      have h1 := ha_mul_d a ha
      have h2 := mul_sub_D1 (show 1 ≤ a.card by have := hge3 a ha; omega) (show 1 ≤ d by omega)
      dsimp only [D1]
      rw [h2]
      exact Nat.mul_le_mul h1 (Nat.sub_le_sub_right h1 (d - 1))
    have hS_other_eq : U_out ∪ (S0 \ U_out) = S0 :=
      Finset.union_sdiff_of_subset ((Finset.filter_subset _ _).trans hUS0)
    have hS_other_disj : Disjoint U_out (S0 \ U_out) := Finset.disjoint_sdiff
    have hS_other_card : (S0 \ U_out).card = k + u_off + sp := by
      have h1 := Finset.card_sdiff_add_card_eq_card ((Finset.filter_subset (p ∉ ·) U).trans hUS0)
      change (S0 \ U_out).card + U_out.card = S0.card at h1
      omega
    have hsum_all : (∑ a ∈ U_out, a.card * (a.card - 1) * D1) +
        (∑ a ∈ S0 \ U_out, a.card * (a.card - 1) * D1) ≤ n * (n - 1) * D1 := by
      rw [← Finset.sum_union hS_other_disj, hS_other_eq, ← Finset.sum_mul]
      exact Nat.mul_le_mul_right D1 hpair_cap
    have hsum_Uout : U_out.card * (d * (d - 1) * D1) ≤ ∑ a ∈ U_out, a.card * (a.card - 1) * D1 := by
      calc U_out.card * (d * (d - 1) * D1)
          = ∑ _a ∈ U_out, d * (d - 1) * D1 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ U_out, a.card * (a.card - 1) * D1 := Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul_right D1 (Nat.mul_le_mul (hUout_ge_d a ha) (Nat.sub_le_sub_right (hUout_ge_d a ha) 1))
    have hsum_other : (k + u_off + sp) * (n * (n - (d - 1))) ≤ ∑ a ∈ S0 \ U_out, a.card * (a.card - 1) * D1 := by
      calc (k + u_off + sp) * (n * (n - (d - 1)))
          = ∑ _a ∈ S0 \ U_out, n * (n - (d - 1)) := by rw [Finset.sum_const, smul_eq_mul, hS_other_card]
        _ ≤ ∑ a ∈ S0 \ U_out, a.card * (a.card - 1) * D1 :=
            Finset.sum_le_sum fun a ha => hmul_other a (Finset.mem_sdiff.mp ha).1
    have hAB : n * (n - (d - 1)) ≤ d * (d - 1) * D1 := by
      have h1 : n ≤ d * (d - 1) := by
        have hdd : (d - 1) * (d - 1) ≤ d * (d - 1) := Nat.mul_le_mul_right (d - 1) (by omega)
        omega
      have h2 : n - (d - 1) ≤ D1 := by dsimp only [D1]; omega
      exact Nat.mul_le_mul h1 h2
    have hUout_eq : U_out.card = (n - u_off - d) + sr := by omega
    have hother_eq : (k + u_off + sp) + sr = k + u_off + d := by omega
    have hmono_sp : (n - u_off - d) * (d * (d - 1) * D1) + (k + u_off + d) * (n * (n - (d - 1))) ≤
        U_out.card * (d * (d - 1) * D1) + (k + u_off + sp) * (n * (n - (d - 1))) := by
      have hsr_mul : sr * (n * (n - (d - 1))) ≤ sr * (d * (d - 1) * D1) := Nat.mul_le_mul_left sr hAB
      have h1 : U_out.card * (d * (d - 1) * D1) =
          (n - u_off - d) * (d * (d - 1) * D1) + sr * (d * (d - 1) * D1) := by
        rw [hUout_eq, Nat.add_mul]
      have h2 : (k + u_off + d) * (n * (n - (d - 1))) =
          (k + u_off + sp) * (n * (n - (d - 1))) + sr * (n * (n - (d - 1))) := by
        rw [← hother_eq, Nat.add_mul]
      omega
    have hcapA : (n - u_off - d) * (d * (d - 1) * D1) + (k + u_off + d) * (n * (n - (d - 1))) ≤
        n * (n - 1) * D1 := by omega
    exact boundA_nat_false hd8 hk15 h3k h3d hreg1 huo_le (by omega) hAB hcapA

/-- Pure-`Nat` finite 3-piece checker for `k = 15`, `15 ≤ n ≤ 44`, `4 ≤ d ≤ 21`,
excluding the single parity case `(n = 15, d = 7, m = 2)`. -/
private def tiny3Ok15Fast (d n U_sz Rs_sz Rb_sz m_u m_s m_b sz_u sz_s sz_b p_mu p_ms p_mb p_zu p_zs p_zb sp ss : ℕ) : Bool :=
  let sb := d - sp - ss
  if sb > Rb_sz then true
  else if sp * (m_u - 1) + ss * (m_s - 1) + sb * (m_b - 1) > n - 1 then true
  else
    let inc :=
      sp * m_u + (U_sz - sp) * sz_u +
      ss * m_s + (Rs_sz - ss) * sz_s +
      sb * m_b + (Rb_sz - sb) * sz_b
    if n * d < inc then true
    else
      let pairs :=
        sp * p_mu + (U_sz - sp) * p_zu +
        ss * p_ms + (Rs_sz - ss) * p_zs +
        sb * p_mb + (Rb_sz - sb) * p_zb
      decide (n * (n - 1) < pairs)

private def tiny3Ok15 (d n m sp ss : ℕ) : Bool :=
  let U_sz := n - (13 + m)
  let Rs_sz := 5 * (m - 1)
  if U_sz + Rs_sz > n + 15 then true
  else
    let Rb_sz := n + 15 - U_sz - Rs_sz
    if sp > d ∨ sp > U_sz ∨ ss > d - sp ∨ ss > Rs_sz then true
    else
      let miss_s := (18 - 2 * m) / 2
      let miss_b := 16 - 2 * m
      let m_u := max 3 ((n + 14 + d - 2) / (d - 1))
      let m_s := max 3 ((n + 14 - miss_s + d - 2) / (d - 1))
      let m_b := max 3 ((n + 14 - miss_b + d - 2) / (d - 1))
      let sz_u := max d m_u
      let sz_s := max 3 (max (d - miss_s) m_s)
      let sz_b := max 3 (max (d - miss_b) m_b)
      tiny3Ok15Fast d n U_sz Rs_sz Rb_sz m_u m_s m_b sz_u sz_s sz_b
        (m_u * (m_u - 1)) (m_s * (m_s - 1)) (m_b * (m_b - 1))
        (sz_u * (sz_u - 1)) (sz_s * (sz_s - 1)) (sz_b * (sz_b - 1)) sp ss

private def tiny3Box15ForNDM (d n m : ℕ) : Bool :=
  let U_sz := n - (13 + m)
  let Rs_sz := 5 * (m - 1)
  if U_sz + Rs_sz > n + 15 then true
  else
    let Rb_sz := n + 15 - U_sz - Rs_sz
    let miss_s := (18 - 2 * m) / 2
    let miss_b := 16 - 2 * m
    let m_u := max 3 ((n + 14 + d - 2) / (d - 1))
    let m_s := max 3 ((n + 14 - miss_s + d - 2) / (d - 1))
    let m_b := max 3 ((n + 14 - miss_b + d - 2) / (d - 1))
    let sz_u := max d m_u
    let sz_s := max 3 (max (d - miss_s) m_s)
    let sz_b := max 3 (max (d - miss_b) m_b)
    let p_mu := m_u * (m_u - 1)
    let p_ms := m_s * (m_s - 1)
    let p_mb := m_b * (m_b - 1)
    let p_zu := sz_u * (sz_u - 1)
    let p_zs := sz_s * (sz_s - 1)
    let p_zb := sz_b * (sz_b - 1)
    (List.range (min d U_sz + 1)).all fun sp =>
      (List.range (min (d - sp) Rs_sz + 1)).all fun ss =>
        tiny3Ok15Fast d n U_sz Rs_sz Rb_sz m_u m_s m_b sz_u sz_s sz_b p_mu p_ms p_mb p_zu p_zs p_zb sp ss

private def tiny3Box15ForN (n : ℕ) : Bool :=
  (List.range 18).all fun di =>
    let d := di + 4
    if 2 * d + 1 ≤ n ∧ n ≤ (d - 1) * (d - 1) then
      (List.range 7).all fun mi =>
        let m := mi + 1
        if n == 15 && d == 7 && m == 2 then true
        else tiny3Box15ForNDM d n m
    else true

private def tiny3Box15C1 : Bool := (List.range 10).all fun ni => tiny3Box15ForN (ni + 15)
private def tiny3Box15C2 : Bool := (List.range 10).all fun ni => tiny3Box15ForN (ni + 25)
private def tiny3Box15C3 : Bool := (List.range 2).all fun ni => tiny3Box15ForN (ni + 35)
private def tiny3Box15C4 : Bool := (List.range 2).all fun ni => tiny3Box15ForN (ni + 37)
private def tiny3Box15C5 : Bool := (List.range 2).all fun ni => tiny3Box15ForN (ni + 39)
private def tiny3Box15C6 : Bool := (List.range 2).all fun ni => tiny3Box15ForN (ni + 41)
private def tiny3Box15C7 : Bool := (List.range 2).all fun ni => tiny3Box15ForN (ni + 43)

private lemma tiny3Box15C1_true : tiny3Box15C1 = true := by decide
private lemma tiny3Box15C2_true : tiny3Box15C2 = true := by decide
private lemma tiny3Box15C3_true : tiny3Box15C3 = true := by decide
private lemma tiny3Box15C4_true : tiny3Box15C4 = true := by decide
private lemma tiny3Box15C5_true : tiny3Box15C5 = true := by decide
private lemma tiny3Box15C6_true : tiny3Box15C6 = true := by decide
private lemma tiny3Box15C7_true : tiny3Box15C7 = true := by decide

private lemma tiny3Ok15_true {d n m sp ss : ℕ}
    (hn15 : 15 ≤ n) (hn44 : n ≤ 44) (h2d : 2 * d + 1 ≤ n) (hsq : n ≤ (d - 1) * (d - 1))
    (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (hne : ¬ (n = 15 ∧ d = 7 ∧ m = 2))
    (hsp : sp ≤ d) (hss : ss ≤ d - sp) :
    tiny3Ok15 d n m sp ss = true := by
  have hd4 : 4 ≤ d := by
    by_contra hlt
    have hd3 : d - 1 ≤ 2 := by omega
    have hs : (d - 1) * (d - 1) ≤ 2 * 2 := Nat.mul_le_mul hd3 hd3
    omega
  have hd21 : d ≤ 21 := by omega
  have hfn : tiny3Box15ForN n = true := by
    by_cases h1 : n ≤ 24
    · have h := List.all_eq_true.mp tiny3Box15C1_true (n - 15) (List.mem_range.mpr (by omega))
      rwa [show n - 15 + 15 = n by omega] at h
    · by_cases h2 : n ≤ 34
      · have h := List.all_eq_true.mp tiny3Box15C2_true (n - 25) (List.mem_range.mpr (by omega))
        rwa [show n - 25 + 25 = n by omega] at h
      · by_cases h3 : n ≤ 36
        · have h := List.all_eq_true.mp tiny3Box15C3_true (n - 35) (List.mem_range.mpr (by omega))
          rwa [show n - 35 + 35 = n by omega] at h
        · by_cases h4 : n ≤ 38
          · have h := List.all_eq_true.mp tiny3Box15C4_true (n - 37) (List.mem_range.mpr (by omega))
            rwa [show n - 37 + 37 = n by omega] at h
          · by_cases h5 : n ≤ 40
            · have h := List.all_eq_true.mp tiny3Box15C5_true (n - 39) (List.mem_range.mpr (by omega))
              rwa [show n - 39 + 39 = n by omega] at h
            · by_cases h6 : n ≤ 42
              · have h := List.all_eq_true.mp tiny3Box15C6_true (n - 41) (List.mem_range.mpr (by omega))
                rwa [show n - 41 + 41 = n by omega] at h
              · have h := List.all_eq_true.mp tiny3Box15C7_true (n - 43) (List.mem_range.mpr (by omega))
                rwa [show n - 43 + 43 = n by omega] at h
  have hd' := List.all_eq_true.mp hfn (d - 4) (List.mem_range.mpr (by omega))
  have hdeq : d - 4 + 4 = d := by omega
  simp only [hdeq] at hd'
  rw [if_pos ⟨h2d, hsq⟩] at hd'
  have hm' := List.all_eq_true.mp hd' (m - 1) (List.mem_range.mpr (by omega))
  have hmeq : m - 1 + 1 = m := by omega
  simp only [hmeq] at hm'
  have hnotc : (n == 15 && d == 7 && m == 2) = false := by
    cases h : (n == 15 && d == 7 && m == 2)
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact (hne ⟨h.1.1, h.1.2, h.2⟩).elim
  rw [hnotc] at hm'
  simp only [Bool.false_eq_true, ↓reduceIte] at hm'
  dsimp only [tiny3Ok15]
  dsimp only [tiny3Box15ForNDM] at hm'
  split_ifs with h1 h2
  · rfl
  · rfl
  · rw [if_neg h1] at hm'
    have hsp_mem : sp ∈ List.range (min d (n - (13 + m)) + 1) := List.mem_range.mpr (by omega)
    have hss_mem : ss ∈ List.range (min (d - sp) (5 * (m - 1)) + 1) := List.mem_range.mpr (by omega)
    exact List.all_eq_true.mp (List.all_eq_true.mp hm' sp hsp_mem) ss hss_mem

/-- Exact parity elimination of `(n = 15, k = 15, d = 7, m = 2)`:
`30` blocks on `Fin 15` with `|R_sm| ≥ 5`, every `r ∈ R_sm` having `deg ≥ 22` (hence `|r| ≥ 4`),
forces `∑ |a|(|a|-1) = 5*12 + 25*6 = 210 = 15*14`, so every point satisfies `3*d4 + 2*d3 = 14`.
Hence every point in a 4-block has `2 ≤ d4` and `deg ≤ 6`, so every `r ∈ R_sm` has `deg(r) ≤ 20 < 22`! -/
private lemma case_15_7_2_false {S0 R_sm : Finset (Finset (Fin 15))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card)
    (hcard30 : S0.card = 30)
    (hRsm_S0 : R_sm ⊆ S0)
    (hRsm_ge : 5 ≤ R_sm.card)
    (hRsm_deg : ∀ r ∈ R_sm, 22 ≤ ((S0.erase r).filter fun a => (r ∩ a).Nonempty).card)
    (hdp_le : ∀ x : Fin 15, (S0.filter (x ∈ ·)).card ≤ 7) : False := by
  have hRsm_ge4 : ∀ r ∈ R_sm, 4 ≤ r.card := by
    intro r hr
    have h1 := linear_space_block_deg_eq_pt_sum hlin (hRsm_S0 hr)
    have h2 : ∑ x ∈ r, ((S0.filter (x ∈ ·)).card - 1) ≤ ∑ _x ∈ r, 6 :=
      Finset.sum_le_sum fun x _ => by have := hdp_le x; omega
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 := hRsm_deg r hr
    omega
  have hpair_cap : ∑ a ∈ S0, a.card * (a.card - 1) ≤ 210 := by
    simpa using linear_space_pair_sum hlin
  have hsplit : ∑ a ∈ S0, a.card * (a.card - 1) =
      (∑ a ∈ R_sm, a.card * (a.card - 1)) + (∑ a ∈ S0 \ R_sm, a.card * (a.card - 1)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hRsm_S0]
  have hR_lb : R_sm.card * 12 ≤ ∑ a ∈ R_sm, a.card * (a.card - 1) := by
    calc R_sm.card * 12 = ∑ _a ∈ R_sm, 4 * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ R_sm, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
          have := hRsm_ge4 a ha; exact Nat.mul_le_mul this (by omega)
  have hRest_lb : (S0 \ R_sm).card * 6 ≤ ∑ a ∈ S0 \ R_sm, a.card * (a.card - 1) := by
    calc (S0 \ R_sm).card * 6 = ∑ _a ∈ S0 \ R_sm, 3 * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ S0 \ R_sm, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha => by
          have := hge3 a (Finset.mem_sdiff.mp ha).1; exact Nat.mul_le_mul this (by omega)
  have hcard_split : R_sm.card + (S0 \ R_sm).card = 30 := by
    have := Finset.card_sdiff_add_card_eq_card hRsm_S0; omega
  have hpair_eq : ∑ a ∈ S0, a.card * (a.card - 1) = 210 := by omega
  have hR_eq5 : R_sm.card = 5 := by omega
  have hR_sum_eq : ∑ a ∈ R_sm, a.card * (a.card - 1) = 60 := by omega
  have hRest_sum_eq : ∑ a ∈ S0 \ R_sm, a.card * (a.card - 1) = 150 := by omega
  have hR_card4 : ∀ a ∈ R_sm, a.card = 4 := by
    intro a ha
    have h4 := hRsm_ge4 a ha
    by_contra hne
    have h5 : 5 ≤ a.card := by omega
    have h20 : 20 ≤ a.card * (a.card - 1) := Nat.mul_le_mul h5 (show 4 ≤ a.card - 1 by omega)
    have her : (R_sm.erase a).card * 12 ≤ ∑ b ∈ R_sm.erase a, b.card * (b.card - 1) := by
      calc (R_sm.erase a).card * 12 = ∑ _b ∈ R_sm.erase a, 4 * 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ R_sm.erase a, b.card * (b.card - 1) := Finset.sum_le_sum fun b hb => by
            have := hRsm_ge4 b (Finset.mem_of_mem_erase hb); exact Nat.mul_le_mul this (by omega)
    have hadd := Finset.add_sum_erase R_sm (fun b => b.card * (b.card - 1)) ha
    have hce := Finset.card_erase_of_mem ha
    omega
  have hRest_card3 : ∀ a ∈ S0 \ R_sm, a.card = 3 := by
    intro a ha
    have h3 := hge3 a (Finset.mem_sdiff.mp ha).1
    by_contra hne
    have h4 : 4 ≤ a.card := by omega
    have h12 : 12 ≤ a.card * (a.card - 1) := Nat.mul_le_mul h4 (show 3 ≤ a.card - 1 by omega)
    have her : ((S0 \ R_sm).erase a).card * 6 ≤ ∑ b ∈ (S0 \ R_sm).erase a, b.card * (b.card - 1) := by
      calc ((S0 \ R_sm).erase a).card * 6 = ∑ _b ∈ (S0 \ R_sm).erase a, 3 * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ (S0 \ R_sm).erase a, b.card * (b.card - 1) := Finset.sum_le_sum fun b hb => by
            have := hge3 b (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hb)).1
            exact Nat.mul_le_mul this (by omega)
    have hadd := Finset.add_sum_erase (S0 \ R_sm) (fun b => b.card * (b.card - 1)) ha
    have hce := Finset.card_erase_of_mem ha
    omega
  -- Point-sum equality: ∑ x : Fin 15, ∑ a ∈ S0.filter (x ∈ ·), (a.card - 1) = ∑ a ∈ S0, a.card * (a.card - 1) = 210
  have hpt_sum_eq : ∑ x : Fin 15, ∑ a ∈ S0.filter (x ∈ ·), (a.card - 1) = 210 := by
    calc ∑ x : Fin 15, ∑ a ∈ S0.filter (x ∈ ·), (a.card - 1)
        = ∑ x : Fin 15, ∑ a ∈ S0, if x ∈ a then a.card - 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_filter]
      _ = ∑ a ∈ S0, ∑ x : Fin 15, if x ∈ a then a.card - 1 else 0 := Finset.sum_comm
      _ = ∑ a ∈ S0, a.card * (a.card - 1) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            have hf : (Finset.univ.filter (· ∈ a)) = a := by ext x; simp
            rw [hf]
      _ = 210 := hpair_eq
  have hpt_le14 : ∀ x : Fin 15, ∑ a ∈ S0.filter (x ∈ ·), (a.card - 1) ≤ 14 := fun x =>
    (linear_space_pt_deg_sum hlin hge3 x).1
  have hpt_eq14 : ∀ x : Fin 15, ∑ a ∈ S0.filter (x ∈ ·), (a.card - 1) = 14 := by
    intro x
    have h1 := hpt_le14 x
    by_contra hne
    have hlt : ∑ a ∈ S0.filter (x ∈ ·), (a.card - 1) ≤ 13 := by omega
    have hrest : ∑ y ∈ Finset.univ.erase x, ∑ a ∈ S0.filter (y ∈ ·), (a.card - 1) ≤ 14 * 14 := by
      calc ∑ y ∈ Finset.univ.erase x, ∑ a ∈ S0.filter (y ∈ ·), (a.card - 1)
          ≤ ∑ _y ∈ Finset.univ.erase x, 14 := Finset.sum_le_sum fun y _ => hpt_le14 y
        _ = 14 * 14 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 15))
      (fun y => ∑ a ∈ S0.filter (y ∈ ·), (a.card - 1)) (Finset.mem_univ x)
    omega
  obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < R_sm.card)
  have hdeg_le6 : ∀ x ∈ r0, (S0.filter (x ∈ ·)).card ≤ 6 := by
    intro x hxr0
    let A4 := R_sm.filter (x ∈ ·)
    let A3 := (S0 \ R_sm).filter (x ∈ ·)
    have hd34 : Disjoint A4 A3 := by
      rw [Finset.disjoint_left]; intro a h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    have hu34 : A4 ∪ A3 = S0.filter (x ∈ ·) := by
      ext a; simp only [A4, A3, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
        · exact ⟨hRsm_S0 h1, h2⟩
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hR : a ∈ R_sm
        · exact Or.inl ⟨hR, h2⟩
        · exact Or.inr ⟨⟨h1, hR⟩, h2⟩
    have hcard_eq : A4.card + A3.card = (S0.filter (x ∈ ·)).card := by
      rw [← Finset.card_union_of_disjoint hd34, hu34]
    have hsum_eq : 3 * A4.card + 2 * A3.card = 14 := by
      have h14 := hpt_eq14 x
      rw [← hu34, Finset.sum_union hd34] at h14
      have hs4 : ∑ a ∈ A4, (a.card - 1) = A4.card * 3 := by
        calc ∑ a ∈ A4, (a.card - 1) = ∑ _a ∈ A4, 3 :=
              Finset.sum_congr rfl fun a ha => by have := hR_card4 a (Finset.mem_filter.mp ha).1; omega
          _ = A4.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      have hs3 : ∑ a ∈ A3, (a.card - 1) = A3.card * 2 := by
        calc ∑ a ∈ A3, (a.card - 1) = ∑ _a ∈ A3, 2 :=
              Finset.sum_congr rfl fun a ha => by have := hRest_card3 a (Finset.mem_filter.mp ha).1; omega
          _ = A3.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      omega
    have hA4_pos : 1 ≤ A4.card := Finset.card_pos.mpr ⟨r0, Finset.mem_filter.mpr ⟨hr0, hxr0⟩⟩
    omega
  have hr0_deg_eq := linear_space_block_deg_eq_pt_sum hlin (hRsm_S0 hr0)
  have hr0_deg_ub : ∑ x ∈ r0, ((S0.filter (x ∈ ·)).card - 1) ≤ r0.card * 5 := by
    calc ∑ x ∈ r0, ((S0.filter (x ∈ ·)).card - 1)
        ≤ ∑ _x ∈ r0, 5 := Finset.sum_le_sum fun x hx => by have := hdeg_le6 x hx; omega
      _ = r0.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
  have hr0_4 := hR_card4 r0 hr0
  have hr0_22 := hRsm_deg r0 hr0
  omega

/-- Pure-`Nat` discharge helper for `k = 15`, `15 ≤ n ≤ 44`, `(n, d, m) ≠ (15, 7, 2)`. -/
private lemma tiny3_discharge15 {d n m sp ss sb U_sz Rs_sz Rb_sz miss_s miss_b m_u m_s m_b sz_u sz_s sz_b : ℕ}
    (hn15 : 15 ≤ n) (hn44 : n ≤ 44) (h2d : 2 * d + 1 ≤ n) (hsq : n ≤ (d - 1) * (d - 1))
    (hm1 : 1 ≤ m) (hm7 : m ≤ 7) (hne : ¬ (n = 15 ∧ d = 7 ∧ m = 2))
    (hU : U_sz = n - (13 + m))
    (hRs : Rs_sz = 5 * (m - 1))
    (hUR_le : U_sz + Rs_sz ≤ n + 15)
    (hRb : Rb_sz = n + 15 - U_sz - Rs_sz)
    (hd_sum : sp + ss + sb = d)
    (hsp_le : sp ≤ U_sz) (hss_le : ss ≤ Rs_sz) (hsb_le : sb ≤ Rb_sz)
    (hmis_s : miss_s = (18 - 2 * m) / 2)
    (hmis_b : miss_b = 16 - 2 * m)
    (hmu : m_u = max 3 ((n + 14 + d - 2) / (d - 1)))
    (hms : m_s = max 3 ((n + 14 - miss_s + d - 2) / (d - 1)))
    (hmb : m_b = max 3 ((n + 14 - miss_b + d - 2) / (d - 1)))
    (hszu : sz_u = max d m_u)
    (hszs : sz_s = max 3 (max (d - miss_s) m_s))
    (hszb : sz_b = max 3 (max (d - miss_b) m_b))
    (hdeg : sp * (m_u - 1) + ss * (m_s - 1) + sb * (m_b - 1) ≤ n - 1)
    (hinc : sp * m_u + (U_sz - sp) * sz_u + ss * m_s + (Rs_sz - ss) * sz_s +
      sb * m_b + (Rb_sz - sb) * sz_b ≤ n * d)
    (hpairs : sp * m_u * (m_u - 1) + (U_sz - sp) * sz_u * (sz_u - 1) +
      ss * m_s * (m_s - 1) + (Rs_sz - ss) * sz_s * (sz_s - 1) +
      sb * m_b * (m_b - 1) + (Rb_sz - sb) * sz_b * (sz_b - 1) ≤ n * (n - 1)) :
    False := by
  have hchk := tiny3Ok15_true hn15 hn44 h2d hsq hm1 hm7 hne (by omega : sp ≤ d) (by omega : ss ≤ d - sp)
  dsimp only [tiny3Ok15] at hchk
  rw [← hU, ← hRs] at hchk
  have hnot_ur : ¬ U_sz + Rs_sz > n + 15 := Nat.not_lt.mpr hUR_le
  rw [if_neg hnot_ur, ← hRb] at hchk
  have hnot_guard : ¬ (sp > d ∨ sp > U_sz ∨ ss > d - sp ∨ ss > Rs_sz) := by omega
  rw [if_neg hnot_guard] at hchk
  rw [← hmis_s, ← hmis_b, ← hmu, ← hms, ← hmb, ← hszu, ← hszs, ← hszb] at hchk
  dsimp only [tiny3Ok15Fast] at hchk
  have hsb_eq : d - sp - ss = sb := by omega
  rw [hsb_eq] at hchk
  have hnot_sb : ¬ sb > Rb_sz := Nat.not_lt.mpr hsb_le
  rw [if_neg hnot_sb] at hchk
  have hnot_deg : ¬ sp * (m_u - 1) + ss * (m_s - 1) + sb * (m_b - 1) > n - 1 := Nat.not_lt.mpr hdeg
  rw [if_neg hnot_deg] at hchk
  have hnot_inc : ¬ n * d < sp * m_u + (U_sz - sp) * sz_u + ss * m_s + (Rs_sz - ss) * sz_s + sb * m_b + (Rb_sz - sb) * sz_b :=
    Nat.not_lt.mpr hinc
  rw [if_neg hnot_inc] at hchk
  have hlt := of_decide_eq_true hchk
  have hp2 : sp * (m_u * (m_u - 1)) + (U_sz - sp) * (sz_u * (sz_u - 1)) +
      ss * (m_s * (m_s - 1)) + (Rs_sz - ss) * (sz_s * (sz_s - 1)) +
      sb * (m_b * (m_b - 1)) + (Rb_sz - sb) * (sz_b * (sz_b - 1)) ≤ n * (n - 1) := by
    simpa only [Nat.mul_assoc] using hpairs
  exact Nat.not_le.mpr hlt hp2

/-- Unconditional all-`n` elimination of `S0.card = n + 15` for ALL `n ≥ 14`. -/
theorem not_S0_card_15 {n : ℕ} (hn14 : 14 ≤ n)
    {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card)
    (hcard15 : S0.card = n + 15)
    (hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) :
    False := by
  by_cases hn14eq : n = 14
  · exact not_S0_n14 hn14eq hlin hge3 (by omega)
  by_cases hn45 : 45 ≤ n
  · exact not_S0_card_le_four_thirds hn14 (le_refl 15) (by omega) hlin hge3 hcard15 hcrit hbad
  have hn15 : 15 ≤ n := by omega
  have hn44 : n ≤ 44 := by omega
  obtain ⟨_hS0_deg, p, hdp_le, hd_ge2, h2d_le, hreg1⟩ :=
    crit_deg_and_reg1 hn14 (by omega) hlin hge3 hcard15 hcrit hbad
  let d := (S0.filter (p ∈ ·)).card
  obtain ⟨m, U_sg, R_sm, hm1, hm2, hUsg_S0, hRsm_S0, hdisj_UR, hUsg_ge, hRsm_ge, hUsg_univ, hRsm_miss, hall_miss⟩ :=
    comps_three_piece_of_crit_card (by omega) (by omega) (by omega) hcard15 hcrit hbad
  have hdeg_of_miss : ∀ r ∈ S0, ∀ M : ℕ,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ M →
      n + 14 - M ≤ ((S0.erase r).filter fun a => (r ∩ a).Nonempty).card := by
    intro r hrS0 M hM
    have hd1 : Disjoint ((S0.erase r).filter fun a => (r ∩ a).Nonempty)
        ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty) := by
      rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu1 : ((S0.erase r).filter fun a => (r ∩ a).Nonempty) ∪
        ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty) = S0.erase r := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have h1 : ((S0.erase r).filter fun a => (r ∩ a).Nonempty).card +
        ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card = (S0.erase r).card := by
      rw [← Finset.card_union_of_disjoint hd1, hu1]
    have h3 := Finset.card_erase_of_mem hrS0
    omega
  by_cases h1572 : n = 15 ∧ d = 7 ∧ m = 2
  · rcases h1572 with ⟨rfl, hd7, hm2eq⟩
    exact case_15_7_2_false hlin hge3 (by omega) hRsm_S0 (by omega)
      (fun r hr => by
        have hm := hRsm_miss r hr
        have hd := hdeg_of_miss r (hRsm_S0 hr) 7 (by omega)
        omega)
      (fun x => by have := hdp_le x; omega)
  have hm7 : m ≤ 7 := by omega
  let U_sz := n - (13 + m)
  let Rs_sz := 5 * (m - 1)
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (by omega : U_sz ≤ U_sg.card)
  obtain ⟨Rs, hRssub, hRscard⟩ := Finset.exists_subset_card_eq (by omega : Rs_sz ≤ R_sm.card)
  have hUS0 : U ⊆ S0 := hUsub.trans hUsg_S0
  have hRsS0 : Rs ⊆ S0 := hRssub.trans hRsm_S0
  have hURs_disj : Disjoint U Rs := hdisj_UR.mono hUsub hRssub
  have hURs_sub : U ∪ Rs ⊆ S0 := Finset.union_subset hUS0 hRsS0
  have hUR_le : U_sz + Rs_sz ≤ n + 15 := by
    have h1 := Finset.card_le_card hURs_sub
    rw [Finset.card_union_of_disjoint hURs_disj, hUcard, hRscard, hcard15] at h1
    exact h1
  let Rb := S0 \ (U ∪ Rs)
  let Rb_sz := n + 15 - U_sz - Rs_sz
  have hRbcard : Rb.card = Rb_sz := by
    have h1 := Finset.card_sdiff_add_card_eq_card hURs_sub
    rw [Finset.card_union_of_disjoint hURs_disj, hUcard, hRscard, hcard15] at h1
    dsimp only [Rb, Rb_sz] at *; omega
  let U_in := U.filter (p ∈ ·); let U_out := U.filter (p ∉ ·)
  let Rs_in := Rs.filter (p ∈ ·); let Rs_out := Rs.filter (p ∉ ·)
  let Rb_in := Rb.filter (p ∈ ·); let Rb_out := Rb.filter (p ∉ ·)
  let sp := U_in.card; let ss := Rs_in.card; let sb := Rb_in.card
  have hUd : Disjoint U_in U_out := by
    rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hUeq : U_in ∪ U_out = U := by
    ext a; simp only [U_in, U_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hRsd : Disjoint Rs_in Rs_out := by
    rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hRseq : Rs_in ∪ Rs_out = Rs := by
    ext a; simp only [Rs_in, Rs_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hRbd : Disjoint Rb_in Rb_out := by
    rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hRbeq : Rb_in ∪ Rb_out = Rb := by
    ext a; simp only [Rb_in, Rb_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hU_part : sp + U_out.card = U_sz := by
    dsimp only [sp]; rw [← Finset.card_union_of_disjoint hUd, hUeq, hUcard]
  have hRs_part : ss + Rs_out.card = Rs_sz := by
    dsimp only [ss]; rw [← Finset.card_union_of_disjoint hRsd, hRseq, hRscard]
  have hRb_part : sb + Rb_out.card = Rb_sz := by
    dsimp only [sb]; rw [← Finset.card_union_of_disjoint hRbd, hRbeq, hRbcard]
  have hd_URs : Disjoint U_in Rs_in :=
    hURs_disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd_URsRb : Disjoint (U_in ∪ Rs_in) Rb_in := by
    rw [Finset.disjoint_left]; intro a h1 h2
    have h2b := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · exact h2b (Finset.mem_union_left _ (Finset.mem_filter.mp h1a).1)
    · exact h2b (Finset.mem_union_right _ (Finset.mem_filter.mp h1b).1)
  have hun_in : (U_in ∪ Rs_in) ∪ Rb_in = S0.filter (p ∈ ·) := by
    ext a; simp only [U_in, Rs_in, Rb_in, Rb, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ((⟨h1, hp⟩ | ⟨h1, hp⟩) | ⟨⟨h1, _⟩, hp⟩)
      · exact ⟨hUS0 h1, hp⟩
      · exact ⟨hRsS0 h1, hp⟩
      · exact ⟨h1, hp⟩
    · rintro ⟨ha, hp⟩
      by_cases h1 : a ∈ U
      · exact Or.inl (Or.inl ⟨h1, hp⟩)
      · by_cases h2 : a ∈ Rs
        · exact Or.inl (Or.inr ⟨h2, hp⟩)
        · exact Or.inr ⟨⟨ha, fun h => by rcases h with hu | hr; exact h1 hu; exact h2 hr⟩, hp⟩
  have hd_sum : sp + ss + sb = d := by
    dsimp only [sp, ss, sb, d]
    rw [← Finset.card_union_of_disjoint hd_URs, ← Finset.card_union_of_disjoint hd_URsRb, hun_in]
  let miss_s := (18 - 2 * m) / 2
  let miss_b := 16 - 2 * m
  let m_u := max 3 ((n + 14 + d - 2) / (d - 1))
  let m_s := max 3 ((n + 14 - miss_s + d - 2) / (d - 1))
  let m_b := max 3 ((n + 14 - miss_b + d - 2) / (d - 1))
  let sz_u := max d m_u
  let sz_s := max 3 (max (d - miss_s) m_s)
  let sz_b := max 3 (max (d - miss_b) m_b)
  have hceil_le : ∀ {sz B : ℕ}, 3 ≤ sz → B ≤ sz * (d - 1) → max 3 ((B + d - 2) / (d - 1)) ≤ sz := by
    intro sz B h3 hmul
    apply max_le h3
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d - 1), Nat.mul_comm (d - 1) sz]
    omega
  have ha_mul_d_of_deg : ∀ a ∈ S0, ((S0.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ a.card * (d - 1) := by
    intro a ha
    have h1 := linear_space_block_deg_eq_pt_sum hlin ha
    have h2 : ∑ x ∈ a, ((S0.filter (x ∈ ·)).card - 1) ≤ ∑ _x ∈ a, (d - 1) :=
      Finset.sum_le_sum fun x _ => Nat.sub_le_sub_right (hdp_le x) 1
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  have hout_ge_of_miss : ∀ r ∈ S0, p ∉ r → ∀ M : ℕ,
      ((S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty).card ≤ M → d - M ≤ r.card := by
    intro r hrS0 hpnr M hM
    let Tp := S0.filter (p ∈ ·)
    let hit := Tp.filter fun a => (r ∩ a).Nonempty
    have hhit_le : hit.card ≤ r.card :=
      linear_space_nonmem_deg_le hlin ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hrS0 hpnr
        (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2)
        (fun a ha => (Finset.mem_filter.mp ha).2)
    have hmiss_sub : Tp.filter (fun a => ¬ (r ∩ a).Nonempty) ⊆
        (S0.erase r).filter fun a => ¬ (r ∩ a).Nonempty := by
      intro a ha
      obtain ⟨haTp, hnm⟩ := Finset.mem_filter.mp ha
      obtain ⟨haS0, hpa⟩ := Finset.mem_filter.mp haTp
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hpnr (h ▸ hpa), haS0⟩, hnm⟩
    have hd2 : Disjoint hit (Tp.filter fun a => ¬ (r ∩ a).Nonempty) := by
      rw [Finset.disjoint_left]; intro a h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu2 : hit ∪ Tp.filter (fun a => ¬ (r ∩ a).Nonempty) = Tp := by
      ext a; simp only [hit, Finset.mem_union, Finset.mem_filter]; tauto
    have hpart : hit.card + (Tp.filter fun a => ¬ (r ∩ a).Nonempty).card = d := by
      rw [← Finset.card_union_of_disjoint hd2, hu2]
    have hle := Finset.card_le_card hmiss_sub
    omega
  have hU_ge_mu : ∀ a ∈ U, m_u ≤ a.card := fun a ha => by
    have hmiss0 : ((S0.erase a).filter fun b => ¬ (a ∩ b).Nonempty).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hnm
      exact hnm (hUsg_univ a (hUsub ha) b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb))
    have hdeg := hdeg_of_miss a (hUS0 ha) 0 (by omega)
    exact hceil_le (hge3 a (hUS0 ha)) ((by omega : n + 14 ≤ _).trans (ha_mul_d_of_deg a (hUS0 ha)))
  have hRs_ge_ms : ∀ a ∈ Rs, m_s ≤ a.card := fun a ha => by
    have hmiss := hRsm_miss a (hRssub ha)
    have hdeg := hdeg_of_miss a (hRsS0 ha) miss_s (by dsimp only [miss_s]; omega)
    exact hceil_le (hge3 a (hRsS0 ha)) (hdeg.trans (ha_mul_d_of_deg a (hRsS0 ha)))
  have hRb_ge_mb : ∀ a ∈ Rb, m_b ≤ a.card := fun a ha => by
    have haS0 := (Finset.mem_sdiff.mp ha).1
    have hmiss := hall_miss a haS0
    have hdeg := hdeg_of_miss a haS0 miss_b (by dsimp only [miss_b]; omega)
    exact hceil_le (hge3 a haS0) (hdeg.trans (ha_mul_d_of_deg a haS0))
  have hUout_ge : ∀ a ∈ U_out, sz_u ≤ a.card := fun a ha => by
    obtain ⟨haU, hpna⟩ := Finset.mem_filter.mp ha
    have hd_le : d ≤ a.card :=
      linear_space_nonmem_deg_le hlin (Finset.filter_subset _ _) (hUS0 haU) hpna
        (fun b hb => (Finset.mem_filter.mp hb).2)
        (fun b hb => hUsg_univ a (hUsub haU) b (Finset.mem_filter.mp hb).1
          (fun he => hpna (he ▸ (Finset.mem_filter.mp hb).2)))
    exact max_le hd_le (hU_ge_mu a haU)
  have hRsout_ge : ∀ a ∈ Rs_out, sz_s ≤ a.card := fun a ha => by
    obtain ⟨haRs, hpna⟩ := Finset.mem_filter.mp ha
    have h1 := hout_ge_of_miss a (hRsS0 haRs) hpna miss_s (by have := hRsm_miss a (hRssub haRs); dsimp only [miss_s]; omega)
    exact max_le (hge3 a (hRsS0 haRs)) (max_le h1 (hRs_ge_ms a haRs))
  have hRbout_ge : ∀ a ∈ Rb_out, sz_b ≤ a.card := fun a ha => by
    obtain ⟨haRb, hpna⟩ := Finset.mem_filter.mp ha
    have haS0 := (Finset.mem_sdiff.mp haRb).1
    have h1 := hout_ge_of_miss a haS0 hpna miss_b (by have := hall_miss a haS0; dsimp only [miss_b]; omega)
    exact max_le (hge3 a haS0) (max_le h1 (hRb_ge_mb a haRb))
  have hp_deg_le : sp * (m_u - 1) + ss * (m_s - 1) + sb * (m_b - 1) ≤ n - 1 := by
    have hp1 := (linear_space_pt_deg_sum hlin hge3 p).1
    rw [← hun_in, Finset.sum_union hd_URsRb, Finset.sum_union hd_URs] at hp1
    have h1 : sp * (m_u - 1) ≤ ∑ a ∈ U_in, (a.card - 1) := by
      calc sp * (m_u - 1) = ∑ _a ∈ U_in, (m_u - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ U_in, (a.card - 1) := Finset.sum_le_sum fun a ha =>
            Nat.sub_le_sub_right (hU_ge_mu a (Finset.mem_filter.mp ha).1) 1
    have h2 : ss * (m_s - 1) ≤ ∑ a ∈ Rs_in, (a.card - 1) := by
      calc ss * (m_s - 1) = ∑ _a ∈ Rs_in, (m_s - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ Rs_in, (a.card - 1) := Finset.sum_le_sum fun a ha =>
            Nat.sub_le_sub_right (hRs_ge_ms a (Finset.mem_filter.mp ha).1) 1
    have h3 : sb * (m_b - 1) ≤ ∑ a ∈ Rb_in, (a.card - 1) := by
      calc sb * (m_b - 1) = ∑ _a ∈ Rb_in, (m_b - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ Rb_in, (a.card - 1) := Finset.sum_le_sum fun a ha =>
            Nat.sub_le_sub_right (hRb_ge_mb a (Finset.mem_filter.mp ha).1) 1
    omega
  have hsum6 : ∀ f : Finset (Fin n) → ℕ, ∑ a ∈ S0, f a =
      (∑ a ∈ U_in, f a) + (∑ a ∈ U_out, f a) + (∑ a ∈ Rs_in, f a) +
      (∑ a ∈ Rs_out, f a) + (∑ a ∈ Rb_in, f a) + (∑ a ∈ Rb_out, f a) := by
    intro f
    have h1 : (U ∪ Rs) ∪ Rb = S0 := Finset.union_sdiff_of_subset hURs_sub
    have h2 : Disjoint (U ∪ Rs) Rb := Finset.disjoint_sdiff
    rw [← h1, Finset.sum_union h2, Finset.sum_union hURs_disj,
        ← hUeq, Finset.sum_union hUd, ← hRseq, Finset.sum_union hRsd, ← hRbeq, Finset.sum_union hRbd]
    omega
  have hinc_lb : sp * m_u + (U_sz - sp) * sz_u + ss * m_s + (Rs_sz - ss) * sz_s +
      sb * m_b + (Rb_sz - sb) * sz_b ≤ n * d := by
    have hle_c : ∀ (T : Finset (Finset (Fin n))) (s : ℕ), (∀ a ∈ T, s ≤ a.card) →
        T.card * s ≤ ∑ a ∈ T, a.card := fun T s hs => by
      calc T.card * s = ∑ _a ∈ T, s := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ a ∈ T, a.card := Finset.sum_le_sum hs
    have h1 := hle_c U_in m_u (fun a ha => hU_ge_mu a (Finset.mem_filter.mp ha).1)
    have h2 := hle_c U_out sz_u hUout_ge
    have h3 := hle_c Rs_in m_s (fun a ha => hRs_ge_ms a (Finset.mem_filter.mp ha).1)
    have h4 := hle_c Rs_out sz_s hRsout_ge
    have h5 := hle_c Rb_in m_b (fun a ha => hRb_ge_mb a (Finset.mem_filter.mp ha).1)
    have h6 := hle_c Rb_out sz_b hRbout_ge
    have hinc_ub : ∑ a ∈ S0, a.card ≤ n * d := by
      rw [linear_space_inc_sum]
      calc ∑ x : Fin n, (S0.filter (x ∈ ·)).card
          ≤ ∑ _x : Fin n, d := Finset.sum_le_sum fun x _ => hdp_le x
        _ = n * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hUoc : U_out.card = U_sz - sp := by omega
    have hRsoc : Rs_out.card = Rs_sz - ss := by omega
    have hRboc : Rb_out.card = Rb_sz - sb := by omega
    rw [hUoc] at h2; rw [hRsoc] at h4; rw [hRboc] at h6
    change sp * m_u ≤ _ at h1; change ss * m_s ≤ _ at h3; change sb * m_b ≤ _ at h5
    have hs6 := hsum6 Finset.card
    omega
  have hpair_lb : sp * m_u * (m_u - 1) + (U_sz - sp) * sz_u * (sz_u - 1) +
      ss * m_s * (m_s - 1) + (Rs_sz - ss) * sz_s * (sz_s - 1) +
      sb * m_b * (m_b - 1) + (Rb_sz - sb) * sz_b * (sz_b - 1) ≤ n * (n - 1) := by
    have hle_p : ∀ (T : Finset (Finset (Fin n))) (s : ℕ), (∀ a ∈ T, s ≤ a.card) →
        T.card * s * (s - 1) ≤ ∑ a ∈ T, a.card * (a.card - 1) := fun T s hs => by
      calc T.card * s * (s - 1) = ∑ _a ∈ T, s * (s - 1) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
        _ ≤ ∑ a ∈ T, a.card * (a.card - 1) := Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul (hs a ha) (Nat.sub_le_sub_right (hs a ha) 1)
    have h1 := hle_p U_in m_u (fun a ha => hU_ge_mu a (Finset.mem_filter.mp ha).1)
    have h2 := hle_p U_out sz_u hUout_ge
    have h3 := hle_p Rs_in m_s (fun a ha => hRs_ge_ms a (Finset.mem_filter.mp ha).1)
    have h4 := hle_p Rs_out sz_s hRsout_ge
    have h5 := hle_p Rb_in m_b (fun a ha => hRb_ge_mb a (Finset.mem_filter.mp ha).1)
    have h6 := hle_p Rb_out sz_b hRbout_ge
    have hUoc : U_out.card = U_sz - sp := by omega
    have hRsoc : Rs_out.card = Rs_sz - ss := by omega
    have hRboc : Rb_out.card = Rb_sz - sb := by omega
    rw [hUoc] at h2; rw [hRsoc] at h4; rw [hRboc] at h6
    change sp * m_u * (m_u - 1) ≤ _ at h1; change ss * m_s * (m_s - 1) ≤ _ at h3; change sb * m_b * (m_b - 1) ≤ _ at h5
    have hs6 := hsum6 (fun a => a.card * (a.card - 1))
    have hcap := linear_space_pair_sum hlin
    omega
  exact tiny3_discharge15 hn15 hn44 h2d_le hreg1 hm1 hm7 h1572 rfl rfl hUR_le rfl hd_sum
    (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl hp_deg_le hinc_lb hpair_lb

/-- **MASTER WAVE 15 S0 STRUCTURAL THEOREM**:
For ALL `n ≥ 14`, any `(n+1)`-critical linear hypergraph `S0` of blocks of size `≥ 3` with `n + 15 ≤ S0.card`
must satisfy:
  1. `15 ≤ n` (all `n = 14` eliminated),
  2. `n + 16 ≤ S0.card` (all `|S0| = n + 15` eliminated), AND
  3. `4 * n + 1 ≤ 3 * S0.card` (ALL `|S0| ≤ 4n/3` eliminated unconditionally for all `n`!). -/
theorem not_S0_w15 {n : ℕ} (hn14 : 14 ≤ n)
    {S0 : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1)
    (hge3 : ∀ a ∈ S0, 3 ≤ a.card)
    (hcard15 : n + 15 ≤ S0.card)
    (hcrit : ∀ a ∈ S0, ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0.erase a, ∀ y ∈ S0.erase a, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n,
      ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y) :
    15 ≤ n ∧ n + 16 ≤ S0.card ∧ 4 * n + 1 ≤ 3 * S0.card := by
  have hn15 : 15 ≤ n := by
    by_contra hlt
    have hn14eq : n = 14 := by omega
    exact not_S0_n14 hn14eq hlin hge3 (by omega)
  have hcard16 : n + 16 ≤ S0.card := by
    by_contra hlt
    have heq : S0.card = n + 15 := by omega
    exact not_S0_card_15 hn14 hlin hge3 heq hcrit hbad
  have hlin43 : 4 * n + 1 ≤ 3 * S0.card := by
    by_contra hlt
    let k := S0.card - n
    have hcardk : S0.card = n + k := by omega
    have hk15 : 15 ≤ k := by omega
    have h3k : 3 * k ≤ n := by omega
    exact not_S0_card_le_four_thirds hn14 hk15 h3k hlin hge3 hcardk hcrit hbad
  exact ⟨hn15, hcard16, hlin43⟩

end LinearSpaceS0

end E19GallaiS0Wave15

namespace E19TargetAS0Wave15

open Finset E19AlonTarsi E19ERTWave15 E19TargetAE0Wave15
open scoped Classical

/-- Unconditional contradiction from a 14-Class Disjoint-Family Precoloring + Exact-C Peel
+ Unbounded Independent-Set Cover Hall SDR + Component-Local Alon-Tarsi + Full ERT on `S0`. -/
theorem not_k14_bidir_hall_localat_ert_S0 {n : ℕ} (hn14 : 14 ≤ n)
    (S0 : Finset (Finset (Fin n)))
    (hbad : ¬ ∃ c : Finset (Fin n) → Fin n, ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → (x ∩ y).Nonempty → c x ≠ c y)
    (K : Fin 14 → Finset (Finset (Fin n)))
    (P Q : Finset (Finset (Fin n)))
    (hKS0 : ∀ i : Fin 14, K i ⊆ S0)
    (hKdisj : ∀ i : Fin 14, ∀ a ∈ K i, ∀ b ∈ K i, a ≠ b → ¬ (a ∩ b).Nonempty)
    (hKsep : ∀ i j : Fin 14, i ≠ j → Disjoint (K i) (K j))
    (hPW : P ⊆ S0 \ Finset.univ.biUnion K) (_hQP : Q ⊆ P)
    (hpeel : ∀ S ⊆ (S0 \ Finset.univ.biUnion K) \ P, S ≠ ∅ →
      ∃ e ∈ S, (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
        (Finset.univ.filter fun i : Fin 14 => ∃ b ∈ K i, (e ∩ b).Nonempty).card < n)
    (hcore :
      let C (e : Finset (Fin n)) := Finset.univ.filter fun i : Fin 14 => ∃ b ∈ K i, (e ∩ b).Nonempty
      let R := P \ Q
      let cp (D : Finset (Finset (Fin n))) :=
        D ⊆ R ∧ D ≠ ∅ ∧ ConnNe D ∧ ∀ x ∈ D, ∀ y ∈ R \ D, ¬ (x ∩ y).Nonempty
      let ng (D : Finset (Finset (Fin n))) :=
        (∃ B ⊆ D, ConnNe B ∧
          ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ ¬ (u ∩ w).Nonempty ∧
            ConnNe ((B.erase u).erase w) ∧ ConnNe (B.erase v)) ∨
        (∃ B ⊆ D, 4 ≤ B.card ∧ Even B.card ∧ ConnNe B ∧
          ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2)
      let sl (T D : Finset (Finset (Fin n))) :=
        ∃ y ∈ D, ((D.erase y).filter fun f => (y ∩ f).Nonempty).card +
          (T.filter fun f => (y ∩ f).Nonempty).card + (C y).card < n
      let aT (B T : Finset (Finset (Fin n))) :=
        ∃ A ⊆ B ×ˢ B,
          (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧
          ((A.powerset.filter fun H => ∀ v ∈ B, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Even ·.card)).card ≠
          ((A.powerset.filter fun H => ∀ v ∈ B, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Odd ·.card)).card ∧
          ∀ e ∈ B, (A.filter (·.1 = e)).card + (T.filter fun f => (e ∩ f).Nonempty).card + (C e).card < n
      let eO (T D : Finset (Finset (Fin n))) :=
        ∀ e ∈ D, ((D.erase e).filter fun f => (e ∩ f).Nonempty).card +
          (T.filter fun f => (e ∩ f).Nonempty).card + (C e).card ≤ n
      let hl (T D : Finset (Finset (Fin n))) :=
        ∃ F : Finset (Finset (Finset (Fin n))), D ⊆ F.biUnion id ∧
          (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
          ∀ S ⊆ F, S ≠ ∅ → S.card + (T.filter fun q => ∃ I ∈ S, ∃ v ∈ I, (v ∩ q).Nonempty).card ≤
            n - 14 + (S.biUnion fun I => Finset.univ \ I.biUnion fun v => C v).card
      (aT Q ∅ ∧ ∀ D, cp D → hl Q D ∨ aT D Q ∨ (eO Q D ∧ (sl Q D ∨ ng D))) ∨
      ((∀ D, cp D → hl ∅ D ∨ aT D ∅ ∨
        (eO ∅ D ∧ (sl ∅ D ∨ ng D ∨
          ∃ x ∈ D, ∃ y ∈ D, (x ∩ y).Nonempty ∧ C y \ C x ≠ ∅ ∧ ConnNe (D.erase x)))) ∧ aT Q R)) :
    False := by
  classical
  let U0 := Finset.univ.biUnion K
  let emb (i : Fin 14) : Fin n := ⟨i.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun i j h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  let c0 (a : Finset (Fin n)) : Fin n :=
    if h : ∃ i : Fin 14, a ∈ K i then emb h.choose else ⟨0, by omega⟩
  have hc0_eq : ∀ i : Fin 14, ∀ a ∈ K i, c0 a = emb i := by
    intro i a ha
    have hex : ∃ j : Fin 14, a ∈ K j := ⟨i, ha⟩
    dsimp only [c0]; rw [dif_pos hex]
    have hji : hex.choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hKsep hex.choose i hne) hex.choose_spec ha
    rw [hji]
  have hU0S0 : U0 ⊆ S0 := fun a ha => by
    obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp ha
    exact hKS0 i hai
  have hc0_p : ∀ a ∈ U0, ∀ d ∈ U0, a ≠ d → (a ∩ d).Nonempty → c0 a ≠ c0 d := by
    intro a ha d hd had hmt heq
    obtain ⟨ia, _, haia⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨id_, _, hdid⟩ := Finset.mem_biUnion.mp hd
    rw [hc0_eq ia a haia, hc0_eq id_ d hdid] at heq
    have hieq : ia = id_ := hemb_inj heq
    subst hieq
    exact hKdisj ia a haia d hdid had hmt
  have himg_eq : ∀ e : Finset (Fin n),
      (U0.filter fun a => (e ∩ a).Nonempty).image c0 =
      (Finset.univ.filter fun i : Fin 14 => ∃ b ∈ K i, (e ∩ b).Nonempty).image emb := by
    intro e; ext γ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨haU, hmt⟩, rfl⟩
      obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp haU
      exact ⟨i, ⟨a, hai, hmt⟩, (hc0_eq i a hai).symm⟩
    · rintro ⟨i, ⟨b, hbi, hmt⟩, rfl⟩
      exact ⟨b, ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hbi⟩, hmt⟩, hc0_eq i b hbi⟩
  have hcard_eq : ∀ e : Finset (Fin n),
      ((U0.filter fun a => (e ∩ a).Nonempty).image c0).card =
      (Finset.univ.filter fun i : Fin 14 => ∃ b ∈ K i, (e ∩ b).Nonempty).card := fun e => by
    rw [himg_eq e, Finset.card_image_of_injective _ hemb_inj]
  have hdiff_iff : ∀ x y : Finset (Fin n),
      ((Finset.univ.filter fun i : Fin 14 => ∃ b ∈ K i, (y ∩ b).Nonempty) \
       (Finset.univ.filter fun i : Fin 14 => ∃ b ∈ K i, (x ∩ b).Nonempty)) ≠ ∅ →
      (((U0.filter fun a => (y ∩ a).Nonempty).image c0) \
       ((U0.filter fun a => (x ∩ a).Nonempty).image c0)) ≠ ∅ := by
    intro x y hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨hiy, hix⟩ := Finset.mem_sdiff.mp hi
    apply Finset.nonempty_iff_ne_empty.mp
    refine ⟨emb i, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · rw [himg_eq y]; exact Finset.mem_image.mpr ⟨i, hiy, rfl⟩
    · rw [himg_eq x]; rintro hmem
      obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hmem
      exact hix (hemb_inj hjEq ▸ hj)
  have hhall_lift : ∀ S : Finset (Finset (Finset (Fin n))), S ≠ ∅ →
      n - 14 + (S.biUnion fun I => Finset.univ \
        I.biUnion fun v => Finset.univ.filter fun i : Fin 14 => ∃ b ∈ K i, (v ∩ b).Nonempty).card ≤
      (S.biUnion fun I => Finset.univ \
        I.biUnion fun v => (U0.filter fun a => (v ∩ a).Nonempty).image c0).card := by
    intro S hSne
    obtain ⟨I0, hI0⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    let Base : Finset (Fin n) := Finset.univ \ (Finset.univ : Finset (Fin 14)).image emb
    let Bot : Finset (Fin n) :=
      (S.biUnion fun I => Finset.univ \
        I.biUnion fun v => Finset.univ.filter fun i : Fin 14 => ∃ b ∈ K i, (v ∩ b).Nonempty).image emb
    have hdisj : Disjoint Base Bot := by
      rw [Finset.disjoint_left]; intro γ hγB hγT
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hγT
      exact (Finset.mem_sdiff.mp hγB).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hBase_card : Base.card = n - 14 := by
      dsimp only [Base]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
    have hBot_card : Bot.card =
        (S.biUnion fun I => Finset.univ \
          I.biUnion fun v => Finset.univ.filter fun i : Fin 14 => ∃ b ∈ K i, (v ∩ b).Nonempty).card :=
      Finset.card_image_of_injective _ hemb_inj
    have hsub : Base ∪ Bot ⊆
        S.biUnion fun I => Finset.univ \
          I.biUnion fun v => (U0.filter fun a => (v ∩ a).Nonempty).image c0 := by
      intro γ hγ
      rcases Finset.mem_union.mp hγ with hγB | hγT
      · refine Finset.mem_biUnion.mpr ⟨I0, hI0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro hmem
        obtain ⟨v, _, hγv⟩ := Finset.mem_biUnion.mp hmem
        rw [himg_eq v] at hγv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hγv
        exact (Finset.mem_sdiff.mp hγB).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hγT
        obtain ⟨I, hIS, hiI⟩ := Finset.mem_biUnion.mp hi
        refine Finset.mem_biUnion.mpr ⟨I, hIS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro hmem
        obtain ⟨v, hvI, hγv⟩ := Finset.mem_biUnion.mp hmem
        rw [himg_eq v] at hγv
        obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hγv
        exact (Finset.mem_sdiff.mp hiI).2 (Finset.mem_biUnion.mpr ⟨v, hvI, hemb_inj hjEq ▸ hj⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hBase_card, hBot_card] at hle
    exact hle
  have hpeel' : ∀ S ⊆ (S0 \ U0) \ P, S ≠ ∅ →
      ∃ e ∈ S, (((P ∪ S).erase e).filter fun f => (e ∩ f).Nonempty).card +
        ((U0.filter fun a => (e ∩ a).Nonempty).image c0).card < n := by
    intro S hS hSne
    obtain ⟨e, he, hlt⟩ := hpeel S hS hSne
    exact ⟨e, he, by rw [hcard_eq e]; exact hlt⟩
  have hcore' :
      let C (e : Finset (Fin n)) := (U0.filter fun a => (e ∩ a).Nonempty).image c0
      let R := P \ Q
      let cp (D : Finset (Finset (Fin n))) :=
        D ⊆ R ∧ D ≠ ∅ ∧ ConnNe D ∧ ∀ x ∈ D, ∀ y ∈ R \ D, ¬ (x ∩ y).Nonempty
      let ng (D : Finset (Finset (Fin n))) :=
        (∃ B ⊆ D, ConnNe B ∧
          ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, (u ∩ v).Nonempty ∧ (v ∩ w).Nonempty ∧ ¬ (u ∩ w).Nonempty ∧
            ConnNe ((B.erase u).erase w) ∧ ConnNe (B.erase v)) ∨
        (∃ B ⊆ D, 4 ≤ B.card ∧ Even B.card ∧ ConnNe B ∧
          ∀ x ∈ B, ((B.erase x).filter fun y => (x ∩ y).Nonempty).card = 2)
      let sl (T D : Finset (Finset (Fin n))) :=
        ∃ y ∈ D, ((D.erase y).filter fun f => (y ∩ f).Nonempty).card +
          (T.filter fun f => (y ∩ f).Nonempty).card + (C y).card < n
      let aT (B T : Finset (Finset (Fin n))) :=
        ∃ A ⊆ B ×ˢ B,
          (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x ∩ y).Nonempty → (x, y) ∈ A ∨ (y, x) ∈ A) ∧
          ((A.powerset.filter fun H => ∀ v ∈ B, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Even ·.card)).card ≠
          ((A.powerset.filter fun H => ∀ v ∈ B, (H.filter (·.1 = v)).card = (H.filter (·.2 = v)).card).filter (Odd ·.card)).card ∧
          ∀ e ∈ B, (A.filter (·.1 = e)).card + (T.filter fun f => (e ∩ f).Nonempty).card + (C e).card < n
      let eO (T D : Finset (Finset (Fin n))) :=
        ∀ e ∈ D, ((D.erase e).filter fun f => (e ∩ f).Nonempty).card +
          (T.filter fun f => (e ∩ f).Nonempty).card + (C e).card ≤ n
      let hl (T D : Finset (Finset (Fin n))) :=
        ∃ F : Finset (Finset (Finset (Fin n))), D ⊆ F.biUnion id ∧
          (∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ (x ∩ y).Nonempty) ∧
          ∀ S ⊆ F, S.card + (T.filter fun q => ∃ I ∈ S, ∃ v ∈ I, (v ∩ q).Nonempty).card ≤
            (S.biUnion fun I => Finset.univ \ I.biUnion fun v => C v).card
      (aT Q ∅ ∧ ∀ D, cp D → hl Q D ∨ aT D Q ∨ (eO Q D ∧ (sl Q D ∨ ng D))) ∨
      ((∀ D, cp D → hl ∅ D ∨ aT D ∅ ∨
        (eO ∅ D ∧ (sl ∅ D ∨ ng D ∨
          ∃ x ∈ D, ∃ y ∈ D, (x ∩ y).Nonempty ∧ C y \ C x ≠ ∅ ∧ ConnNe (D.erase x)))) ∧ aT Q R) := by
    dsimp only at hcore ⊢
    rcases hcore with ⟨⟨AQ, hAQsub, hAQcov, hAQEE, ha0⟩, hD1⟩ | ⟨hD2, ⟨AQ, hAQsub, hAQcov, hAQEE, haR⟩⟩
    · left
      refine ⟨⟨AQ, hAQsub, hAQcov, hAQEE, fun e he => by rw [hcard_eq e]; exact ha0 e he⟩, fun D hD => ?_⟩
      rcases hD1 D hD with ⟨F, hcovF, hindF, hhallF⟩ | ⟨AD, hADsub, hADcov, hADEE, hADout⟩ | ⟨heQ, hert⟩
      · left
        refine ⟨F, hcovF, hindF, fun S hSF => ?_⟩
        by_cases hSne : S = ∅
        · subst hSne; simp
        · exact (hhallF S hSF hSne).trans (hhall_lift S hSne)
      · right; left
        exact ⟨AD, hADsub, hADcov, hADEE, fun e he => by rw [hcard_eq e]; exact hADout e he⟩
      · right; right
        refine ⟨fun e he => by rw [hcard_eq e]; exact heQ e he, ?_⟩
        rcases hert with ⟨y, hy, hlt⟩ | hng
        · left; exact ⟨y, hy, by rw [hcard_eq y]; exact hlt⟩
        · right; exact hng
    · right
      refine ⟨fun D hD => ?_, ⟨AQ, hAQsub, hAQcov, hAQEE, fun e he => by rw [hcard_eq e]; exact haR e he⟩⟩
      rcases hD2 D hD with ⟨F, hcovF, hindF, hhallF⟩ | ⟨AD, hADsub, hADcov, hADEE, hADout⟩ | ⟨he0, hert⟩
      · left
        refine ⟨F, hcovF, hindF, fun S hSF => ?_⟩
        by_cases hSne : S = ∅
        · subst hSne; simp
        · exact (hhallF S hSF hSne).trans (hhall_lift S hSne)
      · right; left
        exact ⟨AD, hADsub, hADcov, hADEE, fun e he => by rw [hcard_eq e]; exact hADout e he⟩
      · right; right
        refine ⟨fun e he => by rw [hcard_eq e]; exact he0 e he, ?_⟩
        rcases hert with ⟨y, hy, hlt⟩ | hng | ⟨x, hx, y, hy, hmt, hdiff, hcn⟩
        · left; exact ⟨y, hy, by rw [hcard_eq y]; exact hlt⟩
        · right; left; exact hng
        · right; right; exact ⟨x, hx, y, hy, hmt, hdiff_iff x y hdiff, hcn⟩
  have hS0_col : ∃ col : S0 → Fin n, ∀ X Y : S0, X ≠ Y → (X.1 ∩ Y.1).Nonempty → col X ≠ col Y :=
    color_of_ext12_c3_bidir_hall_localat_ert (by omega) S0 c0 U0 P Q hU0S0 hc0_p hPW _hQP hpeel' hcore'
  obtain ⟨col, hcol⟩ := hS0_col
  apply hbad
  refine ⟨fun x => if h : x ∈ S0 then col ⟨x, h⟩ else ⟨0, by omega⟩, fun x hx y hy hxy hmt => ?_⟩
  dsimp only; rw [dif_pos hx, dif_pos hy]
  exact hcol ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hxy (congrArg Subtype.val h)) hmt

end E19TargetAS0Wave15


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L hn14 hlin
  rintro ⟨S0, hS0L3, hS0_ge15, hcrit, hbad, hcase⟩
  dsimp only at hS0_ge15 hcrit hbad hcase
  have hlinS0 : ∀ a ∈ S0, ∀ b ∈ S0, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp (hS0L3 ha)).1 b (Finset.mem_filter.mp (hS0L3 hb)).1
  have hge3 : ∀ a ∈ S0, 3 ≤ a.card := fun a ha => (Finset.mem_filter.mp (hS0L3 ha)).2
  exfalso
  rcases hcase with hnot | ⟨K, P, Q, hKS0, hKdisj, hKsep, hPW, hQP, hpeel, hcore⟩
  · exact hnot (E19GallaiS0Wave15.not_S0_w15 hn14 hlinS0 hge3 hS0_ge15 hcrit hbad)
  · exact E19TargetAS0Wave15.not_k14_bidir_hall_localat_ert_S0 hn14 S0 hbad K P Q
      hKS0 hKdisj hKsep hPW hQP (by convert hpeel)
      (by dsimp only [E19TargetAE0Wave15.ConnNe]; convert hcore)
