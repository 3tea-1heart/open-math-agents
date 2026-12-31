import OMAStatements.S_mo_320145_c2

namespace OMA.P_mo_320145_c2

open scoped BigOperators Classical Nat

/-! ### Part 1: Binomial even/odd sums equal `2^(n - 1)` for `n ≥ 1` -/

private lemma sum_choose_even_and_odd {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.range (n + 1)).filter Even, (Nat.choose n k : ℚ)) = (2 : ℚ) ^ (n - 1) ∧
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Even k), (Nat.choose n k : ℚ)) = (2 : ℚ) ^ (n - 1) := by
  set E := ∑ k ∈ (Finset.range (n + 1)).filter Even, (Nat.choose n k : ℚ)
  set O := ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Even k), (Nat.choose n k : ℚ)
  have hadd : E + O = (2 : ℚ) ^ n := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even (fun k => (Nat.choose n k : ℚ))
    rw [h1]
    have h2 : ∑ k ∈ Finset.range (n + 1), Nat.choose n k = 2 ^ n := Nat.sum_range_choose n
    exact_mod_cast h2
  have hsub : E - O = 0 := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even
      (fun k => (-1 : ℚ) ^ k * (Nat.choose n k : ℚ))
    have hE : ∑ k ∈ (Finset.range (n + 1)).filter Even, (-1 : ℚ) ^ k * (Nat.choose n k : ℚ) = E := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2.neg_one_pow, one_mul]
    have hO : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Even k), (-1 : ℚ) ^ k * (Nat.choose n k : ℚ) = -O := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hodd : Odd k := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
      rw [hodd.neg_one_pow]; ring
    have hbin : ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (Nat.choose n k : ℚ) = 0 := by
      have hb := add_pow (-1 : ℚ) (1 : ℚ) n
      simp only [neg_add_cancel, zero_pow (by omega : n ≠ 0), one_pow, mul_one] at hb
      exact hb.symm
    linarith
  have hpow : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    ring
  constructor <;> linarith

/-! ### Part 2: Lagrange interpolation formula for the degree-`n` coefficient -/

private lemma leadingCoeff_eq_lagrange_sum {n : ℕ} (P : Polynomial ℚ) (hdeg : P.natDegree ≤ n)
    (v : Fin (n + 1) → ℚ) (hv : Function.Injective v) :
    P.coeff n = ∑ i : Fin (n + 1), P.eval (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j) := by
  have hdeg_lt : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    by_cases hP : P = 0
    · subst hP; simp
    · rw [Polynomial.degree_eq_natDegree hP]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg)
  nth_rw 1 [Lagrange.eq_interpolate hv.injOn hdeg_lt]
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul]
  -- Compute coeff n of Lagrange.basis Finset.univ v i
  have hbasis_coeff : (Lagrange.basis Finset.univ v i).coeff n =
      (∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹ := by
    simp only [Lagrange.basis, Lagrange.basisDivisor]
    have hprod_eq : (∏ j ∈ Finset.univ.erase i, Polynomial.C (v i - v j)⁻¹ * (Polynomial.X - Polynomial.C (v j))) =
        Polynomial.C (∏ j ∈ Finset.univ.erase i, (v i - v j))⁻¹ *
          ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (v j)) := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]
    have hmonic : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (v j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (v j)
    have hndeg : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (v j))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (v j)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hlc : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (v j))).coeff n = 1 := by
      have h1 := hmonic.leadingCoeff
      rw [Polynomial.leadingCoeff, hndeg] at h1
      exact h1
    rw [hprod_eq, Polynomial.coeff_C_mul, hlc, mul_one]
  rw [hbasis_coeff, div_eq_mul_inv]

/-! ### Part 3: Lower bound on `∏_{j ≠ i} |x_i - x_j|` for strictly increasing integers -/

private lemma strictMono_int_gap {n : ℕ} (x : Fin (n + 1) ↪o ℤ) {a b : Fin (n + 1)} (hab : a ≤ b) :
    (b.val - a.val : ℤ) ≤ x b - x a := by
  -- Induction on k = b.val - a.val
  have haux : ∀ k : ℕ, ∀ (a b : Fin (n + 1)), b.val = a.val + k → (k : ℤ) ≤ x b - x a := by
    intro k
    induction k with
    | zero =>
      intro a b h
      have : a = b := Fin.ext (by omega)
      subst this; simp
    | succ k ih =>
      intro a b h
      let c : Fin (n + 1) := ⟨a.val + k, by omega⟩
      have hcb : c < b := by change a.val + k < b.val; omega
      have hxc : x c < x b := x.strictMono hcb
      have ihc := ih a c rfl
      omega
  have := haux (b.val - a.val) a b (by omega)
  have hcast : ((b.val - a.val : ℕ) : ℤ) = (b.val : ℤ) - (a.val : ℤ) := Int.ofNat_sub hab
  omega

private lemma prod_sub_orderEmb {n : ℕ} (x : Fin (n + 1) ↪o ℤ) (i : Fin (n + 1)) :
    ∃ (M : ℚ), ((i.val ! * (n - i.val)! : ℕ) : ℚ) ≤ M ∧
      (∏ j ∈ Finset.univ.erase i, ((x i : ℚ) - (x j : ℚ))) = (-1 : ℚ) ^ (n - i.val) * M := by
  let L := Finset.univ.filter fun j : Fin (n + 1) => j < i
  let R := Finset.univ.filter fun j : Fin (n + 1) => i < j
  have herase : Finset.univ.erase i = L ∪ R := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, L, R]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint L R := Finset.disjoint_filter.mpr fun j _ h1 h2 => not_lt_of_gt h1 h2
  have hR_card : R.card = n - i.val := by
    have hbij : R.card = (Finset.Ico (i.val + 1) (n + 1)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
        exact Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro k hk
        rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
        refine ⟨⟨k, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        change i.val < k; omega
    rw [hbij, Nat.card_Ico]; omega
  have hprod_R : (∏ j ∈ R, ((x i : ℚ) - (x j : ℚ))) =
      (-1 : ℚ) ^ (n - i.val) * ∏ j ∈ R, ((x j : ℚ) - (x i : ℚ)) := by
    have hneg : ∀ j ∈ R, ((x i : ℚ) - (x j : ℚ)) = (-1 : ℚ) * ((x j : ℚ) - (x i : ℚ)) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, hR_card]
  have hL_ge : ((i.val ! : ℕ) : ℚ) ≤ ∏ j ∈ L, ((x i : ℚ) - (x j : ℚ)) := by
    have hfac : ((i.val ! : ℕ) : ℚ) = ∏ j ∈ L, ((i.val - j.val : ℕ) : ℚ) := by
      have hnat : i.val ! = ∏ j ∈ L, (i.val - j.val) := by
        have h1 : ∏ j ∈ L, (i.val - j.val) = ∏ k ∈ Finset.range i.val, (k + 1) := by
          refine Finset.prod_bij (fun j _ => i.val - j.val - 1) ?_ ?_ ?_ ?_
          · intro j hj
            have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h
            have ha' : a.val < i.val := (Finset.mem_filter.mp ha).2
            have hb' : b.val < i.val := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          · intro k hk
            have hk' : k < i.val := Finset.mem_range.mp hk
            refine ⟨⟨i.val - k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · change i.val - k - 1 < i.val; omega
            · dsimp only; omega
          · intro j hj
            have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
            omega
        rw [h1, Finset.prod_range_add_one_eq_factorial]
      exact_mod_cast hnat
    rw [hfac]
    refine Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) fun j hj => ?_
    have hlt : j < i := (Finset.mem_filter.mp hj).2
    have hgap := strictMono_int_gap x (le_of_lt hlt)
    have hcast : ((i.val - j.val : ℕ) : ℤ) = (i.val : ℤ) - (j.val : ℤ) := Int.ofNat_sub (le_of_lt hlt)
    have hgap' : ((i.val - j.val : ℕ) : ℤ) ≤ x i - x j := by omega
    exact_mod_cast hgap'
  have hR_ge : (((n - i.val)! : ℕ) : ℚ) ≤ ∏ j ∈ R, ((x j : ℚ) - (x i : ℚ)) := by
    have hfac : (((n - i.val)! : ℕ) : ℚ) = ∏ j ∈ R, ((j.val - i.val : ℕ) : ℚ) := by
      have hnat : (n - i.val)! = ∏ j ∈ R, (j.val - i.val) := by
        have h1 : ∏ j ∈ R, (j.val - i.val) = ∏ k ∈ Finset.range (n - i.val), (k + 1) := by
          refine Finset.prod_bij (fun j _ => j.val - i.val - 1) ?_ ?_ ?_ ?_
          · intro j hj
            have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h
            have ha' : i.val < a.val := (Finset.mem_filter.mp ha).2
            have hb' : i.val < b.val := (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega)
          · intro k hk
            have hk' : k < n - i.val := Finset.mem_range.mp hk
            refine ⟨⟨i.val + k + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · change i.val < i.val + k + 1; omega
            · dsimp only; omega
          · intro j hj
            have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
            omega
        rw [h1, Finset.prod_range_add_one_eq_factorial]
      exact_mod_cast hnat
    rw [hfac]
    refine Finset.prod_le_prod (fun j _ => Nat.cast_nonneg _) fun j hj => ?_
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    have hgap := strictMono_int_gap x (le_of_lt hlt)
    have hcast : ((j.val - i.val : ℕ) : ℤ) = (j.val : ℤ) - (i.val : ℤ) := Int.ofNat_sub (le_of_lt hlt)
    have hgap' : ((j.val - i.val : ℕ) : ℤ) ≤ x j - x i := by omega
    exact_mod_cast hgap'
  refine ⟨(∏ j ∈ L, ((x i : ℚ) - (x j : ℚ))) * (∏ j ∈ R, ((x j : ℚ) - (x i : ℚ))), ?_, ?_⟩
  · push_cast
    exact mul_le_mul hL_ge hR_ge (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hL_ge)
  · rw [herase, Finset.prod_union hdisj, hprod_R]
    ring

/-! ### Part 4: Main theorem -/

private theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    (∀ (d : ℕ) (P : Polynomial ℤ), P.natDegree = n →
      (∃ S : Finset ℤ, S.card = n + 1 ∧ ∀ x ∈ S, 0 ≤ P.eval x ∧ P.eval x ≤ (d : ℤ)) →
      Nat.factorial n ≤ 2 ^ (n - 1) * d) ∧
    (∃ P : Polynomial ℤ, P.natDegree = n ∧
      ∃ S : Finset ℤ, S.card = n + 1 ∧
        ∀ x ∈ S, 0 ≤ P.eval x ∧
          P.eval x ≤ ((Nat.factorial (n / 2) * Nat.factorial (n - n / 2) : ℕ) : ℤ)) := by
  intro n hn
  constructor
  · -- Part 1: Lagrange interpolation lower bound
    rintro d P hdeg ⟨S, hS_card, hS_val⟩
    let x : Fin (n + 1) ↪o ℤ := S.orderEmbOfFin hS_card
    have hx_mem : ∀ i : Fin (n + 1), x i ∈ S := fun i => S.orderEmbOfFin_mem hS_card i
    let Pℚ : Polynomial ℚ := P.map (Int.castRingHom ℚ)
    have hP_ne : P ≠ 0 := by intro h0; subst h0; simp at hdeg; omega
    have hPℚ_deg : Pℚ.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
    have hPℚ_lc : Pℚ.coeff n = (P.leadingCoeff : ℚ) := by
      rw [Polynomial.coeff_map, ← hdeg]
      rfl
    have hlag := leadingCoeff_eq_lagrange_sum Pℚ (le_of_eq hPℚ_deg) (fun i => (x i : ℚ))
      (fun a b h => x.injective (Int.cast_injective h))
    rw [hPℚ_lc] at hlag
    have heval : ∀ i : Fin (n + 1), Pℚ.eval (x i : ℚ) = ((P.eval (x i) : ℤ) : ℚ) := fun i => by
      simp [Pℚ, Polynomial.eval_map]
    simp_rw [heval] at hlag
    -- For each i, get M_i ≥ i! * (n - i)! with denom = (-1)^(n - i) * M_i
    have hM_ex : ∀ i : Fin (n + 1), ∃ M : ℚ,
        ((i.val ! * (n - i.val)! : ℕ) : ℚ) ≤ M ∧
        (∏ j ∈ Finset.univ.erase i, ((x i : ℚ) - (x j : ℚ))) = (-1 : ℚ) ^ (n - i.val) * M :=
      fun i => prod_sub_orderEmb x i
    choose M hM_ge hM_eq using hM_ex
    have hM_pos : ∀ i : Fin (n + 1), (0 : ℚ) < M i := fun i =>
      lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))) (hM_ge i)
    -- Rewrite each term using (-1)^(n - i) / M i
    have hterm_rew : ∀ i : Fin (n + 1),
        ((P.eval (x i) : ℤ) : ℚ) / (∏ j ∈ Finset.univ.erase i, ((x i : ℚ) - (x j : ℚ))) =
        (-1 : ℚ) ^ (n - i.val) * (((P.eval (x i) : ℤ) : ℚ) / M i) := by
      intro i
      rw [hM_eq i]
      have hsign : (-1 : ℚ) ^ (n - i.val) * (-1 : ℚ) ^ (n - i.val) = 1 := by
        rw [← mul_pow]; norm_num
      have hne1 : (-1 : ℚ) ^ (n - i.val) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hneM : M i ≠ 0 := ne_of_gt (hM_pos i)
      field_simp [hne1, hneM]
      rw [sq, hsign, mul_one]
    simp_rw [hterm_rew] at hlag
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hchoose_eq : ∀ i : Fin (n + 1),
        (n ! : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ) = (Nat.choose n i.val : ℚ) := by
      intro i
      have hmul : Nat.choose n i.val * (i.val ! * (n - i.val)!) = n ! := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp i.isLt)
      have hpos : ((i.val ! * (n - i.val)! : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)))
      rw [div_eq_iff hpos]
      exact_mod_cast hmul.symm
    have hsum_even_odd := sum_choose_even_and_odd hn
    -- Helper: sum of choose n i over i : Fin (n+1) with Even (n - i.val) equals 2^(n-1), same for Odd
    have hsum_fin : ∀ (p : ℕ → Prop) [DecidablePred p],
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => p (n - i.val)), (Nat.choose n i.val : ℚ)) =
        ∑ k ∈ (Finset.range (n + 1)).filter p, (Nat.choose n k : ℚ) := by
      intro p _
      refine Finset.sum_bij (fun (i : Fin (n + 1)) _ => n - i.val) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hi).2⟩
      · intro a _ b _ h; exact Fin.ext (by omega)
      · intro k hk
        have hk' := Finset.mem_filter.mp hk
        have hklt : k < n + 1 := Finset.mem_range.mp hk'.1
        refine ⟨⟨n - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only; rw [Nat.sub_sub_self (by omega)]; exact hk'.2
        · dsimp only; omega
      · intro i _
        rw [Nat.choose_symm (Nat.lt_succ_iff.mp i.isLt)]
    have hgoal_Q : (n ! : ℚ) ≤ (2 : ℚ) ^ (n - 1) * (d : ℚ) := by
      rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
      · -- Leading coeff ≤ -1: negate hlag, bound odd (n - i) terms
        have hlc_ge : (1 : ℚ) ≤ -(P.leadingCoeff : ℚ) := by
          have : (1 : ℤ) ≤ -P.leadingCoeff := by omega
          exact_mod_cast this
        have h1 : -(P.leadingCoeff : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ Even (n - i.val)),
            (d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ) := by
          rw [hlag, ← Finset.sum_neg_distrib]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => ¬ Even (n - i.val))]
          have hnonpos : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ ¬ Even (n - i.val)),
              -((-1 : ℚ) ^ (n - i.val) * (((P.eval (x i) : ℤ) : ℚ) / M i)) ≤ 0 := by
            refine Finset.sum_nonpos fun i hi => ?_
            have hev : Even (n - i.val) := not_not.mp (Finset.mem_filter.mp hi).2
            rw [hev.neg_one_pow, one_mul]
            have hval0 : (0 : ℚ) ≤ ((P.eval (x i) : ℤ) : ℚ) := by exact_mod_cast (hS_val (x i) (hx_mem i)).1
            have : (0 : ℚ) ≤ ((P.eval (x i) : ℤ) : ℚ) / M i := div_nonneg hval0 (le_of_lt (hM_pos i))
            linarith
          have hbound : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ Even (n - i.val)),
              -((-1 : ℚ) ^ (n - i.val) * (((P.eval (x i) : ℤ) : ℚ) / M i)) ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ Even (n - i.val)),
                (d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hodd : Odd (n - i.val) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2
            rw [hodd.neg_one_pow]
            simp only [neg_mul, one_mul, neg_neg]
            have hval_le : ((P.eval (x i) : ℤ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast (hS_val (x i) (hx_mem i)).2
            have hfac_pos : (0 : ℚ) < ((i.val ! * (n - i.val)! : ℕ) : ℚ) :=
              Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
            calc ((P.eval (x i) : ℤ) : ℚ) / M i
                ≤ (d : ℚ) / M i := div_le_div_of_nonneg_right hval_le (le_of_lt (hM_pos i))
              _ ≤ (d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg d) hfac_pos (hM_ge i)
          linarith
        have hmul : (n ! : ℚ) * 1 ≤ (n ! : ℚ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ Even (n - i.val)),
            (d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (le_trans hlc_ge h1) (Nat.cast_nonneg _)
        rw [mul_one, Finset.mul_sum] at hmul
        have hrew : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ Even (n - i.val)),
            (n ! : ℚ) * ((d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ))) =
            (d : ℚ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ Even (n - i.val)),
              (Nat.choose n i.val : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hchoose_eq i]; ring
        rw [hrew, hsum_fin (fun k => ¬ Even k), hsum_even_odd.2, mul_comm] at hmul
        exact hmul
      · -- Leading coeff ≥ 1: bound even (n - i) terms
        have hlc_ge : (1 : ℚ) ≤ (P.leadingCoeff : ℚ) := by
          have : (1 : ℤ) ≤ P.leadingCoeff := by omega
          exact_mod_cast this
        have h1 : (P.leadingCoeff : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => Even (n - i.val)),
            (d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ) := by
          rw [hlag]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => Even (n - i.val))]
          have hnonpos : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ Even (n - i.val)),
              (-1 : ℚ) ^ (n - i.val) * (((P.eval (x i) : ℤ) : ℚ) / M i) ≤ 0 := by
            refine Finset.sum_nonpos fun i hi => ?_
            have hodd : Odd (n - i.val) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hi).2
            rw [hodd.neg_one_pow]
            have hval0 : (0 : ℚ) ≤ ((P.eval (x i) : ℤ) : ℚ) := by exact_mod_cast (hS_val (x i) (hx_mem i)).1
            have : (0 : ℚ) ≤ ((P.eval (x i) : ℤ) : ℚ) / M i := div_nonneg hval0 (le_of_lt (hM_pos i))
            linarith
          have hbound : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => Even (n - i.val)),
              (-1 : ℚ) ^ (n - i.val) * (((P.eval (x i) : ℤ) : ℚ) / M i) ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => Even (n - i.val)),
                (d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hev : Even (n - i.val) := (Finset.mem_filter.mp hi).2
            rw [hev.neg_one_pow, one_mul]
            have hval_le : ((P.eval (x i) : ℤ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast (hS_val (x i) (hx_mem i)).2
            have hfac_pos : (0 : ℚ) < ((i.val ! * (n - i.val)! : ℕ) : ℚ) :=
              Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
            calc ((P.eval (x i) : ℤ) : ℚ) / M i
                ≤ (d : ℚ) / M i := div_le_div_of_nonneg_right hval_le (le_of_lt (hM_pos i))
              _ ≤ (d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg d) hfac_pos (hM_ge i)
          linarith
        have hmul : (n ! : ℚ) * 1 ≤ (n ! : ℚ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => Even (n - i.val)),
            (d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (le_trans hlc_ge h1) (Nat.cast_nonneg _)
        rw [mul_one, Finset.mul_sum] at hmul
        have hrew : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => Even (n - i.val)),
            (n ! : ℚ) * ((d : ℚ) / ((i.val ! * (n - i.val)! : ℕ) : ℚ))) =
            (d : ℚ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => Even (n - i.val)),
              (Nat.choose n i.val : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hchoose_eq i]; ring
        rw [hrew, hsum_fin Even, hsum_even_odd.1, mul_comm] at hmul
        exact hmul
    exact_mod_cast hgoal_Q
  · -- Part 2: Wolfgang's explicit construction achieving d = (n/2)! * (n - n/2)!
    let m : ℕ := n / 2
    have hm_le : m ≤ n := Nat.div_le_self n 2
    let idx : Finset ℕ := (Finset.range (n + 1)).erase m
    let Q : Polynomial ℤ := ∏ j ∈ idx, (Polynomial.X - Polynomial.C (j : ℤ))
    let P : Polynomial ℤ := Polynomial.C ((-1 : ℤ) ^ (n - m)) * Q
    have hQ_monic : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (j : ℤ)
    have hQ_deg : Q.natDegree = n := by
      dsimp only [Q]
      rw [Polynomial.natDegree_prod_of_monic idx (fun j => Polynomial.X - Polynomial.C (j : ℤ))
        (fun j _ => Polynomial.monic_X_sub_C (j : ℤ))]
      have hcard_idx : idx.card = n := by
        dsimp only [idx]
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le)), Finset.card_range]
        omega
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hcard_idx]
    have hP_deg : P.natDegree = n := by
      have hc : (-1 : ℤ) ^ (n - m) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [Polynomial.natDegree_C_mul hc, hQ_deg]
    let S : Finset ℤ := (Finset.range (n + 1)).image (fun k : ℕ => (k : ℤ))
    have hS_card : S.card = n + 1 := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    refine ⟨P, hP_deg, S, hS_card, ?_⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkm : k = m
    · subst hkm
      have hsplit : idx = Finset.range m ∪ Finset.Ico (m + 1) (n + 1) := by
        ext j
        simp only [idx, Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range m) (Finset.Ico (m + 1) (n + 1)) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by
          have := Finset.mem_range.mp h1
          have := Finset.mem_Ico.mp h2
          omega
      have heval_Q : Q.eval (m : ℤ) = (-1 : ℤ) ^ (n - m) * ((m ! * (n - m)! : ℕ) : ℤ) := by
        simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [hsplit, Finset.prod_union hdisj]
        have hleft : ∏ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ)) = (m ! : ℤ) := by
          have h1 : ∏ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ)) = ∏ t ∈ Finset.range m, ((t + 1 : ℕ) : ℤ) := by
            refine Finset.prod_bij (fun j _ => m - j - 1) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
            · intro a ha b hb h
              have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
            · intro t ht
              have ht' := Finset.mem_range.mp ht
              exact ⟨m - t - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro j hj; have := Finset.mem_range.mp hj; omega
          rw [h1, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
        have hright : ∏ j ∈ Finset.Ico (m + 1) (n + 1), ((m : ℤ) - (j : ℤ)) =
            (-1 : ℤ) ^ (n - m) * ((n - m)! : ℤ) := by
          have hneg : ∀ j ∈ Finset.Ico (m + 1) (n + 1), ((m : ℤ) - (j : ℤ)) = (-1 : ℤ) * ((j : ℤ) - (m : ℤ)) :=
            fun _ _ => by ring
          rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
          have hsub : n + 1 - (m + 1) = n - m := by omega
          rw [hsub]
          congr 1
          have h1 : ∏ j ∈ Finset.Ico (m + 1) (n + 1), ((j : ℤ) - (m : ℤ)) =
              ∏ t ∈ Finset.range (n - m), ((t + 1 : ℕ) : ℤ) := by
            refine Finset.prod_bij (fun j _ => j - m - 1) ?_ ?_ ?_ ?_
            · intro j hj; have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega)
            · intro a ha b hb h
              have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
            · intro t ht
              have ht' := Finset.mem_range.mp ht
              exact ⟨m + t + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; have := Finset.mem_Ico.mp hj; omega
          rw [h1, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
        rw [hleft, hright]
        push_cast
        ring
      have heval_P : P.eval (m : ℤ) = ((m ! * (n - m)! : ℕ) : ℤ) := by
        simp only [P, Polynomial.eval_mul, Polynomial.eval_C, heval_Q]
        have hsq : (-1 : ℤ) ^ (n - m) * (-1 : ℤ) ^ (n - m) = 1 := by
          rw [← mul_pow]; norm_num
        rw [← mul_assoc, hsq, one_mul]
      rw [heval_P]
      exact ⟨Nat.cast_nonneg _, le_refl _⟩
    · have hk_idx : k ∈ idx := Finset.mem_erase.mpr ⟨hkm, hk⟩
      have heval_Q0 : Q.eval (k : ℤ) = 0 := by
        simp only [Q, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hk_idx (by simp)
      have heval_P0 : P.eval (k : ℤ) = 0 := by
        simp [P, heval_Q0]
      rw [heval_P0]
      exact ⟨le_refl 0, Nat.cast_nonneg _⟩

end OMA.P_mo_320145_c2

theorem OMA.solution : type_of% @OMA.S_mo_320145_c2.main :=
  @OMA.P_mo_320145_c2.main_proof
