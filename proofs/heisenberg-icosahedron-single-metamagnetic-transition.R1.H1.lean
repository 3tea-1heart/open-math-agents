import OMAReductions.R_heisenberg_icosahedron_single_metamagnetic_transition_R1
/-!
Proof of OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1.H1:
  ∃ hc : ℝ, 2.938 < hc ∧ hc < 2.939 ∧ coexist hc

Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/heisenberg-icosahedron-single-metamagnetic-transition.R1.lean (via LTS Wiki)

Method:
  1. Four explicit pure-rational Pythagorean-triple spin witnesses (C3v at h = 2.938 and
     h0 = 2.938069 with M < 4.80; D5d at h = 2.939 and h0 = 2.938069 with M > 5.05).
  2. Three exact-integer sum-of-squares (SOS) certificates in an I_h-invariant degree-2.5
     polynomial basis, compressed via the six integer subgroup channels (A4+, A4-, D5+, D5-,
     sD5+, sD5-) of I_h = A5 x C2, verified in the Lean kernel using Kronecker-packed
     unsigned Nat arithmetic and an exact L1 residual bound on the 1,082 orbit monomials:
       - H1-a (h = 2.938, M >= 5.05): energy >= -20.0677549
       - H1-b (h = 2.939, M <= 4.80): energy >= -20.072836
       - H1-c (h0 = 2.938069, M in [4.80, 5.05]): energy >= -20.0680802
     Because M_low(h0) < 4.80 <= M(s) <= 5.05 < M_high(h0), H1-c excludes M(s) in [4.80, 5.05]
     for every ground state at every real field h.
  3. Compactness of (S^2)^12 and hc := sSup {h in [2.938, 2.939] | exists ground state with M < 4.80}
     yield two ground states at hc in (2.938, 2.939) with M(s_minus) < 4.80 < 5.05 <= M(s_plus).
-/
namespace H1Proof
noncomputable section
open OMA.S_heisenberg_icosahedron_single_metamagnetic_transition
open scoped BigOperators
private abbrev Spin := Fin 12 → EuclideanSpace ℝ (Fin 3)
private noncomputable def mag (s : Spin) : ℝ := ∑ v : Fin 12, inner ℝ (s v) ez
private noncomputable def mkV (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]
private lemma mkV_0 (a b c : ℝ) : (mkV a b c) 0 = a := rfl
private lemma mkV_1 (a b c : ℝ) : (mkV a b c) 1 = b := rfl
private lemma mkV_2 (a b c : ℝ) : (mkV a b c) 2 = c := rfl
private lemma mag_eq_sum_z (s : Spin) : mag s = ∑ v : Fin 12, s v 2 := by
  unfold mag ez
  apply Finset.sum_congr rfl
  intro v _
  rw [EuclideanSpace.inner_single_right]
  simp
private def adjNat : Fin 12 → Fin 12 → ℕ
  | 0, 2 | 0, 4 | 0, 6 | 0, 8 | 0, 10
  | 1, 3 | 1, 4 | 1, 6 | 1, 9 | 1, 11
  | 2, 0 | 2, 5 | 2, 7 | 2, 8 | 2, 10
  | 3, 1 | 3, 5 | 3, 7 | 3, 9 | 3, 11
  | 4, 0 | 4, 1 | 4, 6 | 4, 8 | 4, 9
  | 5, 2 | 5, 3 | 5, 7 | 5, 8 | 5, 9
  | 6, 0 | 6, 1 | 6, 4 | 6, 10 | 6, 11
  | 7, 2 | 7, 3 | 7, 5 | 7, 10 | 7, 11
  | 8, 0 | 8, 2 | 8, 4 | 8, 5 | 8, 9
  | 9, 1 | 9, 3 | 9, 4 | 9, 5 | 9, 8
  | 10, 0 | 10, 2 | 10, 6 | 10, 7 | 10, 11
  | 11, 1 | 11, 3 | 11, 6 | 11, 7 | 11, 10 => 1
  | _, _ => 0
private lemma isEdge_iff_adjNat (u v : Fin 12) : IsEdge u v ↔ adjNat u v = 1 := by
  rw [IcoGraph.edge_iff]
  fin_cases u <;> fin_cases v <;> decide
private lemma energy_eq_exch_sub (h : ℝ) (s : Spin) :
    energy h s = (∑ u : Fin 12, ∑ v : Fin 12,
      if u < v ∧ adjNat u v = 1 then inner ℝ (s u) (s v) else 0) - h * mag s := by
  unfold energy mag
  congr 1
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  by_cases huv : u < v ∧ IsEdge u v
  · have h2 : u < v ∧ adjNat u v = 1 := ⟨huv.1, (isEdge_iff_adjNat u v).mp huv.2⟩
    simp [huv, h2]
  · have h2 : ¬ (u < v ∧ adjNat u v = 1) := fun ⟨a, b⟩ => huv ⟨a, (isEdge_iff_adjNat u v).mpr b⟩
    simp [huv, h2]
private lemma energy_sub_energy (h h0 : ℝ) (s t : Spin) :
    energy h s - energy h t = (energy h0 s - energy h0 t) + (h0 - h) * (mag s - mag t) := by
  rw [energy_eq_exch_sub h s, energy_eq_exch_sub h t,
      energy_eq_exch_sub h0 s, energy_eq_exch_sub h0 t]
  ring
private lemma inner_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring
private lemma norm_eq_one_of_sq_sum (x : EuclideanSpace ℝ (Fin 3))
    (h : (x 0)^2 + (x 1)^2 + (x 2)^2 = 1) : ‖x‖ = 1 := by
  have hsq : ‖x‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact h
  nlinarith [norm_nonneg x]
private lemma sum_fin12 (f : Fin 12 → ℝ) :
    ∑ v : Fin 12, f v =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + 0))))))))))) = _
  ring
private lemma exch_row_0 (s : Spin) :
    (∑ v : Fin 12, if (0 : Fin 12) < v ∧ adjNat 0 v = 1 then inner ℝ (s 0) (s v) else 0) =
    inner ℝ (s 0) (s 2) + inner ℝ (s 0) (s 4) + inner ℝ (s 0) (s 6) + inner ℝ (s 0) (s 8) + inner ℝ (s 0) (s 10) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_1 (s : Spin) :
    (∑ v : Fin 12, if (1 : Fin 12) < v ∧ adjNat 1 v = 1 then inner ℝ (s 1) (s v) else 0) =
    inner ℝ (s 1) (s 3) + inner ℝ (s 1) (s 4) + inner ℝ (s 1) (s 6) + inner ℝ (s 1) (s 9) + inner ℝ (s 1) (s 11) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_2 (s : Spin) :
    (∑ v : Fin 12, if (2 : Fin 12) < v ∧ adjNat 2 v = 1 then inner ℝ (s 2) (s v) else 0) =
    inner ℝ (s 2) (s 5) + inner ℝ (s 2) (s 7) + inner ℝ (s 2) (s 8) + inner ℝ (s 2) (s 10) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_3 (s : Spin) :
    (∑ v : Fin 12, if (3 : Fin 12) < v ∧ adjNat 3 v = 1 then inner ℝ (s 3) (s v) else 0) =
    inner ℝ (s 3) (s 5) + inner ℝ (s 3) (s 7) + inner ℝ (s 3) (s 9) + inner ℝ (s 3) (s 11) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_4 (s : Spin) :
    (∑ v : Fin 12, if (4 : Fin 12) < v ∧ adjNat 4 v = 1 then inner ℝ (s 4) (s v) else 0) =
    inner ℝ (s 4) (s 6) + inner ℝ (s 4) (s 8) + inner ℝ (s 4) (s 9) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_5 (s : Spin) :
    (∑ v : Fin 12, if (5 : Fin 12) < v ∧ adjNat 5 v = 1 then inner ℝ (s 5) (s v) else 0) =
    inner ℝ (s 5) (s 7) + inner ℝ (s 5) (s 8) + inner ℝ (s 5) (s 9) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_6 (s : Spin) :
    (∑ v : Fin 12, if (6 : Fin 12) < v ∧ adjNat 6 v = 1 then inner ℝ (s 6) (s v) else 0) =
    inner ℝ (s 6) (s 10) + inner ℝ (s 6) (s 11) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_7 (s : Spin) :
    (∑ v : Fin 12, if (7 : Fin 12) < v ∧ adjNat 7 v = 1 then inner ℝ (s 7) (s v) else 0) =
    inner ℝ (s 7) (s 10) + inner ℝ (s 7) (s 11) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_8 (s : Spin) :
    (∑ v : Fin 12, if (8 : Fin 12) < v ∧ adjNat 8 v = 1 then inner ℝ (s 8) (s v) else 0) =
    inner ℝ (s 8) (s 9) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_9 (s : Spin) :
    (∑ v : Fin 12, if (9 : Fin 12) < v ∧ adjNat 9 v = 1 then inner ℝ (s 9) (s v) else 0) = 0 := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_10 (s : Spin) :
    (∑ v : Fin 12, if (10 : Fin 12) < v ∧ adjNat 10 v = 1 then inner ℝ (s 10) (s v) else 0) =
    inner ℝ (s 10) (s 11) := by
  rw [sum_fin12]; simp [adjNat]
private lemma exch_row_11 (s : Spin) :
    (∑ v : Fin 12, if (11 : Fin 12) < v ∧ adjNat 11 v = 1 then inner ℝ (s 11) (s v) else 0) = 0 := by
  rw [sum_fin12]; simp [adjNat]
private lemma energy_eq_explicit (h : ℝ) (s : Spin) :
    energy h s =
      (inner ℝ (s 0) (s 2) + inner ℝ (s 0) (s 4) + inner ℝ (s 0) (s 6) +
       inner ℝ (s 0) (s 8) + inner ℝ (s 0) (s 10) + inner ℝ (s 1) (s 3) +
       inner ℝ (s 1) (s 4) + inner ℝ (s 1) (s 6) + inner ℝ (s 1) (s 9) +
       inner ℝ (s 1) (s 11) + inner ℝ (s 2) (s 5) + inner ℝ (s 2) (s 7) +
       inner ℝ (s 2) (s 8) + inner ℝ (s 2) (s 10) + inner ℝ (s 3) (s 5) +
       inner ℝ (s 3) (s 7) + inner ℝ (s 3) (s 9) + inner ℝ (s 3) (s 11) +
       inner ℝ (s 4) (s 6) + inner ℝ (s 4) (s 8) + inner ℝ (s 4) (s 9) +
       inner ℝ (s 5) (s 7) + inner ℝ (s 5) (s 8) + inner ℝ (s 5) (s 9) +
       inner ℝ (s 6) (s 10) + inner ℝ (s 6) (s 11) + inner ℝ (s 7) (s 10) +
       inner ℝ (s 7) (s 11) + inner ℝ (s 8) (s 9) + inner ℝ (s 10) (s 11)) -
      h * (s 0 2 + s 1 2 + s 2 2 + s 3 2 + s 4 2 + s 5 2 +
           s 6 2 + s 7 2 + s 8 2 + s 9 2 + s 10 2 + s 11 2) := by
  rw [energy_eq_exch_sub, mag_eq_sum_z]
  congr 1
  · rw [sum_fin12, exch_row_0, exch_row_1, exch_row_2, exch_row_3, exch_row_4, exch_row_5,
        exch_row_6, exch_row_7, exch_row_8, exch_row_9, exch_row_10, exch_row_11]
    ring
  · rw [sum_fin12]
private noncomputable def wLow2938 : Fin 12 → EuclideanSpace ℝ (Fin 3)
  | 0 => mkV (2123735 / 2448553 : ℝ) (0 : ℝ) (1218672 / 2448553 : ℝ)
  | 1 => mkV (1072799902456 / 2230699516625 : ℝ) (-371628583872 / 446139903325 : ℝ) (250767 / 916625 : ℝ)
  | 2 => mkV (-7752480120265 / 17876398190953 : ℝ) (13427696809800 / 17876398190953 : ℝ) (1218672 / 2448553 : ℝ)
  | 3 => mkV (-881656 / 916625 : ℝ) (0 : ℝ) (250767 / 916625 : ℝ)
  | 4 => mkV (-11723092120545 / 23652967161377 : ℝ) (20305002299400 / 23652967161377 : ℝ) (-427448 / 3239777 : ℝ)
  | 5 => mkV (3211455 / 3239777 : ℝ) (0 : ℝ) (-427448 / 3239777 : ℝ)
  | 6 => mkV (-783732 / 2164357 : ℝ) (0 : ℝ) (2017475 / 2164357 : ℝ)
  | 7 => mkV (953645881332 / 5267181359557 : ℝ) (-127058631840 / 405167796889 : ℝ) (2017475 / 2164357 : ℝ)
  | 8 => mkV (-7752480120265 / 17876398190953 : ℝ) (-13427696809800 / 17876398190953 : ℝ) (1218672 / 2448553 : ℝ)
  | 9 => mkV (953645881332 / 5267181359557 : ℝ) (127058631840 / 405167796889 : ℝ) (2017475 / 2164357 : ℝ)
  | 10 => mkV (-11723092120545 / 23652967161377 : ℝ) (-20305002299400 / 23652967161377 : ℝ) (-427448 / 3239777 : ℝ)
  | 11 => mkV (1072799902456 / 2230699516625 : ℝ) (371628583872 / 446139903325 : ℝ) (250767 / 916625 : ℝ)
private noncomputable def wHigh2939 : Fin 12 → EuclideanSpace ℝ (Fin 3)
  | 0 => mkV (0 : ℝ) (0 : ℝ) (1 : ℝ)
  | 1 => mkV (-2320 / 2441 : ℝ) (0 : ℝ) (759 / 2441 : ℝ)
  | 2 => mkV (2320 / 2441 : ℝ) (0 : ℝ) (759 / 2441 : ℝ)
  | 3 => mkV (0 : ℝ) (0 : ℝ) (1 : ℝ)
  | 4 => mkV (4350800400 / 14813826073 : ℝ) (-13390408960 / 14813826073 : ℝ) (759 / 2441 : ℝ)
  | 5 => mkV (-283361680 / 964802809 : ℝ) (-872097600 / 964802809 : ℝ) (759 / 2441 : ℝ)
  | 6 => mkV (4350800400 / 14813826073 : ℝ) (13390408960 / 14813826073 : ℝ) (759 / 2441 : ℝ)
  | 7 => mkV (-283361680 / 964802809 : ℝ) (872097600 / 964802809 : ℝ) (759 / 2441 : ℝ)
  | 8 => mkV (-1970504528 / 2562710701 : ℝ) (1431655296 / 2562710701 : ℝ) (759 / 2441 : ℝ)
  | 9 => mkV (7194364080 / 9356521429 : ℝ) (5227006400 / 9356521429 : ℝ) (759 / 2441 : ℝ)
  | 10 => mkV (-1970504528 / 2562710701 : ℝ) (-1431655296 / 2562710701 : ℝ) (759 / 2441 : ℝ)
  | 11 => mkV (7194364080 / 9356521429 : ℝ) (-5227006400 / 9356521429 : ℝ) (759 / 2441 : ℝ)
private noncomputable def wLowH0 : Fin 12 → EuclideanSpace ℝ (Fin 3)
  | 0 => mkV (102168 / 117793 : ℝ) (0 : ℝ) (58625 / 117793 : ℝ)
  | 1 => mkV (1072799902456 / 2230699516625 : ℝ) (-371628583872 / 446139903325 : ℝ) (250767 / 916625 : ℝ)
  | 2 => mkV (-372953965032 / 859983252193 : ℝ) (49690428480 / 66152557861 : ℝ) (58625 / 117793 : ℝ)
  | 3 => mkV (-881656 / 916625 : ℝ) (0 : ℝ) (250767 / 916625 : ℝ)
  | 4 => mkV (-8006201102760 / 16153467561361 : ℝ) (1066704206400 / 1242574427797 : ℝ) (-291761 / 2212561 : ℝ)
  | 5 => mkV (2193240 / 2212561 : ℝ) (0 : ℝ) (-291761 / 2212561 : ℝ)
  | 6 => mkV (-854660 / 2360189 : ℝ) (0 : ℝ) (2200011 / 2360189 : ℝ)
  | 7 => mkV (1039951142660 / 5743758310589 : ℝ) (-138557479200 / 441827562353 : ℝ) (2200011 / 2360189 : ℝ)
  | 8 => mkV (-372953965032 / 859983252193 : ℝ) (-49690428480 / 66152557861 : ℝ) (58625 / 117793 : ℝ)
  | 9 => mkV (1039951142660 / 5743758310589 : ℝ) (138557479200 / 441827562353 : ℝ) (2200011 / 2360189 : ℝ)
  | 10 => mkV (-8006201102760 / 16153467561361 : ℝ) (-1066704206400 / 1242574427797 : ℝ) (-291761 / 2212561 : ℝ)
  | 11 => mkV (1072799902456 / 2230699516625 : ℝ) (371628583872 / 446139903325 : ℝ) (250767 / 916625 : ℝ)
private noncomputable def wHighH0 : Fin 12 → EuclideanSpace ℝ (Fin 3)
  | 0 => mkV (0 : ℝ) (0 : ℝ) (1 : ℝ)
  | 1 => mkV (-2399261 / 2524261 : ℝ) (0 : ℝ) (784500 / 2524261 : ℝ)
  | 2 => mkV (2399261 / 2524261 : ℝ) (0 : ℝ) (784500 / 2524261 : ℝ)
  | 3 => mkV (0 : ℝ) (0 : ℝ) (1 : ℝ)
  | 4 => mkV (4499442120045 / 15319116516533 : ℝ) (-13847881893008 / 15319116516533 : ℝ) (784500 / 2524261 : ℝ)
  | 5 => mkV (-8498232846481 / 28933637443681 : ℝ) (-26154871998420 / 28933637443681 : ℝ) (784500 / 2524261 : ℝ)
  | 6 => mkV (4499442120045 / 15319116516533 : ℝ) (13847881893008 / 15319116516533 : ℝ) (784500 / 2524261 : ℝ)
  | 7 => mkV (-8498232846481 / 28933637443681 : ℝ) (26154871998420 / 28933637443681 : ℝ) (784500 / 2524261 : ℝ)
  | 8 => mkV (-10189126431797 / 13250615888605 : ℝ) (7402833442104 / 13250615888605 : ℝ) (784500 / 2524261 : ℝ)
  | 9 => mkV (7440153946959 / 9675666587009 : ℝ) (5405583018220 / 9675666587009 : ℝ) (784500 / 2524261 : ℝ)
  | 10 => mkV (-10189126431797 / 13250615888605 : ℝ) (-7402833442104 / 13250615888605 : ℝ) (784500 / 2524261 : ℝ)
  | 11 => mkV (7440153946959 / 9675666587009 : ℝ) (-5405583018220 / 9675666587009 : ℝ) (784500 / 2524261 : ℝ)
private lemma wLow2938_unit : ∀ v : Fin 12, ‖wLow2938 v‖ = 1 := by
  intro v; apply norm_eq_one_of_sq_sum
  fin_cases v <;> simp only [wLow2938, mkV_0, mkV_1, mkV_2] <;> norm_num
private lemma wHigh2939_unit : ∀ v : Fin 12, ‖wHigh2939 v‖ = 1 := by
  intro v; apply norm_eq_one_of_sq_sum
  fin_cases v <;> simp only [wHigh2939, mkV_0, mkV_1, mkV_2] <;> norm_num
private lemma wLowH0_unit : ∀ v : Fin 12, ‖wLowH0 v‖ = 1 := by
  intro v; apply norm_eq_one_of_sq_sum
  fin_cases v <;> simp only [wLowH0, mkV_0, mkV_1, mkV_2] <;> norm_num
private lemma wHighH0_unit : ∀ v : Fin 12, ‖wHighH0 v‖ = 1 := by
  intro v; apply norm_eq_one_of_sq_sum
  fin_cases v <;> simp only [wHighH0, mkV_0, mkV_1, mkV_2] <;> norm_num
private lemma wLow2938_mag : mag wLow2938 < (48 / 10 : ℝ) := by
  rw [mag_eq_sum_z, sum_fin12]; simp only [wLow2938, mkV_2]; norm_num
private lemma wHigh2939_mag : (505 / 100 : ℝ) < mag wHigh2939 := by
  rw [mag_eq_sum_z, sum_fin12]; simp only [wHigh2939, mkV_2]; norm_num
private lemma wLowH0_mag : mag wLowH0 < (48 / 10 : ℝ) := by
  rw [mag_eq_sum_z, sum_fin12]; simp only [wLowH0, mkV_2]; norm_num
private lemma wHighH0_mag : (505 / 100 : ℝ) < mag wHighH0 := by
  rw [mag_eq_sum_z, sum_fin12]; simp only [wHighH0, mkV_2]; norm_num
private lemma wLow2938_energy : energy (2938 / 1000 : ℝ) wLow2938 < (-200677549 / 10000000 : ℝ) := by
  rw [energy_eq_explicit]; simp only [inner_fin3, wLow2938, mkV_0, mkV_1, mkV_2]; norm_num
private lemma wHigh2939_energy : energy (2939 / 1000 : ℝ) wHigh2939 < (-20072836 / 1000000 : ℝ) := by
  rw [energy_eq_explicit]; simp only [inner_fin3, wHigh2939, mkV_0, mkV_1, mkV_2]; norm_num
private lemma wLowH0_energy : energy (2938069 / 1000000 : ℝ) wLowH0 < (-200680802 / 10000000 : ℝ) := by
  rw [energy_eq_explicit]; simp only [inner_fin3, wLowH0, mkV_0, mkV_1, mkV_2]; norm_num
private lemma wHighH0_energy : energy (2938069 / 1000000 : ℝ) wHighH0 < (-200680802 / 10000000 : ℝ) := by
  rw [energy_eq_explicit]; simp only [inner_fin3, wHighH0, mkV_0, mkV_1, mkV_2]; norm_num
private lemma continuous_mag : Continuous mag := by
  unfold mag
  exact continuous_finsetSum _ fun v _ => (continuous_apply v).inner continuous_const
private lemma continuous_energy_pair : Continuous (fun p : ℝ × Spin => energy p.1 p.2) := by
  have h : (fun p : ℝ × Spin => energy p.1 p.2) =
      fun p => (∑ u : Fin 12, ∑ v : Fin 12,
        if u < v ∧ adjNat u v = 1 then inner ℝ (p.2 u) (p.2 v) else 0) - p.1 * mag p.2 := by
    ext p; exact energy_eq_exch_sub p.1 p.2
  rw [h]
  apply Continuous.sub
  · apply continuous_finsetSum; intro u _
    apply continuous_finsetSum; intro v _
    by_cases huv : u < v ∧ adjNat u v = 1
    · simp only [huv]
      exact ((continuous_apply u).comp continuous_snd).inner ((continuous_apply v).comp continuous_snd)
    · simp only [huv]; exact continuous_const
  · exact continuous_fst.mul (continuous_mag.comp continuous_snd)
private lemma isCompact_unit : IsCompact {s : Spin | ∀ v : Fin 12, ‖s v‖ = 1} := by
  have h : {s : Spin | ∀ v : Fin 12, ‖s v‖ = 1} =
      Set.pi Set.univ (fun _ : Fin 12 => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    ext s; simp
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private lemma tendsto_energy {h : ℕ → ℝ} {s : ℕ → Spin} {h0 : ℝ} {s0 : Spin}
    (hh : Filter.Tendsto h Filter.atTop (nhds h0))
    (hs : Filter.Tendsto s Filter.atTop (nhds s0)) :
    Filter.Tendsto (fun n => energy (h n) (s n)) Filter.atTop (nhds (energy h0 s0)) := by
  have hcomp : Filter.Tendsto (fun n => (fun p : ℝ × Spin => energy p.1 p.2) (h n, s n))
      Filter.atTop (nhds ((fun p : ℝ × Spin => energy p.1 p.2) (h0, s0))) :=
    (continuous_energy_pair.tendsto (h0, s0)).comp (hh.prodMk_nhds hs)
  exact hcomp
private lemma mk_H1 (hc : ℝ) (hlo : 2.938 < hc) (hhi : hc < 2.939)
    (s t : Spin)
    (hsu : ∀ v, ‖s v‖ = 1) (hsmin : ∀ u : Spin, (∀ v, ‖u v‖ = 1) → energy hc s ≤ energy hc u)
    (htu : ∀ v, ‖t v‖ = 1) (htmin : ∀ u : Spin, (∀ v, ‖u v‖ = 1) → energy hc t ≤ energy hc u)
    (hne : mag s ≠ mag t) :
    OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1.H1 := by
  refine ⟨hc, hlo, hhi, ?_⟩
  refine ⟨s, t, ?_, ?_, hne⟩
  · exact ⟨hsu, fun u hu => hsmin u hu⟩
  · exact ⟨htu, fun u hu => htmin u hu⟩
set_option maxHeartbeats 800000 in
private theorem h1_of_sos
    (hSosA : ∀ s : Spin, (∀ v, ‖s v‖ = 1) → (505 / 100 : ℝ) ≤ mag s →
      (-200677549 / 10000000 : ℝ) ≤ energy (2938 / 1000 : ℝ) s)
    (hSosB : ∀ s : Spin, (∀ v, ‖s v‖ = 1) → mag s ≤ (48 / 10 : ℝ) →
      (-20072836 / 1000000 : ℝ) ≤ energy (2939 / 1000 : ℝ) s)
    (hSosC : ∀ s : Spin, (∀ v, ‖s v‖ = 1) → (48 / 10 : ℝ) ≤ mag s → mag s ≤ (505 / 100 : ℝ) →
      (-200680802 / 10000000 : ℝ) ≤ energy (2938069 / 1000000 : ℝ) s) :
    OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1.H1 := by
  have no_mid : ∀ (h : ℝ) (s : Spin),
      (∀ v, ‖s v‖ = 1) → (∀ t : Spin, (∀ v, ‖t v‖ = 1) → energy h s ≤ energy h t) →
      ¬ ((48 / 10 : ℝ) ≤ mag s ∧ mag s ≤ (505 / 100 : ℝ)) := by
    intro h s hsu hsmin ⟨hlo, hhi⟩
    have hsC := hSosC s hsu hlo hhi
    by_cases hh : h ≤ (2938069 / 1000000 : ℝ)
    · have hle := hsmin wLowH0 wLowH0_unit
      have hdiff := energy_sub_energy h (2938069 / 1000000 : ℝ) s wLowH0
      have hm : (0 : ℝ) ≤ ((2938069 / 1000000 : ℝ) - h) * (mag s - mag wLowH0) := by
        apply mul_nonneg <;> linarith [wLowH0_mag]
      linarith [wLowH0_energy]
    · have hle := hsmin wHighH0 wHighH0_unit
      have hdiff := energy_sub_energy h (2938069 / 1000000 : ℝ) s wHighH0
      have hm : (0 : ℝ) ≤ (h - (2938069 / 1000000 : ℝ)) * (mag wHighH0 - mag s) := by
        apply mul_nonneg <;> linarith [wHighH0_mag]
      linarith [wHighH0_energy]
  have low_2938 : ∀ s : Spin,
      (∀ v, ‖s v‖ = 1) → (∀ t : Spin, (∀ v, ‖t v‖ = 1) → energy (2938 / 1000 : ℝ) s ≤ energy (2938 / 1000 : ℝ) t) →
      mag s < (48 / 10 : ℝ) := by
    intro s hsu hsmin
    by_contra hge; push Not at hge
    by_cases hhi : mag s ≤ (505 / 100 : ℝ)
    · exact no_mid _ s hsu hsmin ⟨hge, hhi⟩
    · push Not at hhi
      have h1 := hSosA s hsu (le_of_lt hhi)
      have h2 := hsmin wLow2938 wLow2938_unit
      linarith [wLow2938_energy]
  have high_2939 : ∀ s : Spin,
      (∀ v, ‖s v‖ = 1) → (∀ t : Spin, (∀ v, ‖t v‖ = 1) → energy (2939 / 1000 : ℝ) s ≤ energy (2939 / 1000 : ℝ) t) →
      (505 / 100 : ℝ) < mag s := by
    intro s hsu hsmin
    by_contra hle; push Not at hle
    by_cases hlo : (48 / 10 : ℝ) ≤ mag s
    · exact no_mid _ s hsu hsmin ⟨hlo, hle⟩
    · push Not at hlo
      have h1 := hSosB s hsu (le_of_lt hlo)
      have h2 := hsmin wHigh2939 wHigh2939_unit
      linarith [wHigh2939_energy]
  have exists_min : ∀ h : ℝ, ∃ s : Spin,
      (∀ v, ‖s v‖ = 1) ∧ ∀ t : Spin, (∀ v, ‖t v‖ = 1) → energy h s ≤ energy h t := by
    intro h
    have hne : ({s : Spin | ∀ v : Fin 12, ‖s v‖ = 1}).Nonempty := ⟨wLow2938, wLow2938_unit⟩
    have hcont : ContinuousOn (fun s : Spin => energy h s) {s : Spin | ∀ v : Fin 12, ‖s v‖ = 1} :=
      (continuous_energy_pair.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨s, hs, hmin⟩ := isCompact_unit.exists_isMinOn hne hcont
    exact ⟨s, hs, fun t ht => hmin ht⟩
  let S : Set ℝ := {h : ℝ | (2938 / 1000 : ℝ) ≤ h ∧ h ≤ (2939 / 1000 : ℝ) ∧
      ∃ s : Spin, (∀ v, ‖s v‖ = 1) ∧
        (∀ t : Spin, (∀ v, ‖t v‖ = 1) → energy h s ≤ energy h t) ∧ mag s < (48 / 10 : ℝ)}
  have h2938_mem : (2938 / 1000 : ℝ) ∈ S := by
    obtain ⟨s, hsu, hsmin⟩ := exists_min (2938 / 1000 : ℝ)
    exact ⟨le_refl _, by norm_num, s, hsu, hsmin, low_2938 s hsu hsmin⟩
  have hS_ne : S.Nonempty := ⟨2938 / 1000, h2938_mem⟩
  have hS_bdd : BddAbove S := ⟨2939 / 1000, fun _ hx => hx.2.1⟩
  let hc : ℝ := sSup S
  have hhc_lo : (2938 / 1000 : ℝ) ≤ hc := le_csSup hS_bdd h2938_mem
  have hhc_hi : hc ≤ (2939 / 1000 : ℝ) := csSup_le hS_ne (fun _ hx => hx.2.1)
  have hseqL : ∀ n : ℕ, ∃ h ∈ S, hc - 1 / ((n : ℝ) + 1) < h := by
    intro n
    have hlt : hc - 1 / ((n : ℝ) + 1) < hc := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact exists_lt_of_lt_csSup hS_ne hlt
  choose hL hL_mem hL_gt using hseqL
  have hL_tendsto : Filter.Tendsto hL Filter.atTop (nhds hc) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => hc - 1 / ((n : ℝ) + 1))
      (h := fun _ => hc) ?_ tendsto_const_nhds (fun n => le_of_lt (hL_gt n))
      (fun n => le_csSup hS_bdd (hL_mem n))
    have hsub := tendsto_const_nhds (x := hc) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using hsub
  choose sL sL_unit sL_min sL_mag using fun n => (hL_mem n).2.2
  obtain ⟨s_minus, hs_minus_unit, φ, hφ_mono, hsL_lim⟩ :=
    isCompact_unit.tendsto_subseq sL_unit
  have hs_minus_min : ∀ t : Spin, (∀ v, ‖t v‖ = 1) → energy hc s_minus ≤ energy hc t := by
    intro t ht
    have h1 := tendsto_energy (hL_tendsto.comp hφ_mono.tendsto_atTop) hsL_lim
    have h2 := tendsto_energy (hL_tendsto.comp hφ_mono.tendsto_atTop) (tendsto_const_nhds (x := t))
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => sL_min (φ n) t ht)
  have hs_minus_mag_le : mag s_minus ≤ (48 / 10 : ℝ) := by
    have h1 : Filter.Tendsto (fun n => mag (sL (φ n))) Filter.atTop (nhds (mag s_minus)) :=
      (continuous_mag.tendsto s_minus).comp hsL_lim
    exact le_of_tendsto h1 (Filter.Eventually.of_forall fun n => le_of_lt (sL_mag (φ n)))
  have hs_minus_mag : mag s_minus < (48 / 10 : ℝ) := by
    by_contra hge; push Not at hge
    exact no_mid hc s_minus hs_minus_unit hs_minus_min ⟨hge, by linarith⟩
  have hhc_lt : hc < (2939 / 1000 : ℝ) := by
    rcases lt_or_eq_of_le hhc_hi with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at hs_minus_min; linarith [high_2939 s_minus hs_minus_unit hs_minus_min]
  let hR : ℕ → ℝ := fun n => min (2939 / 1000 : ℝ) (hc + 1 / ((n : ℝ) + 1))
  have hR_gt : ∀ n, hc < hR n := by
    intro n; apply lt_min hhc_lt
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hR_le : ∀ n, hR n ≤ (2939 / 1000 : ℝ) := fun n => min_le_left _ _
  have hR_tendsto : Filter.Tendsto hR Filter.atTop (nhds hc) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => hc)
      (h := fun n : ℕ => hc + 1 / ((n : ℝ) + 1)) tendsto_const_nhds ?_
      (fun n => le_of_lt (hR_gt n)) (fun n => min_le_right _ _)
    have hadd := tendsto_const_nhds (x := hc) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using hadd
  choose sR sR_unit sR_min using fun n => exists_min (hR n)
  have sR_mag : ∀ n, (505 / 100 : ℝ) < mag (sR n) := by
    intro n
    have hnotS : hR n ∉ S := fun hmem => not_lt_of_ge (le_csSup hS_bdd hmem) (hR_gt n)
    have hge48 : (48 / 10 : ℝ) ≤ mag (sR n) := by
      by_contra hlt; push Not at hlt
      exact hnotS ⟨by linarith [hR_gt n], hR_le n, sR n, sR_unit n, sR_min n, hlt⟩
    by_contra hle505; push Not at hle505
    exact no_mid (hR n) (sR n) (sR_unit n) (sR_min n) ⟨hge48, hle505⟩
  obtain ⟨s_plus, hs_plus_unit, ψ, hψ_mono, hsR_lim⟩ :=
    isCompact_unit.tendsto_subseq sR_unit
  have hs_plus_min : ∀ t : Spin, (∀ v, ‖t v‖ = 1) → energy hc s_plus ≤ energy hc t := by
    intro t ht
    have h1 := tendsto_energy (hR_tendsto.comp hψ_mono.tendsto_atTop) hsR_lim
    have h2 := tendsto_energy (hR_tendsto.comp hψ_mono.tendsto_atTop) (tendsto_const_nhds (x := t))
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => sR_min (ψ n) t ht)
  have hs_plus_mag_ge : (505 / 100 : ℝ) ≤ mag s_plus := by
    have h1 : Filter.Tendsto (fun n => mag (sR (ψ n))) Filter.atTop (nhds (mag s_plus)) :=
      (continuous_mag.tendsto s_plus).comp hsR_lim
    exact ge_of_tendsto h1 (Filter.Eventually.of_forall fun n => le_of_lt (sR_mag (ψ n)))
  have hhc_gt : (2938 / 1000 : ℝ) < hc := by
    rcases lt_or_eq_of_le hhc_lo with hlt | heq
    · exact hlt
    · exfalso; rw [← heq] at hs_plus_min; linarith [low_2938 s_plus hs_plus_unit hs_plus_min]
  have hne_mag : mag s_minus ≠ mag s_plus := by linarith
  exact mk_H1 hc (by norm_num at hhc_gt; linarith) (by norm_num at hhc_lt; linarith)
    s_minus s_plus hs_minus_unit hs_minus_min hs_plus_unit hs_plus_min hne_mag
private def ihCodePack : Nat := 0x465701238a9b574623018a9b912a4307865b2a910743865b930a5126874b0a932651874b5306974a812b06534a97812b4127965a830b27415a96830b465710329b8a574632109b8a803b4217965a3b801742965a821b5036974a1b823650974a5216874b903a16524b87903a4037865b921a37405b86921a64750123a8b975642301a8b9b1286305a47928b10563a479b3087124a56908b32471a5697304b568a129047368b5a1296125b478a309256178b4a30964751032b9a875643210b9a8a0396215b47839a01562b478a2197034b56819a23470b5687214a569b038147269a5b0386035a479b218356079a4b2181b8263054a97821b05634a970a9362154b87930a15624b8702138a9b456713029b8a4567956a830b42176a950b834217856b921a43076b851a9243073b8071245a96803b24715a962a9170345b86912a34705b8620318a9b547631209b8a5476947a812b50367a942b815036847b903a51267b843a90512619a2430768b5a219074368b508b3421769a5b308174269a50213a8b967451302b9a86745b748a309621548b709a36215a749b218630549a718b2630539a0512678b4a039265178b428b1503679a4b128365079a42031a8b976543120b9a87654b658a129703458b629a17034a659b038712459a638b071242561874b09a361254b8709a32741a5690b83412769a50b8349a7812b0563a7492b8105636b85a1290743856b29a1074389ab45670123ab89674501233560974a18b260354a9718b23740b5681a92403768b51a9248b7903a1562b7483a9015626a95b0381742956a38b0174298ba45671032ba98674510320473865b29a173045b8629a10653a4792b81530679a42b8159a6830b2471a6590b8324717b84a3092651847b09a3265189ab54762301ab89765423011472965a38b072145a9638b01652b4783a90521678b43a9058b6921a3470b6581a9234707a94b2183650947a18b2365098ba54763210ba9876543210
private def ihInvPack  : Nat := 0x96ddccdbdcae7026460add75e23034732d194d9c4cbfceef1244202cd55a2b13677250753ba60ef8da48183aae986bf6d9325dea9773fae1ed89ac91a3ea6884bb6583059e2848992a746851203e7a966a79dfab7ca8a94df6f75a65199c7162848710181040614080
private def ihWordPack : Nat := 0x995b00099500165b00006500016500065b00025b00056500002500565b00065600065700025900565700259b00565600165600025700165700025600019500195b00096601595b00096700159500059500095b00595b00009500265700265600059700019600059600019700009700159600009600159700656700016600099600259700256700056600002605656701656700006600656600016700099700259600256600056700002705656601656600006700026500965b01959b00005900015900959b05959b00001900000915959b00265b00096500195900059b00159b00095900595900019b00009b01595900005700965600959600001701959600000700015702595900000305959600256500005b00015b00259500026705656500656500001b01656500000b00005600965700959700001601959700000600009915959700000205959702565b00000500001502595b00005509656706565b00000116565b000000
private inductive IhTree where
  | leaf (v : Nat)
  | node (l r : IhTree)
private def mkIhPowers (b : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => mkIhPowers (b * b) k (b :: acc)
private def buildIhTree : List Nat → Nat → IhTree
  | [], x => .leaf x
  | sp :: rest, x => .node (buildIhTree rest (x % sp)) (buildIhTree rest (x / sp))
private def getIhTree : Nat → Nat → IhTree → Nat
  | 0, _, .leaf v => v
  | d + 1, i, .node l r =>
    let half := 2 ^ d
    if Nat.blt i half then getIhTree d i l else getIhTree d (i - half) r
  | _, _, _ => 0
private def b48_ih : Nat := 281474976710656
private def ihCodeTree : IhTree := buildIhTree (mkIhPowers b48_ih 7 []) ihCodePack
private def ihInvTree  : IhTree := buildIhTree (mkIhPowers 128 7 []) ihInvPack
private def ihWordTree : IhTree := buildIhTree (mkIhPowers 16777216 7 []) ihWordPack
private def ihCode (g : Fin 120) : Nat := getIhTree 7 g.val ihCodeTree
private def ihPerm (g : Fin 120) (v : Fin 12) : Fin 12 :=
  ⟨(ihCode g / Nat.pow 16 v.val) % 16, by
    have h : ∀ (x : Fin 120) (u : Fin 12), (ihCode x / Nat.pow 16 u.val) % 16 < 12 := by decide
    exact h g v⟩
private def ihInv (g : Fin 120) : Fin 120 :=
  let v := getIhTree 7 g.val ihInvTree
  if h : v < 120 then ⟨v, h⟩ else ⟨0, by decide⟩
private def ihLookup (k : Nat) : Fin 120 :=
  (if Nat.blt k 868 then (if Nat.blt k 453 then (if Nat.blt k 227 then (if Nat.blt k 100 then (if Nat.blt k 56 then (if Nat.blt k 34 then (if k == 32 then ⟨0, by decide⟩ else ⟨0, by decide⟩) else (if Nat.blt k 54 then (if k == 34 then ⟨1, by decide⟩ else ⟨0, by decide⟩) else (if k == 54 then ⟨5, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 82 then (if Nat.blt k 76 then (if k == 56 then ⟨4, by decide⟩ else ⟨0, by decide⟩) else (if k == 76 then ⟨3, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 98 then (if k == 82 then ⟨2, by decide⟩ else ⟨0, by decide⟩) else (if k == 98 then ⟨9, by decide⟩ else ⟨0, by decide⟩)))) else (if Nat.blt k 191 then (if Nat.blt k 126 then (if Nat.blt k 122 then (if k == 100 then ⟨8, by decide⟩ else ⟨0, by decide⟩) else (if k == 122 then ⟨7, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 189 then (if k == 126 then ⟨6, by decide⟩ else ⟨0, by decide⟩) else (if k == 189 then ⟨10, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 201 then (if Nat.blt k 198 then (if k == 191 then ⟨11, by decide⟩ else ⟨0, by decide⟩) else (if k == 198 then ⟨15, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 220 then (if k == 201 then ⟨14, by decide⟩ else ⟨0, by decide⟩) else (if k == 220 then ⟨13, by decide⟩ else ⟨0, by decide⟩))))) else (if Nat.blt k 355 then (if Nat.blt k 279 then (if Nat.blt k 255 then (if k == 227 then ⟨12, by decide⟩ else ⟨0, by decide⟩) else (if Nat.blt k 256 then (if k == 255 then ⟨19, by decide⟩ else ⟨0, by decide⟩) else (if k == 256 then ⟨18, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 296 then (if Nat.blt k 282 then (if k == 279 then ⟨17, by decide⟩ else ⟨0, by decide⟩) else (if k == 282 then ⟨16, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 298 then (if k == 296 then ⟨20, by decide⟩ else ⟨0, by decide⟩) else (if k == 298 then ⟨21, by decide⟩ else ⟨0, by decide⟩)))) else (if Nat.blt k 384 then (if Nat.blt k 377 then (if Nat.blt k 356 then (if k == 355 then ⟨25, by decide⟩ else ⟨0, by decide⟩) else (if k == 356 then ⟨24, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 382 then (if k == 377 then ⟨23, by decide⟩ else ⟨0, by decide⟩) else (if k == 382 then ⟨22, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 408 then (if Nat.blt k 389 then (if k == 384 then ⟨29, by decide⟩ else ⟨0, by decide⟩) else (if k == 389 then ⟨28, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 415 then (if k == 408 then ⟨27, by decide⟩ else ⟨0, by decide⟩) else (if k == 415 then ⟨26, by decide⟩ else ⟨0, by decide⟩)))))) else (if Nat.blt k 649 then (if Nat.blt k 545 then (if Nat.blt k 501 then (if Nat.blt k 455 then (if k == 453 then ⟨30, by decide⟩ else ⟨0, by decide⟩) else (if Nat.blt k 499 then (if k == 455 then ⟨31, by decide⟩ else ⟨0, by decide⟩) else (if k == 499 then ⟨35, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 527 then (if Nat.blt k 521 then (if k == 501 then ⟨34, by decide⟩ else ⟨0, by decide⟩) else (if k == 521 then ⟨33, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 541 then (if k == 527 then ⟨32, by decide⟩ else ⟨0, by decide⟩) else (if k == 541 then ⟨39, by decide⟩ else ⟨0, by decide⟩)))) else (if Nat.blt k 584 then (if Nat.blt k 571 then (if Nat.blt k 565 then (if k == 545 then ⟨38, by decide⟩ else ⟨0, by decide⟩) else (if k == 565 then ⟨37, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 582 then (if k == 571 then ⟨36, by decide⟩ else ⟨0, by decide⟩) else (if k == 582 then ⟨42, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 597 then (if Nat.blt k 594 then (if k == 584 then ⟨43, by decide⟩ else ⟨0, by decide⟩) else (if k == 594 then ⟨40, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 648 then (if k == 597 then ⟨41, by decide⟩ else ⟨0, by decide⟩) else (if k == 648 then ⟨44, by decide⟩ else ⟨0, by decide⟩))))) else (if Nat.blt k 763 then (if Nat.blt k 685 then (if Nat.blt k 672 then (if k == 649 then ⟨45, by decide⟩ else ⟨0, by decide⟩) else (if Nat.blt k 681 then (if k == 672 then ⟨49, by decide⟩ else ⟨0, by decide⟩) else (if k == 681 then ⟨48, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 751 then (if Nat.blt k 692 then (if k == 685 then ⟨47, by decide⟩ else ⟨0, by decide⟩) else (if k == 692 then ⟨46, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 752 then (if k == 751 then ⟨52, by decide⟩ else ⟨0, by decide⟩) else (if k == 752 then ⟨53, by decide⟩ else ⟨0, by decide⟩)))) else (if Nat.blt k 818 then (if Nat.blt k 806 then (if Nat.blt k 765 then (if k == 763 then ⟨50, by decide⟩ else ⟨0, by decide⟩) else (if k == 765 then ⟨51, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 807 then (if k == 806 then ⟨54, by decide⟩ else ⟨0, by decide⟩) else (if k == 807 then ⟨55, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 831 then (if Nat.blt k 825 then (if k == 818 then ⟨59, by decide⟩ else ⟨0, by decide⟩) else (if k == 825 then ⟨58, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 836 then (if k == 831 then ⟨57, by decide⟩ else ⟨0, by decide⟩) else (if k == 836 then ⟨56, by decide⟩ else ⟨0, by decide⟩))))))) else (if Nat.blt k 1311 then (if Nat.blt k 1071 then (if Nat.blt k 995 then (if Nat.blt k 887 then (if Nat.blt k 874 then (if k == 868 then ⟨62, by decide⟩ else ⟨0, by decide⟩) else (if Nat.blt k 880 then (if k == 874 then ⟨63, by decide⟩ else ⟨0, by decide⟩) else (if k == 880 then ⟨60, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 913 then (if Nat.blt k 912 then (if k == 887 then ⟨61, by decide⟩ else ⟨0, by decide⟩) else (if k == 912 then ⟨64, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 984 then (if k == 913 then ⟨65, by decide⟩ else ⟨0, by decide⟩) else (if k == 984 then ⟨69, by decide⟩ else ⟨0, by decide⟩)))) else (if Nat.blt k 1042 then (if Nat.blt k 1006 then (if Nat.blt k 997 then (if k == 995 then ⟨68, by decide⟩ else ⟨0, by decide⟩) else (if k == 997 then ⟨67, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1037 then (if k == 1006 then ⟨66, by decide⟩ else ⟨0, by decide⟩) else (if k == 1037 then ⟨72, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 1055 then (if Nat.blt k 1049 then (if k == 1042 then ⟨73, by decide⟩ else ⟨0, by decide⟩) else (if k == 1049 then ⟨70, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1070 then (if k == 1055 then ⟨71, by decide⟩ else ⟨0, by decide⟩) else (if k == 1070 then ⟨74, by decide⟩ else ⟨0, by decide⟩))))) else (if Nat.blt k 1176 then (if Nat.blt k 1143 then (if Nat.blt k 1130 then (if k == 1071 then ⟨75, by decide⟩ else ⟨0, by decide⟩) else (if Nat.blt k 1139 then (if k == 1130 then ⟨79, by decide⟩ else ⟨0, by decide⟩) else (if k == 1139 then ⟨78, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 1154 then (if Nat.blt k 1150 then (if k == 1143 then ⟨77, by decide⟩ else ⟨0, by decide⟩) else (if k == 1150 then ⟨76, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1156 then (if k == 1154 then ⟨82, by decide⟩ else ⟨0, by decide⟩) else (if k == 1156 then ⟨83, by decide⟩ else ⟨0, by decide⟩)))) else (if Nat.blt k 1214 then (if Nat.blt k 1200 then (if Nat.blt k 1181 then (if k == 1176 then ⟨80, by decide⟩ else ⟨0, by decide⟩) else (if k == 1181 then ⟨81, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1209 then (if k == 1200 then ⟨86, by decide⟩ else ⟨0, by decide⟩) else (if k == 1209 then ⟨87, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 1264 then (if Nat.blt k 1221 then (if k == 1214 then ⟨84, by decide⟩ else ⟨0, by decide⟩) else (if k == 1221 then ⟨85, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1265 then (if k == 1264 then ⟨88, by decide⟩ else ⟨0, by decide⟩) else (if k == 1265 then ⟨89, by decide⟩ else ⟨0, by decide⟩)))))) else (if Nat.blt k 1523 then (if Nat.blt k 1364 then (if Nat.blt k 1337 then (if Nat.blt k 1312 then (if k == 1311 then ⟨92, by decide⟩ else ⟨0, by decide⟩) else (if Nat.blt k 1333 then (if k == 1312 then ⟨93, by decide⟩ else ⟨0, by decide⟩) else (if k == 1333 then ⟨90, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 1352 then (if Nat.blt k 1345 then (if k == 1337 then ⟨91, by decide⟩ else ⟨0, by decide⟩) else (if k == 1345 then ⟨96, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1359 then (if k == 1352 then ⟨97, by decide⟩ else ⟨0, by decide⟩) else (if k == 1359 then ⟨94, by decide⟩ else ⟨0, by decide⟩)))) else (if Nat.blt k 1446 then (if Nat.blt k 1397 then (if Nat.blt k 1396 then (if k == 1364 then ⟨95, by decide⟩ else ⟨0, by decide⟩) else (if k == 1396 then ⟨98, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1442 then (if k == 1397 then ⟨99, by decide⟩ else ⟨0, by decide⟩) else (if k == 1442 then ⟨102, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 1471 then (if Nat.blt k 1464 then (if k == 1446 then ⟨103, by decide⟩ else ⟨0, by decide⟩) else (if k == 1464 then ⟨100, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1512 then (if k == 1471 then ⟨101, by decide⟩ else ⟨0, by decide⟩) else (if k == 1512 then ⟨106, by decide⟩ else ⟨0, by decide⟩))))) else (if Nat.blt k 1621 then (if Nat.blt k 1578 then (if Nat.blt k 1526 then (if k == 1523 then ⟨107, by decide⟩ else ⟨0, by decide⟩) else (if Nat.blt k 1535 then (if k == 1526 then ⟨104, by decide⟩ else ⟨0, by decide⟩) else (if k == 1535 then ⟨105, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 1599 then (if Nat.blt k 1579 then (if k == 1578 then ⟨108, by decide⟩ else ⟨0, by decide⟩) else (if k == 1579 then ⟨109, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1602 then (if k == 1599 then ⟨112, by decide⟩ else ⟨0, by decide⟩) else (if k == 1602 then ⟨113, by decide⟩ else ⟨0, by decide⟩)))) else (if Nat.blt k 1671 then (if Nat.blt k 1657 then (if Nat.blt k 1627 then (if k == 1621 then ⟨110, by decide⟩ else ⟨0, by decide⟩) else (if k == 1627 then ⟨111, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1666 then (if k == 1657 then ⟨116, by decide⟩ else ⟨0, by decide⟩) else (if k == 1666 then ⟨117, by decide⟩ else ⟨0, by decide⟩))) else (if Nat.blt k 1710 then (if Nat.blt k 1678 then (if k == 1671 then ⟨114, by decide⟩ else ⟨0, by decide⟩) else (if k == 1678 then ⟨115, by decide⟩ else ⟨0, by decide⟩)) else (if Nat.blt k 1711 then (if k == 1710 then ⟨118, by decide⟩ else ⟨0, by decide⟩) else (if k == 1711 then ⟨119, by decide⟩ else ⟨0, by decide⟩))))))))
private def ihMul (g₁ g₂ : Fin 120) : Fin 120 :=
  let c2 := ihCode g₂
  let v0 := c2 % 16
  let v2 := (c2 / 256) % 16
  let v8 := (c2 / 4294967296) % 16
  let c1 := ihCode g₁
  let a := (c1 / Nat.pow 16 v0) % 16
  let b := (c1 / Nat.pow 16 v2) % 16
  let c := (c1 / Nat.pow 16 v8) % 16
  ihLookup (a * 144 + b * 12 + c)
private def pow16 : Nat → Nat
  | 0 => 1 | 1 => 16 | 2 => 256 | 3 => 4096 | 4 => 65536 | 5 => 1048576
  | 6 => 16777216 | 7 => 268435456 | 8 => 4294967296 | 9 => 68719476736
  | 10 => 1099511627776 | _ => 17592186044416
private lemma pow16_eq (v : Fin 12) : pow16 v.val = Nat.pow 16 v.val := by
  fin_cases v <;> decide
private def composeCode (c1 c2 : Nat) : Nat :=
  let step (v : Nat) := ((c1 / pow16 ((c2 / pow16 v) % 16)) % 16) * pow16 v
  step 0 + step 1 + step 2 + step 3 + step 4 + step 5 +
  step 6 + step 7 + step 8 + step 9 + step 10 + step 11
private def ihGen : Fin 3 → Fin 120
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨11, by decide⟩
  | ⟨2, _⟩ => ⟨31, by decide⟩
private def decodeWord3 : Nat → Nat → List (Fin 3)
  | 0, _ => []
  | fuel + 1, x =>
    let d := x % 4
    if d == 0 then []
    else if h : d - 1 < 3 then ⟨d - 1, h⟩ :: decodeWord3 fuel (x / 4)
    else []
private def ihWord (g : Fin 120) : List (Fin 3) :=
  decodeWord3 12 (getIhTree 7 g.val ihWordTree)
private def evalWord : List (Fin 3) → Fin 120
  | [] => 0
  | k :: rest => ihMul (ihGen k) (evalWord rest)
private def allRange (f : Nat → Bool) : Nat → Nat → Bool
  | 0, s => f s
  | d + 1, s => allRange f d s && allRange f d (s + 2 ^ d)
private lemma allRange_sound (f : Nat → Bool) : ∀ d s, allRange f d s = true →
    ∀ k, s ≤ k → k < s + 2 ^ d → f k = true := by
  intro d
  induction d with
  | zero =>
    intro s h k h1 h2
    have hk : k = s := by simp at h2; omega
    subst hk; exact h
  | succ d ih =>
    intro s h k h1 h2
    simp only [allRange, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hlt : k < s + 2 ^ d
    · exact ih s h.1 k h1 hlt
    · exact ih (s + 2 ^ d) h.2 k (by omega) (by omega)
private lemma ihCode_bound (g : Fin 120) : ∀ u < 12, (ihCode g / Nat.pow 16 u) % 16 < 12 := by
  revert g; decide
private lemma composeCode_digit_aux (d : Nat → Nat) (hd : ∀ u < 12, d u < 16) (v : Fin 12) :
    ((d 0 * pow16 0 + d 1 * pow16 1 + d 2 * pow16 2 + d 3 * pow16 3 +
      d 4 * pow16 4 + d 5 * pow16 5 + d 6 * pow16 6 + d 7 * pow16 7 +
      d 8 * pow16 8 + d 9 * pow16 9 + d 10 * pow16 10 + d 11 * pow16 11) /
      pow16 v.val) % 16 = d v.val := by
  have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide)
  have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide)
  have h6 := hd 6 (by decide); have h7 := hd 7 (by decide); have h8 := hd 8 (by decide)
  have h9 := hd 9 (by decide); have h10 := hd 10 (by decide); have h11 := hd 11 (by decide)
  fin_cases v <;> simp only [pow16] <;> omega
private lemma composeCode_digit (c1 c2 : Nat) (h1 : ∀ u < 12, (c1 / Nat.pow 16 u) % 16 < 12)
    (h2 : ∀ u < 12, (c2 / Nat.pow 16 u) % 16 < 12) (v : Fin 12) :
    (composeCode c1 c2 / Nat.pow 16 v.val) % 16 =
      (c1 / Nat.pow 16 ((c2 / Nat.pow 16 v.val) % 16)) % 16 := by
  rw [← pow16_eq v]
  unfold composeCode
  have hlt : ∀ u < 12, (c1 / pow16 ((c2 / pow16 u) % 16)) % 16 < 16 := by
    intro u hu
    have hu1 : pow16 u = Nat.pow 16 u := pow16_eq ⟨u, hu⟩
    have hv := h2 u hu
    have hv1 : pow16 ((c2 / pow16 u) % 16) = Nat.pow 16 ((c2 / Nat.pow 16 u) % 16) := by
      rw [hu1]; exact pow16_eq ⟨_, hv⟩
    rw [hv1]; exact Nat.lt_trans (h1 _ hv) (by decide)
  rw [composeCode_digit_aux (fun u => (c1 / pow16 ((c2 / pow16 u) % 16)) % 16) hlt v]
  have hv := h2 v.val v.isLt
  rw [pow16_eq v, pow16_eq ⟨_, hv⟩]
private lemma ihCode_mul_gen (k : Fin 3) (g : Fin 120) :
    ihCode (ihMul (ihGen k) g) = composeCode (ihCode (ihGen k)) (ihCode g) := by
  fin_cases k <;> revert g <;> decide
set_option maxRecDepth 4000 in
private lemma ihWord_eq (g : Fin 120) : evalWord (ihWord g) = g := by
  have h : allRange (fun k => if hk : k < 120 then evalWord (ihWord ⟨k, hk⟩) == ⟨k, hk⟩ else true) 7 0 = true := rfl
  have hk := allRange_sound _ 7 0 h g.val (Nat.zero_le _) (by have := g.isLt; norm_num; omega)
  simp only [g.isLt, dite_true, beq_iff_eq] at hk
  exact hk
private lemma ihCode_inv_right (g : Fin 120) : ihMul g (ihInv g) = 0 := by revert g; decide
private lemma ihCode_inv_left (g : Fin 120) : ihMul (ihInv g) g = 0 := by revert g; decide
private lemma ihPerm_id (v : Fin 12) : ihPerm 0 v = v := by revert v; decide
private lemma ihMul_id_left (g : Fin 120) : ihMul 0 g = g := by revert g; decide
private lemma ihMul_id_right (g : Fin 120) : ihMul g 0 = g := by revert g; decide
private lemma ihPerm_mul_gen (k : Fin 3) (g : Fin 120) (v : Fin 12) :
    ihPerm (ihMul (ihGen k) g) v = ihPerm (ihGen k) (ihPerm g v) := by
  apply Fin.ext
  change (ihCode (ihMul (ihGen k) g) / Nat.pow 16 v.val) % 16 =
    (ihCode (ihGen k) / Nat.pow 16 ((ihCode g / Nat.pow 16 v.val) % 16)) % 16
  rw [ihCode_mul_gen]
  exact composeCode_digit (ihCode (ihGen k)) (ihCode g) (ihCode_bound _) (ihCode_bound _) v
private lemma ihLookup_tri (g : Fin 120) :
    ihLookup ((ihPerm g 0).val * 144 + (ihPerm g 2).val * 12 + (ihPerm g 8).val) = g := by
  revert g; decide
private lemma ihMul_eq_of_perm (a b c : Fin 120) (h : ∀ v : Fin 12, ihPerm c v = ihPerm a (ihPerm b v)) :
    ihMul a b = c := by
  have hkey : ihMul a b = ihLookup ((ihPerm a (ihPerm b 0)).val * 144 +
      (ihPerm a (ihPerm b 2)).val * 12 + (ihPerm a (ihPerm b 8)).val) := by
    simp [ihMul, ihPerm]
  rw [hkey, ← h 0, ← h 2, ← h 8, ihLookup_tri]
private lemma ihPerm_mul_word (w : List (Fin 3)) (g : Fin 120) :
    ∀ v : Fin 12, ihPerm (ihMul (evalWord w) g) v = ihPerm (evalWord w) (ihPerm g v) := by
  induction w with
  | nil => intro v; simp only [evalWord, ihMul_id_left, ihPerm_id]
  | cons k rest ih =>
    have hmul : ihMul (evalWord (k :: rest)) g = ihMul (ihGen k) (ihMul (evalWord rest) g) := by
      apply ihMul_eq_of_perm; intro v; rw [ihPerm_mul_gen, ih, evalWord, ihPerm_mul_gen]
    intro v; rw [hmul, ihPerm_mul_gen, ih, evalWord, ihPerm_mul_gen]
private lemma ihPerm_mul (g₁ g₂ : Fin 120) (v : Fin 12) :
    ihPerm (ihMul g₁ g₂) v = ihPerm g₁ (ihPerm g₂ v) := by
  rw [← ihWord_eq g₁]; exact ihPerm_mul_word (ihWord g₁) g₂ v
private lemma ihPerm_bijective (g : Fin 120) : Function.Bijective (ihPerm g) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨ihPerm (ihInv g), ?_, ?_⟩
  · intro v; rw [← ihPerm_mul, ihCode_inv_left, ihPerm_id]
  · intro v; rw [← ihPerm_mul, ihCode_inv_right, ihPerm_id]
private lemma ihMul_assoc (a b c : Fin 120) : ihMul (ihMul a b) c = ihMul a (ihMul b c) :=
  ihMul_eq_of_perm (ihMul a b) c (ihMul a (ihMul b c)) fun v => by simp only [ihPerm_mul]
private lemma ihMul_right_bijective (h : Fin 120) : Function.Bijective (fun g => ihMul g h) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun g => ihMul g (ihInv h), ?_, ?_⟩
  · intro g; dsimp only; rw [ihMul_assoc, ihCode_inv_right, ihMul_id_right]
  · intro g; dsimp only; rw [ihMul_assoc, ihCode_inv_left, ihMul_id_right]
private noncomputable def actSpin (g : Fin 120) (s : Spin) : Spin := fun v => s (ihPerm g v)
private lemma actSpin_unit (g : Fin 120) (s : Spin) (hs : ∀ v, ‖s v‖ = 1) : ∀ v, ‖actSpin g s v‖ = 1 :=
  fun v => hs (ihPerm g v)
private lemma actSpin_mag (g : Fin 120) (s : Spin) : mag (actSpin g s) = mag s := by
  rw [mag_eq_sum_z, mag_eq_sum_z]
  exact Equiv.sum_comp (Equiv.ofBijective (ihPerm g) (ihPerm_bijective g)) (fun v => s v 2)
private noncomputable def zVal (s : Spin) (v : Fin 12) : ℝ := s v 2
private noncomputable def wVal (s : Spin) (v : Fin 12) : ℂ := ⟨s v 0, s v 1⟩
private lemma inner_eq_zw (s : Spin) (u v : Fin 12) :
    inner ℝ (s u) (s v) = zVal s u * zVal s v + (wVal s u * star (wVal s v)).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, zVal, wVal, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, star_trivial]
  ring
private lemma sq_sum_unit (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (v : Fin 12) :
    (s v 0)^2 + (s v 1)^2 + (s v 2)^2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (s v); rw [hs v, Fin.sum_univ_three] at h; linarith
private lemma abs_zVal_le_one (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (v : Fin 12) : |zVal s v| ≤ 1 := by
  have h := sq_sum_unit s hs v
  have hsq : (zVal s v)^2 ≤ 1 := by unfold zVal; nlinarith [sq_nonneg (s v 0), sq_nonneg (s v 1)]
  exact (sq_le_one_iff_abs_le_one _).mp hsq
private lemma norm_wVal_le_one (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (v : Fin 12) : ‖wVal s v‖ ≤ 1 := by
  have h := sq_sum_unit s hs v
  have hnsq : ‖wVal s v‖^2 ≤ 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [wVal]; nlinarith [sq_nonneg (s v 2)]
  nlinarith [norm_nonneg (wVal s v)]
private lemma wVal_mul_star (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (v : Fin 12) :
    wVal s v * star (wVal s v) = ((1 - (zVal s v)^2 : ℝ) : ℂ) := by
  have h := sq_sum_unit s hs v
  apply Complex.ext
  · simp only [wVal, zVal, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
    nlinarith
  · simp only [wVal, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring
private structure Mon where
  zs : List (Fin 12)
  ws : List (Fin 12)
  wbs : List (Fin 12)
  deriving DecidableEq
private noncomputable def evalMon (s : Spin) (m : Mon) : ℂ :=
  (m.zs.map (fun v => (zVal s v : ℂ))).prod *
  (m.ws.map (wVal s)).prod *
  (m.wbs.map (fun v => star (wVal s v))).prod
private lemma norm_list_prod_le_one {α : Type*} (f : α → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (l : List α) :
    ‖(l.map f).prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul]
    calc ‖f a‖ * ‖(t.map f).prod‖ ≤ 1 * 1 := mul_le_mul (hf a) ih (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1
private lemma norm_evalMon_le_one (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (m : Mon) : ‖evalMon s m‖ ≤ 1 := by
  unfold evalMon; rw [norm_mul, norm_mul]
  have h1 : ‖(m.zs.map (fun v => (zVal s v : ℂ))).prod‖ ≤ 1 :=
    norm_list_prod_le_one _ (fun v => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_zVal_le_one s hs v) _
  have h2 : ‖(m.ws.map (wVal s)).prod‖ ≤ 1 := norm_list_prod_le_one _ (norm_wVal_le_one s hs) _
  have h3 : ‖(m.wbs.map (fun v => star (wVal s v))).prod‖ ≤ 1 :=
    norm_list_prod_le_one _ (fun v => by rw [norm_star]; exact norm_wVal_le_one s hs v) _
  calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by positivity)
    _ = 1 := by ring
private def conjMon (m : Mon) : Mon := ⟨m.zs, m.wbs, m.ws⟩
private def mulRaw (m₁ m₂ : Mon) : Mon := ⟨m₁.zs ++ m₂.zs, m₁.ws ++ m₂.ws, m₁.wbs ++ m₂.wbs⟩
private def applyPerm (g : Fin 120) (m : Mon) : Mon :=
  ⟨m.zs.map (ihPerm g), m.ws.map (ihPerm g), m.wbs.map (ihPerm g)⟩
private lemma star_list_prod (l : List ℂ) : star l.prod = (l.map star).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.prod_cons, star_mul, ih, mul_comm]
private lemma evalMon_conj (s : Spin) (m : Mon) : evalMon s (conjMon m) = star (evalMon s m) := by
  unfold evalMon conjMon
  simp only [star_mul, star_list_prod, List.map_map, Function.comp_def, Complex.star_def,
    Complex.conj_ofReal, starRingEnd_self_apply]
  ring
private lemma evalMon_mulRaw (s : Spin) (m₁ m₂ : Mon) :
    evalMon s (mulRaw m₁ m₂) = evalMon s m₁ * evalMon s m₂ := by
  unfold evalMon mulRaw; simp only [List.map_append, List.prod_append]; ring
private lemma evalMon_actSpin (g : Fin 120) (s : Spin) (m : Mon) :
    evalMon (actSpin g s) m = evalMon s (applyPerm g m) := by
  unfold evalMon applyPerm actSpin zVal wVal; simp only [List.map_map]; rfl
private def insertFin (v : Fin 12) : List (Fin 12) → List (Fin 12)
  | [] => [v]
  | a :: t => if v ≤ a then v :: a :: t else a :: insertFin v t
private def sortFin : List (Fin 12) → List (Fin 12)
  | [] => []
  | a :: t => insertFin a (sortFin t)
private lemma list_prod_insertFin (f : Fin 12 → ℂ) (v : Fin 12) (l : List (Fin 12)) :
    ((insertFin v l).map f).prod = f v * (l.map f).prod := by
  induction l with
  | nil => simp [insertFin]
  | cons a t ih =>
    unfold insertFin; split_ifs
    · simp
    · simp only [List.map_cons, List.prod_cons, ih]; ring
private lemma list_prod_sortFin (f : Fin 12 → ℂ) (l : List (Fin 12)) :
    ((sortFin l).map f).prod = (l.map f).prod := by
  induction l with | nil => rfl | cons a t ih => simp [sortFin, list_prod_insertFin, ih]
private def sortMon (m : Mon) : Mon := ⟨sortFin m.zs, sortFin m.ws, sortFin m.wbs⟩
private lemma evalMon_sortMon (s : Spin) (m : Mon) : evalMon s (sortMon m) = evalMon s m := by
  unfold evalMon sortMon; rw [list_prod_sortFin, list_prod_sortFin, list_prod_sortFin]
private def nsMon (m : Mon) : Mon := m
private lemma evalMon_nsMon (s : Spin) (m : Mon) : evalMon s (nsMon m) = evalMon s m := rfl
private def removeOne (v : Fin 12) : List (Fin 12) → Option (List (Fin 12))
  | [] => none
  | a :: t => if a = v then some t else (removeOne v t).map (a :: ·)
private lemma list_prod_removeOne (f : Fin 12 → ℂ) (v : Fin 12) (l l' : List (Fin 12))
    (h : removeOne v l = some l') : (l.map f).prod = f v * (l'.map f).prod := by
  induction l generalizing l' with
  | nil => simp [removeOne] at h
  | cons a t ih =>
    unfold removeOne at h
    split_ifs at h with hav
    · injection h with h'; subst hav h'; simp
    · cases hr : removeOne v t with
      | none => simp [hr] at h
      | some t' =>
        simp only [hr, Option.map_some, Option.some.injEq] at h; subst h
        simp only [List.map_cons, List.prod_cons, ih t' hr]; ring
private def reduceAux : List (Fin 12) → List (Fin 12) → List (Fin 12) → List (Int × Mon)
  | zs, [], wbs => [(1, nsMon ⟨zs, [], wbs⟩)]
  | zs, v :: ws, wbs =>
    match removeOne v wbs with
    | none => (reduceAux zs ws wbs).map fun (c, m) => (c, nsMon ⟨m.zs, v :: m.ws, m.wbs⟩)
    | some wbs' =>
      let rest := reduceAux zs ws wbs'
      rest ++ rest.map (fun (c, m) => (-c, nsMon ⟨v :: v :: m.zs, m.ws, m.wbs⟩))
private def reduceMon (m : Mon) : List (Int × Mon) := reduceAux m.zs m.ws m.wbs
private lemma list_mul_sum (c : ℂ) (l : List ℂ) : c * l.sum = (l.map (fun x => c * x)).sum := by
  induction l with | nil => simp | cons a t ih => simp only [List.sum_cons, List.map_cons, mul_add, ih]
private lemma list_neg_sum (l : List ℂ) : -l.sum = (l.map (fun x => -x)).sum := by
  induction l with | nil => simp | cons a t ih => simp only [List.sum_cons, List.map_cons, neg_add, ih]
private lemma evalMon_reduceAux (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (zs ws wbs : List (Fin 12)) :
    evalMon s ⟨zs, ws, wbs⟩ =
      ((reduceAux zs ws wbs).map (fun x => (x.1 : ℂ) * evalMon s x.2)).sum := by
  induction ws generalizing zs wbs with
  | nil => simp [reduceAux, evalMon_nsMon]
  | cons v ws ih =>
    unfold reduceAux
    cases hr : removeOne v wbs with
    | none =>
      simp only [List.map_map, Function.comp_def]
      have h1 : evalMon s ⟨zs, v :: ws, wbs⟩ = wVal s v * evalMon s ⟨zs, ws, wbs⟩ := by
        unfold evalMon; simp only [List.map_cons, List.prod_cons]; ring
      rw [h1, ih zs wbs, list_mul_sum, List.map_map]
      congr 1; apply List.map_congr_left; intro x _
      dsimp only [Function.comp_def]; rw [evalMon_nsMon]
      unfold evalMon; simp only [List.map_cons, List.prod_cons]; ring
    | some wbs' =>
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
      have hwb := list_prod_removeOne (fun u => star (wVal s u)) v wbs wbs' hr
      have h1 : evalMon s ⟨zs, v :: ws, wbs⟩ =
          ((1 - (zVal s v)^2 : ℝ) : ℂ) * evalMon s ⟨zs, ws, wbs'⟩ := by
        have hw := wVal_mul_star s hs v
        change (zs.map (fun v => (zVal s v : ℂ))).prod * (wVal s v * (ws.map (wVal s)).prod) *
            (wbs.map (fun v => star (wVal s v))).prod =
          ((1 - (zVal s v)^2 : ℝ) : ℂ) * ((zs.map (fun v => (zVal s v : ℂ))).prod *
            (ws.map (wVal s)).prod * (wbs'.map (fun v => star (wVal s v))).prod)
        rw [hwb]
        linear_combination ((zs.map (fun v => (zVal s v : ℂ))).prod * (ws.map (wVal s)).prod *
          (wbs'.map (fun v => star (wVal s v))).prod) * hw
      rw [h1, ih zs wbs']
      have h2 : (((reduceAux zs ws wbs').map (fun x => ((-x.1 : ℤ) : ℂ) *
            evalMon s (nsMon ⟨v :: v :: x.2.zs, x.2.ws, x.2.wbs⟩))).sum) =
          -(((zVal s v : ℂ)^2) * ((reduceAux zs ws wbs').map (fun x => (x.1 : ℂ) * evalMon s x.2)).sum) := by
        rw [list_mul_sum, list_neg_sum, List.map_map, List.map_map]
        congr 1; apply List.map_congr_left; intro x _
        dsimp only [Function.comp_def]; rw [evalMon_nsMon]
        unfold evalMon; simp only [List.map_cons, List.prod_cons, Int.cast_neg]; ring
      rw [h2]; push_cast; ring
private lemma evalMon_reduceMon (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (m : Mon) :
    evalMon s m = ((reduceMon m).map (fun x => (x.1 : ℂ) * evalMon s x.2)).sum :=
  evalMon_reduceAux s hs m.zs m.ws m.wbs
private noncomputable def evalOrb (s : Spin) (m : Mon) : ℝ :=
  (1 / 120 : ℝ) * ∑ g : Fin 120, (evalMon s (applyPerm g m)).re
private lemma abs_evalOrb_le_one (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (m : Mon) : |evalOrb s m| ≤ 1 := by
  unfold evalOrb; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 120)]
  have hsum : |∑ g : Fin 120, (evalMon s (applyPerm g m)).re| ≤ 120 := by
    calc _ ≤ ∑ g : Fin 120, |(evalMon s (applyPerm g m)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g : Fin 120, (1 : ℝ) := Finset.sum_le_sum fun g _ =>
          le_trans (Complex.abs_re_le_norm _) (norm_evalMon_le_one s hs _)
      _ = 120 := by norm_num
  linarith
private lemma evalOrb_applyPerm (g : Fin 120) (s : Spin) (m : Mon) :
    evalOrb s (applyPerm g m) = evalOrb s m := by
  unfold evalOrb; congr 1
  have hcomp : ∀ h : Fin 120, applyPerm h (applyPerm g m) = applyPerm (ihMul h g) m := by
    intro h; unfold applyPerm; simp only [List.map_map, Function.comp_def, ← ihPerm_mul]
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.ofBijective (fun h => ihMul h g) (ihMul_right_bijective g))
    (fun x => (evalMon s (applyPerm x m)).re)
private lemma evalOrb_conj (s : Spin) (m : Mon) : evalOrb s (conjMon m) = evalOrb s m := by
  unfold evalOrb; congr 1; apply Finset.sum_congr rfl; intro g _
  have hc : applyPerm g (conjMon m) = conjMon (applyPerm g m) := rfl
  rw [hc, evalMon_conj, Complex.star_def, Complex.conj_re]
private lemma evalOrb_sortMon (s : Spin) (m : Mon) : evalOrb s (sortMon m) = evalOrb s m := by
  unfold evalOrb; congr 1; apply Finset.sum_congr rfl; intro g _
  rw [← evalMon_actSpin, evalMon_sortMon, evalMon_actSpin]
private lemma evalOrb_nsMon (s : Spin) (m : Mon) : evalOrb s (nsMon m) = evalOrb s m := rfl
private lemma evalOrb_one (s : Spin) : evalOrb s ⟨[], [], []⟩ = 1 := by
  unfold evalOrb applyPerm evalMon; simp
private lemma evalOrb_actSpin (g : Fin 120) (s : Spin) (m : Mon) :
    evalOrb (actSpin g s) m = evalOrb s m := by
  unfold evalOrb
  simp_rw [evalMon_actSpin]
  have hcomp : ∀ h : Fin 120, applyPerm g (applyPerm h m) = applyPerm (ihMul g h) m := by
    intro h; unfold applyPerm; simp only [List.map_map, Function.comp_def, ← ihPerm_mul]
  congr 1
  simp_rw [hcomp]
  have hbij : Function.Bijective (fun h => ihMul g h) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun h => ihMul (ihInv g) h, ?_, ?_⟩
    · intro h; dsimp only; rw [← ihMul_assoc, ihCode_inv_left, ihMul_id_left]
    · intro h; dsimp only; rw [← ihMul_assoc, ihCode_inv_right, ihMul_id_left]
  exact Equiv.sum_comp (Equiv.ofBijective _ hbij) (fun x => (evalMon s (applyPerm x m)).re)
private lemma evalOrb_reduceMon (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (m : Mon) :
    evalOrb s m = ((reduceMon m).map (fun x => (x.1 : ℝ) * evalOrb s x.2)).sum := by
  unfold evalOrb
  have h1 : ∀ g : Fin 120, (evalMon s (applyPerm g m)).re =
      ((reduceMon m).map (fun x => (x.1 : ℝ) * (evalMon s (applyPerm g x.2)).re)).sum := by
    intro g
    rw [← evalMon_actSpin, evalMon_reduceMon (actSpin g s) (actSpin_unit g s hs) m]
    have hre : ∀ l : List ℂ, l.sum.re = (l.map Complex.re).sum := by
      intro l; induction l with | nil => simp | cons a t ih => simp [ih]
    rw [hre, List.map_map]
    congr 1; apply List.map_congr_left; intro x _; simp [evalMon_actSpin]
  simp_rw [h1]
  have hcomm : ∀ (l : List (Int × Mon)),
      (1 / 120 : ℝ) * ∑ g : Fin 120, (l.map (fun x => (x.1 : ℝ) * (evalMon s (applyPerm g x.2)).re)).sum =
      (l.map (fun x => (x.1 : ℝ) * ((1 / 120 : ℝ) * ∑ g : Fin 120, (evalMon s (applyPerm g x.2)).re))).sum := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ih]; ring
  exact hcomm (reduceMon m)
private lemma ihPerm_adj (g : Fin 120) (u v : Fin 12) : adjNat (ihPerm g u) (ihPerm g v) = adjNat u v := by
  have hgen : ∀ (k : Fin 3) (a b : Fin 12), adjNat (ihPerm (ihGen k) a) (ihPerm (ihGen k) b) = adjNat a b := by
    decide
  rw [← ihWord_eq g]
  induction ihWord g generalizing u v with
  | nil => simp only [evalWord, ihPerm_id]
  | cons k rest ih =>
    simp only [evalWord, ihPerm_mul, hgen, ih]
private lemma energy_actSpin (g : Fin 120) (h : ℝ) (s : Spin) :
    energy h (actSpin g s) = energy h s := by
  rw [energy_eq_exch_sub, energy_eq_exch_sub, actSpin_mag]
  congr 1
  have hdouble : ∀ t : Spin,
      (∑ u : Fin 12, ∑ v : Fin 12, if u < v ∧ adjNat u v = 1 then inner ℝ (t u) (t v) else 0) =
      (1 / 2 : ℝ) * ∑ u : Fin 12, ∑ v : Fin 12, if adjNat u v = 1 then inner ℝ (t u) (t v) else 0 := by
    intro t
    have hadj : ∀ a b : Fin 12, adjNat a b = adjNat b a := by decide
    have hdiag : ∀ a : Fin 12, adjNat a a = 0 := by decide
    have hsym : ∀ u v : Fin 12, (if adjNat u v = 1 then inner ℝ (t u) (t v) else 0) =
        (if u < v ∧ adjNat u v = 1 then inner ℝ (t u) (t v) else 0) +
        (if v < u ∧ adjNat v u = 1 then inner ℝ (t v) (t u) else 0) := by
      intro u v
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · have hng : ¬ v < u := not_lt_of_gt hlt
        rw [hadj u v]; simp [hlt, hng]
      · simp [hdiag u]
      · have hnl : ¬ u < v := not_lt_of_gt hgt
        rw [hadj u v, real_inner_comm]; simp [hgt, hnl]
    have hsum : (∑ u : Fin 12, ∑ v : Fin 12, if adjNat u v = 1 then inner ℝ (t u) (t v) else 0) =
        (∑ u : Fin 12, ∑ v : Fin 12, if u < v ∧ adjNat u v = 1 then inner ℝ (t u) (t v) else 0) +
        (∑ u : Fin 12, ∑ v : Fin 12, if v < u ∧ adjNat v u = 1 then inner ℝ (t v) (t u) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _; exact hsym u v
    have hswap : (∑ u : Fin 12, ∑ v : Fin 12, if v < u ∧ adjNat v u = 1 then inner ℝ (t v) (t u) else 0) =
        ∑ u : Fin 12, ∑ v : Fin 12, if u < v ∧ adjNat u v = 1 then inner ℝ (t u) (t v) else 0 :=
      Finset.sum_comm
    linarith
  rw [hdouble, hdouble]; congr 1
  let e := Equiv.ofBijective (ihPerm g) (ihPerm_bijective g)
  have h1 : (∑ u : Fin 12, ∑ v : Fin 12, if adjNat u v = 1 then inner ℝ (actSpin g s u) (actSpin g s v) else 0) =
      ∑ u : Fin 12, ∑ v : Fin 12, if adjNat (e u) (e v) = 1 then inner ℝ (s (e u)) (s (e v)) else 0 := by
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    simp only [actSpin, e, Equiv.ofBijective_apply, ihPerm_adj]
  rw [h1]
  trans ∑ u : Fin 12, ∑ v : Fin 12, if adjNat (e u) v = 1 then inner ℝ (s (e u)) (s v) else 0
  · apply Finset.sum_congr rfl; intro u _
    exact Equiv.sum_comp e (fun v => if adjNat (e u) v = 1 then inner ℝ (s (e u)) (s v) else 0)
  · exact Equiv.sum_comp e (fun u => ∑ v : Fin 12, if adjNat u v = 1 then inner ℝ (s u) (s v) else 0)
private lemma evalOrb_edge_eq (s : Spin) (u v : Fin 12) (g : Fin 120)
    (hg : (ihPerm g 0 = u ∧ ihPerm g 2 = v) ∨ (ihPerm g 0 = v ∧ ihPerm g 2 = u)) :
    (1 / 120 : ℝ) * ∑ h : Fin 120, inner ℝ (actSpin h s u) (actSpin h s v) =
      evalOrb s ⟨[0, 2], [], []⟩ + evalOrb s ⟨[], [0], [2]⟩ := by
  have h1 : ∀ h : Fin 120, inner ℝ (actSpin h s u) (actSpin h s v) =
      (evalMon s (applyPerm h ⟨[u, v], [], []⟩)).re + (evalMon s (applyPerm h ⟨[], [u], [v]⟩)).re := by
    intro h
    rw [inner_eq_zw]
    simp only [evalMon, applyPerm, actSpin, zVal, wVal, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  simp_rw [h1, Finset.sum_add_distrib, mul_add]
  change evalOrb s ⟨[u, v], [], []⟩ + evalOrb s ⟨[], [u], [v]⟩ = _
  rcases hg with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · have hm1 : applyPerm g ⟨[0, 2], [], []⟩ = ⟨[u, v], [], []⟩ := by simp [applyPerm, h0, h2]
    have hm2 : applyPerm g ⟨[], [0], [2]⟩ = ⟨[], [u], [v]⟩ := by simp [applyPerm, h0, h2]
    rw [← hm1, ← hm2, evalOrb_applyPerm, evalOrb_applyPerm]
  · have hm1 : sortMon (applyPerm g ⟨[0, 2], [], []⟩) = sortMon ⟨[u, v], [], []⟩ := by
      simp only [applyPerm, sortMon, sortFin, insertFin, List.map_cons, List.map_nil, h0, h2]
      by_cases ha : v ≤ u <;> by_cases hb : u ≤ v
      · have heq : u = v := le_antisymm hb ha; subst heq; simp [ha]
      · simp [ha, hb]
      · simp [ha, hb]
      · exact absurd (le_of_lt (lt_of_not_ge ha)) hb
    have hm2 : conjMon (applyPerm g ⟨[], [0], [2]⟩) = ⟨[], [u], [v]⟩ := by
      simp [applyPerm, conjMon, h0, h2]
    rw [← evalOrb_sortMon s ⟨[u, v], [], []⟩, ← hm1, evalOrb_sortMon, evalOrb_applyPerm,
        ← hm2, evalOrb_conj, evalOrb_applyPerm]
private lemma evalOrb_vert_eq (s : Spin) (v : Fin 12) (g : Fin 120) (hg : ihPerm g 0 = v) :
    (1 / 120 : ℝ) * ∑ h : Fin 120, (actSpin h s v) 2 = evalOrb s ⟨[0], [], []⟩ := by
  have h1 : ∀ h : Fin 120, (actSpin h s v) 2 = (evalMon s (applyPerm h ⟨[v], [], []⟩)).re := by
    intro h
    simp only [evalMon, applyPerm, actSpin, zVal, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Complex.ofReal_re]
  simp_rw [h1]
  change evalOrb s ⟨[v], [], []⟩ = evalOrb s ⟨[0], [], []⟩
  have hm : applyPerm g ⟨[0], [], []⟩ = ⟨[v], [], []⟩ := by simp [applyPerm, hg]
  rw [← hm, evalOrb_applyPerm]
private lemma energy_eq_evalOrb (h : ℝ) (s : Spin) :
    energy h s =
      30 * evalOrb s ⟨[0, 2], [], []⟩ + 30 * evalOrb s ⟨[], [0], [2]⟩ -
      12 * h * evalOrb s ⟨[0], [], []⟩ := by
  have havg : energy h s = (1 / 120 : ℝ) * ∑ g : Fin 120, energy h (actSpin g s) := by
    simp_rw [energy_actSpin]; simp [Finset.sum_const]
  rw [havg]
  simp_rw [energy_eq_explicit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    mul_sub, mul_add]
  have he : ∀ (u v : Fin 12) (gid : Fin 120),
      ((ihPerm gid 0 = u ∧ ihPerm gid 2 = v) ∨ (ihPerm gid 0 = v ∧ ihPerm gid 2 = u)) →
      (1 / 120 : ℝ) * ∑ g : Fin 120, inner ℝ (actSpin g s u) (actSpin g s v) =
        evalOrb s ⟨[0, 2], [], []⟩ + evalOrb s ⟨[], [0], [2]⟩ :=
    fun u v gid hg => evalOrb_edge_eq s u v gid hg
  have hv : ∀ (v : Fin 12) (gid : Fin 120), ihPerm gid 0 = v →
      (1 / 120 : ℝ) * ∑ g : Fin 120, (actSpin g s v) 2 = evalOrb s ⟨[0], [], []⟩ :=
    fun v gid hg => evalOrb_vert_eq s v gid hg
  have hscale : ∀ (x : ℝ), (1 / 120 : ℝ) * (h * x) = h * ((1 / 120 : ℝ) * x) := fun x => by ring
  rw [
    he 0 2 ⟨0, by decide⟩ (by decide),
    he 0 4 ⟨4, by decide⟩ (by decide),
    he 0 6 ⟨2, by decide⟩ (by decide),
    he 0 8 ⟨8, by decide⟩ (by decide),
    he 0 10 ⟨6, by decide⟩ (by decide),
    he 1 3 ⟨10, by decide⟩ (by decide),
    he 1 4 ⟨14, by decide⟩ (by decide),
    he 1 6 ⟨12, by decide⟩ (by decide),
    he 1 9 ⟨18, by decide⟩ (by decide),
    he 1 11 ⟨16, by decide⟩ (by decide),
    he 2 5 ⟨24, by decide⟩ (by decide),
    he 2 7 ⟨22, by decide⟩ (by decide),
    he 2 8 ⟨28, by decide⟩ (by decide),
    he 2 10 ⟨26, by decide⟩ (by decide),
    he 3 5 ⟨34, by decide⟩ (by decide),
    he 3 7 ⟨32, by decide⟩ (by decide),
    he 3 9 ⟨38, by decide⟩ (by decide),
    he 3 11 ⟨36, by decide⟩ (by decide),
    he 4 6 ⟨44, by decide⟩ (by decide),
    he 4 8 ⟨48, by decide⟩ (by decide),
    he 4 9 ⟨46, by decide⟩ (by decide),
    he 5 7 ⟨54, by decide⟩ (by decide),
    he 5 8 ⟨58, by decide⟩ (by decide),
    he 5 9 ⟨56, by decide⟩ (by decide),
    he 6 10 ⟨68, by decide⟩ (by decide),
    he 6 11 ⟨66, by decide⟩ (by decide),
    he 7 10 ⟨78, by decide⟩ (by decide),
    he 7 11 ⟨76, by decide⟩ (by decide),
    he 8 9 ⟨88, by decide⟩ (by decide),
    he 10 11 ⟨108, by decide⟩ (by decide)]
  simp_rw [hscale]
  rw [
    hv 0 ⟨0, by decide⟩ (by decide),
    hv 1 ⟨10, by decide⟩ (by decide),
    hv 2 ⟨20, by decide⟩ (by decide),
    hv 3 ⟨30, by decide⟩ (by decide),
    hv 4 ⟨40, by decide⟩ (by decide),
    hv 5 ⟨50, by decide⟩ (by decide),
    hv 6 ⟨60, by decide⟩ (by decide),
    hv 7 ⟨70, by decide⟩ (by decide),
    hv 8 ⟨80, by decide⟩ (by decide),
    hv 9 ⟨90, by decide⟩ (by decide),
    hv 10 ⟨100, by decide⟩ (by decide),
    hv 11 ⟨110, by decide⟩ (by decide)]
  ring
private def b9 : Nat := 512
private def b18 : Nat := b9 * b9
private def b36 : Nat := b18 * b18
private def b72 : Nat := b36 * b36
private def B144 : Nat := b72 * b72
private def pB0 : Nat := B144
private def pB1 : Nat := pB0 * pB0
private def pB2 : Nat := pB1 * pB1
private def pB3 : Nat := pB2 * pB2
private def pB4 : Nat := pB3 * pB3
private def pB5 : Nat := pB4 * pB4
private def pB6 : Nat := pB5 * pB5
private def pB7 : Nat := pB6 * pB6
private def pB8 : Nat := pB7 * pB7
private def pB9 : Nat := pB8 * pB8
private def pB10 : Nat := pB9 * pB9
private def pow2B : Nat → Nat
  | 0 => pB0 | 1 => pB1 | 2 => pB2 | 3 => pB3 | 4 => pB4
  | 5 => pB5 | 6 => pB6 | 7 => pB7 | 8 => pB8 | 9 => pB9 | _ => pB10
private lemma B144_pos : 0 < B144 := by decide
private lemma pow2B_eq (d : Nat) (hd : d ≤ 10) : pow2B d = B144 ^ (2 ^ d) := by
  have e0 : pB0 = B144 ^ 1 := by simp only [pB0, pow_one]
  have e1 : pB1 = B144 ^ 2 := by rw [pB1, e0, ← pow_add]
  have e2 : pB2 = B144 ^ 4 := by rw [pB2, e1, ← pow_add]
  have e3 : pB3 = B144 ^ 8 := by rw [pB3, e2, ← pow_add]
  have e4 : pB4 = B144 ^ 16 := by rw [pB4, e3, ← pow_add]
  have e5 : pB5 = B144 ^ 32 := by rw [pB5, e4, ← pow_add]
  have e6 : pB6 = B144 ^ 64 := by rw [pB6, e5, ← pow_add]
  have e7 : pB7 = B144 ^ 128 := by rw [pB7, e6, ← pow_add]
  have e8 : pB8 = B144 ^ 256 := by rw [pB8, e7, ← pow_add]
  have e9 : pB9 = B144 ^ 512 := by rw [pB9, e8, ← pow_add]
  have e10 : pB10 = B144 ^ 1024 := by rw [pB10, e9, ← pow_add]
  interval_cases d
  · exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
private lemma ble_false_of_not_le {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases h' : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp h') h
private def powB144 (k : Nat) : Nat := Nat.pow 2 (144 * k)
private lemma B144_two : B144 = 2 ^ 144 := by decide
private lemma powB144_eq (k : Nat) (_hk : k < 2048) : powB144 k = B144 ^ k := by
  rw [B144_two, ← pow_mul]; rfl
private def unpackL1 : Nat → Nat → Nat → Nat
  | 0, p, n => let a := p % B144; let b := n % B144; if Nat.ble b a then a - b else b - a
  | d + 1, p, n => let sp := pow2B d; unpackL1 d (p % sp) (n % sp) + unpackL1 d (p / sp) (n / sp)
private lemma nat_abs_sub_cast (p n : Nat) :
    |(p : ℝ) - (n : ℝ)| = ((if Nat.ble n p then p - n else n - p : Nat) : ℝ) := by
  by_cases h : n ≤ p
  · rw [Nat.ble_eq.mpr h, if_pos rfl, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have hlt : p < n := Nat.lt_of_not_le h
    rw [ble_false_of_not_le h, if_neg (by decide), Nat.cast_sub (le_of_lt hlt),
        abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt)), neg_sub]
private lemma slot_div_mod (B x m k : Nat) (hk : k < m) :
    ((x % B ^ m) / B ^ k) % B = (x / B ^ k) % B := by
  have hm : B ^ m = B ^ k * B ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hk)]
  have h1 : B ^ (m - k) = B * B ^ (m - k - 1) := by
    have hpos : 1 ≤ m - k := Nat.sub_pos_of_lt hk
    conv_lhs => rw [← Nat.add_sub_cancel' hpos, add_comm, pow_succ']
  rw [hm, Nat.mod_mul_right_div_self, h1, Nat.mod_mul_right_mod]
private lemma slot_div_shift (B x m k : Nat) : ((x / B ^ m) / B ^ k) % B = (x / B ^ (m + k)) % B := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]
private lemma unpackL1_eq (d : Nat) (hd : d ≤ 11) (p n : Nat) :
    (unpackL1 d p n : ℝ) =
      ∑ k ∈ Finset.range (2 ^ d),
        |(((p / B144 ^ k) % B144 : Nat) : ℝ) - (((n / B144 ^ k) % B144 : Nat) : ℝ)| := by
  induction d generalizing p n with
  | zero =>
    simp only [unpackL1, pow_zero, Finset.range_one, Finset.sum_singleton, Nat.div_one]
    exact (nat_abs_sub_cast (p % B144) (n % B144)).symm
  | succ d ih =>
    have hd10 : d ≤ 10 := Nat.le_of_succ_le_succ hd
    have hpow : pow2B d = B144 ^ (2 ^ d) := pow2B_eq d hd10
    simp only [unpackL1, Nat.cast_add, hpow]
    rw [ih (Nat.le_succ_of_le hd10), ih (Nat.le_succ_of_le hd10)]
    have hsplit : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hsplit, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl; intro k hk
      rw [slot_div_mod B144 p (2 ^ d) k (Finset.mem_range.mp hk),
          slot_div_mod B144 n (2 ^ d) k (Finset.mem_range.mp hk)]
    · apply Finset.sum_congr rfl; intro k _
      rw [slot_div_shift B144 p (2 ^ d) k, slot_div_shift B144 n (2 ^ d) k]
private def slot (B x k : Nat) : Nat := (x / B ^ k) % B
private lemma nat_eq_sum_slots (B : Nat) (hB : 0 < B) : ∀ (N x : Nat), x < B ^ N →
    x = ∑ k ∈ Finset.range N, slot B x k * B ^ k := by
  intro N; induction N with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ N ih =>
    intro x hx
    have hdiv : x / B < B ^ N := by rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]; exact hx
    have h1 := ih (x / B) hdiv
    rw [Finset.sum_range_succ']
    have h2 : ∑ k ∈ Finset.range N, slot B x (k + 1) * B ^ (k + 1) =
        (∑ k ∈ Finset.range N, slot B (x / B) k * B ^ k) * B := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _
      simp only [slot, Nat.div_div_eq_div_mul, pow_succ']; ring
    rw [h2, ← h1]; simp only [slot, pow_zero, Nat.div_one, mul_one]
    have := Nat.div_add_mod x B; linarith
private lemma slot_sum_unique (B : Nat) (hB : 0 < B) : ∀ (N : Nat) (f : Nat → Nat),
    (∀ k < N, f k < B) →
    (∑ k ∈ Finset.range N, f k * B ^ k) < B ^ N ∧
    ∀ k < N, slot B (∑ j ∈ Finset.range N, f j * B ^ j) k = f k := by
  intro N; induction N with
  | zero => intro f _; simp
  | succ N ih =>
    intro f hf
    obtain ⟨hlt, hslot⟩ := ih (fun k => f (k + 1)) (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk))
    have hsum : ∑ j ∈ Finset.range (N + 1), f j * B ^ j =
        f 0 + (∑ j ∈ Finset.range N, f (j + 1) * B ^ j) * B := by
      rw [Finset.sum_range_succ', Finset.sum_mul]; simp only [pow_zero, mul_one]; rw [add_comm]
      congr 1; apply Finset.sum_congr rfl; intro j _; rw [pow_succ']; ring
    constructor
    · rw [hsum, pow_succ']
      have hf0 := hf 0 (Nat.zero_lt_succ N)
      have := Nat.mul_le_mul_right B hlt; linarith
    · intro k hk; rw [hsum]
      cases k with
      | zero =>
        simp only [slot, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 0 (Nat.zero_lt_succ N))]
      | succ k =>
        simp only [slot, pow_succ', ← Nat.div_div_eq_div_mul]
        rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (hf 0 (Nat.zero_lt_succ N)), zero_add]
        exact hslot k (Nat.lt_of_succ_lt_succ hk)
private lemma slot_add_no_carry (B N x y : Nat) (hB : 0 < B) (hx : x < B ^ N) (hy : y < B ^ N)
    (hnc : ∀ k < N, slot B x k + slot B y k < B) :
    x + y < B ^ N ∧ ∀ k < N, slot B (x + y) k = slot B x k + slot B y k := by
  have hx' := nat_eq_sum_slots B hB N x hx
  have hy' := nat_eq_sum_slots B hB N y hy
  have hxy : x + y = ∑ k ∈ Finset.range N, (slot B x k + slot B y k) * B ^ k := by
    conv_lhs => rw [hx', hy']; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [hxy]; exact slot_sum_unique B hB N (fun k => slot B x k + slot B y k) hnc
private lemma slot_mul_no_carry (B N c x : Nat) (hB : 0 < B) (hx : x < B ^ N)
    (hnc : ∀ k < N, c * slot B x k < B) :
    c * x < B ^ N ∧ ∀ k < N, slot B (c * x) k = c * slot B x k := by
  have hx' := nat_eq_sum_slots B hB N x hx
  have hcx : c * x = ∑ k ∈ Finset.range N, (c * slot B x k) * B ^ k := by
    conv_lhs => rw [hx']
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hcx]; exact slot_sum_unique B hB N (fun k => c * slot B x k) hnc
private lemma slot_single (B N c k : Nat) (hB : 0 < B) (hk : k < N) (hc : c < B) :
    c * B ^ k < B ^ N ∧ ∀ j < N, slot B (c * B ^ k) j = if j = k then c else 0 := by
  have hsum : c * B ^ k = ∑ j ∈ Finset.range N, (if j = k then c else 0) * B ^ j := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  rw [hsum]
  exact slot_sum_unique B hB N (fun j => if j = k then c else 0) (fun j _ => by split_ifs; exact hc; exact hB)
private def PackBounded (p n bd : Nat) : Prop :=
  p < B144 ^ 1082 ∧ n < B144 ^ 1082 ∧ (∀ k < 1082, slot B144 p k ≤ bd ∧ slot B144 n k ≤ bd)
private noncomputable def evalPack (canonMons : Nat → Mon) (s : Spin) (x : Nat) : ℝ :=
  ∑ k ∈ Finset.range 1082, ((slot B144 x k : Nat) : ℝ) * evalOrb s (canonMons k)
private lemma packBounded_zero : PackBounded 0 0 0 := by
  refine ⟨Nat.pow_pos B144_pos, Nat.pow_pos B144_pos, fun k _ => by simp [slot]⟩
private lemma evalPack_zero (canonMons : Nat → Mon) (s : Spin) : evalPack canonMons s 0 = 0 := by
  simp [evalPack, slot]
private lemma packBounded_add (canonMons : Nat → Mon) (s : Spin)
    {p1 n1 b1 p2 n2 b2 : Nat}
    (h1 : PackBounded p1 n1 b1) (h2 : PackBounded p2 n2 b2) (hbd : b1 + b2 < B144) :
    PackBounded (p1 + p2) (n1 + n2) (b1 + b2) ∧
    (evalPack canonMons s (p1 + p2) - evalPack canonMons s (n1 + n2)) =
      (evalPack canonMons s p1 - evalPack canonMons s n1) +
      (evalPack canonMons s p2 - evalPack canonMons s n2) := by
  have hp := slot_add_no_carry B144 1082 p1 p2 B144_pos h1.1 h2.1 (fun k hk => by
    have := (h1.2.2 k hk).1; have := (h2.2.2 k hk).1; omega)
  have hn := slot_add_no_carry B144 1082 n1 n2 B144_pos h1.2.1 h2.2.1 (fun k hk => by
    have := (h1.2.2 k hk).2; have := (h2.2.2 k hk).2; omega)
  refine ⟨⟨hp.1, hn.1, fun k hk => ⟨by rw [hp.2 k hk]; have := (h1.2.2 k hk).1; have := (h2.2.2 k hk).1; omega,
    by rw [hn.2 k hk]; have := (h1.2.2 k hk).2; have := (h2.2.2 k hk).2; omega⟩⟩, ?_⟩
  have hEp : evalPack canonMons s (p1 + p2) = evalPack canonMons s p1 + evalPack canonMons s p2 := by
    unfold evalPack; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    rw [hp.2 k (Finset.mem_range.mp hk), Nat.cast_add, add_mul]
  have hEn : evalPack canonMons s (n1 + n2) = evalPack canonMons s n1 + evalPack canonMons s n2 := by
    unfold evalPack; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    rw [hn.2 k (Finset.mem_range.mp hk), Nat.cast_add, add_mul]
  rw [hEp, hEn]; ring
private lemma packBounded_mul (canonMons : Nat → Mon) (s : Spin)
    {c p n bd : Nat} (h : PackBounded p n bd) (hbd : c * bd < B144) :
    PackBounded (c * p) (c * n) (c * bd) ∧
    (evalPack canonMons s (c * p) - evalPack canonMons s (c * n)) =
      (c : ℝ) * (evalPack canonMons s p - evalPack canonMons s n) := by
  have hp := slot_mul_no_carry B144 1082 c p B144_pos h.1 (fun k hk =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (h.2.2 k hk).1) hbd)
  have hn := slot_mul_no_carry B144 1082 c n B144_pos h.2.1 (fun k hk =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (h.2.2 k hk).2) hbd)
  refine ⟨⟨hp.1, hn.1, fun k hk => ⟨by rw [hp.2 k hk]; exact Nat.mul_le_mul_left c (h.2.2 k hk).1,
    by rw [hn.2 k hk]; exact Nat.mul_le_mul_left c (h.2.2 k hk).2⟩⟩, ?_⟩
  have hEp : evalPack canonMons s (c * p) = (c : ℝ) * evalPack canonMons s p := by
    unfold evalPack; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    rw [hp.2 k (Finset.mem_range.mp hk), Nat.cast_mul, mul_assoc]
  have hEn : evalPack canonMons s (c * n) = (c : ℝ) * evalPack canonMons s n := by
    unfold evalPack; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k hk
    rw [hn.2 k (Finset.mem_range.mp hk), Nat.cast_mul, mul_assoc]
  rw [hEp, hEn]; ring
private lemma packBounded_swap {p n bd : Nat} (h : PackBounded p n bd) : PackBounded n p bd :=
  ⟨h.2.1, h.1, fun k hk => ⟨(h.2.2 k hk).2, (h.2.2 k hk).1⟩⟩
private lemma packBounded_single_pos (canonMons : Nat → Mon) (s : Spin)
    (c vid : Nat) (hvid : vid < 1082) (hc : c < B144) :
    PackBounded (c * B144 ^ vid) 0 c ∧
    evalPack canonMons s (c * B144 ^ vid) - evalPack canonMons s 0 = (c : ℝ) * evalOrb s (canonMons vid) := by
  have hs := slot_single B144 1082 c vid B144_pos hvid hc
  refine ⟨⟨hs.1, Nat.pow_pos B144_pos, fun k hk => ⟨by rw [hs.2 k hk]; split_ifs <;> omega, by simp [slot]⟩⟩, ?_⟩
  rw [evalPack_zero, sub_zero]
  unfold evalPack
  rw [Finset.sum_eq_single vid]
  · rw [hs.2 vid hvid, if_pos rfl]
  · intro k hk hne; rw [hs.2 k (Finset.mem_range.mp hk), if_neg hne]; simp
  · intro hm; exact absurd (Finset.mem_range.mpr hvid) hm
private lemma evalPack_L1_nonneg (canonMons : Nat → Mon) (h0 : canonMons 0 = ⟨[], [], []⟩)
    (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (tp tn : Nat)
    (hge : slot B144 tn 0 ≤ slot B144 tp 0)
    (hL1 : unpackL1 11 (tp / B144) (tn / B144) ≤ slot B144 tp 0 - slot B144 tn 0) :
    0 ≤ evalPack canonMons s tp - evalPack canonMons s tn := by
  unfold evalPack
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [← sub_mul, h0, evalOrb_one, mul_one]
  have htail : ∑ k ∈ Finset.range 1081,
      ((slot B144 tp (k + 1) : ℝ) - (slot B144 tn (k + 1) : ℝ)) * evalOrb s (canonMons (k + 1)) ≥
      -(unpackL1 11 (tp / B144) (tn / B144) : ℝ) := by
    have habs : |∑ k ∈ Finset.range 1081,
        ((slot B144 tp (k + 1) : ℝ) - (slot B144 tn (k + 1) : ℝ)) * evalOrb s (canonMons (k + 1))| ≤
        (unpackL1 11 (tp / B144) (tn / B144) : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.range 1081,
              |((slot B144 tp (k + 1) : ℝ) - (slot B144 tn (k + 1) : ℝ)) * evalOrb s (canonMons (k + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range 1081, |(slot B144 tp (k + 1) : ℝ) - (slot B144 tn (k + 1) : ℝ)| := by
            apply Finset.sum_le_sum; intro k _; rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_evalOrb_le_one s hs _)
        _ ≤ ∑ k ∈ Finset.range (2 ^ 11),
              |(((tp / B144) / B144 ^ k % B144 : Nat) : ℝ) - (((tn / B144) / B144 ^ k % B144 : Nat) : ℝ)| := by
            have hsub : Finset.range 1081 ⊆ Finset.range (2 ^ 11) := Finset.range_mono (by decide)
            have hcongr : ∀ k ∈ Finset.range 1081,
                |(slot B144 tp (k + 1) : ℝ) - (slot B144 tn (k + 1) : ℝ)| =
                |(((tp / B144) / B144 ^ k % B144 : Nat) : ℝ) - (((tn / B144) / B144 ^ k % B144 : Nat) : ℝ)| := by
              intro k _; simp only [slot, Nat.div_div_eq_div_mul, pow_succ']
            rw [Finset.sum_congr rfl hcongr]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ = (unpackL1 11 (tp / B144) (tn / B144) : ℝ) := (unpackL1_eq 11 (le_refl 11) (tp / B144) (tn / B144)).symm
    linarith [(abs_le.mp habs).1]
  have hcast : (unpackL1 11 (tp / B144) (tn / B144) : ℝ) ≤ (slot B144 tp 0 : ℝ) - (slot B144 tn 0 : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hL1; rwa [Nat.cast_sub hge] at this
  linarith
private def b10 : Nat := 1024
private def b20 : Nat := b10 * b10
private def b40 : Nat := b20 * b20
private def BG  : Nat := b40 * b40
private lemma BG_pos : 0 < BG := by decide
private def powBG (m : Nat) : Nat := Nat.pow 2 (80 * m)
private lemma BG_two : BG = 2 ^ 80 := by decide
private lemma powBG_eq (m : Nat) (_hm : m < 64) : powBG m = BG ^ m := by
  rw [BG_two, ← pow_mul]; rfl
private def getNTree (w i T : Nat) : Nat :=
  Nat.mod (Nat.div T (Nat.pow 2 (Nat.mul w i))) (Nat.pow 2 w)
private lemma kronecker_outer_prod (B m : Nat) (hB : 0 < B) (a b : Nat → Nat)
    (hab : ∀ i < m, ∀ j < m, a i * b j < B) :
    let wRow := ∑ j ∈ Finset.range m, b j * B ^ j
    let wCol := ∑ i ∈ Finset.range m, a i * (B ^ m) ^ i
    wCol * wRow < B ^ (m * m) ∧
    ∀ i < m, ∀ j < m, slot B (wCol * wRow) (i * m + j) = a i * b j := by
  intro wRow wCol
  have hprod : wCol * wRow = ∑ k ∈ Finset.range (m * m), (a (k / m) * b (k % m)) * B ^ k := by
    rcases (Nat.eq_zero_or_pos m).symm with hm | rfl
    · simp only [wCol, wRow, Finset.sum_mul, Finset.mul_sum]
      have hbij : ∀ (f : Nat → Nat → Nat),
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, f i j =
          ∑ k ∈ Finset.range (m * m), f (k / m) (k % m) := by
        intro f; rw [← Finset.sum_product']; symm
        refine Finset.sum_bij (fun k _ => (k / m, k % m)) ?_ ?_ ?_ ?_
        · intro k hk; have hk' := Finset.mem_range.mp hk
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
            Finset.mem_range.mpr (Nat.mod_lt k hm)⟩
        · intro k1 _ k2 _ heq
          have ⟨h1, h2⟩ := Prod.mk.inj heq
          rw [← Nat.div_add_mod k1 m, ← Nat.div_add_mod k2 m, h1, h2]
        · intro ⟨i, j⟩ hij; obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
          have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_range.mp hj
          refine ⟨i * m + j, Finset.mem_range.mpr (by have := Nat.mul_le_mul_right m hi'; linarith), ?_⟩
          ext
          · dsimp; rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hj', add_zero]
          · dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
        · intro k _; rfl
      rw [Finset.sum_comm, hbij (fun i j => a i * (B ^ m) ^ i * (b j * B ^ j))]
      apply Finset.sum_congr rfl; intro k _
      have hpow : (B ^ m) ^ (k / m) * B ^ (k % m) = B ^ k := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      calc a (k / m) * (B ^ m) ^ (k / m) * (b (k % m) * B ^ (k % m))
          = (a (k / m) * b (k % m)) * ((B ^ m) ^ (k / m) * B ^ (k % m)) := by ring
        _ = (a (k / m) * b (k % m)) * B ^ k := by rw [hpow]
    · simp [wCol, wRow]
  rw [hprod]
  have hlt : ∀ k < m * m, a (k / m) * b (k % m) < B := by
    intro k hk
    have hm : 0 < m := by by_contra h0; push Not at h0; have : m = 0 := Nat.le_zero.mp h0; subst this; simp at hk
    exact hab (k / m) (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (k % m) (Nat.mod_lt k hm)
  obtain ⟨hbound, hslot⟩ := slot_sum_unique B hB (m * m) (fun k => a (k / m) * b (k % m)) hlt
  refine ⟨hbound, fun i hi j hj => ?_⟩
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hlt_ij : i * m + j < m * m := by have := Nat.mul_le_mul_right m hi; linarith
  have hs := hslot (i * m + j) hlt_ij
  have hdiv : (i * m + j) / m = i := by rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (i * m + j) % m = j := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod] at hs; exact hs
private def unzz (z : Nat) : Int :=
  if z % 2 == 0 then Int.ofNat (z / 2) else -Int.ofNat ((z + 1) / 2)
private def zzPos (z : Nat) : Nat := if z % 2 == 0 then z / 2 else 0
private def zzNeg (z : Nat) : Nat := if z % 2 == 0 then 0 else (z + 1) / 2
private lemma unzz_eq_sub (z : Nat) : unzz z = (zzPos z : Int) - (zzNeg z : Int) := by
  unfold unzz zzPos zzNeg; split_ifs <;> simp [Int.ofNat_eq_natCast]
private lemma zzPos_le_abs (z : Nat) : zzPos z ≤ (unzz z).natAbs ∧ zzNeg z ≤ (unzz z).natAbs := by
  unfold unzz zzPos zzNeg; split_ifs
  · simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; exact ⟨le_refl _, Nat.zero_le _⟩
  · simp only [Int.ofNat_eq_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact ⟨Nat.zero_le _, le_refl _⟩
private def packVecZ (base : Nat) : List Nat → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | z :: xs =>
    let (rp, rn, mx) := packVecZ base xs
    let p := zzPos z; let n := zzNeg z
    let mx' := max mx (max p n)
    (p + rp * base, n + rn * base, mx')
private lemma packVecZ_eq (base : Nat) : ∀ (l : List Nat),
    let r := packVecZ base l
    r.1 = ∑ j ∈ Finset.range l.length, zzPos (l.getD j 0) * base ^ j ∧
    r.2.1 = ∑ j ∈ Finset.range l.length, zzNeg (l.getD j 0) * base ^ j ∧
    ∀ j < l.length, zzPos (l.getD j 0) ≤ r.2.2 ∧ zzNeg (l.getD j 0) ≤ r.2.2 := by
  intro l; induction l with
  | nil => simp [packVecZ]
  | cons z xs ih =>
    obtain ⟨hp, hn, hmx⟩ := ih
    dsimp only [packVecZ]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_cons, Finset.sum_range_succ', hp, Finset.sum_mul]
      simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
      rw [add_comm]; congr 1; apply Finset.sum_congr rfl; intro j _; rw [pow_succ']; ring
    · rw [List.length_cons, Finset.sum_range_succ', hn, Finset.sum_mul]
      simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
      rw [add_comm]; congr 1; apply Finset.sum_congr rfl; intro j _; rw [pow_succ']; ring
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getD_cons_zero]
        exact ⟨le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
      | succ j =>
        simp only [List.getD_cons_succ]
        have h := hmx j (Nat.lt_of_succ_lt_succ hj)
        exact ⟨le_trans h.1 (le_max_left _ _), le_trans h.2 (le_max_left _ _)⟩
private def buildGramAux (m bCol : Nat) : List (List Nat) → Nat × Nat × Nat × Bool
  | [] => (0, 0, 0, true)
  | w :: rest =>
    let (gp, gn, bd, ok) := buildGramAux m bCol rest
    let (rp, rn, mx) := packVecZ BG w
    let (cp, cn, _) := packVecZ bCol w
    (gp + cp * rp + cn * rn, gn + cp * rn + cn * rp, bd + mx * mx, ok && (w.length == m))
private lemma buildGramAux_sound (m : Nat) (hm : m < 64) : ∀ (sqs : List (List Nat)),
    let res := buildGramAux m (powBG m) sqs
    res.2.2.2 = true → res.2.2.1 < BG →
    res.1 < BG ^ (m * m) ∧ res.2.1 < BG ^ (m * m) ∧
    (∀ i < m, ∀ j < m,
      slot BG res.1 (i * m + j) ≤ res.2.2.1 ∧ slot BG res.2.1 (i * m + j) ≤ res.2.2.1 ∧
      ((slot BG res.1 (i * m + j) : Int) - (slot BG res.2.1 (i * m + j) : Int)) =
        (sqs.map fun w => unzz (w.getD i 0) * unzz (w.getD j 0)).sum) := by
  intro sqs
  induction sqs with
  | nil =>
    dsimp only; intro _ _
    refine ⟨Nat.pow_pos BG_pos, Nat.pow_pos BG_pos, fun i _ j _ => ?_⟩
    simp [buildGramAux, slot]
  | cons w rest ih =>
    dsimp only; intro hok hbd
    unfold buildGramAux at hok hbd ⊢
    dsimp only at hok hbd ⊢
    set prev := buildGramAux m (powBG m) rest
    set rv := packVecZ BG w
    set cv := packVecZ (powBG m) w
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hlen : w.length = m := hok.2
    have hprev_bd : prev.2.2.1 < BG := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbd
    have hmx_bd : rv.2.2 * rv.2.2 < BG := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbd
    obtain ⟨hgp_lt, hgn_lt, hprev⟩ := ih hok.1 hprev_bd
    have ⟨hrp, hrn, hrmx⟩ := packVecZ_eq BG w
    have ⟨hcp, hcn, _⟩ := packVecZ_eq (powBG m) w
    rw [hlen] at hrp hrn hrmx hcp hcn
    rw [powBG_eq m hm] at hcp hcn
    have hrp' : rv.1 = ∑ j ∈ Finset.range m, zzPos (w.getD j 0) * BG ^ j := hrp
    have hrn' : rv.2.1 = ∑ j ∈ Finset.range m, zzNeg (w.getD j 0) * BG ^ j := hrn
    have hcp' : cv.1 = ∑ j ∈ Finset.range m, zzPos (w.getD j 0) * (BG ^ m) ^ j := by
      dsimp only [cv]; rw [powBG_eq m hm]; exact hcp
    have hcn' : cv.2.1 = ∑ j ∈ Finset.range m, zzNeg (w.getD j 0) * (BG ^ m) ^ j := by
      dsimp only [cv]; rw [powBG_eq m hm]; exact hcn
    have hpp := kronecker_outer_prod BG m BG_pos (fun i => zzPos (w.getD i 0)) (fun j => zzPos (w.getD j 0))
      (fun i hi j hj => Nat.lt_of_le_of_lt (Nat.mul_le_mul (hrmx i hi).1 (hrmx j hj).1) hmx_bd)
    have hnn := kronecker_outer_prod BG m BG_pos (fun i => zzNeg (w.getD i 0)) (fun j => zzNeg (w.getD j 0))
      (fun i hi j hj => Nat.lt_of_le_of_lt (Nat.mul_le_mul (hrmx i hi).2 (hrmx j hj).2) hmx_bd)
    have hpn := kronecker_outer_prod BG m BG_pos (fun i => zzPos (w.getD i 0)) (fun j => zzNeg (w.getD j 0))
      (fun i hi j hj => Nat.lt_of_le_of_lt (Nat.mul_le_mul (hrmx i hi).1 (hrmx j hj).2) hmx_bd)
    have hnp := kronecker_outer_prod BG m BG_pos (fun i => zzNeg (w.getD i 0)) (fun j => zzPos (w.getD j 0))
      (fun i hi j hj => Nat.lt_of_le_of_lt (Nat.mul_le_mul (hrmx i hi).2 (hrmx j hj).1) hmx_bd)
    rw [← hrp', ← hcp'] at hpp; rw [← hrn', ← hcn'] at hnn
    rw [← hrn', ← hcp'] at hpn; rw [← hrp', ← hcn'] at hnp
    have hdisj : ∀ z, zzPos z = 0 ∨ zzNeg z = 0 := fun z => by unfold zzPos zzNeg; split_ifs <;> simp
    have hprod_p_le : ∀ k < m * m, slot BG (cv.1 * rv.1) k + slot BG (cv.2.1 * rv.2.1) k ≤ rv.2.2 * rv.2.2 := by
      intro k hk
      have hm_pos : 0 < m := by by_contra h0; push Not at h0; have : m = 0 := Nat.le_zero.mp h0; subst this; simp at hk
      have hi : k / m < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hj : k % m < m := Nat.mod_lt k hm_pos
      have hk_eq : (k / m) * m + k % m = k := by rw [mul_comm, Nat.div_add_mod]
      rw [← hk_eq, hpp.2 _ hi _ hj, hnn.2 _ hi _ hj]
      rcases hdisj (w.getD (k / m) 0) with hz | hz
      · rw [hz, zero_mul, zero_add]; exact Nat.mul_le_mul (hrmx _ hi).2 (hrmx _ hj).2
      · rw [hz, zero_mul, add_zero]; exact Nat.mul_le_mul (hrmx _ hi).1 (hrmx _ hj).1
    have hprod_n_le : ∀ k < m * m, slot BG (cv.1 * rv.2.1) k + slot BG (cv.2.1 * rv.1) k ≤ rv.2.2 * rv.2.2 := by
      intro k hk
      have hm_pos : 0 < m := by by_contra h0; push Not at h0; have : m = 0 := Nat.le_zero.mp h0; subst this; simp at hk
      have hi : k / m < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hj : k % m < m := Nat.mod_lt k hm_pos
      have hk_eq : (k / m) * m + k % m = k := by rw [mul_comm, Nat.div_add_mod]
      rw [← hk_eq, hpn.2 _ hi _ hj, hnp.2 _ hi _ hj]
      rcases hdisj (w.getD (k / m) 0) with hz | hz
      · rw [hz, zero_mul, zero_add]; exact Nat.mul_le_mul (hrmx _ hi).2 (hrmx _ hj).1
      · rw [hz, zero_mul, add_zero]; exact Nat.mul_le_mul (hrmx _ hi).1 (hrmx _ hj).2
    have hadd_p1 := slot_add_no_carry BG (m * m) (cv.1 * rv.1) (cv.2.1 * rv.2.1) BG_pos hpp.1 hnn.1
      (fun k hk => Nat.lt_of_le_of_lt (hprod_p_le k hk) hmx_bd)
    have hadd_n1 := slot_add_no_carry BG (m * m) (cv.1 * rv.2.1) (cv.2.1 * rv.1) BG_pos hpn.1 hnp.1
      (fun k hk => Nat.lt_of_le_of_lt (hprod_n_le k hk) hmx_bd)
    have hprev_k : ∀ k < m * m, slot BG prev.1 k ≤ prev.2.2.1 ∧ slot BG prev.2.1 k ≤ prev.2.2.1 := by
      intro k hk
      have hm_pos : 0 < m := by by_contra h0; push Not at h0; have : m = 0 := Nat.le_zero.mp h0; subst this; simp at hk
      have hi : k / m < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hj : k % m < m := Nat.mod_lt k hm_pos
      have hk_eq : (k / m) * m + k % m = k := by rw [mul_comm, Nat.div_add_mod]
      rw [← hk_eq]; exact ⟨(hprev _ hi _ hj).1, (hprev _ hi _ hj).2.1⟩
    have hadd_p2 := slot_add_no_carry BG (m * m) prev.1 (cv.1 * rv.1 + cv.2.1 * rv.2.1) BG_pos hgp_lt hadd_p1.1
      (fun k hk => by rw [hadd_p1.2 k hk]; exact Nat.lt_of_le_of_lt (Nat.add_le_add (hprev_k k hk).1 (hprod_p_le k hk)) hbd)
    have hadd_n2 := slot_add_no_carry BG (m * m) prev.2.1 (cv.1 * rv.2.1 + cv.2.1 * rv.1) BG_pos hgn_lt hadd_n1.1
      (fun k hk => by rw [hadd_n1.2 k hk]; exact Nat.lt_of_le_of_lt (Nat.add_le_add (hprev_k k hk).2 (hprod_n_le k hk)) hbd)
    have hassoc_p : prev.1 + cv.1 * rv.1 + cv.2.1 * rv.2.1 = prev.1 + (cv.1 * rv.1 + cv.2.1 * rv.2.1) := by omega
    have hassoc_n : prev.2.1 + cv.1 * rv.2.1 + cv.2.1 * rv.1 = prev.2.1 + (cv.1 * rv.2.1 + cv.2.1 * rv.1) := by omega
    rw [hassoc_p, hassoc_n]
    refine ⟨hadd_p2.1, hadd_n2.1, fun i hi j hj => ?_⟩
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    have hk_lt : i * m + j < m * m := by have := Nat.mul_le_mul_right m hi; linarith
    rw [hadd_p2.2 _ hk_lt, hadd_p1.2 _ hk_lt, hadd_n2.2 _ hk_lt, hadd_n1.2 _ hk_lt]
    refine ⟨Nat.add_le_add (hprev i hi j hj).1 (hprod_p_le (i * m + j) hk_lt),
      Nat.add_le_add (hprev i hi j hj).2.1 (hprod_n_le (i * m + j) hk_lt), ?_⟩
    rw [hpp.2 i hi j hj, hnn.2 i hi j hj, hpn.2 i hi j hj, hnp.2 i hi j hj]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    have hp_eq := (hprev i hi j hj).2.2
    rw [unzz_eq_sub (w.getD i 0), unzz_eq_sub (w.getD j 0)]
    linarith
private inductive BasisKey where
  | one | z (v : Fin 12) | zz (u v : Fin 12) | rw (u v : Fin 12)
  | z3 (u : Fin 12) | z2z (u v : Fin 12) | zrw (u v : Fin 12)
  | ztri (u v w : Fin 12) | zrwt (a b c : Fin 12)
  | iw (u v : Fin 12) | ziw (u v : Fin 12)
  | w (v : Fin 12) | zw (u v : Fin 12) | z2w_s (u : Fin 12)
  | z2w_e (u v : Fin 12) | zzw_e (u v : Fin 12) | w2wb_e (u v : Fin 12) | wwb_t (u v w : Fin 12)
  | ww (u v : Fin 12) | zw2_s (u : Fin 12) | zww_e (u a b : Fin 12)
  deriving DecidableEq
private def sort2 (a b : Fin 12) : Fin 12 × Fin 12 := if a ≤ b then (a, b) else (b, a)
private def sort3 (a b c : Fin 12) : Fin 12 × Fin 12 × Fin 12 :=
  let (a, b) := sort2 a b; let (b, c) := sort2 b c; let (a, b) := sort2 a b; (a, b, c)
private def keyTerms : BasisKey → List (Int × Int × Mon)
  | .one => [(1, 0, ⟨[], [], []⟩)]
  | .z v => [(1, 0, ⟨[v], [], []⟩)]
  | .zz u v => [(1, 0, ⟨[u, v], [], []⟩)]
  | .rw u v => [(1, 0, ⟨[], [u], [v]⟩), (1, 0, ⟨[], [v], [u]⟩)]
  | .z3 u => [(1, 0, ⟨[u, u, u], [], []⟩)]
  | .z2z u v => [(1, 0, sortMon ⟨[u, u, v], [], []⟩)]
  | .zrw u v => [(1, 0, ⟨[u], [u], [v]⟩), (1, 0, ⟨[u], [v], [u]⟩)]
  | .ztri u v w => [(1, 0, ⟨[u, v, w], [], []⟩)]
  | .zrwt a b c => [(1, 0, ⟨[a], [b], [c]⟩), (1, 0, ⟨[a], [c], [b]⟩)]
  | .iw u v => [(0, 1, ⟨[], [v], [u]⟩), (0, -1, ⟨[], [u], [v]⟩)]
  | .ziw u v => [(0, 1, ⟨[u], [v], [u]⟩), (0, -1, ⟨[u], [u], [v]⟩)]
  | .w v => [(1, 0, ⟨[], [v], []⟩)]
  | .zw u v => [(1, 0, ⟨[u], [v], []⟩)]
  | .z2w_s u => [(1, 0, ⟨[u, u], [u], []⟩)]
  | .z2w_e u v => [(1, 0, ⟨[u, u], [v], []⟩)]
  | .zzw_e u v => [(1, 0, sortMon ⟨[u, v], [v], []⟩)]
  | .w2wb_e u v => [(1, 0, ⟨[], [u, u], [v]⟩)]
  | .wwb_t u v w => [(1, 0, ⟨[], [u, v], [w]⟩)]
  | .ww u v => [(1, 0, ⟨[], [u, v], []⟩)]
  | .zw2_s u => [(1, 0, ⟨[u], [u, u], []⟩)]
  | .zww_e u a b => [(1, 0, ⟨[u], [a, b], []⟩)]
private noncomputable def evalKey (s : Spin) (k : BasisKey) : ℂ :=
  ((keyTerms k).map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon s t.2.2).sum
private def permKeyWith (p : Fin 12 → Fin 12) : BasisKey → BasisKey × Int
  | .one => (.one, 1)
  | .z v => (.z (p v), 1)
  | .zz u v => let (a, b) := sort2 (p u) (p v); (.zz a b, 1)
  | .rw u v => let (a, b) := sort2 (p u) (p v); (.rw a b, 1)
  | .z3 u => (.z3 (p u), 1)
  | .z2z u v => (.z2z (p u) (p v), 1)
  | .zrw u v => (.zrw (p u) (p v), 1)
  | .ztri u v w => let (a, b, c) := sort3 (p u) (p v) (p w); (.ztri a b c, 1)
  | .zrwt a b c => let (x, y) := sort2 (p b) (p c); (.zrwt (p a) x y, 1)
  | .iw u v => if p u < p v then (.iw (p u) (p v), 1) else if p v < p u then (.iw (p v) (p u), -1) else (.iw (p u) (p v), 1)
  | .ziw u v => (.ziw (p u) (p v), 1)
  | .w v => (.w (p v), 1)
  | .zw u v => (.zw (p u) (p v), 1)
  | .z2w_s u => (.z2w_s (p u), 1)
  | .z2w_e u v => (.z2w_e (p u) (p v), 1)
  | .zzw_e u v => (.zzw_e (p u) (p v), 1)
  | .w2wb_e u v => (.w2wb_e (p u) (p v), 1)
  | .wwb_t u v w => let (a, b) := sort2 (p u) (p v); (.wwb_t a b (p w), 1)
  | .ww u v => let (a, b) := sort2 (p u) (p v); (.ww a b, 1)
  | .zw2_s u => (.zw2_s (p u), 1)
  | .zww_e u a b => let (x, y) := sort2 (p a) (p b); (.zww_e (p u) x y, 1)
private lemma mkC_one : (⟨(1 : ℝ), 0⟩ : ℂ) = 1 := rfl
private lemma mkC_I : (⟨(0 : ℝ), 1⟩ : ℂ) = Complex.I := rfl
private lemma mkC_negI : (⟨(0 : ℝ), -1⟩ : ℂ) = -Complex.I := by apply Complex.ext <;> simp
private lemma evalKey_comp (p : Fin 12 → Fin 12) (s : Spin) (k : BasisKey) :
    evalKey (fun v => s (p v)) k =
      ((permKeyWith p k).2 : ℂ) * evalKey s (permKeyWith p k).1 := by
  cases k <;>
    simp only [evalKey, keyTerms, permKeyWith, sort2, sort3,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Int.cast_one, Int.cast_zero, Int.cast_neg, mkC_one, mkC_I, mkC_negI, one_mul, evalMon_sortMon] <;>
    (try split_ifs) <;>
    simp only [evalKey, keyTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Int.cast_one, Int.cast_zero, Int.cast_neg, mkC_one, mkC_I, mkC_negI, one_mul, evalMon_sortMon,
      evalMon, zVal, wVal, List.prod_cons, List.prod_nil, mul_one] <;>
    ring
private lemma permKeyWith_sgn_sq (p : Fin 12 → Fin 12) (k : BasisKey) :
    (permKeyWith p k).2 * (permKeyWith p k).2 = 1 := by
  cases k <;> simp only [permKeyWith] <;> (try split_ifs) <;> rfl
private lemma sort2_multiset (x y : Fin 12) :
    ({(sort2 x y).1, (sort2 x y).2} : Multiset (Fin 12)) = {x, y} := by
  unfold sort2; by_cases h : x ≤ y
  · simp [h]
  · simp only [h, ite_false]; exact Multiset.pair_comm y x
private lemma sort3_multiset (u v w : Fin 12) :
    ({(sort3 u v w).1, (sort3 u v w).2.1, (sort3 u v w).2.2} : Multiset (Fin 12)) = {u, v, w} := by
  unfold sort3
  set s1 := sort2 u v; set s2 := sort2 s1.2 w; set s3 := sort2 s1.1 s2.1
  have h1 := sort2_multiset u v; have h2 := sort2_multiset s1.2 w; have h3 := sort2_multiset s1.1 s2.1
  have e1 : ({s3.1, s3.2, s2.2} : Multiset (Fin 12)) = s2.2 ::ₘ {s3.1, s3.2} := by
    ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm, add_left_comm]
  have e2 : (s2.2 ::ₘ ({s1.1, s2.1} : Multiset (Fin 12))) = s1.1 ::ₘ {s2.1, s2.2} := by
    ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm, add_left_comm]
  have e3 : (s1.1 ::ₘ ({s1.2, w} : Multiset (Fin 12))) = w ::ₘ {s1.1, s1.2} := by
    ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm, add_left_comm]
  have e4 : (w ::ₘ ({u, v} : Multiset (Fin 12))) = {u, v, w} := by
    ext t; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, add_comm, add_left_comm]
  calc ({s3.1, s3.2, s2.2} : Multiset (Fin 12)) = s2.2 ::ₘ {s3.1, s3.2} := e1
    _ = s2.2 ::ₘ {s1.1, s2.1} := by rw [h3]
    _ = s1.1 ::ₘ {s2.1, s2.2} := e2
    _ = s1.1 ::ₘ {s1.2, w} := by rw [h2]
    _ = w ::ₘ {s1.1, s1.2} := e3
    _ = w ::ₘ {u, v} := by rw [h1]
    _ = {u, v, w} := e4
private lemma sort3_sorted (u v w : Fin 12) :
    (sort3 u v w).1 ≤ (sort3 u v w).2.1 ∧ (sort3 u v w).2.1 ≤ (sort3 u v w).2.2 := by
  unfold sort3 sort2; dsimp only; split_ifs <;> simp only [Fin.le_def, not_le] at * <;> omega
private lemma sort3_eq_of_perm (a b c x y z : Fin 12)
    (h : ({a, b, c} : Multiset (Fin 12)) = {x, y, z}) :
    sort3 a b c = sort3 x y z := by
  obtain ⟨ha1, ha2⟩ := sort3_sorted a b c
  obtain ⟨hx1, hx2⟩ := sort3_sorted x y z
  have hm : ({(sort3 a b c).1, (sort3 a b c).2.1, (sort3 a b c).2.2} : Multiset (Fin 12)) =
      {(sort3 x y z).1, (sort3 x y z).2.1, (sort3 x y z).2.2} := by
    rw [sort3_multiset, sort3_multiset, h]
  have hsort_uniq : ∀ (a0 a1 a2 b0 b1 b2 : Fin 12), a0 ≤ a1 → a1 ≤ a2 → b0 ≤ b1 → b1 ≤ b2 →
      ({a0, a1, a2} : Multiset (Fin 12)) = {b0, b1, b2} → (a0, a1, a2) = (b0, b1, b2) := by
    intro a0 a1 a2 b0 b1 b2 ha01 ha12 hb01 hb12 heq
    have ha0_in : a0 = b0 ∨ a0 = b1 ∨ a0 = b2 := by
      have : a0 ∈ ({b0, b1, b2} : Multiset (Fin 12)) := heq ▸ by simp
      simpa using this
    have hb0_in : b0 = a0 ∨ b0 = a1 ∨ b0 = a2 := by
      have : b0 ∈ ({a0, a1, a2} : Multiset (Fin 12)) := heq.symm ▸ by simp
      simpa using this
    have h0 : a0 = b0 := by rcases ha0_in with h | h | h <;> rcases hb0_in with h' | h' | h' <;>
      apply Fin.ext <;> simp only [Fin.le_def] at * <;> omega
    subst h0
    have heq' : ({a1, a2} : Multiset (Fin 12)) = {b1, b2} := by
      have := congrArg (Multiset.erase · a0) heq
      simpa [Multiset.insert_eq_cons] using this
    have ha1_in : a1 = b1 ∨ a1 = b2 := by
      have : a1 ∈ ({b1, b2} : Multiset (Fin 12)) := heq' ▸ by simp
      simpa using this
    have hb1_in : b1 = a1 ∨ b1 = a2 := by
      have : b1 ∈ ({a1, a2} : Multiset (Fin 12)) := heq'.symm ▸ by simp
      simpa using this
    have h1 : a1 = b1 := by rcases ha1_in with h | h <;> rcases hb1_in with h' | h' <;>
      apply Fin.ext <;> simp only [Fin.le_def] at * <;> omega
    subst h1
    have heq'' : ({a2} : Multiset (Fin 12)) = {b2} := by
      have := congrArg (Multiset.erase · a1) heq'
      simpa [Multiset.insert_eq_cons] using this
    have h2 : a2 = b2 := by simpa using heq''
    subst h2; rfl
  exact hsort_uniq _ _ _ _ _ _ ha1 ha2 hx1 hx2 hm
private lemma permKeyWith_comp (p q : Fin 12 → Fin 12) (k : BasisKey)
    (h_ne : ∀ u v, u ≠ v → p u ≠ p v) :
    (permKeyWith p (permKeyWith q k).1).1 = (permKeyWith (fun v => p (q v)) k).1 ∧
    (permKeyWith p (permKeyWith q k).1).2 * (permKeyWith q k).2 = (permKeyWith (fun v => p (q v)) k).2 := by
  cases k with
  | iw u v =>
    simp only [permKeyWith]
    rcases lt_trichotomy (q u) (q v) with hq_lt | hq_eq | hq_gt
    · have hne : p (q u) ≠ p (q v) := h_ne _ _ (ne_of_lt hq_lt)
      rcases lt_trichotomy (p (q u)) (p (q v)) with hp_lt | hp_eq | hp_gt
      · simp [hq_lt, hp_lt]
      · exact absurd hp_eq hne
      · simp [hq_lt, hp_gt, not_lt_of_gt hp_gt]
    · simp [hq_eq]
    · have hne : p (q u) ≠ p (q v) := h_ne _ _ (ne_of_gt hq_gt)
      rcases lt_trichotomy (p (q u)) (p (q v)) with hp_lt | hp_eq | hp_gt
      · simp [hq_gt, not_lt_of_gt hq_gt, hp_lt, not_lt_of_gt hp_lt]
      · exact absurd hp_eq hne
      · simp [hq_gt, not_lt_of_gt hq_gt, hp_gt, not_lt_of_gt hp_gt]
  | zz u v | rw u v | wwb_t u v w | ww u v | zww_e u a b | zrwt a b c =>
    simp only [permKeyWith, sort2]
    split_ifs <;> simp_all only [BasisKey.zz.injEq, BasisKey.rw.injEq, BasisKey.wwb_t.injEq,
      BasisKey.ww.injEq, BasisKey.zww_e.injEq, BasisKey.zrwt.injEq, and_true, true_and, mul_one] <;>
      exact ⟨by omega, by omega⟩
  | ztri u v w =>
    simp only [permKeyWith, mul_one, and_true]
    have hm : ({p (sort3 (q u) (q v) (q w)).1, p (sort3 (q u) (q v) (q w)).2.1, p (sort3 (q u) (q v) (q w)).2.2} : Multiset (Fin 12)) =
        {p (q u), p (q v), p (q w)} := by
      have := congrArg (Multiset.map p) (sort3_multiset (q u) (q v) (q w))
      simpa [Multiset.insert_eq_cons] using this
    have heq := sort3_eq_of_perm _ _ _ _ _ _ hm
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun t => t.2.1) heq
    have h3 := congrArg (fun t => t.2.2) heq
    simp [h1, h2, h3]
  | _ => simp [permKeyWith]
private noncomputable def evalOrbPair (s : Spin) (k1 k2 : BasisKey) : ℝ :=
  (1 / 120 : ℝ) * ∑ g : Fin 120, (star (evalKey (actSpin g s) k1) * evalKey (actSpin g s) k2).re
private lemma evalOrbPair_symm (s : Spin) (k1 k2 : BasisKey) :
    evalOrbPair s k1 k2 = evalOrbPair s k2 k1 := by
  unfold evalOrbPair; congr 1; apply Finset.sum_congr rfl; intro g _
  have h : star (star (evalKey (actSpin g s) k1) * evalKey (actSpin g s) k2) =
      star (evalKey (actSpin g s) k2) * evalKey (actSpin g s) k1 := by simp [star_mul]
  rw [← h, Complex.star_def, Complex.conj_re]
private lemma evalOrbPair_perm (g : Fin 120) (s : Spin) (k1 k2 : BasisKey) :
    evalOrbPair s (permKeyWith (ihPerm g) k1).1 (permKeyWith (ihPerm g) k2).1 =
      (((permKeyWith (ihPerm g) k1).2 * (permKeyWith (ihPerm g) k2).2 : Int) : ℝ) * evalOrbPair s k1 k2 := by
  unfold evalOrbPair
  have h1 : ∀ h : Fin 120,
      (star (evalKey (actSpin h s) (permKeyWith (ihPerm g) k1).1) *
       evalKey (actSpin h s) (permKeyWith (ihPerm g) k2).1).re =
      (((permKeyWith (ihPerm g) k1).2 * (permKeyWith (ihPerm g) k2).2 : Int) : ℝ) *
      (star (evalKey (actSpin (ihMul h g) s) k1) * evalKey (actSpin (ihMul h g) s) k2).re := by
    intro h
    have hc1 : evalKey (actSpin (ihMul h g) s) k1 =
        ((permKeyWith (ihPerm g) k1).2 : ℂ) * evalKey (actSpin h s) (permKeyWith (ihPerm g) k1).1 := by
      have : actSpin (ihMul h g) s = fun v => (actSpin h s) (ihPerm g v) := by
        funext v; simp [actSpin, ihPerm_mul]
      rw [this]; exact evalKey_comp (ihPerm g) (actSpin h s) k1
    have hc2 : evalKey (actSpin (ihMul h g) s) k2 =
        ((permKeyWith (ihPerm g) k2).2 : ℂ) * evalKey (actSpin h s) (permKeyWith (ihPerm g) k2).1 := by
      have : actSpin (ihMul h g) s = fun v => (actSpin h s) (ihPerm g v) := by
        funext v; simp [actSpin, ihPerm_mul]
      rw [this]; exact evalKey_comp (ihPerm g) (actSpin h s) k2
    rw [hc1, hc2]
    have hs1 := permKeyWith_sgn_sq (ihPerm g) k1
    have hs2 := permKeyWith_sgn_sq (ihPerm g) k2
    simp only [star_mul, Complex.star_def, map_intCast]
    have hcomm : (starRingEnd ℂ (evalKey (actSpin h s) (permKeyWith (ihPerm g) k1).1) * ((permKeyWith (ihPerm g) k1).2 : ℂ)) *
        (((permKeyWith (ihPerm g) k2).2 : ℂ) * evalKey (actSpin h s) (permKeyWith (ihPerm g) k2).1) =
        ((((permKeyWith (ihPerm g) k1).2 * (permKeyWith (ihPerm g) k2).2 : Int) : ℝ) : ℂ) *
        (starRingEnd ℂ (evalKey (actSpin h s) (permKeyWith (ihPerm g) k1).1) *
         evalKey (actSpin h s) (permKeyWith (ihPerm g) k2).1) := by push_cast; ring
    rw [hcomm, Complex.re_ofReal_mul]
    have hsq : (((permKeyWith (ihPerm g) k1).2 * (permKeyWith (ihPerm g) k2).2 : Int) : ℝ) *
        (((permKeyWith (ihPerm g) k1).2 * (permKeyWith (ihPerm g) k2).2 : Int) : ℝ) = 1 := by
      have : ((permKeyWith (ihPerm g) k1).2 * (permKeyWith (ihPerm g) k2).2) *
             ((permKeyWith (ihPerm g) k1).2 * (permKeyWith (ihPerm g) k2).2) = 1 := by
        calc _ = ((permKeyWith (ihPerm g) k1).2 * (permKeyWith (ihPerm g) k1).2) *
                 ((permKeyWith (ihPerm g) k2).2 * (permKeyWith (ihPerm g) k2).2) := by ring
          _ = 1 * 1 := by rw [hs1, hs2]
          _ = 1 := one_mul 1
      exact_mod_cast this
    calc (star (evalKey (actSpin h s) (permKeyWith (ihPerm g) k1).1) *
          evalKey (actSpin h s) (permKeyWith (ihPerm g) k2).1).re
        = 1 * (starRingEnd ℂ (evalKey (actSpin h s) (permKeyWith (ihPerm g) k1).1) *
          evalKey (actSpin h s) (permKeyWith (ihPerm g) k2).1).re := by simp [Complex.star_def]
      _ = _ := by rw [← hsq]; ring
  simp_rw [h1, ← Finset.mul_sum]
  have hsum_eq : (∑ h : Fin 120, (star (evalKey (actSpin (ihMul h g) s) k1) * evalKey (actSpin (ihMul h g) s) k2).re) =
      ∑ x : Fin 120, (star (evalKey (actSpin x s) k1) * evalKey (actSpin x s) k2).re :=
    Equiv.sum_comp (Equiv.ofBijective (fun h => ihMul h g) (ihMul_right_bijective g))
      (fun x => (star (evalKey (actSpin x s) k1) * evalKey (actSpin x s) k2).re)
  rw [hsum_eq]; ring
private def mulZList (l : List (Int × Mon)) : List (Int × Mon) :=
  l.flatMap fun (c, m) =>
    (List.finRange 12).map fun u => (c, nsMon ⟨u :: m.zs, m.ws, m.wbs⟩)
private def expandKeyPair (k1 k2 : BasisKey) (mM : Nat) : List (Int × Mon) :=
  let base := (keyTerms k1).flatMap fun (r1, i1, m1) =>
    (keyTerms k2).flatMap fun (r2, i2, m2) =>
      let cre := r1 * r2 + i1 * i2
      if cre == 0 then []
      else (reduceMon (mulRaw (conjMon m1) m2)).map fun (c, m) => (cre * c, m)
  match mM with
  | 0 => base
  | 1 => mulZList base
  | _ => mulZList (mulZList base)
private lemma evalOrb_mulZ_single (s : Spin) (m : Mon) :
    mag s * evalOrb s m = ((List.finRange 12).map fun u => evalOrb s (nsMon ⟨u :: m.zs, m.ws, m.wbs⟩)).sum := by
  have h1 : ∀ u : Fin 12, evalOrb s (nsMon ⟨u :: m.zs, m.ws, m.wbs⟩) =
      (1 / 120 : ℝ) * ∑ g : Fin 120, zVal (actSpin g s) u * (evalMon (actSpin g s) m).re := by
    intro u; rw [evalOrb_nsMon]; unfold evalOrb; congr 1
    apply Finset.sum_congr rfl; intro g _
    rw [← evalMon_actSpin]
    have hm : evalMon (actSpin g s) ⟨u :: m.zs, m.ws, m.wbs⟩ =
        ((zVal (actSpin g s) u : ℝ) : ℂ) * evalMon (actSpin g s) m := by
      unfold evalMon; simp only [List.map_cons, List.prod_cons]; ring
    rw [hm, Complex.re_ofReal_mul]
  simp_rw [h1]
  have hfin : ∀ (f : Fin 12 → ℝ), ((List.finRange 12).map f).sum = ∑ u : Fin 12, f u := by
    intro f; rw [sum_fin12]; simp [List.finRange]; ring
  rw [hfin, ← Finset.mul_sum, Finset.sum_comm]
  have hmag : ∀ g : Fin 120, ∑ u : Fin 12, zVal (actSpin g s) u * (evalMon (actSpin g s) m).re =
      mag s * (evalMon (actSpin g s) m).re := by
    intro g; rw [← Finset.sum_mul, ← actSpin_mag g s, mag_eq_sum_z]; rfl
  simp_rw [hmag, ← Finset.mul_sum]
  unfold evalOrb; simp_rw [evalMon_actSpin]; ring
private lemma evalOrb_mulZList (s : Spin) (l : List (Int × Mon)) :
    mag s * (l.map fun x => (x.1 : ℝ) * evalOrb s x.2).sum =
      ((mulZList l).map fun x => (x.1 : ℝ) * evalOrb s x.2).sum := by
  induction l with
  | nil => simp [mulZList]
  | cons x t ih =>
    rcases x with ⟨c, m⟩
    simp only [mulZList, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, mul_add, ih]
    congr 1
    rw [List.map_map]
    have hmul : ∀ (a : ℝ) (ll : List ℝ), a * ll.sum = (ll.map (a * ·)).sum := by
      intro a ll; induction ll with | nil => simp | cons h tl ih2 => simp [mul_add, ih2]
    have heq : mag s * ((c : ℝ) * evalOrb s m) = (c : ℝ) * (mag s * evalOrb s m) := by ring
    rw [heq, evalOrb_mulZ_single, hmul, List.map_map]; rfl
private lemma evalOrbPair_eq_expand (s : Spin) (hs : ∀ v, ‖s v‖ = 1) (k1 k2 : BasisKey) (mM : Nat) (hm : mM ≤ 2)
    (hphase : ∀ t1 ∈ keyTerms k1, ∀ t2 ∈ keyTerms k2, t1.1 * t2.2.1 - t1.2.1 * t2.1 = 0) :
    (mag s) ^ mM * evalOrbPair s k1 k2 =
      ((expandKeyPair k1 k2 mM).map fun x => (x.1 : ℝ) * evalOrb s x.2).sum := by
  have hbase : evalOrbPair s k1 k2 =
      (((keyTerms k1).flatMap fun (r1, i1, m1) =>
        (keyTerms k2).flatMap fun (r2, i2, m2) =>
          let cre := r1 * r2 + i1 * i2
          if cre == 0 then []
          else (reduceMon (mulRaw (conjMon m1) m2)).map fun (c, m) => (cre * c, m)).map
        fun x => (x.1 : ℝ) * evalOrb s x.2).sum := by
    have hterm : ∀ (t1 t2 : Int × Int × Mon), t1.1 * t2.2.1 - t1.2.1 * t2.1 = 0 →
        (1 / 120 : ℝ) * ∑ g : Fin 120,
          (star ((⟨t1.1, t1.2.1⟩ : ℂ) * evalMon (actSpin g s) t1.2.2) *
           ((⟨t2.1, t2.2.1⟩ : ℂ) * evalMon (actSpin g s) t2.2.2)).re =
        ((let cre := t1.1 * t2.1 + t1.2.1 * t2.2.1
          if cre == 0 then []
          else (reduceMon (mulRaw (conjMon t1.2.2) t2.2.2)).map fun (c, m) => (cre * c, m)).map
          fun x => (x.1 : ℝ) * evalOrb s x.2).sum := by
      rintro ⟨r1, i1, m1⟩ ⟨r2, i2, m2⟩ hph
      dsimp only at hph ⊢
      have hre_g : ∀ g : Fin 120,
          (star ((⟨r1, i1⟩ : ℂ) * evalMon (actSpin g s) m1) *
           ((⟨r2, i2⟩ : ℂ) * evalMon (actSpin g s) m2)).re =
          ((r1 * r2 + i1 * i2 : Int) : ℝ) * (evalMon s (applyPerm g (mulRaw (conjMon m1) m2))).re := by
        intro g
        have hm : star (evalMon (actSpin g s) m1) * evalMon (actSpin g s) m2 =
            evalMon s (applyPerm g (mulRaw (conjMon m1) m2)) := by
          rw [← evalMon_conj, ← evalMon_mulRaw, evalMon_actSpin]
        have hc : star ((⟨r1, i1⟩ : ℂ) * evalMon (actSpin g s) m1) *
            ((⟨r2, i2⟩ : ℂ) * evalMon (actSpin g s) m2) =
            (star (⟨r1, i1⟩ : ℂ) * (⟨r2, i2⟩ : ℂ)) * evalMon s (applyPerm g (mulRaw (conjMon m1) m2)) := by
          rw [star_mul, ← hm]; ring
        have hphR : (r1 : ℝ) * (i2 : ℝ) - (i1 : ℝ) * (r2 : ℝ) = 0 := by exact_mod_cast hph
        have hcoef : star (⟨(r1 : ℝ), (i1 : ℝ)⟩ : ℂ) * (⟨(r2 : ℝ), (i2 : ℝ)⟩ : ℂ) =
            (((r1 * r2 + i1 * i2 : Int) : ℝ) : ℂ) := by
          apply Complex.ext
          · simp
          · simp; linarith
        rw [hc, hcoef, Complex.re_ofReal_mul]
      simp_rw [hre_g, ← Finset.mul_sum]
      have hpull : (1 / 120 : ℝ) * (((r1 * r2 + i1 * i2 : Int) : ℝ) *
          ∑ g : Fin 120, (evalMon s (applyPerm g (mulRaw (conjMon m1) m2))).re) =
          ((r1 * r2 + i1 * i2 : Int) : ℝ) * evalOrb s (mulRaw (conjMon m1) m2) := by
        unfold evalOrb; ring
      rw [hpull]
      by_cases h0 : (r1 * r2 + i1 * i2 == 0) = true
      · rw [if_pos h0]; simp only [beq_iff_eq] at h0; simp [h0]
      · rw [if_neg h0, evalOrb_reduceMon s hs, List.map_map]
        have hmul : ∀ (a : ℝ) (ll : List (Int × Mon)),
            a * (ll.map fun x => (x.1 : ℝ) * evalOrb s x.2).sum =
            (ll.map fun x => (a * (x.1 : ℝ)) * evalOrb s x.2).sum := by
          intro a ll; induction ll with
          | nil => simp
          | cons hd tl ih => simp only [List.map_cons, List.sum_cons, mul_add, mul_assoc, ih]
        rw [hmul]; congr 1; apply List.map_congr_left; intro x _
        simp only [Function.comp_def, Int.cast_mul]
    have hdist : ∀ (l1 l2 : List (Int × Int × Mon)),
        (∀ t1 ∈ l1, ∀ t2 ∈ l2, t1.1 * t2.2.1 - t1.2.1 * t2.1 = 0) →
        (1 / 120 : ℝ) * ∑ g : Fin 120,
          (star ((l1.map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon (actSpin g s) t.2.2).sum) *
           (l2.map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon (actSpin g s) t.2.2).sum).re =
        ((l1.flatMap fun (r1, i1, m1) => l2.flatMap fun (r2, i2, m2) =>
          let cre := r1 * r2 + i1 * i2
          if cre == 0 then []
          else (reduceMon (mulRaw (conjMon m1) m2)).map fun (c, m) => (cre * c, m)).map
          fun x => (x.1 : ℝ) * evalOrb s x.2).sum := by
      intro l1; induction l1 with
      | nil => intro l2 _; simp
      | cons t1 r1 ih1 =>
        intro l2 hph
        have h1 : ∀ g : Fin 120,
            (star (((t1 :: r1).map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon (actSpin g s) t.2.2).sum) *
             (l2.map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon (actSpin g s) t.2.2).sum).re =
            (star ((⟨t1.1, t1.2.1⟩ : ℂ) * evalMon (actSpin g s) t1.2.2) *
             (l2.map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon (actSpin g s) t.2.2).sum).re +
            (star ((r1.map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon (actSpin g s) t.2.2).sum) *
             (l2.map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon (actSpin g s) t.2.2).sum).re := by
          intro g; simp only [List.map_cons, List.sum_cons, star_add, add_mul, Complex.add_re]
        simp_rw [h1, Finset.sum_add_distrib, mul_add]
        simp only [List.flatMap_cons, List.map_append, List.sum_append]
        rw [ih1 l2 (fun a ha b hb => hph a (List.mem_cons_of_mem _ ha) b hb)]
        congr 1
        have hph1 : ∀ t2 ∈ l2, t1.1 * t2.2.1 - t1.2.1 * t2.1 = 0 :=
          fun t2 ht2 => hph t1 (List.mem_cons_self ..) t2 ht2
        clear ih1 h1 hph r1
        induction l2 with
        | nil => simp
        | cons t2 r2 ih2 =>
          have h2 : ∀ g : Fin 120,
              (star ((⟨t1.1, t1.2.1⟩ : ℂ) * evalMon (actSpin g s) t1.2.2) *
               ((t2 :: r2).map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon (actSpin g s) t.2.2).sum).re =
              (star ((⟨t1.1, t1.2.1⟩ : ℂ) * evalMon (actSpin g s) t1.2.2) *
               ((⟨t2.1, t2.2.1⟩ : ℂ) * evalMon (actSpin g s) t2.2.2)).re +
              (star ((⟨t1.1, t1.2.1⟩ : ℂ) * evalMon (actSpin g s) t1.2.2) *
               (r2.map fun t => (⟨t.1, t.2.1⟩ : ℂ) * evalMon (actSpin g s) t.2.2).sum).re := by
            intro g; simp only [List.map_cons, List.sum_cons, mul_add, Complex.add_re]
          simp_rw [h2, Finset.sum_add_distrib, mul_add]
          simp only [List.flatMap_cons, List.map_append, List.sum_append]
          rw [hterm t1 t2 (hph1 t2 (List.mem_cons_self ..)),
              ih2 (fun b hb => hph1 b (List.mem_cons_of_mem _ hb))]
    exact hdist (keyTerms k1) (keyTerms k2) hphase
  match mM with
  | 0 => simp only [pow_zero, one_mul, expandKeyPair]; exact hbase
  | 1 => simp only [pow_one, expandKeyPair]; rw [hbase, evalOrb_mulZList]
  | 2 => simp only [expandKeyPair, pow_two]; rw [mul_assoc, hbase, evalOrb_mulZList, evalOrb_mulZList]
  | mM + 3 => omega
private def sigL : List (Fin 12) → Nat
  | [] => 0
  | v :: t => Nat.add (Nat.pow 16 v.val) (sigL t)
private def msEq (a b : List (Fin 12)) : Bool :=
  Nat.beq (sigL a) (sigL b) && (Nat.ble a.length 15 && Nat.ble b.length 15)
private def monEq (a b : Mon) : Bool := msEq a.zs b.zs && (msEq a.ws b.ws && msEq a.wbs b.wbs)
private lemma sigL_eq (l : List (Fin 12)) :
    sigL l = ∑ k ∈ Finset.range 12, (l.countP (fun v => v.val == k)) * 16 ^ k := by
  induction l with
  | nil => simp [sigL]
  | cons v t ih =>
    have h : sigL (v :: t) = 16 ^ v.val + sigL t := rfl
    rw [h, ih]; simp only [List.countP_cons, add_mul, Finset.sum_add_distrib]
    rw [add_comm]; congr 1
    rw [Finset.sum_eq_single v.val]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr v.isLt) h
private lemma msEq_perm {a b : List (Fin 12)} (h : msEq a b = true) : a.Perm b := by
  simp only [msEq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rw [List.perm_iff_count]; intro v
  have hs : ∀ l : List (Fin 12), l.length ≤ 15 → slot 16 (sigL l) v.val = l.count v := by
    intro l hl
    rw [sigL_eq, (slot_sum_unique 16 (by decide) 12 (fun k => l.countP (fun v => v.val == k))
      (fun k _ => Nat.lt_of_le_of_lt List.countP_le_length (by omega))).2 v.val v.isLt]
    unfold List.count; apply List.countP_congr; intro u _; simp [Fin.ext_iff]
  rw [← hs a h.2.1, ← hs b h.2.2, h.1]
private lemma evalOrb_monEq (s : Spin) {a b : Mon} (h : monEq a b = true) : evalOrb s a = evalOrb s b := by
  simp only [monEq, Bool.and_eq_true] at h
  unfold evalOrb; congr 1; apply Finset.sum_congr rfl; intro g _
  unfold evalMon applyPerm; dsimp only
  rw [(((msEq_perm h.1).map (ihPerm g)).map _).prod_eq, (((msEq_perm h.2.1).map (ihPerm g)).map _).prod_eq,
    (((msEq_perm h.2.2).map (ihPerm g)).map _).prod_eq]
private def checkWitsAux (canonMons : Nat → Mon) : List (Int × Mon) → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | [], _, pp, pn, bd => some (pp, pn, bd)
  | (c, m) :: rest, wp, pp, pn, bd =>
    let code := wp % 524288
    let flip := (code % 2) == 1
    let gidNat := (code / 2) % 120
    let vid := code / 240
    if _hvid : vid < 1082 then
      if hgid : gidNat < 120 then
        let m' := if flip then conjMon m else m
        if monEq (applyPerm ⟨gidNat, hgid⟩ m') (canonMons vid) then
          let pw := powB144 vid
          let (pp', pn', bd') := match c with
            | .ofNat k => (pp + k * pw, pn, bd + k)
            | .negSucc k => (pp, pn + (k + 1) * pw, bd + (k + 1))
          checkWitsAux canonMons rest (wp / 524288) pp' pn' bd'
        else none
      else none
    else none
private lemma checkWitsAux_mono (canonMons : Nat → Mon) :
    ∀ (ll : List (Int × Mon)) (w p0 n0 b0 p2 n2 b2 : Nat),
      checkWitsAux canonMons ll w p0 n0 b0 = some (p2, n2, b2) → b0 ≤ b2 := by
  intro ll; induction ll with
  | nil => intro w p0 n0 b0 p2 n2 b2 hh; simp [checkWitsAux] at hh; omega
  | cons a t iht =>
    rcases a with ⟨ca, ma⟩
    intro w p0 n0 b0 p2 n2 b2 hh
    unfold checkWitsAux at hh; dsimp only at hh
    by_cases hvid : w % 524288 / 240 < 1082
    · rw [dif_pos hvid] at hh
      by_cases hgid : w % 524288 / 2 % 120 < 120
      · rw [dif_pos hgid] at hh
        by_cases hmeq : monEq (applyPerm ⟨w % 524288 / 2 % 120, hgid⟩ (if (w % 524288 % 2 == 1) = true then conjMon ma else ma)) (canonMons (w % 524288 / 240)) = true
        · rw [if_pos hmeq] at hh
          cases ca with
          | ofNat k => exact le_trans (Nat.le_add_right b0 k) (iht _ _ _ _ _ _ _ hh)
          | negSucc k => exact le_trans (Nat.le_add_right b0 (k + 1)) (iht _ _ _ _ _ _ _ hh)
        · rw [if_neg hmeq] at hh; contradiction
      · rw [dif_neg hgid] at hh; contradiction
    · rw [dif_neg hvid] at hh; contradiction
private lemma checkWitsAux_sound (canonMons : Nat → Mon) (s : Spin) :
    ∀ (l : List (Int × Mon)) (wp pp0 pn0 bd0 pp pn bd : Nat),
      PackBounded pp0 pn0 bd0 →
      checkWitsAux canonMons l wp pp0 pn0 bd0 = some (pp, pn, bd) →
      bd < B144 →
      PackBounded pp pn bd ∧
      (evalPack canonMons s pp - evalPack canonMons s pn) =
        (evalPack canonMons s pp0 - evalPack canonMons s pn0) +
        (l.map fun x => (x.1 : ℝ) * evalOrb s x.2).sum := by
  intro l; induction l with
  | nil =>
    intro wp pp0 pn0 bd0 pp pn bd hpb hchk _
    simp only [checkWitsAux, Option.some.injEq, Prod.mk.injEq] at hchk
    obtain ⟨rfl, rfl, rfl⟩ := hchk
    exact ⟨hpb, by simp⟩
  | cons cm rest ih =>
    rcases cm with ⟨c, m⟩
    intro wp pp0 pn0 bd0 pp pn bd hpb hchk hbd
    unfold checkWitsAux at hchk; dsimp only at hchk
    by_cases hvid : wp % 524288 / 240 < 1082
    · rw [dif_pos hvid] at hchk
      by_cases hgid : wp % 524288 / 2 % 120 < 120
      · rw [dif_pos hgid] at hchk
        by_cases hmeq : monEq (applyPerm ⟨wp % 524288 / 2 % 120, hgid⟩ (if (wp % 524288 % 2 == 1) = true then conjMon m else m)) (canonMons (wp % 524288 / 240)) = true
        · rw [if_pos hmeq] at hchk
          have horb : evalOrb s (canonMons (wp % 524288 / 240)) = evalOrb s m := by
            rw [← evalOrb_monEq s hmeq, evalOrb_applyPerm]
            split_ifs
            · exact evalOrb_conj s m
            · rfl
          have hpw : powB144 (wp % 524288 / 240) = B144 ^ (wp % 524288 / 240) :=
            powB144_eq _ (Nat.lt_trans hvid (by decide))
          cases c with
          | ofNat k =>
            dsimp only at hchk
            have h1le : bd0 + k ≤ bd := checkWitsAux_mono canonMons rest _ _ _ _ _ _ _ hchk
            have h1lt : bd0 + k < B144 := Nat.lt_of_le_of_lt h1le hbd
            have hklt : k < B144 := by omega
            rw [hpw] at hchk
            obtain ⟨hs_pb, hs_ev⟩ := packBounded_single_pos canonMons s k _ hvid hklt
            obtain ⟨ha_pb, ha_ev⟩ := packBounded_add canonMons s hpb hs_pb h1lt
            rw [add_zero] at ha_pb ha_ev
            obtain ⟨hres_pb, hres_ev⟩ := ih _ _ _ _ _ _ _ ha_pb hchk hbd
            refine ⟨hres_pb, ?_⟩
            rw [hres_ev, ha_ev, hs_ev, horb]
            simp only [List.map_cons, List.sum_cons, Int.ofNat_eq_natCast, Int.cast_natCast]; ring
          | negSucc k =>
            dsimp only at hchk
            have h1le : bd0 + (k + 1) ≤ bd := checkWitsAux_mono canonMons rest _ _ _ _ _ _ _ hchk
            have h1lt : bd0 + (k + 1) < B144 := Nat.lt_of_le_of_lt h1le hbd
            have hklt : k + 1 < B144 := by omega
            rw [hpw] at hchk
            obtain ⟨hs_pb, hs_ev⟩ := packBounded_single_pos canonMons s (k + 1) _ hvid hklt
            have hs_pb' := packBounded_swap hs_pb
            obtain ⟨ha_pb, ha_ev⟩ := packBounded_add canonMons s hpb hs_pb' h1lt
            rw [add_zero] at ha_pb ha_ev
            obtain ⟨hres_pb, hres_ev⟩ := ih _ _ _ _ _ _ _ ha_pb hchk hbd
            refine ⟨hres_pb, ?_⟩
            rw [hres_ev, ha_ev]
            have hneg : evalPack canonMons s 0 - evalPack canonMons s ((k + 1) * B144 ^ (wp % 524288 / 240)) =
                -((k + 1 : ℝ) * evalOrb s (canonMons (wp % 524288 / 240))) := by
              rw [evalPack_zero, sub_zero] at hs_ev; rw [evalPack_zero, zero_sub, hs_ev]; push_cast; ring
            rw [hneg, horb]
            simp only [List.map_cons, List.sum_cons, Int.cast_negSucc]; push_cast; ring
        · rw [if_neg hmeq] at hchk; contradiction
      · rw [dif_neg hgid] at hchk; contradiction
    · rw [dif_neg hvid] at hchk; contradiction
private lemma sos_quad_nonneg {n : Nat} (evalB : Fin 120 → Fin n → ℂ) (u : Fin n → Int) :
    0 ≤ (1 / 120 : ℝ) * ∑ g : Fin 120,
      ∑ a : Fin n, ∑ b : Fin n,
        ((u a * u b : Int) : ℝ) * (star (evalB g a) * evalB g b).re := by
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg; intro g _
  have hnorm : ((Complex.normSq (∑ a : Fin n, (u a : ℂ) * evalB g a) : ℝ) : ℂ) =
      starRingEnd ℂ (∑ a : Fin n, (u a : ℂ) * evalB g a) * ∑ b : Fin n, (u b : ℂ) * evalB g b := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]
  have hre : (starRingEnd ℂ (∑ a : Fin n, (u a : ℂ) * evalB g a) *
      ∑ b : Fin n, (u b : ℂ) * evalB g b).re =
      ∑ a : Fin n, ∑ b : Fin n, ((u a * u b : Int) : ℝ) * (star (evalB g a) * evalB g b).re := by
    rw [map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro a _; rw [Complex.re_sum]
    apply Finset.sum_congr rfl; intro b _
    simp only [map_mul, map_intCast, Int.cast_mul, Complex.star_def]
    have hcomm : ((u a : ℂ) * starRingEnd ℂ (evalB g a)) * ((u b : ℂ) * evalB g b) =
        (((u a : ℝ) * (u b : ℝ) : ℝ) : ℂ) * (starRingEnd ℂ (evalB g a) * evalB g b) := by
      push_cast; ring
    rw [hcomm, Complex.re_ofReal_mul]
  rw [← hre, ← hnorm, Complex.ofReal_re]
  exact Complex.normSq_nonneg _
private lemma sos_list_nonneg {n : Nat} (s : Spin) (keys : Fin n → BasisKey)
    (us : List (Fin n → Int)) :
    0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      (((us.map fun u => u a * u b).sum : Int) : ℝ) * evalOrbPair s (keys a) (keys b) := by
  induction us with
  | nil => simp
  | cons u rest ih =>
    have hstep : ∑ a : Fin n, ∑ b : Fin n,
        ((((u :: rest).map fun v => v a * v b).sum : Int) : ℝ) * evalOrbPair s (keys a) (keys b) =
        (∑ a : Fin n, ∑ b : Fin n, ((u a * u b : Int) : ℝ) * evalOrbPair s (keys a) (keys b)) +
        (∑ a : Fin n, ∑ b : Fin n, (((rest.map fun v => v a * v b).sum : Int) : ℝ) * evalOrbPair s (keys a) (keys b)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro b _
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
    rw [hstep]
    refine add_nonneg ?_ ih
    have heq : (∑ a : Fin n, ∑ b : Fin n, ((u a * u b : Int) : ℝ) * evalOrbPair s (keys a) (keys b)) =
        (1 / 120 : ℝ) * ∑ g : Fin 120, ∑ a : Fin n, ∑ b : Fin n,
          ((u a * u b : Int) : ℝ) * (star (evalKey (actSpin g s) (keys a)) * evalKey (actSpin g s) (keys b)).re := by
      unfold evalOrbPair
      simp_rw [← mul_assoc, mul_comm _ (1 / 120 : ℝ), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      have hsw1 : ∀ a : Fin n,
          (∑ b : Fin n, ∑ g : Fin 120, ((u a * u b : Int) : ℝ) * (star (evalKey (actSpin g s) (keys a)) * evalKey (actSpin g s) (keys b)).re) =
          ∑ g : Fin 120, ∑ b : Fin n, ((u a * u b : Int) : ℝ) * (star (evalKey (actSpin g s) (keys a)) * evalKey (actSpin g s) (keys b)).re :=
        fun a => Finset.sum_comm
      simp_rw [hsw1]
      exact Finset.sum_comm
    rw [heq]
    exact sos_quad_nonneg (fun g a => evalKey (actSpin g s) (keys a)) u
private lemma coset_average_sum {n : Nat}
    (act : Fin 120 → Fin n → Fin n) (sgn : Fin 120 → Fin n → Int)
    (hact_mul : ∀ g₁ g₂ a, act (ihMul g₁ g₂) a = act g₁ (act g₂ a))
    (hsgn_mul : ∀ g₁ g₂ a, sgn (ihMul g₁ g₂) a = sgn g₁ (act g₂ a) * sgn g₂ a)
    (hsgn_sq : ∀ g a, sgn g a * sgn g a = 1)
    (H R : List (Fin 120))
    (hHR_bij : ∀ (f : Fin 120 → ℝ),
      ∑ g : Fin 120, f g = (H.map fun h => (R.map fun r => f (ihMul h r)).sum).sum)
    (G : Fin n → Fin n → Int)
    (hG_inv : ∀ h ∈ H, ∀ a b, G (act h a) (act h b) = sgn h a * sgn h b * G a b)
    (a b : Fin n) :
    (∑ g : Fin 120, ((sgn g a * sgn g b * G (act g a) (act g b) : Int) : ℝ)) =
      (H.length : ℝ) * (R.map fun r => ((sgn r a * sgn r b * G (act r a) (act r b) : Int) : ℝ)).sum := by
  rw [hHR_bij]
  have hinner : ∀ h ∈ H,
      (R.map fun r => ((sgn (ihMul h r) a * sgn (ihMul h r) b * G (act (ihMul h r) a) (act (ihMul h r) b) : Int) : ℝ)).sum =
      (R.map fun r => ((sgn r a * sgn r b * G (act r a) (act r b) : Int) : ℝ)).sum := by
    intro h hh; congr 1; apply List.map_congr_left; intro r _
    rw [hact_mul, hact_mul, hsgn_mul, hsgn_mul, hG_inv h hh]
    have ha := hsgn_sq h (act r a); have hb := hsgn_sq h (act r b)
    have heq : (sgn h (act r a) * sgn r a) * (sgn h (act r b) * sgn r b) *
        (sgn h (act r a) * sgn h (act r b) * G (act r a) (act r b)) =
        sgn r a * sgn r b * G (act r a) (act r b) := by
      calc _ = (sgn h (act r a) * sgn h (act r a)) * (sgn h (act r b) * sgn h (act r b)) *
               (sgn r a * sgn r b * G (act r a) (act r b)) := by ring
        _ = 1 * 1 * (sgn r a * sgn r b * G (act r a) (act r b)) := by rw [ha, hb]
        _ = _ := by ring
    exact_mod_cast heq
  rw [List.map_congr_left hinner, List.map_const', List.sum_replicate, nsmul_eq_mul]
private def ToPairProp {n K P : Nat}
    (act : Fin 120 → Fin n → Fin n) (sgn : Fin 120 → Fin n → Int)
    (orbReps : Fin K → Fin n) (pairA pairB : Fin P → Fin n)
    (toPair : Fin K → Fin n → Option (Fin P) × Fin 120 × Bool) : Prop :=
  ∀ (o : Fin K) (b : Fin n),
    match toPair o b with
    | (some pid, g, false) => act g (pairA pid) = orbReps o ∧ act g (pairB pid) = b
    | (some pid, g, true)  => act g (pairB pid) = orbReps o ∧ act g (pairA pid) = b
    | (none, g, false) => act g (orbReps o) = orbReps o ∧ act g b = b ∧ sgn g (orbReps o) * sgn g b = -1
    | (none, g, true)  => act g (orbReps o) = b ∧ act g b = orbReps o ∧ sgn g (orbReps o) * sgn g b = -1
private lemma sum_pair_orbits
    {n K P : Nat}
    (act : Fin 120 → Fin n → Fin n) (sgn : Fin 120 → Fin n → Int)
    (hact_bij : ∀ g : Fin 120, Function.Bijective (act g))
    (orbReps : Fin K → Fin n) (orbSz : Fin K → Nat)
    (toOrbRep : Fin n → Fin K × Fin 120)
    (htoOrb : ∀ a : Fin n, act (toOrbRep a).2 (orbReps (toOrbRep a).1) = a)
    (horbSz : ∀ o : Fin K, (Finset.univ.filter (fun a : Fin n => (toOrbRep a).1 = o)).card = orbSz o)
    (pairA pairB : Fin P → Fin n) (ordSize : Fin P → Nat)
    (toPair : Fin K → Fin n → Option (Fin P) × Fin 120 × Bool)
    (htoPair : ToPairProp act sgn orbReps pairA pairB toPair)
    (hordSz : ∀ pid : Fin P,
      (∑ x ∈ Finset.univ.filter (fun p : Fin K × Fin n => (toPair p.1 p.2).1 = some pid), orbSz x.1) = ordSize pid)
    (F : Fin n → Fin n → ℝ)
    (hF_symm : ∀ a b, F a b = F b a)
    (hcancel : ∀ a b, (∃ g, ((act g a = a ∧ act g b = b) ∨ (act g a = b ∧ act g b = a)) ∧ sgn g a * sgn g b = -1) → F a b = 0)
    (hF_strict : ∀ g a b, F (act g a) (act g b) = F a b) :
    ∑ a : Fin n, ∑ b : Fin n, F a b = ∑ pid : Fin P, (ordSize pid : ℝ) * F (pairA pid) (pairB pid) := by
  have step1 : ∑ a : Fin n, ∑ b : Fin n, F a b =
      ∑ o : Fin K, (orbSz o : ℝ) * ∑ b : Fin n, F (orbReps o) b := by
    have hrow : ∀ a : Fin n, ∑ b : Fin n, F a b = ∑ b : Fin n, F (orbReps (toOrbRep a).1) b := by
      intro a
      let g := (toOrbRep a).2
      have ha : a = act g (orbReps (toOrbRep a).1) := (htoOrb a).symm
      conv_lhs => rw [ha]
      let hbij := Equiv.ofBijective (act g) (hact_bij g)
      rw [← Equiv.sum_comp hbij (fun b => F (act g (orbReps (toOrbRep a).1)) b)]
      apply Finset.sum_congr rfl; intro b _
      exact hF_strict g (orbReps (toOrbRep a).1) b
    rw [Finset.sum_congr rfl fun a _ => hrow a]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : Fin n => (toOrbRep a).1)
      (t := (Finset.univ : Finset (Fin K))) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro o _
    have hcard : (Finset.univ.filter (fun a : Fin n => (toOrbRep a).1 = o)).card = orbSz o := horbSz o
    have hcongr : ∑ x ∈ Finset.univ.filter (fun a : Fin n => (toOrbRep a).1 = o),
        ∑ b : Fin n, F (orbReps (toOrbRep x).1) b =
        ∑ _x ∈ Finset.univ.filter (fun a : Fin n => (toOrbRep a).1 = o),
        ∑ b : Fin n, F (orbReps o) b := by
      apply Finset.sum_congr rfl; intro x hx; rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [step1]
  have step2 : ∑ o : Fin K, (orbSz o : ℝ) * ∑ b : Fin n, F (orbReps o) b =
      ∑ x : Fin K × Fin n, (orbSz x.1 : ℝ) * F (orbReps x.1) x.2 := by
    simp_rw [Finset.mul_sum]; rw [Fintype.sum_prod_type]
  rw [step2]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin K × Fin n => (toPair x.1 x.2).1)
    (t := (Finset.univ : Finset (Option (Fin P)))) (fun _ _ => Finset.mem_univ _)]
  rw [Fintype.sum_option]
  have hnone : ∑ x ∈ Finset.univ.filter (fun x : Fin K × Fin n => (toPair x.1 x.2).1 = none),
      (orbSz x.1 : ℝ) * F (orbReps x.1) x.2 = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hnx := (Finset.mem_filter.mp hx).2; have hspec := htoPair x.1 x.2
    cases hp : toPair x.1 x.2 with
    | mk opt gb =>
      cases gb with
      | mk g sw =>
        rw [hp] at hnx hspec; dsimp only at hnx; subst hnx
        cases sw
        · dsimp only at hspec; rw [hcancel (orbReps x.1) x.2 ⟨g, Or.inl ⟨hspec.1, hspec.2.1⟩, hspec.2.2⟩, mul_zero]
        · dsimp only at hspec; rw [hcancel (orbReps x.1) x.2 ⟨g, Or.inr ⟨hspec.1, hspec.2.1⟩, hspec.2.2⟩, mul_zero]
  rw [hnone, zero_add]
  apply Finset.sum_congr rfl; intro pid _
  have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin K × Fin n => (toPair x.1 x.2).1 = some pid),
      (orbSz x.1 : ℝ) * F (orbReps x.1) x.2 =
      ∑ x ∈ Finset.univ.filter (fun x : Fin K × Fin n => (toPair x.1 x.2).1 = some pid),
      (orbSz x.1 : ℝ) * F (pairA pid) (pairB pid) := by
    apply Finset.sum_congr rfl; intro x hx
    have hpx := (Finset.mem_filter.mp hx).2; have hspec := htoPair x.1 x.2
    cases hp : toPair x.1 x.2 with
    | mk opt gb =>
      cases gb with
      | mk g sw =>
        rw [hp] at hpx hspec; dsimp only at hpx; subst hpx
        cases sw
        · dsimp only at hspec; rw [← hspec.1, ← hspec.2, hF_strict g]
        · dsimp only at hspec; rw [← hspec.1, ← hspec.2, hF_strict g, hF_symm]
  rw [hcongr, ← Finset.sum_mul]; congr 1; exact_mod_cast hordSz pid
private lemma channel_sos_nonneg
    {n K P : Nat}
    (s : Spin) (keys : Fin n → BasisKey)
    (act : Fin 120 → Fin n → Fin n) (sgn : Fin 120 → Fin n → Int)
    (hact_key : ∀ g a, keys (act g a) = (permKeyWith (ihPerm g) (keys a)).1 ∧
                       sgn g a = (permKeyWith (ihPerm g) (keys a)).2)
    (hact_mul : ∀ g₁ g₂ a, act (ihMul g₁ g₂) a = act g₁ (act g₂ a))
    (hsgn_mul : ∀ g₁ g₂ a, sgn (ihMul g₁ g₂) a = sgn g₁ (act g₂ a) * sgn g₂ a)
    (hact_bij : ∀ g : Fin 120, Function.Bijective (act g))
    (orbReps : Fin K → Fin n) (orbSz : Fin K → Nat) (toOrbRep : Fin n → Fin K × Fin 120)
    (htoOrb : ∀ a : Fin n, act (toOrbRep a).2 (orbReps (toOrbRep a).1) = a)
    (horbSz : ∀ o : Fin K, (Finset.univ.filter (fun a : Fin n => (toOrbRep a).1 = o)).card = orbSz o)
    (pairA pairB : Fin P → Fin n) (ordSize : Fin P → Nat)
    (toPair : Fin K → Fin n → Option (Fin P) × Fin 120 × Bool)
    (htoPair : ToPairProp act sgn orbReps pairA pairB toPair)
    (hordSz : ∀ pid : Fin P,
      (∑ x ∈ Finset.univ.filter (fun p : Fin K × Fin n => (toPair p.1 p.2).1 = some pid), orbSz x.1) = ordSize pid)
    (H R : List (Fin 120)) (cosetMult : Nat) (hmult : H.length * 30 = 120 * cosetMult)
    (hHR_bij : ∀ (f : Fin 120 → ℝ),
      ∑ g : Fin 120, f g = (H.map fun h => (R.map fun r => f (ihMul h r)).sum).sum)
    (us : List (Fin n → Int))
    (hG_inv : ∀ h ∈ H, ∀ a b,
      (us.map fun u => u (act h a) * u (act h b)).sum =
      sgn h a * sgn h b * (us.map fun u => u a * u b).sum) :
    0 ≤ ∑ pid : Fin P, (ordSize pid : ℝ) * (cosetMult : ℝ) *
      (R.map fun r => ((sgn r (pairA pid) * sgn r (pairB pid) *
        (us.map fun u => u (act r (pairA pid)) * u (act r (pairB pid))).sum : Int) : ℝ)).sum *
      evalOrbPair s (keys (pairA pid)) (keys (pairB pid)) := by
  let G : Fin n → Fin n → Int := fun a b => (us.map fun u => u a * u b).sum
  have hsgn_sq : ∀ g a, sgn g a * sgn g a = 1 := fun g a => by
    rw [(hact_key g a).2]; exact permKeyWith_sgn_sq (ihPerm g) (keys a)
  have hG_symm : ∀ a b, G a b = G b a := fun a b => by
    dsimp only [G]; congr 1; apply List.map_congr_left; intro u _; ring
  have horb_perm : ∀ g a b, evalOrbPair s (keys (act g a)) (keys (act g b)) =
      ((sgn g a * sgn g b : Int) : ℝ) * evalOrbPair s (keys a) (keys b) := fun g a b => by
    rw [(hact_key g a).1, (hact_key g b).1, (hact_key g a).2, (hact_key g b).2]
    exact evalOrbPair_perm g s (keys a) (keys b)
  have hnn : 0 ≤ 30 * ∑ a : Fin n, ∑ b : Fin n, (G a b : ℝ) * evalOrbPair s (keys a) (keys b) :=
    mul_nonneg (by norm_num) (sos_list_nonneg s keys us)
  let avgG : Fin n → Fin n → ℝ := fun a b =>
    (1 / 4 : ℝ) * ∑ g : Fin 120, ((sgn g a * sgn g b * G (act g a) (act g b) : Int) : ℝ)
  have havg_eq : 30 * ∑ a : Fin n, ∑ b : Fin n, (G a b : ℝ) * evalOrbPair s (keys a) (keys b) =
      ∑ a : Fin n, ∑ b : Fin n, avgG a b * evalOrbPair s (keys a) (keys b) := by
    have hconst : ∀ g : Fin 120,
        ∑ a : Fin n, ∑ b : Fin n, (G a b : ℝ) * evalOrbPair s (keys a) (keys b) =
        ∑ a : Fin n, ∑ b : Fin n,
          ((sgn g a * sgn g b * G (act g a) (act g b) : Int) : ℝ) * evalOrbPair s (keys a) (keys b) := by
      intro g
      let e := Equiv.ofBijective (act g) (hact_bij g)
      rw [← Equiv.sum_comp e (fun a => ∑ b : Fin n, (G a b : ℝ) * evalOrbPair s (keys a) (keys b))]
      apply Finset.sum_congr rfl; intro a _
      rw [← Equiv.sum_comp e (fun b => (G (e a) b : ℝ) * evalOrbPair s (keys (e a)) (keys b))]
      apply Finset.sum_congr rfl; intro b _
      simp only [e, Equiv.ofBijective_apply, horb_perm g a b, Int.cast_mul]; ring
    have hsum120 : 30 * ∑ a : Fin n, ∑ b : Fin n, (G a b : ℝ) * evalOrbPair s (keys a) (keys b) =
        (1 / 4 : ℝ) * ∑ g : Fin 120, ∑ a : Fin n, ∑ b : Fin n,
          ((sgn g a * sgn g b * G (act g a) (act g b) : Int) : ℝ) * evalOrbPair s (keys a) (keys b) := by
      have h120 : (∑ _g : Fin 120, (∑ a : Fin n, ∑ b : Fin n, (G a b : ℝ) * evalOrbPair s (keys a) (keys b))) =
          (120 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (G a b : ℝ) * evalOrbPair s (keys a) (keys b) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      have h30 : (30 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, (G a b : ℝ) * evalOrbPair s (keys a) (keys b)) =
          (1 / 4 : ℝ) * ((120 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (G a b : ℝ) * evalOrbPair s (keys a) (keys b)) := by ring
      rw [h30, ← h120]
      congr 1; apply Finset.sum_congr rfl; intro g _; exact hconst g
    rw [hsum120, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    dsimp only [avgG]; rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro g _; ring
  have havg_coset : ∀ a b, avgG a b = (cosetMult : ℝ) *
      (R.map fun r => ((sgn r a * sgn r b * G (act r a) (act r b) : Int) : ℝ)).sum := by
    intro a b; dsimp only [avgG]
    rw [coset_average_sum act sgn hact_mul hsgn_mul hsgn_sq H R hHR_bij G hG_inv a b]
    have hmR : (H.length : ℝ) * 30 = 120 * (cosetMult : ℝ) := by exact_mod_cast hmult
    have h14 : (1 / 4 : ℝ) * (H.length : ℝ) = (cosetMult : ℝ) := by linarith
    rw [← mul_assoc, h14]
  let F : Fin n → Fin n → ℝ := fun a b => avgG a b * evalOrbPair s (keys a) (keys b)
  have hF_symm : ∀ a b, F a b = F b a := by
    intro a b; dsimp only [F, avgG]
    rw [evalOrbPair_symm]
    congr 2; apply Finset.sum_congr rfl; intro g _
    rw [hG_symm]; push_cast; ring
  have hF_strict : ∀ g a b, F (act g a) (act g b) = F a b := by
    intro g a b; dsimp only [F, avgG]
    rw [horb_perm g a b]
    have hsum_eq : ∑ h : Fin 120, ((sgn h (act g a) * sgn h (act g b) * G (act h (act g a)) (act h (act g b)) : Int) : ℝ) =
        ((sgn g a * sgn g b : Int) : ℝ) * ∑ h : Fin 120, ((sgn h a * sgn h b * G (act h a) (act h b) : Int) : ℝ) := by
      have hterm : ∀ h : Fin 120,
          ((sgn h (act g a) * sgn h (act g b) * G (act h (act g a)) (act h (act g b)) : Int) : ℝ) =
          ((sgn g a * sgn g b : Int) : ℝ) *
          ((sgn (ihMul h g) a * sgn (ihMul h g) b * G (act (ihMul h g) a) (act (ihMul h g) b) : Int) : ℝ) := by
        intro h
        rw [hact_mul, hact_mul, hsgn_mul, hsgn_mul]
        have ha := hsgn_sq g a; have hb := hsgn_sq g b
        have heq : sgn h (act g a) * sgn h (act g b) * G (act h (act g a)) (act h (act g b)) =
            (sgn g a * sgn g b) * ((sgn h (act g a) * sgn g a) * (sgn h (act g b) * sgn g b) *
            G (act h (act g a)) (act h (act g b))) := by
          calc _ = 1 * 1 * (sgn h (act g a) * sgn h (act g b) * G (act h (act g a)) (act h (act g b))) := by ring
            _ = (sgn g a * sgn g a) * (sgn g b * sgn g b) *
                (sgn h (act g a) * sgn h (act g b) * G (act h (act g a)) (act h (act g b))) := by rw [ha, hb]
            _ = _ := by ring
        exact_mod_cast heq
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.ofBijective (fun h => ihMul h g) (ihMul_right_bijective g))
        (fun x => ((sgn x a * sgn x b * G (act x a) (act x b) : Int) : ℝ))
    rw [hsum_eq]
    have hsq : ((sgn g a * sgn g b : Int) : ℝ) * ((sgn g a * sgn g b : Int) : ℝ) = 1 := by
      have : (sgn g a * sgn g b) * (sgn g a * sgn g b) = 1 := by
        calc _ = (sgn g a * sgn g a) * (sgn g b * sgn g b) := by ring
          _ = 1 * 1 := by rw [hsgn_sq g a, hsgn_sq g b]
          _ = 1 := one_mul 1
      exact_mod_cast this
    set sgR : ℝ := ((sgn g a * sgn g b : Int) : ℝ)
    set sumR : ℝ := ∑ h : Fin 120, ((sgn h a * sgn h b * G (act h a) (act h b) : Int) : ℝ)
    calc (1 / 4 : ℝ) * (sgR * sumR) * (sgR * evalOrbPair s (keys a) (keys b))
        = (sgR * sgR) * ((1 / 4 : ℝ) * sumR * evalOrbPair s (keys a) (keys b)) := by ring
      _ = 1 * ((1 / 4 : ℝ) * sumR * evalOrbPair s (keys a) (keys b)) := by rw [hsq]
      _ = (1 / 4 : ℝ) * sumR * evalOrbPair s (keys a) (keys b) := one_mul _
  have hcancel : ∀ a b,
      (∃ g, ((act g a = a ∧ act g b = b) ∨ (act g a = b ∧ act g b = a)) ∧ sgn g a * sgn g b = -1) → F a b = 0 := by
    rintro a b ⟨g, hfix, hneg⟩
    dsimp only [F]
    have horb0 : evalOrbPair s (keys a) (keys b) = 0 := by
      have hp := horb_perm g a b
      rw [hneg] at hp
      rcases hfix with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb] at hp; norm_num at hp; linarith
      · rw [ha, hb, evalOrbPair_symm] at hp; norm_num at hp; linarith
    rw [horb0, mul_zero]
  rw [havg_eq] at hnn
  have hpo := sum_pair_orbits act sgn hact_bij orbReps orbSz toOrbRep htoOrb horbSz
    pairA pairB ordSize toPair htoPair hordSz F hF_symm hcancel hF_strict
  rw [hpo] at hnn
  have hrew : ∀ pid : Fin P, (ordSize pid : ℝ) * F (pairA pid) (pairB pid) =
      (ordSize pid : ℝ) * (cosetMult : ℝ) *
      (R.map fun r => ((sgn r (pairA pid) * sgn r (pairB pid) * G (act r (pairA pid)) (act r (pairB pid)) : Int) : ℝ)).sum *
      evalOrbPair s (keys (pairA pid)) (keys (pairB pid)) := by
    intro pid; dsimp only [F]; rw [havg_coset]; ring
  simp_rw [hrew] at hnn
  exact hnn
private def forceNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.casesOn (motive := fun _ => α) x (k 0) (fun n => k (Nat.succ n))
private lemma forceNat_eq {α : Type} (x : Nat) (k : Nat → α) : forceNat x k = k x := by
  cases x <;> rfl
private noncomputable def sumRange (f : Nat → Nat) (d s : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun s => forceNat s f)
    (fun d ih s => Nat.add (ih s) (ih (Nat.add s (Nat.pow 2 d)))) d s
private lemma sumRange_zero (f : Nat → Nat) (s : Nat) : sumRange f 0 s = f s := forceNat_eq s f
private lemma sumRange_succ (f : Nat → Nat) (d s : Nat) :
    sumRange f (d + 1) s = sumRange f d s + sumRange f d (s + 2 ^ d) := rfl
private lemma sumRange_eq_finset (f : Nat → Nat) : ∀ d s,
    sumRange f d s = ∑ k ∈ Finset.range (2 ^ d), f (s + k) := by
  intro d; induction d with
  | zero => intro s; simp [sumRange_zero]
  | succ d ih =>
    intro s; simp only [sumRange_succ, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [hpow, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro k _; congr 1; omega
private lemma sumRange_fin {n : Nat} (d : Nat) (hd : n ≤ 2 ^ d) (g : Fin n → Nat) :
    sumRange (fun k => if hk : k < n then g ⟨k, hk⟩ else 0) d 0 = ∑ x : Fin n, g x := by
  rw [sumRange_eq_finset]
  simp only [Nat.zero_add]
  have hsub : Finset.range n ⊆ Finset.range (2 ^ d) := Finset.range_mono hd
  rw [← Finset.sum_subset hsub (fun k _ hk => by
    have hlt : ¬ k < n := fun h => hk (Finset.mem_range.mpr h)
    simp [hlt])]
  rw [← Fin.sum_univ_eq_sum_range (fun k => if hk : k < n then g ⟨k, hk⟩ else 0)]
  apply Finset.sum_congr rfl; intro x _; simp [x.isLt]
private lemma hist_eq_of_pack {ι : Type*} [Fintype ι] {P : Nat} (hP : P < 2048)
    (f : ι → Option (Fin P)) (w : ι → Nat) (expected : Fin P → Nat)
    (hw : (∑ x : ι, w x) < B144) (hexp : ∀ p : Fin P, expected p < B144)
    (heq : (∑ x : ι, match f x with | none => 0 | some p => w x * powB144 p.val) =
           ∑ p : Fin P, expected p * powB144 p.val) :
    ∀ p : Fin P, (∑ x ∈ Finset.univ.filter (fun x => f x = some p), w x) = expected p := by
  have hlhs : (∑ x : ι, match f x with | none => 0 | some p => w x * powB144 p.val) =
      ∑ p : Fin P, (∑ x ∈ Finset.univ.filter (fun x => f x = some p), w x) * B144 ^ p.val := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (Finset.univ : Finset (Option (Fin P))))
      (fun _ _ => Finset.mem_univ _)]
    rw [Fintype.sum_option]
    have hnone : ∑ x ∈ Finset.univ.filter (fun x => f x = none),
        (match f x with | none => 0 | some p => w x * powB144 p.val) = 0 := by
      apply Finset.sum_eq_zero; intro x hx; rw [(Finset.mem_filter.mp hx).2]
    rw [hnone, zero_add]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x hx
    rw [(Finset.mem_filter.mp hx).2]; dsimp only
    rw [powB144_eq p.val (Nat.lt_trans p.isLt hP)]
  have hrhs : (∑ p : Fin P, expected p * powB144 p.val) =
      ∑ p : Fin P, expected p * B144 ^ p.val := by
    apply Finset.sum_congr rfl; intro p _; rw [powB144_eq p.val (Nat.lt_trans p.isLt hP)]
  rw [hlhs, hrhs] at heq
  let lhsF : Nat → Nat := fun k => if hk : k < P then
    ∑ x ∈ Finset.univ.filter (fun x => f x = some ⟨k, hk⟩), w x else 0
  let rhsF : Nat → Nat := fun k => if hk : k < P then expected ⟨k, hk⟩ else 0
  have hlhs_r : ∑ p : Fin P, (∑ x ∈ Finset.univ.filter (fun x => f x = some p), w x) * B144 ^ p.val =
      ∑ k ∈ Finset.range P, lhsF k * B144 ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => lhsF k * B144 ^ k)]
    apply Finset.sum_congr rfl; intro p _; simp [lhsF, p.isLt]
  have hrhs_r : ∑ p : Fin P, expected p * B144 ^ p.val =
      ∑ k ∈ Finset.range P, rhsF k * B144 ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => rhsF k * B144 ^ k)]
    apply Finset.sum_congr rfl; intro p _; simp [rhsF, p.isLt]
  rw [hlhs_r, hrhs_r] at heq
  have hlhs_lt : ∀ k < P, lhsF k < B144 := by
    intro k hk; simp only [lhsF, hk, dite_true]
    exact Nat.lt_of_le_of_lt (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hw
  have hrhs_lt : ∀ k < P, rhsF k < B144 := by
    intro k hk; simp only [rhsF, hk, dite_true]; exact hexp ⟨k, hk⟩
  have hu1 := (slot_sum_unique B144 B144_pos P lhsF hlhs_lt).2
  have hu2 := (slot_sum_unique B144 B144_pos P rhsF hrhs_lt).2
  intro p
  have hs1 := hu1 p.val p.isLt
  have hs2 := hu2 p.val p.isLt
  rw [heq] at hs1
  have hEq : lhsF p.val = rhsF p.val := hs1.symm.trans hs2
  simpa only [lhsF, rhsF, p.isLt, dite_true] using hEq
private structure ChannelData where
  hGens     : Fin 3 → Fin 120
  hChi      : Fin 3 → Int
  hWords    : List (List (Fin 3))
  cosets    : List (Fin 120)
  cosetMult : Nat
private def evalHWord (gens : Fin 3 → Fin 120) : List (Fin 3) → Fin 120
  | [] => 0
  | k :: rest => ihMul (gens k) (evalHWord gens rest)
private def evalHChi (chi : Fin 3 → Int) : List (Fin 3) → Int
  | [] => 1
  | k :: rest => chi k * evalHChi chi rest
private def chH (c : ChannelData) : List (Fin 120) := c.hWords.map (evalHWord c.hGens)
private def checkHRBij (H R : List (Fin 120)) : Bool :=
  let flat := H.flatMap fun h => R.map fun r => ihMul h r
  (flat.length == 120) &&
  allRange (fun k => if hk : k < 120 then flat.any (· == ⟨k, hk⟩) else true) 7 0
private lemma checkHRBij_sound (H R : List (Fin 120)) (hchk : checkHRBij H R = true) :
    ∀ (f : Fin 120 → ℝ),
      ∑ g : Fin 120, f g = (H.map fun h => (R.map fun r => f (ihMul h r)).sum).sum := by
  unfold checkHRBij at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  set flat := H.flatMap fun h => R.map fun r => ihMul h r
  have hlen : flat.length = 120 := hchk.1
  have hmem : ∀ g : Fin 120, g ∈ flat := by
    intro g
    have h1 := allRange_sound _ 7 0 hchk.2 g.val (Nat.zero_le _) (by have := g.isLt; norm_num; omega)
    simp only [g.isLt, dite_true, List.any_eq_true, beq_iff_eq] at h1
    rcases h1 with ⟨x, hx, rfl⟩; exact hx
  have hfs : flat.toFinset = Finset.univ :=
    Finset.Subset.antisymm (Finset.subset_univ _) (fun g _ => List.mem_toFinset.mpr (hmem g))
  have hcard : flat.dedup.length = flat.length := by
    have h1 : flat.toFinset.card = 120 := by rw [hfs, Finset.card_univ, Fintype.card_fin]
    rw [List.card_toFinset] at h1; omega
  have hnodup : flat.Nodup := by
    have heq : flat.dedup = flat := (List.dedup_sublist flat).eq_of_length hcard
    rw [← heq]; exact List.nodup_dedup flat
  intro f
  rw [← hfs, List.sum_toFinset f hnodup]
  dsimp only [flat]
  clear hchk hlen hmem hfs hcard hnodup flat
  induction H with
  | nil => simp
  | cons h rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def, ih]
private lemma evalHChi_sq (chi : Fin 3 → Int) (hsq : ∀ k, chi k * chi k = 1) :
    ∀ w : List (Fin 3), evalHChi chi w * evalHChi chi w = 1 := by
  intro w; induction w with
  | nil => simp [evalHChi]
  | cons k rest ih =>
    simp only [evalHChi]
    calc (chi k * evalHChi chi rest) * (chi k * evalHChi chi rest)
        = (chi k * chi k) * (evalHChi chi rest * evalHChi chi rest) := by ring
      _ = 1 * 1 := by rw [hsq k, ih]
      _ = 1 := one_mul 1
private lemma act_closure_of_gens {n : Nat}
    (keys : Fin n → BasisKey) (keyToIdx : BasisKey → Nat)
    (hkey_id : ∀ a : Fin n, (permKeyWith (ihPerm 0) (keys a)).1 = keys a)
    (hkey_inv : ∀ a : Fin n, keyToIdx (keys a) = a.val)
    (hgen : ∀ (k : Fin 3) (a : Fin n),
      let pk := (permKeyWith (ihPerm (ihGen k)) (keys a)).1
      ∃ hlt : keyToIdx pk < n, keys ⟨keyToIdx pk, hlt⟩ = pk) :
    let act : Fin 120 → Fin n → Fin n := fun g a =>
      let idx := keyToIdx (permKeyWith (ihPerm g) (keys a)).1
      if h : idx < n then ⟨idx, h⟩ else a
    let sgn : Fin 120 → Fin n → Int := fun g a => (permKeyWith (ihPerm g) (keys a)).2
    (∀ g a, keys (act g a) = (permKeyWith (ihPerm g) (keys a)).1 ∧
            sgn g a = (permKeyWith (ihPerm g) (keys a)).2) ∧
    (∀ g₁ g₂ a, act (ihMul g₁ g₂) a = act g₁ (act g₂ a)) ∧
    (∀ g₁ g₂ a, sgn (ihMul g₁ g₂) a = sgn g₁ (act g₂ a) * sgn g₂ a) ∧
    (∀ g, Function.Bijective (act g)) ∧
    (∀ a, act 0 a = a) ∧
    (∀ a, (permKeyWith (ihPerm 0) (keys a)).2 = 1 → sgn 0 a = 1) := by
  intro act sgn
  have hword : ∀ (w : List (Fin 3)) (a : Fin n),
      let pk := (permKeyWith (ihPerm (evalWord w)) (keys a)).1
      ∃ hlt : keyToIdx pk < n, keys ⟨keyToIdx pk, hlt⟩ = pk := by
    intro w; induction w with
    | nil =>
      intro a; dsimp only [evalWord]; rw [hkey_id a, hkey_inv a]; exact ⟨a.isLt, rfl⟩
    | cons k rest ih =>
      intro a
      obtain ⟨hlt1, hk1⟩ := ih a
      set b : Fin n := ⟨keyToIdx (permKeyWith (ihPerm (evalWord rest)) (keys a)).1, hlt1⟩
      have hcomp : (permKeyWith (ihPerm (evalWord (k :: rest))) (keys a)).1 =
          (permKeyWith (ihPerm (ihGen k)) (keys b)).1 := by
        have hp : ihPerm (evalWord (k :: rest)) = fun v => ihPerm (ihGen k) (ihPerm (evalWord rest) v) := by
          funext v; exact ihPerm_mul (ihGen k) (evalWord rest) v
        rw [hp, ← (permKeyWith_comp (ihPerm (ihGen k)) (ihPerm (evalWord rest)) (keys a)
          (fun u v huv heq => huv ((ihPerm_bijective (ihGen k)).injective heq))).1, hk1]
      dsimp only; rw [hcomp]; exact hgen k b
  have hact_key : ∀ g a, keys (act g a) = (permKeyWith (ihPerm g) (keys a)).1 ∧
      sgn g a = (permKeyWith (ihPerm g) (keys a)).2 := by
    intro g a; refine ⟨?_, rfl⟩
    have hw := hword (ihWord g) a; rw [ihWord_eq g] at hw
    obtain ⟨hlt, hk⟩ := hw
    dsimp only [act]; rw [dif_pos hlt]; exact hk
  have hact_id : ∀ a, act 0 a = a := by
    intro a; dsimp only [act]; rw [hkey_id a, hkey_inv a, dif_pos a.isLt]
  have hact_mul : ∀ g₁ g₂ a, act (ihMul g₁ g₂) a = act g₁ (act g₂ a) := by
    intro g₁ g₂ a
    have hinj : Function.Injective keys := by
      intro x y hxy; apply Fin.ext; rw [← hkey_inv x, ← hkey_inv y, hxy]
    apply hinj
    rw [(hact_key (ihMul g₁ g₂) a).1, (hact_key g₁ (act g₂ a)).1, (hact_key g₂ a).1]
    have hp : ihPerm (ihMul g₁ g₂) = fun v => ihPerm g₁ (ihPerm g₂ v) := by
      funext v; exact ihPerm_mul g₁ g₂ v
    rw [hp]
    exact ((permKeyWith_comp (ihPerm g₁) (ihPerm g₂) (keys a)
      (fun u v huv heq => huv ((ihPerm_bijective g₁).injective heq))).1).symm
  have hsgn_mul : ∀ g₁ g₂ a, sgn (ihMul g₁ g₂) a = sgn g₁ (act g₂ a) * sgn g₂ a := by
    intro g₁ g₂ a
    dsimp only [sgn]; rw [(hact_key g₂ a).1]
    have hp : ihPerm (ihMul g₁ g₂) = fun v => ihPerm g₁ (ihPerm g₂ v) := by
      funext v; exact ihPerm_mul g₁ g₂ v
    rw [hp]
    exact ((permKeyWith_comp (ihPerm g₁) (ihPerm g₂) (keys a)
      (fun u v huv heq => huv ((ihPerm_bijective g₁).injective heq))).2).symm
  have hact_bij : ∀ g, Function.Bijective (act g) := by
    intro g
    refine Function.bijective_iff_has_inverse.mpr ⟨act (ihInv g), ?_, ?_⟩
    · intro a; rw [← hact_mul, ihCode_inv_left, hact_id]
    · intro a; rw [← hact_mul, ihCode_inv_right, hact_id]
  exact ⟨hact_key, hact_mul, hsgn_mul, hact_bij, hact_id, fun a h => h⟩
private def liftW {n : Nat} (rm : Fin n → Option (Nat × Int)) (w : List Nat) : Fin n → Int :=
  fun a => match rm a with | none => 0 | some (j, sa) => sa * unzz (w.getD j 0)
private lemma rowMap_equiv_word {n : Nat}
    (act : Fin 120 → Fin n → Fin n) (sgn : Fin 120 → Fin n → Int)
    (hact_id : ∀ a, act 0 a = a) (hsgn_id : ∀ a, sgn 0 a = 1)
    (hact_mul : ∀ g₁ g₂ a, act (ihMul g₁ g₂) a = act g₁ (act g₂ a))
    (hsgn_mul : ∀ g₁ g₂ a, sgn (ihMul g₁ g₂) a = sgn g₁ (act g₂ a) * sgn g₂ a)
    (ch : ChannelData) (rm : Fin n → Option (Nat × Int))
    (hgen : ∀ (k : Fin 3) (a : Fin n),
      rm (act (ch.hGens k) a) = (rm a).map fun p => (p.1, ch.hChi k * sgn (ch.hGens k) a * p.2)) :
    ∀ (w : List (Fin 3)) (a : Fin n),
      rm (act (evalHWord ch.hGens w) a) =
        (rm a).map fun p => (p.1, evalHChi ch.hChi w * sgn (evalHWord ch.hGens w) a * p.2) := by
  intro w; induction w with
  | nil =>
    intro a; simp only [evalHWord, evalHChi, hact_id, hsgn_id, one_mul]
    cases rm a <;> simp
  | cons k rest ih =>
    intro a
    simp only [evalHWord, evalHChi, hact_mul, hsgn_mul, hgen, ih]
    cases rm a with
    | none => simp
    | some p => simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]; ring
private lemma liftW_G_inv {n : Nat}
    (act : Fin 120 → Fin n → Fin n) (sgn : Fin 120 → Fin n → Int)
    (hact_id : ∀ a, act 0 a = a) (hsgn_id : ∀ a, sgn 0 a = 1)
    (hact_mul : ∀ g₁ g₂ a, act (ihMul g₁ g₂) a = act g₁ (act g₂ a))
    (hsgn_mul : ∀ g₁ g₂ a, sgn (ihMul g₁ g₂) a = sgn g₁ (act g₂ a) * sgn g₂ a)
    (ch : ChannelData) (hchi_sq : ∀ k, ch.hChi k * ch.hChi k = 1)
    (rm : Fin n → Option (Nat × Int))
    (hgen : ∀ (k : Fin 3) (a : Fin n),
      rm (act (ch.hGens k) a) = (rm a).map fun p => (p.1, ch.hChi k * sgn (ch.hGens k) a * p.2))
    (sqs : List (List Nat)) :
    let us := sqs.map (liftW rm)
    ∀ h ∈ chH ch, ∀ a b,
      (us.map fun u => u (act h a) * u (act h b)).sum =
      sgn h a * sgn h b * (us.map fun u => u a * u b).sum := by
  intro us h hh a b
  unfold chH at hh
  obtain ⟨word, _, rfl⟩ := List.mem_map.mp hh
  have heqA := rowMap_equiv_word act sgn hact_id hsgn_id hact_mul hsgn_mul ch rm hgen word a
  have heqB := rowMap_equiv_word act sgn hact_id hsgn_id hact_mul hsgn_mul ch rm hgen word b
  have hcsq := evalHChi_sq ch.hChi hchi_sq word
  have hsingle : ∀ w : List Nat,
      liftW rm w (act (evalHWord ch.hGens word) a) * liftW rm w (act (evalHWord ch.hGens word) b) =
      sgn (evalHWord ch.hGens word) a * sgn (evalHWord ch.hGens word) b * (liftW rm w a * liftW rm w b) := by
    intro w; unfold liftW; rw [heqA, heqB]
    cases rm a with
    | none => simp
    | some pa =>
      cases rm b with
      | none => simp
      | some pb =>
        simp only [Option.map_some]
        calc (evalHChi ch.hChi word * sgn (evalHWord ch.hGens word) a * pa.2 * unzz (w.getD pa.1 0)) *
             (evalHChi ch.hChi word * sgn (evalHWord ch.hGens word) b * pb.2 * unzz (w.getD pb.1 0))
            = (evalHChi ch.hChi word * evalHChi ch.hChi word) *
              (sgn (evalHWord ch.hGens word) a * sgn (evalHWord ch.hGens word) b *
               (pa.2 * unzz (w.getD pa.1 0) * (pb.2 * unzz (w.getD pb.1 0)))) := by ring
          _ = 1 * _ := by rw [hcsq]
          _ = _ := one_mul _
  dsimp only [us]; rw [List.map_map, List.map_map]
  have hmul : ∀ (c : Int) (l : List (List Nat)) (f : List Nat → Int),
      c * (l.map f).sum = (l.map fun x => c * f x).sum := by
    intro c l f; induction l with | nil => simp | cons hd tl ih => simp [mul_add, ih]
  rw [hmul]; congr 1; apply List.map_congr_left; intro w _; exact hsingle w
private def strictMap {β : Type} (f : β → Nat) : List β → List Nat
  | [] => []
  | b :: bs => forceNat (f b) fun x =>
    match strictMap f bs with
    | [] => [x]
    | y :: ys => x :: y :: ys
private lemma strictMap_eq {β : Type} (f : β → Nat) (l : List β) : strictMap f l = l.map f := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [strictMap, forceNat_eq, ih]; cases bs <;> rfl
private def encE (sg : Int) : Option (Nat × Int) → Nat
  | none => 0
  | some (j, sa) => if sg * sa == 1 then 2 * j + 2 else 2 * j + 3
private noncomputable def tabOf {n : Nat} (dN : Nat) (act : Fin 120 → Fin n → Fin n) (sgn : Fin 120 → Fin n → Int)
    (rm : Fin n → Option (Nat × Int)) (r : Fin 120) : Nat :=
  sumRange (fun k => if hk : k < n then encE (sgn r ⟨k, hk⟩) (rm (act r ⟨k, hk⟩)) * Nat.pow 256 k else 0) dN 0
private lemma tabOf_get {n : Nat} (dN : Nat) (hdN : n ≤ 2 ^ dN)
    (act : Fin 120 → Fin n → Fin n) (sgn : Fin 120 → Fin n → Int)
    (rm : Fin n → Option (Nat × Int)) (r : Fin 120)
    (hbd : ∀ a, encE (sgn r a) (rm (act r a)) < 256) (a : Fin n) :
    tabOf dN act sgn rm r / 256 ^ a.val % 256 = encE (sgn r a) (rm (act r a)) := by
  have h1 : tabOf dN act sgn rm r = ∑ k ∈ Finset.range n,
      (if hk : k < n then encE (sgn r ⟨k, hk⟩) (rm (act r ⟨k, hk⟩)) else 0) * 256 ^ k := by
    unfold tabOf
    rw [sumRange_fin dN hdN (fun x : Fin n => encE (sgn r x) (rm (act r x)) * Nat.pow 256 x.val),
      ← Fin.sum_univ_eq_sum_range (fun k => (if hk : k < n then encE (sgn r ⟨k, hk⟩) (rm (act r ⟨k, hk⟩)) else 0) * 256 ^ k)]
    apply Finset.sum_congr rfl; intro x _; rw [dif_pos x.isLt]; rfl
  have h2 := (slot_sum_unique 256 (by decide) n
    (fun k => if hk : k < n then encE (sgn r ⟨k, hk⟩) (rm (act r ⟨k, hk⟩)) else 0)
    (fun k hk => by simpa [hk] using hbd ⟨k, hk⟩)).2 a.val a.isLt
  rw [← h1] at h2
  simpa [slot, a.isLt] using h2
private noncomputable def evalCos (m gp gn a b : Nat) (l : List Nat) (p n : Nat) : Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat × Nat) (fun p n => (p, n))
    (fun T _ ih p n =>
      forceNat (Nat.mod (Nat.div T (Nat.pow 256 a)) 256) fun x =>
      cond (Nat.beq x 0) (ih p n) <|
      forceNat (Nat.mod (Nat.div T (Nat.pow 256 b)) 256) fun y =>
      cond (Nat.beq y 0) (ih p n) <|
      forceNat (Nat.pow 2 (Nat.mul 80 (Nat.add (Nat.mul (Nat.pred (Nat.div x 2)) m) (Nat.pred (Nat.div y 2))))) fun q =>
      cond (Nat.beq (Nat.mod (Nat.add x y) 2) 0)
        (forceNat (Nat.add p (Nat.mod (Nat.div gp q) BG)) fun p' =>
          forceNat (Nat.add n (Nat.mod (Nat.div gn q) BG)) fun n' => ih p' n')
        (forceNat (Nat.add p (Nat.mod (Nat.div gn q) BG)) fun p' =>
          forceNat (Nat.add n (Nat.mod (Nat.div gp q) BG)) fun n' => ih p' n')) l p n
private lemma evalCos_cons (m gp gn a b T : Nat) (Ts : List Nat) (p n : Nat) :
    evalCos m gp gn a b (T :: Ts) p n =
    if Nat.beq ((T / 256 ^ a % 256) * (T / 256 ^ b % 256)) 0 then evalCos m gp gn a b Ts p n
    else if Nat.beq (((T / 256 ^ a % 256) + (T / 256 ^ b % 256)) % 2) 0 then
      evalCos m gp gn a b Ts
        (p + gp / powBG (((T / 256 ^ a % 256) / 2 - 1) * m + ((T / 256 ^ b % 256) / 2 - 1)) % BG)
        (n + gn / powBG (((T / 256 ^ a % 256) / 2 - 1) * m + ((T / 256 ^ b % 256) / 2 - 1)) % BG)
    else
      evalCos m gp gn a b Ts
        (p + gn / powBG (((T / 256 ^ a % 256) / 2 - 1) * m + ((T / 256 ^ b % 256) / 2 - 1)) % BG)
        (n + gp / powBG (((T / 256 ^ a % 256) / 2 - 1) * m + ((T / 256 ^ b % 256) / 2 - 1)) % BG) := by
  have h : evalCos m gp gn a b (T :: Ts) p n =
      forceNat (T / 256 ^ a % 256) fun x =>
      cond (Nat.beq x 0) (evalCos m gp gn a b Ts p n) <|
      forceNat (T / 256 ^ b % 256) fun y =>
      cond (Nat.beq y 0) (evalCos m gp gn a b Ts p n) <|
      forceNat (powBG ((x / 2 - 1) * m + (y / 2 - 1))) fun q =>
      cond (Nat.beq ((x + y) % 2) 0)
        (forceNat (p + gp / q % BG) fun p' => forceNat (n + gn / q % BG) fun n' => evalCos m gp gn a b Ts p' n')
        (forceNat (p + gn / q % BG) fun p' => forceNat (n + gp / q % BG) fun n' => evalCos m gp gn a b Ts p' n') := rfl
  rw [h]; simp only [forceNat_eq]
  generalize T / 256 ^ a % 256 = x
  generalize T / 256 ^ b % 256 = y
  rcases x with _ | x
  · simp only [Nat.zero_mul, Nat.beq_refl, cond_true, if_true]
  rcases y with _ | y
  · simp only [Nat.mul_zero, Nat.beq_refl, show Nat.beq (x + 1) 0 = false from rfl, cond_true, cond_false, if_true]
  have h1 : Nat.beq ((x + 1) * (y + 1)) 0 = false := rfl
  have h2 : Nat.beq (x + 1) 0 = false := rfl
  have h3 : Nat.beq (y + 1) 0 = false := rfl
  rw [h1, h2, h3]
  cases Nat.beq ((x + 1 + (y + 1)) % 2) 0 <;> rfl
private lemma encE_cases (sg sa : Int) (j : Nat) (hsg : sg = 1 ∨ sg = -1) (hsa : sa = 1 ∨ sa = -1) :
    (encE sg (some (j, sa)) = 2 * j + 2 ∧ sg * sa = 1) ∨
    (encE sg (some (j, sa)) = 2 * j + 3 ∧ sg * sa = -1) := by
  rcases hsg with rfl | rfl <;> rcases hsa with rfl | rfl <;> simp [encE]
private lemma evalCos_sound {n m : Nat} (dN : Nat) (hdN : n ≤ 2 ^ dN) (hm : m < 64)
    (act : Fin 120 → Fin n → Fin n) (sgn : Fin 120 → Fin n → Int)
    (hsgn : ∀ g a, sgn g a = 1 ∨ sgn g a = -1)
    (rm : Fin n → Option (Nat × Int)) (hrm : ∀ a : Fin n, ∀ p, rm a = some p → p.1 < m ∧ (p.2 = 1 ∨ p.2 = -1))
    (gp gn : Nat) (G : Nat → Nat → Int)
    (hG : ∀ i < m, ∀ j < m, ((slot BG gp (i * m + j) : Nat) : Int) - ((slot BG gn (i * m + j) : Nat) : Int) = G i j)
    (a b : Fin n) : ∀ (R : List (Fin 120)) (p q : Nat),
    (((evalCos m gp gn a.val b.val (R.map (tabOf dN act sgn rm)) p q).1 : Nat) : Int) -
      ((evalCos m gp gn a.val b.val (R.map (tabOf dN act sgn rm)) p q).2 : Nat) = (p : Int) - (q : Int) +
      (R.map fun r => sgn r a * sgn r b *
        match rm (act r a), rm (act r b) with
        | some (ja, sa), some (jb, sb) => sa * sb * G ja jb
        | _, _ => 0).sum := by
  have hbd : ∀ r x, encE (sgn r x) (rm (act r x)) < 256 := by
    intro r x
    cases h : rm (act r x) with
    | none => simp [encE]
    | some v =>
      obtain ⟨j, sa⟩ := v
      obtain ⟨hj, hs⟩ := hrm _ _ h
      dsimp only at hj hs
      rcases encE_cases (sgn r x) sa j (hsgn r x) hs with h' | h' <;> rw [h'.1] <;> omega
  have hq : ∀ i < m, ∀ j < m, powBG (i * m + j) = BG ^ (i * m + j) := by
    intro i _ j _; rw [BG_two, ← pow_mul]; rfl
  intro R; induction R with
  | nil => intro p q; simp [show ∀ x y : Nat, evalCos m gp gn a.val b.val [] x y = (x, y) from fun _ _ => rfl]
  | cons r rest ih =>
    intro p q
    rw [List.map_cons, List.map_cons, List.sum_cons]
    rw [evalCos_cons]
    rw [tabOf_get dN hdN act sgn rm r (hbd r) a, tabOf_get dN hdN act sgn rm r (hbd r) b]
    cases h1 : rm (act r a) with
    | none => simp only [encE, Nat.zero_mul, Nat.beq_refl, if_true]; rw [ih]; simp
    | some pa =>
      cases h2 : rm (act r b) with
      | none => simp only [encE, Nat.mul_zero, Nat.beq_refl, if_true]; rw [ih]; simp
      | some pb =>
        obtain ⟨ja, sa⟩ := pa; obtain ⟨jb, sb⟩ := pb
        obtain ⟨hja, hsa⟩ := hrm _ _ h1; obtain ⟨hjb, hsb⟩ := hrm _ _ h2
        dsimp only at hja hsa hjb hsb ⊢
        have hg := hG ja hja jb hjb
        have hqq := hq ja hja jb hjb
        have hd2 : ∀ x : Nat, (2 * x + 2) / 2 - 1 = x := fun x => by omega
        have hd3 : ∀ x : Nat, (2 * x + 3) / 2 - 1 = x := fun x => by omega
        have hne : ∀ x y : Nat, Nat.beq ((x + 1) * (y + 1)) 0 = false := fun x y => rfl
        have hev : ∀ x : Nat, x % 2 = 0 → Nat.beq (x % 2) 0 = true := fun x h => by rw [h]; rfl
        have hod : ∀ x : Nat, x % 2 = 1 → Nat.beq (x % 2) 0 = false := fun x h => by rw [h]; rfl
        have key : ∀ (e : Int), e = sgn r a * sa * (sgn r b * sb) →
            sgn r a * sgn r b * (sa * sb * G ja jb) = e * G ja jb := by intro e he; rw [he]; ring
        rcases encE_cases (sgn r a) sa ja (hsgn r a) hsa with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;>
        rcases encE_cases (sgn r b) sb jb (hsgn r b) hsb with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
        rw [e1, e2, key _ (by rw [s1, s2]), hne, if_neg (by decide)] <;>
        simp only [hd2, hd3, hqq]
        · rw [hev _ (by omega), if_pos rfl, ih]; push_cast; unfold slot at hg; push_cast at hg; linarith
        · rw [hod _ (by omega), if_neg (by decide), ih]; push_cast; unfold slot at hg; push_cast at hg; linarith
        · rw [hod _ (by omega), if_neg (by decide), ih]; push_cast; unfold slot at hg; push_cast at hg; linarith
        · rw [hev _ (by omega), if_pos rfl, ih]; push_cast; unfold slot at hg; push_cast at hg; linarith
private structure ChTab where
  cm : Nat
  m  : Nat
  gp : Nat
  gn : Nat
  ts : List Nat
private def evalTabs (a b : Nat) : List ChTab → Int
  | [] => 0
  | t :: rest =>
    let r := evalCos t.m t.gp t.gn a b t.ts 0 0
    (t.cm : Int) * ((r.1 : Int) - (r.2 : Int)) + evalTabs a b rest
private def addScaledPack (c : Int) (pp pn bd accP accN accBd : Nat) : Nat × Nat × Nat :=
  if c == 0 then (accP, accN, accBd)
  else match c with
    | .ofNat k => (accP + k * pp, accN + k * pn, accBd + k * bd)
    | .negSucc k => let a := k + 1; (accP + a * pn, accN + a * pp, accBd + a * bd)
private lemma addScaledPack_bd_le (c : Int) (pp pn bd accP accN accBd : Nat) :
    accBd ≤ (addScaledPack c pp pn bd accP accN accBd).2.2 := by
  unfold addScaledPack; split_ifs
  · exact le_refl _
  · cases c <;> dsimp only <;> omega
private lemma addScaledPack_sound (canonMons : Nat → Mon) (s : Spin)
    (c : Int) {pp pn bd accP accN accBd : Nat}
    (hacc : PackBounded accP accN accBd) (hp : PackBounded pp pn bd)
    (hlt : (addScaledPack c pp pn bd accP accN accBd).2.2 < B144) :
    let res := addScaledPack c pp pn bd accP accN accBd
    PackBounded res.1 res.2.1 res.2.2 ∧
    (evalPack canonMons s res.1 - evalPack canonMons s res.2.1) =
      (evalPack canonMons s accP - evalPack canonMons s accN) +
      (c : ℝ) * (evalPack canonMons s pp - evalPack canonMons s pn) := by
  unfold addScaledPack at hlt ⊢
  by_cases hc0 : (c == 0) = true
  · rw [if_pos hc0]; simp only [beq_iff_eq] at hc0; subst hc0; exact ⟨hacc, by simp⟩
  · rw [if_neg hc0] at hlt ⊢
    cases c with
    | ofNat k =>
      dsimp only at hlt ⊢
      have hkbd : k * bd < B144 := by omega
      obtain ⟨hm_pb, hm_ev⟩ := packBounded_mul canonMons s hp hkbd
      obtain ⟨ha_pb, ha_ev⟩ := packBounded_add canonMons s hacc hm_pb hlt
      refine ⟨ha_pb, ?_⟩
      rw [ha_ev, hm_ev]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    | negSucc k =>
      dsimp only at hlt ⊢
      have hkbd : (k + 1) * bd < B144 := by omega
      obtain ⟨hm_pb, hm_ev⟩ := packBounded_mul canonMons s (packBounded_swap hp) hkbd
      obtain ⟨ha_pb, ha_ev⟩ := packBounded_add canonMons s hacc hm_pb hlt
      refine ⟨ha_pb, ?_⟩
      rw [ha_ev, hm_ev]
      have hswap : evalPack canonMons s pn - evalPack canonMons s pp =
          -(evalPack canonMons s pp - evalPack canonMons s pn) := by ring
      rw [hswap]; simp only [Int.cast_negSucc]; push_cast; ring
private structure PairEntry where
  ordSize : Nat
  pack0   : Nat × Nat × Nat
  pack1   : Nat × Nat × Nat
  pack2   : Nat × Nat × Nat
  tot     : Int
private def evalSectorLoop (w0 w1 w2 : Int) :
    List PairEntry → Nat → Nat → Nat → Nat × Nat × Nat
  | [], accP, accN, accBd => (accP, accN, accBd)
  | e :: rest, accP, accN, accBd =>
    let tot := e.tot
    if tot == 0 then evalSectorLoop w0 w1 w2 rest accP accN accBd
    else
      let pc := (e.ordSize : Int) * tot
      let r0 := if w0 == 0 then (accP, accN, accBd)
        else addScaledPack (pc * w0) e.pack0.1 e.pack0.2.1 e.pack0.2.2 accP accN accBd
      let r1 := if w1 == 0 then r0
        else addScaledPack (pc * w1) e.pack1.1 e.pack1.2.1 e.pack1.2.2 r0.1 r0.2.1 r0.2.2
      let r2 := if w2 == 0 then r1
        else addScaledPack (pc * w2) e.pack2.1 e.pack2.2.1 e.pack2.2.2 r1.1 r1.2.1 r1.2.2
      forceNat r2.1 fun a => forceNat r2.2.1 fun b => forceNat r2.2.2 fun c =>
        evalSectorLoop w0 w1 w2 rest a b c
private lemma evalSectorLoop_bd_le (w0 w1 w2 : Int) :
    ∀ (entries : List PairEntry) (accP accN accBd : Nat),
      accBd ≤ (evalSectorLoop w0 w1 w2 entries accP accN accBd).2.2 := by
  intro entries; induction entries with
  | nil => intro _ _ _; exact le_refl _
  | cons e rest ih =>
    intro accP accN accBd; unfold evalSectorLoop; simp only [forceNat_eq]
    by_cases htot : (e.tot == 0) = true
    · rw [if_pos htot]; exact ih _ _ _
    · rw [if_neg htot]
      set pc := (e.ordSize : Int) * e.tot
      set r0 := if w0 == 0 then (accP, accN, accBd)
        else addScaledPack (pc * w0) e.pack0.1 e.pack0.2.1 e.pack0.2.2 accP accN accBd
      set r1 := if w1 == 0 then r0
        else addScaledPack (pc * w1) e.pack1.1 e.pack1.2.1 e.pack1.2.2 r0.1 r0.2.1 r0.2.2
      set r2 := if w2 == 0 then r1
        else addScaledPack (pc * w2) e.pack2.1 e.pack2.2.1 e.pack2.2.2 r1.1 r1.2.1 r1.2.2
      have h0 : accBd ≤ r0.2.2 := by
        dsimp only [r0]; by_cases h : (w0 == 0) = true
        · rw [if_pos h]
        · rw [if_neg h]; exact addScaledPack_bd_le ..
      have h1 : r0.2.2 ≤ r1.2.2 := by
        dsimp only [r1]; by_cases h : (w1 == 0) = true
        · rw [if_pos h]
        · rw [if_neg h]; exact addScaledPack_bd_le ..
      have h2 : r1.2.2 ≤ r2.2.2 := by
        dsimp only [r2]; by_cases h : (w2 == 0) = true
        · rw [if_pos h]
        · rw [if_neg h]; exact addScaledPack_bd_le ..
      exact le_trans h0 (le_trans h1 (le_trans h2 (ih r2.1 r2.2.1 r2.2.2)))
private lemma evalSectorLoop_sound (canonMons : Nat → Mon) (s : Spin)
    (w0 w1 w2 : Int)
    (pairVal : PairEntry → ℝ)
    (entries : List PairEntry)
    (hent : ∀ e ∈ entries,
      (w0 ≠ 0 → PackBounded e.pack0.1 e.pack0.2.1 e.pack0.2.2 ∧
        evalPack canonMons s e.pack0.1 - evalPack canonMons s e.pack0.2.1 = pairVal e) ∧
      (w1 ≠ 0 → PackBounded e.pack1.1 e.pack1.2.1 e.pack1.2.2 ∧
        evalPack canonMons s e.pack1.1 - evalPack canonMons s e.pack1.2.1 = mag s * pairVal e) ∧
      (w2 ≠ 0 → PackBounded e.pack2.1 e.pack2.2.1 e.pack2.2.2 ∧
        evalPack canonMons s e.pack2.1 - evalPack canonMons s e.pack2.2.1 = (mag s) ^ 2 * pairVal e))
    (accP accN accBd : Nat) (hacc : PackBounded accP accN accBd)
    (hlt : (evalSectorLoop w0 w1 w2 entries accP accN accBd).2.2 < B144) :
    let res := evalSectorLoop w0 w1 w2 entries accP accN accBd
    PackBounded res.1 res.2.1 res.2.2 ∧
    (evalPack canonMons s res.1 - evalPack canonMons s res.2.1) =
      (evalPack canonMons s accP - evalPack canonMons s accN) +
      ((w0 : ℝ) + (w1 : ℝ) * mag s + (w2 : ℝ) * (mag s) ^ 2) *
        (entries.map fun e => ((e.ordSize : Int) * e.tot : ℝ) * pairVal e).sum := by
  induction entries generalizing accP accN accBd with
  | nil =>
    exact ⟨hacc, by simp [evalSectorLoop]⟩
  | cons e rest ih =>
    have he := hent e (List.mem_cons_self ..)
    have hrest := fun x hx => hent x (List.mem_cons_of_mem _ hx)
    unfold evalSectorLoop at hlt ⊢
    simp only [forceNat_eq] at hlt ⊢
    by_cases htot : (e.tot == 0) = true
    · rw [if_pos htot] at hlt ⊢
      obtain ⟨hpb, hev⟩ := ih hrest accP accN accBd hacc hlt
      refine ⟨hpb, ?_⟩
      simp only [beq_iff_eq] at htot
      rw [hev, List.map_cons, List.sum_cons, htot]; push_cast; ring
    · rw [if_neg htot] at hlt ⊢
      set pc := (e.ordSize : Int) * e.tot
      set r0 := if w0 == 0 then (accP, accN, accBd)
        else addScaledPack (pc * w0) e.pack0.1 e.pack0.2.1 e.pack0.2.2 accP accN accBd
      set r1 := if w1 == 0 then r0
        else addScaledPack (pc * w1) e.pack1.1 e.pack1.2.1 e.pack1.2.2 r0.1 r0.2.1 r0.2.2
      set r2 := if w2 == 0 then r1
        else addScaledPack (pc * w2) e.pack2.1 e.pack2.2.1 e.pack2.2.2 r1.1 r1.2.1 r1.2.2
      have hr2_le : r2.2.2 ≤ (evalSectorLoop w0 w1 w2 rest r2.1 r2.2.1 r2.2.2).2.2 :=
        evalSectorLoop_bd_le w0 w1 w2 rest r2.1 r2.2.1 r2.2.2
      have hr1_le : r1.2.2 ≤ r2.2.2 := by
        dsimp only [r2]; by_cases h : (w2 == 0) = true
        · rw [if_pos h]
        · rw [if_neg h]; exact addScaledPack_bd_le ..
      have hr0_le : r0.2.2 ≤ r1.2.2 := by
        dsimp only [r1]; by_cases h : (w1 == 0) = true
        · rw [if_pos h]
        · rw [if_neg h]; exact addScaledPack_bd_le ..
      have hr0_lt : r0.2.2 < B144 := Nat.lt_of_le_of_lt (le_trans hr0_le (le_trans hr1_le hr2_le)) hlt
      have hr1_lt : r1.2.2 < B144 := Nat.lt_of_le_of_lt (le_trans hr1_le hr2_le) hlt
      have hr2_lt : r2.2.2 < B144 := Nat.lt_of_le_of_lt hr2_le hlt
      have hstep0 : PackBounded r0.1 r0.2.1 r0.2.2 ∧
          evalPack canonMons s r0.1 - evalPack canonMons s r0.2.1 =
          (evalPack canonMons s accP - evalPack canonMons s accN) + (pc : ℝ) * (w0 : ℝ) * pairVal e := by
        dsimp only [r0] at hr0_lt ⊢
        by_cases hw : (w0 == 0) = true
        · rw [if_pos hw]; simp only [beq_iff_eq] at hw; subst hw; exact ⟨hacc, by simp⟩
        · rw [if_neg hw] at hr0_lt ⊢
          have hwne : w0 ≠ 0 := fun h => hw (beq_iff_eq.mpr h)
          obtain ⟨hp0, hev0⟩ := he.1 hwne
          obtain ⟨hpb0, he0⟩ := addScaledPack_sound canonMons s (pc * w0) hacc hp0 hr0_lt
          refine ⟨hpb0, ?_⟩; rw [he0, hev0]; push_cast; ring
      have hstep1 : PackBounded r1.1 r1.2.1 r1.2.2 ∧
          evalPack canonMons s r1.1 - evalPack canonMons s r1.2.1 =
          (evalPack canonMons s r0.1 - evalPack canonMons s r0.2.1) + (pc : ℝ) * (w1 : ℝ) * (mag s * pairVal e) := by
        dsimp only [r1] at hr1_lt ⊢
        by_cases hw : (w1 == 0) = true
        · rw [if_pos hw]; simp only [beq_iff_eq] at hw; subst hw; exact ⟨hstep0.1, by simp⟩
        · rw [if_neg hw] at hr1_lt ⊢
          have hwne : w1 ≠ 0 := fun h => hw (beq_iff_eq.mpr h)
          obtain ⟨hp1, hev1⟩ := he.2.1 hwne
          obtain ⟨hpb1, he1⟩ := addScaledPack_sound canonMons s (pc * w1) hstep0.1 hp1 hr1_lt
          refine ⟨hpb1, ?_⟩; rw [he1, hev1]; push_cast; ring
      have hstep2 : PackBounded r2.1 r2.2.1 r2.2.2 ∧
          evalPack canonMons s r2.1 - evalPack canonMons s r2.2.1 =
          (evalPack canonMons s r1.1 - evalPack canonMons s r1.2.1) + (pc : ℝ) * (w2 : ℝ) * ((mag s) ^ 2 * pairVal e) := by
        dsimp only [r2] at hr2_lt ⊢
        by_cases hw : (w2 == 0) = true
        · rw [if_pos hw]; simp only [beq_iff_eq] at hw; subst hw; exact ⟨hstep1.1, by simp⟩
        · rw [if_neg hw] at hr2_lt ⊢
          have hwne : w2 ≠ 0 := fun h => hw (beq_iff_eq.mpr h)
          obtain ⟨hp2, hev2⟩ := he.2.2 hwne
          obtain ⟨hpb2, he2⟩ := addScaledPack_sound canonMons s (pc * w2) hstep1.1 hp2 hr2_lt
          refine ⟨hpb2, ?_⟩; rw [he2, hev2]; push_cast; ring
      obtain ⟨hpb_fin, hev_fin⟩ := ih hrest r2.1 r2.2.1 r2.2.2 hstep2.1 hlt
      refine ⟨hpb_fin, ?_⟩
      rw [hev_fin, hstep2.2, hstep1.2, hstep0.2, List.map_cons, List.sum_cons]
      dsimp only [pc]; push_cast; ring
private structure SectorSpec where
  n        : Nat
  K        : Nat
  P        : Nat
  dN       : Nat
  dK       : Nat
  dP       : Nat
  dKN      : Nat
  isImag   : Bool
  hasLoc   : Bool
  keys     : Fin n → BasisKey
  keyToIdx : BasisKey → Nat
  orbReps  : Fin K → Fin n
  orbSz    : Fin K → Nat
  toOrbRep : Fin n → Fin K × Fin 120
  pairA    : Fin P → Fin n
  pairB    : Fin P → Fin n
  ordSize  : Fin P → Nat
  toPair   : Fin K → Fin n → Option (Fin P) × Fin 120 × Bool
  chans    : List (ChannelData × Nat × Nat × (Fin n → Option (Nat × Int)))
  wits0    : List Nat
  wits1    : List Nat
  wits2    : List Nat
private def secAct (S : SectorSpec) (g : Fin 120) (a : Fin S.n) : Fin S.n :=
  let idx := S.keyToIdx (permKeyWith (ihPerm g) (S.keys a)).1
  if h : idx < S.n then ⟨idx, h⟩ else a
private def secSgn (S : SectorSpec) (g : Fin 120) (a : Fin S.n) : Int :=
  (permKeyWith (ihPerm g) (S.keys a)).2
private def checkKeyPhase (isImag : Bool) (k : BasisKey) : Bool :=
  (keyTerms k).all fun t => if isImag then t.1 == 0 else t.2.1 == 0
private def checkChanMeta (S : SectorSpec) (c : ChannelData × Nat × Nat × (Fin S.n → Option (Nat × Int))) : Bool :=
  let (ch, m, dRow, rm) := c
  Nat.blt m 64 && Nat.ble m (2 ^ dRow) &&
  checkHRBij (chH ch) ch.cosets &&
  (ch.hWords.length * 30 == 120 * ch.cosetMult) &&
  (ch.hChi 0 * ch.hChi 0 == 1) && (ch.hChi 1 * ch.hChi 1 == 1) && (ch.hChi 2 * ch.hChi 2 == 1) &&
  allRange (fun a => if ha : a < S.n then
    match rm ⟨a, ha⟩ with | none => true | some (j, s) => Nat.blt j m && (s == 1 || s == -1) else true) S.dN 0 &&
  allRange (fun k => if hk : k < 3 then
    allRange (fun a => if ha : a < S.n then
      rm (secAct S (ch.hGens ⟨k, hk⟩) ⟨a, ha⟩) ==
        (rm ⟨a, ha⟩).map fun p => (p.1, ch.hChi ⟨k, hk⟩ * secSgn S (ch.hGens ⟨k, hk⟩) ⟨a, ha⟩ * p.2)
    else true) S.dN 0
  else true) 2 0
private def ckA (S : SectorSpec) : Bool :=
  Nat.ble S.n (2 ^ S.dN) && Nat.ble S.K (2 ^ S.dK) && Nat.ble S.P (2 ^ S.dP) &&
  Nat.ble (S.K * S.n) (2 ^ S.dKN) && Nat.blt S.K 2048 && Nat.blt S.P 2048 &&
  allRange (fun a => if ha : a < S.n then
    let k := S.keys ⟨a, ha⟩
    (permKeyWith (ihPerm 0) k).1 == k && (permKeyWith (ihPerm 0) k).2 == 1 &&
    S.keyToIdx k == a && checkKeyPhase S.isImag k &&
    secAct S (S.toOrbRep ⟨a, ha⟩).2 (S.orbReps (S.toOrbRep ⟨a, ha⟩).1) == ⟨a, ha⟩
  else true) S.dN 0
private def ckB (S : SectorSpec) : Bool :=
  allRange (fun k => if hk : k < 3 then
    allRange (fun a => if ha : a < S.n then
      let pk := (permKeyWith (ihPerm (ihGen ⟨k, hk⟩)) (S.keys ⟨a, ha⟩)).1
      let idx := S.keyToIdx pk
      if hlt : idx < S.n then S.keys ⟨idx, hlt⟩ == pk else false
    else true) S.dN 0
  else true) 2 0
private def ckC (S : SectorSpec) : Bool :=
  (sumRange (fun a => if ha : a < S.n then powB144 (S.toOrbRep ⟨a, ha⟩).1.val else 0) S.dN 0 ==
   sumRange (fun o => if ho : o < S.K then S.orbSz ⟨o, ho⟩ * powB144 o else 0) S.dK 0) &&
  allRange (fun o => if ho : o < S.K then Nat.blt (S.orbSz ⟨o, ho⟩) B144 else true) S.dK 0 &&
  allRange (fun p => if hp : p < S.P then Nat.blt (S.ordSize ⟨p, hp⟩) B144 else true) S.dP 0
private def ckD (S : SectorSpec) : Bool :=
  allRange (fun idx => if hidx : idx < S.K * S.n then
    if hn : 0 < S.n then
      let o : Fin S.K := ⟨idx / S.n, Nat.div_lt_of_lt_mul (Nat.mul_comm S.K S.n ▸ hidx)⟩
      let b : Fin S.n := ⟨idx % S.n, Nat.mod_lt idx hn⟩
      match S.toPair o b with
      | (some pid, g, false) => secAct S g (S.pairA pid) == S.orbReps o && secAct S g (S.pairB pid) == b
      | (some pid, g, true)  => secAct S g (S.pairB pid) == S.orbReps o && secAct S g (S.pairA pid) == b
      | (none, g, false) => secAct S g (S.orbReps o) == S.orbReps o && secAct S g b == b &&
          secSgn S g (S.orbReps o) * secSgn S g b == -1
      | (none, g, true)  => secAct S g (S.orbReps o) == b && secAct S g b == S.orbReps o &&
          secSgn S g (S.orbReps o) * secSgn S g b == -1
    else true
  else true) S.dKN 0
private def ckE (S : SectorSpec) : Bool :=
  (sumRange (fun idx => if hidx : idx < S.K * S.n then
    if hn : 0 < S.n then
      let o : Fin S.K := ⟨idx / S.n, Nat.div_lt_of_lt_mul (Nat.mul_comm S.K S.n ▸ hidx)⟩
      let b : Fin S.n := ⟨idx % S.n, Nat.mod_lt idx hn⟩
      match (S.toPair o b).1 with | none => 0 | some pid => S.orbSz o * powB144 pid.val
    else 0
  else 0) S.dKN 0 ==
   sumRange (fun p => if hp : p < S.P then S.ordSize ⟨p, hp⟩ * powB144 p else 0) S.dP 0) &&
  Nat.blt (sumRange (fun o => if ho : o < S.K then S.orbSz ⟨o, ho⟩ * S.n else 0) S.dK 0) B144 &&
  Nat.blt S.n B144
private def ckF (S : SectorSpec) : Bool :=
  S.chans.all (checkChanMeta S)
private def checkSectorStruct (S : SectorSpec) : Prop :=
  ckA S = true ∧ ckB S = true ∧ ckC S = true ∧ ckD S = true ∧ ckE S = true ∧ ckF S = true
private lemma all_split {α : Type} (l : List α) (f : α → Bool) (k : Nat)
    (h1 : (l.take k).all f = true) (h2 : (l.drop k).all f = true) : l.all f = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]; rfl
private lemma struct_mk (S : SectorSpec) (hA : ckA S = true) (hB : ckB S = true) (hC : ckC S = true)
    (hD : ckD S = true) (hE : ckE S = true) (h1 : (S.chans.take 3).all (checkChanMeta S) = true)
    (h2 : (S.chans.drop 3).all (checkChanMeta S) = true) : checkSectorStruct S :=
  ⟨hA, hB, hC, hD, hE, all_split _ _ 3 h1 h2⟩
private def buildTabs (S : SectorSpec) :
    List (ChannelData × Nat × Nat × (Fin S.n → Option (Nat × Int))) → List (List (List Nat)) → Option (List ChTab)
  | [], [] => some []
  | (ch, m, _, rm) :: cs, sqs :: sqss =>
    let res := buildGramAux m (powBG m) sqs
    if res.2.2.2 && Nat.blt res.2.2.1 BG then
      match buildTabs S cs sqss with
      | none => none
      | some rest =>
        forceNat res.1 fun gp => forceNat res.2.1 fun gn =>
          some (⟨ch.cosetMult, m, gp, gn, strictMap (tabOf S.dN (secAct S) (secSgn S) rm) ch.cosets⟩ :: rest)
    else none
  | _, _ => none
private def buildEntriesAux (canonMons : Nat → Mon) (S : SectorSpec)
    (totF : Fin S.P → Int) :
    Nat → List Nat → List Nat → List Nat → Option (List PairEntry)
  | pid, w0 :: ws0, ws1, ws2 =>
    if hpid : pid < S.P then
      let p : Fin S.P := ⟨pid, hpid⟩
      let ka := S.keys (S.pairA p); let kb := S.keys (S.pairB p)
      match checkWitsAux canonMons (expandKeyPair ka kb 0) w0 0 0 0 with
      | none => none
      | some pk0 =>
        if Nat.blt pk0.2.2 B144 then
          if S.hasLoc then
            match ws1, ws2 with
            | w1 :: rs1, w2 :: rs2 =>
              match checkWitsAux canonMons (expandKeyPair ka kb 1) w1 0 0 0,
                    checkWitsAux canonMons (expandKeyPair ka kb 2) w2 0 0 0 with
              | some pk1, some pk2 =>
                if Nat.blt pk1.2.2 B144 && Nat.blt pk2.2.2 B144 then
                  match buildEntriesAux canonMons S totF (pid + 1) ws0 rs1 rs2 with
                  | none => none
                  | some rest => some (⟨S.ordSize p, pk0, pk1, pk2, totF p⟩ :: rest)
                else none
              | _, _ => none
            | _, _ => none
          else
            match buildEntriesAux canonMons S totF (pid + 1) ws0 ws1 ws2 with
            | none => none
            | some rest => some (⟨S.ordSize p, pk0, (0, 0, 0), (0, 0, 0), totF p⟩ :: rest)
        else none
    else none
  | pid, [], _, _ => if pid == S.P then some [] else none
private def totOf (S : SectorSpec) (ts : List ChTab) (p : Fin S.P) : Int :=
  evalTabs (S.pairA p).val (S.pairB p).val ts
private def witsFast : List (Int × Mon) → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | [], _, pp, pn, bd => (pp, pn, bd)
  | (c, _) :: rest, wp, pp, pn, bd =>
    let pw := powB144 (wp % 524288 / 240)
    match c with
    | .ofNat k => forceNat (pp + k * pw) fun a => forceNat (bd + k) fun b => forceNat (wp / 524288) fun w =>
        witsFast rest w a pn b
    | .negSucc k => forceNat (pn + (k + 1) * pw) fun a => forceNat (bd + (k + 1)) fun b => forceNat (wp / 524288) fun w =>
        witsFast rest w pp a b
private lemma witsFast_eq (cM : Nat → Mon) : ∀ (l : List (Int × Mon)) (w a b c : Nat) (r : Nat × Nat × Nat),
    checkWitsAux cM l w a b c = some r → witsFast l w a b c = r := by
  intro l; induction l with
  | nil => intro w a b c r h; simpa [checkWitsAux, witsFast] using h
  | cons x t ih =>
    rcases x with ⟨x, m⟩
    intro w a b c r h
    cases x <;>
    · unfold checkWitsAux at h; dsimp only at h
      split_ifs at h <;>
      · have h2 := ih _ _ _ _ _ h
        simp only [witsFast, forceNat_eq]; exact h2
private def buildFast (S : SectorSpec) (totF : Fin S.P → Int) : Nat → List Nat → List Nat → List Nat → List PairEntry
  | pid, w0 :: ws0, ws1, ws2 =>
    if hpid : pid < S.P then
      let ka := S.keys (S.pairA ⟨pid, hpid⟩); let kb := S.keys (S.pairB ⟨pid, hpid⟩)
      let F := fun (mM w : Nat) => witsFast (expandKeyPair ka kb mM) w 0 0 0
      if S.hasLoc then
        ⟨S.ordSize ⟨pid, hpid⟩, F 0 w0, F 1 (ws1.headD 0), F 2 (ws2.headD 0), totF ⟨pid, hpid⟩⟩ ::
          buildFast S totF (pid + 1) ws0 ws1.tail ws2.tail
      else ⟨S.ordSize ⟨pid, hpid⟩, F 0 w0, (0, 0, 0), (0, 0, 0), totF ⟨pid, hpid⟩⟩ ::
          buildFast S totF (pid + 1) ws0 ws1 ws2
    else []
  | _, [], _, _ => []
private lemma buildFast_eq (cM : Nat → Mon) (S : SectorSpec) (f g : Fin S.P → Int) :
    ∀ (ws0 ws1 ws2 : List Nat) (pid : Nat), (buildEntriesAux cM S f pid ws0 ws1 ws2).isSome = true →
      buildEntriesAux cM S g pid ws0 ws1 ws2 = some (buildFast S g pid ws0 ws1 ws2) := by
  intro ws0; induction ws0 with
  | nil =>
    intro ws1 ws2 pid h
    unfold buildEntriesAux at h ⊢; unfold buildFast
    split_ifs at h ⊢ <;> simp_all
  | cons w0 rest ih =>
    intro ws1 ws2 pid h
    unfold buildEntriesAux at h ⊢; unfold buildFast
    by_cases hp : pid < S.P
    · simp only [dif_pos hp] at h ⊢
      cases hc0 : checkWitsAux cM (expandKeyPair (S.keys (S.pairA ⟨pid, hp⟩)) (S.keys (S.pairB ⟨pid, hp⟩)) 0) w0 0 0 0 with
      | none => simp [hc0] at h
      | some p0 =>
        have e0 := witsFast_eq cM _ _ _ _ _ _ hc0
        simp only [hc0] at h ⊢
        by_cases hb : Nat.blt p0.2.2 B144 = true
        · simp only [if_pos hb] at h ⊢
          by_cases hl : S.hasLoc = true
          · simp only [if_pos hl] at h ⊢
            rcases ws1 with _ | ⟨w1, rs1⟩
            · simp at h
            rcases ws2 with _ | ⟨w2, rs2⟩
            · simp at h
            dsimp only at h ⊢
            cases hc1 : checkWitsAux cM (expandKeyPair (S.keys (S.pairA ⟨pid, hp⟩)) (S.keys (S.pairB ⟨pid, hp⟩)) 1) w1 0 0 0 with
            | none => simp [hc1] at h
            | some p1 =>
              cases hc2 : checkWitsAux cM (expandKeyPair (S.keys (S.pairA ⟨pid, hp⟩)) (S.keys (S.pairB ⟨pid, hp⟩)) 2) w2 0 0 0 with
              | none => simp [hc1, hc2] at h
              | some p2 =>
                have e1 := witsFast_eq cM _ _ _ _ _ _ hc1
                have e2 := witsFast_eq cM _ _ _ _ _ _ hc2
                simp only [hc1, hc2] at h ⊢
                split_ifs at h ⊢ with hbb
                · cases hr : buildEntriesAux cM S f (pid + 1) rest rs1 rs2 with
                  | none => simp [hr] at h
                  | some es =>
                    rw [ih rs1 rs2 (pid + 1) (by rw [hr]; rfl)]
                    simp only [List.headD_cons, List.tail_cons, e0, e1, e2]
                · simp at h
          · simp only [if_neg hl] at h ⊢
            cases hr : buildEntriesAux cM S f (pid + 1) rest ws1 ws2 with
            | none => simp [hr] at h
            | some es =>
              rw [ih ws1 ws2 (pid + 1) (by rw [hr]; rfl)]
              simp only [e0]
        · rw [if_neg hb] at h; simp at h
    · simp [dif_neg hp] at h
private def witsOk (cM : Nat → Mon) (S : SectorSpec) : Bool :=
  (buildEntriesAux cM S (fun _ => 0) 0 S.wits0 S.wits1 S.wits2).isSome
private def prepSector (S : SectorSpec) (sqsList : List (List (List Nat))) :
    Option (List PairEntry) :=
  match buildTabs S S.chans sqsList with
  | none => none
  | some ts => some (buildFast S (totOf S ts) 0 S.wits0 S.wits1 S.wits2)
private lemma allRange_sound0 (f : Nat → Bool) (d : Nat) (h : allRange f d 0 = true)
    (k : Nat) (hk : k < 2 ^ d) : f k = true :=
  allRange_sound f d 0 h k (Nat.zero_le k) (by simpa using hk)
private lemma list_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i.val] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
set_option maxHeartbeats 1200000 in
private lemma prepSector_eval_sound (canonMons : Nat → Mon) (S : SectorSpec)
    (hstruct : checkSectorStruct S) (hwits : witsOk canonMons S = true) (sqsList : List (List (List Nat)))
    (entries : List PairEntry) (hprep : prepSector S sqsList = some entries)
    (s : Spin) (hs : ∀ v, ‖s v‖ = 1)
    (w0 w1 w2 : Int)
    (hw_loc : ¬ S.hasLoc → w1 = 0 ∧ w2 = 0)
    (hw_nn : 0 ≤ (w0 : ℝ) + (w1 : ℝ) * mag s + (w2 : ℝ) * (mag s) ^ 2)
    (accP accN accBd : Nat) (hacc : PackBounded accP accN accBd)
    (hlt : (evalSectorLoop w0 w1 w2 entries accP accN accBd).2.2 < B144) :
    let res := evalSectorLoop w0 w1 w2 entries accP accN accBd
    PackBounded res.1 res.2.1 res.2.2 ∧
    (evalPack canonMons s accP - evalPack canonMons s accN) ≤
      (evalPack canonMons s res.1 - evalPack canonMons s res.2.1) := by
  unfold prepSector at hprep
  cases hbtS : buildTabs S S.chans sqsList with
  | none => simp [hbtS] at hprep
  | some tabs =>
    simp only [hbtS] at hprep
    replace hprep := (buildFast_eq canonMons S _ (totOf S tabs) _ _ _ _ hwits).trans hprep
    obtain ⟨hA, hB, hC, hD, hE, hF⟩ := hstruct
    unfold ckA at hA; unfold ckB at hB; unfold ckC at hC; unfold ckD at hD; unfold ckE at hE; unfold ckF at hF
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at hA hC hE hF
    obtain ⟨⟨⟨⟨⟨⟨hdN, hdK⟩, hdP⟩, hdKN⟩, hK2048⟩, hP2048⟩, hloopN⟩ := hA
    have hloopG := hB
    obtain ⟨⟨hOrbHist, hOrbBd⟩, hOrdBd⟩ := hC
    have hloopKN := hD
    obtain ⟨⟨hOrdHist, hOrbSumLt⟩, hNLt⟩ := hE
    have hChAll := hF
    have hN_get : ∀ a : Fin S.n,
        (permKeyWith (ihPerm 0) (S.keys a)).1 = S.keys a ∧
        (permKeyWith (ihPerm 0) (S.keys a)).2 = 1 ∧
        S.keyToIdx (S.keys a) = a.val ∧
        checkKeyPhase S.isImag (S.keys a) = true ∧
        secAct S (S.toOrbRep a).2 (S.orbReps (S.toOrbRep a).1) = a := by
      intro a
      have ha := allRange_sound0 _ S.dN hloopN a.val (Nat.lt_of_lt_of_le a.isLt hdN)
      simp only [a.isLt, dite_true, Bool.and_eq_true, beq_iff_eq] at ha
      exact ⟨ha.1.1.1.1, ha.1.1.1.2, ha.1.1.2, ha.1.2, ha.2⟩
    have hG_get : ∀ (k : Fin 3) (a : Fin S.n),
        let pk := (permKeyWith (ihPerm (ihGen k)) (S.keys a)).1
        ∃ hlt' : S.keyToIdx pk < S.n, S.keys ⟨S.keyToIdx pk, hlt'⟩ = pk := by
      intro k a
      have hk := allRange_sound0 _ 2 hloopG k.val (by have := k.isLt; norm_num; omega)
      simp only [k.isLt, dite_true] at hk
      have ha := allRange_sound0 _ S.dN hk a.val (Nat.lt_of_lt_of_le a.isLt hdN)
      simp only [a.isLt, dite_true] at ha
      dsimp only at ha ⊢
      split_ifs at ha with hlt'
      · simp only [beq_iff_eq] at ha; exact ⟨hlt', ha⟩
    obtain ⟨hact_key, hact_mul, hsgn_mul, hact_bij, hact_id, hsgn_id_aux⟩ :=
      act_closure_of_gens S.keys S.keyToIdx (fun a => (hN_get a).1) (fun a => (hN_get a).2.2.1) hG_get
    have hsgn_id : ∀ a : Fin S.n, secSgn S 0 a = 1 := fun a => hsgn_id_aux a (hN_get a).2.1
    have hphase_pair : ∀ a b : Fin S.n, ∀ t1 ∈ keyTerms (S.keys a), ∀ t2 ∈ keyTerms (S.keys b),
        t1.1 * t2.2.1 - t1.2.1 * t2.1 = 0 := by
      intro a b t1 ht1 t2 ht2
      have ha := (hN_get a).2.2.2.1; have hb := (hN_get b).2.2.2.1
      unfold checkKeyPhase at ha hb
      simp only [List.all_eq_true] at ha hb
      have h1 := ha t1 ht1; have h2 := hb t2 ht2
      cases hi : S.isImag <;> simp only [hi, Bool.false_eq_true, ite_true, ite_false, beq_iff_eq] at h1 h2
      · rw [h1, h2]; ring
      · rw [h1, h2]; ring
    have horbSz : ∀ o : Fin S.K, (Finset.univ.filter (fun a : Fin S.n => (S.toOrbRep a).1 = o)).card = S.orbSz o := by
      have h1 := sumRange_fin S.dN hdN (fun a : Fin S.n => powB144 (S.toOrbRep a).1.val)
      have h2 := sumRange_fin S.dK hdK (fun o : Fin S.K => S.orbSz o * powB144 o.val)
      rw [h1, h2] at hOrbHist
      have hpack := hist_eq_of_pack hK2048 (fun a : Fin S.n => some (S.toOrbRep a).1) (fun _ => 1) S.orbSz
        (by simpa using hNLt)
        (fun o => by
          have ho := allRange_sound0 _ S.dK hOrbBd o.val (Nat.lt_of_lt_of_le o.isLt hdK)
          simpa [o.isLt, Nat.blt_eq] using ho)
        (by simpa [one_mul] using hOrbHist)
      intro o; have := hpack o; simpa using this
    have htoPair : ToPairProp (secAct S) (secSgn S) S.orbReps S.pairA S.pairB S.toPair := by
      intro o b
      have hn : 0 < S.n := Nat.lt_of_le_of_lt (Nat.zero_le b.val) b.isLt
      have hidx : o.val * S.n + b.val < S.K * S.n := by
        have := Nat.mul_le_mul_right S.n (Nat.succ_le_of_lt o.isLt); linarith [b.isLt]
      have hchk := allRange_sound0 _ S.dKN hloopKN (o.val * S.n + b.val) (Nat.lt_of_lt_of_le hidx hdKN)
      simp only [hidx, hn, dite_true] at hchk
      have hdiv : (o.val * S.n + b.val) / S.n = o.val := by
        rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, add_zero]
      have hmod : (o.val * S.n + b.val) % S.n = b.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      have ho_eq : (⟨(o.val * S.n + b.val) / S.n, Nat.div_lt_of_lt_mul (Nat.mul_comm S.K S.n ▸ hidx)⟩ : Fin S.K) = o :=
        Fin.ext hdiv
      have hb_eq : (⟨(o.val * S.n + b.val) % S.n, Nat.mod_lt _ hn⟩ : Fin S.n) = b := Fin.ext hmod
      rw [ho_eq, hb_eq] at hchk
      cases hp : S.toPair o b with
      | mk opt gb =>
        cases gb with
        | mk g sw =>
          rw [hp] at hchk
          cases opt <;> cases sw <;> simp only [Bool.and_eq_true, beq_iff_eq] at hchk ⊢
          · exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
          · exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
          · exact hchk
          · exact hchk
    have hordSz : ∀ pid : Fin S.P,
        (∑ x ∈ Finset.univ.filter (fun p : Fin S.K × Fin S.n => (S.toPair p.1 p.2).1 = some pid), S.orbSz x.1) = S.ordSize pid := by
      have h1 := sumRange_fin S.dKN hdKN (fun idx : Fin (S.K * S.n) =>
        if hn : 0 < S.n then
          let o : Fin S.K := ⟨idx.val / S.n, Nat.div_lt_of_lt_mul (Nat.mul_comm S.K S.n ▸ idx.isLt)⟩
          let b : Fin S.n := ⟨idx.val % S.n, Nat.mod_lt idx.val hn⟩
          match (S.toPair o b).1 with | none => 0 | some pid => S.orbSz o * powB144 pid.val
        else 0)
      have h2 := sumRange_fin S.dP hdP (fun p : Fin S.P => S.ordSize p * powB144 p.val)
      rw [h1, h2] at hOrdHist
      have h3 := sumRange_fin S.dK hdK (fun o : Fin S.K => S.orbSz o * S.n)
      rw [h3] at hOrbSumLt
      have hlhs_prod : (∑ idx : Fin (S.K * S.n), if hn : 0 < S.n then
          let o : Fin S.K := ⟨idx.val / S.n, Nat.div_lt_of_lt_mul (Nat.mul_comm S.K S.n ▸ idx.isLt)⟩
          let b : Fin S.n := ⟨idx.val % S.n, Nat.mod_lt idx.val hn⟩
          match (S.toPair o b).1 with | none => 0 | some pid => S.orbSz o * powB144 pid.val
        else 0) =
        ∑ p : Fin S.K × Fin S.n, match (S.toPair p.1 p.2).1 with | none => 0 | some pid => S.orbSz p.1 * powB144 pid.val := by
        by_cases hn : 0 < S.n
        · simp only [hn, dite_true]
          refine Fintype.sum_equiv (finProdFinEquiv.symm) _ _ fun idx => ?_
          have hdiv : (finProdFinEquiv.symm idx).1 = ⟨idx.val / S.n, Nat.div_lt_of_lt_mul (Nat.mul_comm S.K S.n ▸ idx.isLt)⟩ := by
            apply Fin.ext; rfl
          have hmod : (finProdFinEquiv.symm idx).2 = ⟨idx.val % S.n, Nat.mod_lt idx.val hn⟩ := by
            apply Fin.ext; rfl
          rw [hdiv, hmod]
        · have hn0 : S.n = 0 := by omega
          have hEmpty1 : IsEmpty (Fin (S.K * S.n)) := ⟨fun x => by
            have h0 : S.K * S.n = 0 := by rw [hn0, mul_zero]
            exact Nat.not_lt_zero x.val (h0 ▸ x.isLt)⟩
          have hEmpty2 : IsEmpty (Fin S.K × Fin S.n) := ⟨fun x => by
            exact Nat.not_lt_zero x.2.val (hn0 ▸ x.2.isLt)⟩
          simp
      rw [hlhs_prod] at hOrdHist
      have hsum_w : (∑ p : Fin S.K × Fin S.n, S.orbSz p.1) < B144 := by
        have : (∑ p : Fin S.K × Fin S.n, S.orbSz p.1) = ∑ o : Fin S.K, S.orbSz o * S.n := by
          rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro o _
          simp [Finset.sum_const, smul_eq_mul, mul_comm]
        rw [this]; exact hOrbSumLt
      exact hist_eq_of_pack hP2048 (fun p : Fin S.K × Fin S.n => (S.toPair p.1 p.2).1)
        (fun p => S.orbSz p.1) S.ordSize hsum_w
        (fun p => by
          have hp := allRange_sound0 _ S.dP hOrdBd p.val (Nat.lt_of_lt_of_le p.isLt hdP)
          simpa [p.isLt, Nat.blt_eq] using hp)
        (by rw [← hOrdHist]; apply Finset.sum_congr rfl; intro p _; cases (S.toPair p.1 p.2).1 <;> rfl)
    have hent_spec : ∀ (ws0 : List Nat) (pid0 : Nat) (ws1 ws2 : List Nat) (es : List PairEntry),
        buildEntriesAux canonMons S (totOf S tabs) pid0 ws0 ws1 ws2 = some es →
        es.length + pid0 = S.P ∧
        ∀ (idx : Nat) (hidx : idx < es.length),
          ∃ (hpin : pid0 + idx < S.P),
          let p : Fin S.P := ⟨pid0 + idx, hpin⟩
          let e := es[idx]
          e.ordSize = S.ordSize p ∧
          e.tot = totOf S tabs p ∧
          (PackBounded e.pack0.1 e.pack0.2.1 e.pack0.2.2 ∧
           evalPack canonMons s e.pack0.1 - evalPack canonMons s e.pack0.2.1 = evalOrbPair s (S.keys (S.pairA p)) (S.keys (S.pairB p))) ∧
          (S.hasLoc = true →
            PackBounded e.pack1.1 e.pack1.2.1 e.pack1.2.2 ∧
            evalPack canonMons s e.pack1.1 - evalPack canonMons s e.pack1.2.1 = mag s * evalOrbPair s (S.keys (S.pairA p)) (S.keys (S.pairB p)) ∧
            PackBounded e.pack2.1 e.pack2.2.1 e.pack2.2.2 ∧
            evalPack canonMons s e.pack2.1 - evalPack canonMons s e.pack2.2.1 = (mag s) ^ 2 * evalOrbPair s (S.keys (S.pairA p)) (S.keys (S.pairB p))) := by
      intro ws0; induction ws0 with
      | nil =>
        intro pid0 ws1 ws2 es h
        unfold buildEntriesAux at h; split_ifs at h with hpeq
        · simp only [Option.some.injEq] at h; subst h; simp only [beq_iff_eq] at hpeq
          exact ⟨by simp [hpeq], fun idx hidx => by simp at hidx⟩
      | cons w0 rest0 ih =>
        intro pid0 ws1 ws2 es h
        unfold buildEntriesAux at h
        by_cases hpid : pid0 < S.P
        · rw [dif_pos hpid] at h
          set p : Fin S.P := ⟨pid0, hpid⟩
          cases hck0 : checkWitsAux canonMons (expandKeyPair (S.keys (S.pairA p)) (S.keys (S.pairB p)) 0) w0 0 0 0 with
          | none => simp [hck0] at h
          | some pk0 =>
            simp only [hck0] at h
            by_cases hbd0 : Nat.blt pk0.2.2 B144 = true
            · rw [if_pos hbd0] at h
              by_cases hloc : S.hasLoc = true
              · rw [if_pos hloc] at h
                cases ws1 with
                | nil => simp at h
                | cons w1 rs1 =>
                  cases ws2 with
                  | nil => simp at h
                  | cons w2 rs2 =>
                    dsimp only at h
                    cases hck1 : checkWitsAux canonMons (expandKeyPair (S.keys (S.pairA p)) (S.keys (S.pairB p)) 1) w1 0 0 0 with
                    | none => simp [hck1] at h
                    | some pk1 =>
                      cases hck2 : checkWitsAux canonMons (expandKeyPair (S.keys (S.pairA p)) (S.keys (S.pairB p)) 2) w2 0 0 0 with
                      | none => simp [hck1, hck2] at h
                      | some pk2 =>
                        simp only [hck1, hck2] at h
                        by_cases hbd12 : (Nat.blt pk1.2.2 B144 && Nat.blt pk2.2.2 B144) = true
                        · rw [if_pos hbd12] at h
                          cases hrec : buildEntriesAux canonMons S (totOf S tabs) (pid0 + 1) rest0 rs1 rs2 with
                          | none => simp [hrec] at h
                          | some tail =>
                            simp only [hrec, Option.some.injEq] at h; subst h
                            obtain ⟨hlen, htail⟩ := ih (pid0 + 1) rs1 rs2 tail hrec
                            simp only [Bool.and_eq_true, Nat.blt_eq] at hbd0 hbd12
                            obtain ⟨hpb0, hev0⟩ := checkWitsAux_sound canonMons s _ w0 0 0 0 pk0.1 pk0.2.1 pk0.2.2 packBounded_zero hck0 hbd0
                            obtain ⟨hpb1, hev1⟩ := checkWitsAux_sound canonMons s _ w1 0 0 0 pk1.1 pk1.2.1 pk1.2.2 packBounded_zero hck1 hbd12.1
                            obtain ⟨hpb2, hev2⟩ := checkWitsAux_sound canonMons s _ w2 0 0 0 pk2.1 pk2.2.1 pk2.2.2 packBounded_zero hck2 hbd12.2
                            rw [evalPack_zero, sub_zero, zero_add, ← evalOrbPair_eq_expand s hs _ _ 0 (by decide) (hphase_pair _ _), pow_zero, one_mul] at hev0
                            rw [evalPack_zero, sub_zero, zero_add, ← evalOrbPair_eq_expand s hs _ _ 1 (by decide) (hphase_pair _ _), pow_one] at hev1
                            rw [evalPack_zero, sub_zero, zero_add, ← evalOrbPair_eq_expand s hs _ _ 2 (by decide) (hphase_pair _ _)] at hev2
                            refine ⟨by simp; omega, fun idx hidx => ?_⟩
                            cases idx with
                            | zero => exact ⟨hpid, rfl, rfl, ⟨hpb0, hev0⟩, fun _ => ⟨hpb1, hev1, hpb2, hev2⟩⟩
                            | succ j =>
                              obtain ⟨hpin', hj⟩ := htail j (by simp at hidx; omega)
                              have hpin2 : pid0 + (j + 1) < S.P := by omega
                              refine ⟨hpin2, ?_⟩
                              have heq_p : (⟨pid0 + (j + 1), hpin2⟩ : Fin S.P) = ⟨pid0 + 1 + j, hpin'⟩ := Fin.ext (by dsimp only; omega)
                              simpa only [List.getElem_cons_succ, heq_p] using hj
                        · rw [if_neg hbd12] at h; contradiction
              · rw [if_neg hloc] at h
                cases hrec : buildEntriesAux canonMons S (totOf S tabs) (pid0 + 1) rest0 ws1 ws2 with
                | none => simp [hrec] at h
                | some tail =>
                  simp only [hrec, Option.some.injEq] at h; subst h
                  obtain ⟨hlen, htail⟩ := ih (pid0 + 1) ws1 ws2 tail hrec
                  simp only [Nat.blt_eq] at hbd0
                  obtain ⟨hpb0, hev0⟩ := checkWitsAux_sound canonMons s _ w0 0 0 0 pk0.1 pk0.2.1 pk0.2.2 packBounded_zero hck0 hbd0
                  rw [evalPack_zero, sub_zero, zero_add, ← evalOrbPair_eq_expand s hs _ _ 0 (by decide) (hphase_pair _ _), pow_zero, one_mul] at hev0
                  refine ⟨by simp; omega, fun idx hidx => ?_⟩
                  cases idx with
                  | zero => exact ⟨hpid, rfl, rfl, ⟨hpb0, hev0⟩, fun hl => absurd hl hloc⟩
                  | succ j =>
                    obtain ⟨hpin', hj⟩ := htail j (by simp at hidx; omega)
                    have hpin2 : pid0 + (j + 1) < S.P := by omega
                    refine ⟨hpin2, ?_⟩
                    have heq_p : (⟨pid0 + (j + 1), hpin2⟩ : Fin S.P) = ⟨pid0 + 1 + j, hpin'⟩ := Fin.ext (by dsimp only; omega)
                    simpa only [List.getElem_cons_succ, heq_p] using hj
            · rw [if_neg hbd0] at h; contradiction
        · rw [dif_neg hpid] at h; contradiction
    obtain ⟨he_len, he_get⟩ := hent_spec S.wits0 0 S.wits1 S.wits2 entries hprep
    rw [add_zero] at he_len
    let pairVal : PairEntry → ℝ := fun e => evalPack canonMons s e.pack0.1 - evalPack canonMons s e.pack0.2.1
    have hent_valid : ∀ e ∈ entries,
        (w0 ≠ 0 → PackBounded e.pack0.1 e.pack0.2.1 e.pack0.2.2 ∧
          evalPack canonMons s e.pack0.1 - evalPack canonMons s e.pack0.2.1 = pairVal e) ∧
        (w1 ≠ 0 → PackBounded e.pack1.1 e.pack1.2.1 e.pack1.2.2 ∧
          evalPack canonMons s e.pack1.1 - evalPack canonMons s e.pack1.2.1 = mag s * pairVal e) ∧
        (w2 ≠ 0 → PackBounded e.pack2.1 e.pack2.2.1 e.pack2.2.2 ∧
          evalPack canonMons s e.pack2.1 - evalPack canonMons s e.pack2.2.1 = (mag s) ^ 2 * pairVal e) := by
      intro e he
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
      obtain ⟨hpin, hg⟩ := he_get idx hidx
      refine ⟨fun _ => ⟨hg.2.2.1.1, rfl⟩, fun hw1 => ?_, fun hw2 => ?_⟩
      · have hloc : S.hasLoc = true := by
          cases hl : S.hasLoc
          · exact absurd (hw_loc (by simp [hl])).1 hw1
          · rfl
        have h12 := hg.2.2.2 hloc
        exact ⟨h12.1, by dsimp only [pairVal]; rw [hg.2.2.1.2]; exact h12.2.1⟩
      · have hloc : S.hasLoc = true := by
          cases hl : S.hasLoc
          · exact absurd (hw_loc (by simp [hl])).2 hw2
          · rfl
        have h12 := hg.2.2.2 hloc
        exact ⟨h12.2.2.1, by dsimp only [pairVal]; rw [hg.2.2.1.2]; exact h12.2.2.2⟩
    obtain ⟨hpb_out, hev_out⟩ := evalSectorLoop_sound canonMons s w0 w1 w2 pairVal entries hent_valid accP accN accBd hacc hlt
    refine ⟨hpb_out, ?_⟩
    rw [hev_out]
    have hsum_nn : 0 ≤ (entries.map fun e => ((e.ordSize : Int) * e.tot : ℝ) * pairVal e).sum := by
      have hfin_eq : (entries.map fun e => ((e.ordSize : Int) * e.tot : ℝ) * pairVal e).sum =
          ∑ pid : Fin S.P, ((S.ordSize pid : ℝ) *
            (totOf S tabs pid : ℝ) *
            evalOrbPair s (S.keys (S.pairA pid)) (S.keys (S.pairB pid))) := by
        rw [list_sum_eq_fin_sum]
        refine Fintype.sum_equiv (finCongr he_len) _ _ fun i => ?_
        obtain ⟨hpin, hg⟩ := he_get i.val i.isLt
        have hp0 : (⟨0 + i.val, hpin⟩ : Fin S.P) = finCongr he_len i := Fin.ext (Nat.zero_add i.val)
        rw [hp0] at hg
        simp only [hg.1, hg.2.1, pairVal, hg.2.2.1.2, Int.cast_natCast]
      rw [hfin_eq]
      have hsg1 : ∀ g a, secSgn S g a = 1 ∨ secSgn S g a = -1 := fun g a =>
        mul_self_eq_one_iff.mp (permKeyWith_sgn_sq (ihPerm g) (S.keys a))
      have hchans_nn : ∀ (chs : List (ChannelData × Nat × Nat × (Fin S.n → Option (Nat × Int))))
          (sqss : List (List (List Nat))) (ts : List ChTab),
          (∀ c ∈ chs, checkChanMeta S c = true) → buildTabs S chs sqss = some ts →
          0 ≤ ∑ pid : Fin S.P, ((S.ordSize pid : ℝ) * (totOf S ts pid : ℝ) *
            evalOrbPair s (S.keys (S.pairA pid)) (S.keys (S.pairB pid))) := by
        intro chs; induction chs with
        | nil =>
          intro sqss ts _ hbt
          cases sqss with
          | nil => simp [buildTabs] at hbt; subst hbt; simp [totOf, evalTabs]
          | cons _ _ => simp [buildTabs] at hbt
        | cons c rest_c ih_c =>
          rcases c with ⟨ch, m, dRow, rm⟩
          intro sqss ts hmeta hbt
          cases sqss with
          | nil => simp [buildTabs] at hbt
          | cons sqs rest_sqs =>
            simp only [buildTabs] at hbt
            by_cases hgram : ((buildGramAux m (powBG m) sqs).2.2.2 && Nat.blt (buildGramAux m (powBG m) sqs).2.2.1 BG) = true
            · rw [if_pos hgram] at hbt
              cases hrec : buildTabs S rest_c rest_sqs with
              | none => simp [hrec] at hbt
              | some rest_ts =>
                simp only [hrec, forceNat_eq, strictMap_eq, Option.some.injEq] at hbt; subst hbt
                have hrest_nn := ih_c rest_sqs rest_ts (fun x hx => hmeta x (List.mem_cons_of_mem _ hx)) hrec
                have hsplit : ∑ pid : Fin S.P, ((S.ordSize pid : ℝ) *
                    (totOf S (⟨ch.cosetMult, m, (buildGramAux m (powBG m) sqs).1, (buildGramAux m (powBG m) sqs).2.1,
                      ch.cosets.map (tabOf S.dN (secAct S) (secSgn S) rm)⟩ :: rest_ts) pid : ℝ) *
                    evalOrbPair s (S.keys (S.pairA pid)) (S.keys (S.pairB pid))) =
                    (∑ pid : Fin S.P, (S.ordSize pid : ℝ) * (ch.cosetMult : ℝ) *
                      ((ch.cosets.map fun r => ((secSgn S r (S.pairA pid) * secSgn S r (S.pairB pid) *
                        ((sqs.map (liftW rm)).map fun u => u (secAct S r (S.pairA pid)) * u (secAct S r (S.pairB pid))).sum : Int) : ℝ)).sum) *
                      evalOrbPair s (S.keys (S.pairA pid)) (S.keys (S.pairB pid))) +
                    (∑ pid : Fin S.P, ((S.ordSize pid : ℝ) * (totOf S rest_ts pid : ℝ) *
                      evalOrbPair s (S.keys (S.pairA pid)) (S.keys (S.pairB pid)))) := by
                  rw [← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro pid _
                  have hcmeta := hmeta (ch, m, dRow, rm) (List.mem_cons_self ..)
                  unfold checkChanMeta at hcmeta
                  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at hcmeta hgram
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm64, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hrm_bd_b⟩, _⟩ := hcmeta
                  have hrm_bd : ∀ a : Fin S.n, ∀ p, rm a = some p → p.1 < m ∧ (p.2 = 1 ∨ p.2 = -1) := by
                    intro a p hp
                    have ha := allRange_sound0 _ S.dN hrm_bd_b a.val (Nat.lt_of_lt_of_le a.isLt hdN)
                    simp only [a.isLt, dite_true, hp, Nat.blt_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ha
                    exact ha
                  let G : Nat → Nat → Int := fun i j => (sqs.map fun w => unzz (w.getD i 0) * unzz (w.getD j 0)).sum
                  have hGs := (buildGramAux_sound m hm64 sqs hgram.1 hgram.2).2.2
                  have hev := evalCos_sound S.dN hdN hm64 (secAct S) (secSgn S) hsg1 rm hrm_bd
                    (buildGramAux m (powBG m) sqs).1 (buildGramAux m (powBG m) sqs).2.1 G
                    (fun i hi j hj => (hGs i hi j hj).2.2) (S.pairA pid) (S.pairB pid) ch.cosets 0 0
                  have htot : totOf S (⟨ch.cosetMult, m, (buildGramAux m (powBG m) sqs).1, (buildGramAux m (powBG m) sqs).2.1,
                      ch.cosets.map (tabOf S.dN (secAct S) (secSgn S) rm)⟩ :: rest_ts) pid =
                      (ch.cosetMult : Int) * (ch.cosets.map fun r => secSgn S r (S.pairA pid) * secSgn S r (S.pairB pid) *
                        match rm (secAct S r (S.pairA pid)), rm (secAct S r (S.pairB pid)) with
                        | some (ja, sa), some (jb, sb) => sa * sb * G ja jb
                        | _, _ => 0).sum + totOf S rest_ts pid := by
                    simp only [totOf, evalTabs]
                    rw [hev]; simp
                  rw [htot]
                  have hlift_sum : ∀ r : Fin 120,
                      (secSgn S r (S.pairA pid) * secSgn S r (S.pairB pid) *
                        match rm (secAct S r (S.pairA pid)), rm (secAct S r (S.pairB pid)) with
                        | some (ja, sa), some (jb, sb) => sa * sb * G ja jb
                        | _, _ => 0) =
                      secSgn S r (S.pairA pid) * secSgn S r (S.pairB pid) *
                        ((sqs.map (liftW rm)).map fun u => u (secAct S r (S.pairA pid)) * u (secAct S r (S.pairB pid))).sum := by
                    intro r; congr 1
                    rw [List.map_map]; simp only [Function.comp_def]
                    cases h1 : rm (secAct S r (S.pairA pid)) with
                    | none =>
                      have : (sqs.map fun w => liftW rm w (secAct S r (S.pairA pid)) * liftW rm w (secAct S r (S.pairB pid))) = sqs.map fun _ => 0 := by
                        apply List.map_congr_left; intro w _; unfold liftW; rw [h1]; simp
                      dsimp only; rw [this]; simp
                    | some pa =>
                      rcases pa with ⟨ja, sa⟩
                      cases h2 : rm (secAct S r (S.pairB pid)) with
                      | none =>
                        have : (sqs.map fun w => liftW rm w (secAct S r (S.pairA pid)) * liftW rm w (secAct S r (S.pairB pid))) = sqs.map fun _ => 0 := by
                          apply List.map_congr_left; intro w _; unfold liftW; rw [h2]; simp
                        dsimp only; rw [this]; simp
                      | some pb =>
                        rcases pb with ⟨jb, sb⟩
                        dsimp only [G]
                        have hmul : ∀ (c : Int) (l : List (List Nat)) (f : List Nat → Int),
                            c * (l.map f).sum = (l.map fun x => c * f x).sum := by
                          intro c l f; induction l with | nil => simp | cons hd tl ih => simp [mul_add, ih]
                        rw [hmul]; congr 1; apply List.map_congr_left; intro w _
                        unfold liftW; rw [h1, h2]; dsimp only; ring
                  have hint_cast : ∀ l : List Int, ((l.sum : Int) : ℝ) = (l.map (fun x : Int => (x : ℝ))).sum := by
                    intro l; induction l with | nil => simp | cons hd tl ih => simp [ih]
                  rw [Int.cast_add, Int.cast_mul, hint_cast, List.map_map]
                  have hmap_eq : ((ch.cosets.map fun r => ((secSgn S r (S.pairA pid) * secSgn S r (S.pairB pid) *
                      match rm (secAct S r (S.pairA pid)), rm (secAct S r (S.pairB pid)) with
                      | some (ja, sa), some (jb, sb) => sa * sb * G ja jb
                      | _, _ => 0 : Int) : ℝ)).sum) =
                      (ch.cosets.map fun r => ((secSgn S r (S.pairA pid) * secSgn S r (S.pairB pid) *
                        ((sqs.map (liftW rm)).map fun u => u (secAct S r (S.pairA pid)) * u (secAct S r (S.pairB pid))).sum : Int) : ℝ)).sum := by
                    congr 1; apply List.map_congr_left; intro r _; exact congrArg Int.cast (hlift_sum r)
                  simp only [Function.comp_def] at *
                  rw [hmap_eq]
                  simp only [Int.cast_mul, Int.cast_natCast]
                  ring
                rw [hsplit]
                refine add_nonneg ?_ hrest_nn
                have hcmeta := hmeta (ch, m, dRow, rm) (List.mem_cons_self ..)
                unfold checkChanMeta at hcmeta
                simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at hcmeta
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hHR_b⟩, hmult⟩, hc0⟩, hc1⟩, hc2⟩, _⟩, hrm_eq_b⟩ := hcmeta
                have hchi_sq : ∀ k : Fin 3, ch.hChi k * ch.hChi k = 1 := by
                  intro k; fin_cases k; exact hc0; exact hc1; exact hc2
                have hrm_gen : ∀ (k : Fin 3) (a : Fin S.n),
                    rm (secAct S (ch.hGens k) a) = (rm a).map fun p => (p.1, ch.hChi k * secSgn S (ch.hGens k) a * p.2) := by
                  intro k a
                  have hk := allRange_sound0 _ 2 hrm_eq_b k.val (by have := k.isLt; norm_num; omega)
                  simp only [k.isLt, dite_true] at hk
                  have ha := allRange_sound0 _ S.dN hk a.val (Nat.lt_of_lt_of_le a.isLt hdN)
                  simpa only [a.isLt, dite_true, beq_iff_eq] using ha
                have hmult' : (chH ch).length * 30 = 120 * ch.cosetMult := by
                  unfold chH; rw [List.length_map]; exact hmult
                exact channel_sos_nonneg s S.keys (secAct S) (secSgn S) hact_key hact_mul hsgn_mul hact_bij
                  S.orbReps S.orbSz S.toOrbRep (fun a => (hN_get a).2.2.2.2) horbSz
                  S.pairA S.pairB S.ordSize S.toPair htoPair hordSz
                  (chH ch) ch.cosets ch.cosetMult hmult' (checkHRBij_sound _ _ hHR_b)
                  (sqs.map (liftW rm))
                  (liftW_G_inv (secAct S) (secSgn S) hact_id hsgn_id hact_mul hsgn_mul ch hchi_sq rm hrm_gen sqs)
            · rw [if_neg hgram] at hbt; contradiction
      exact hchans_nn S.chans sqsList tabs hChAll hbtS
    have hmul_nn : 0 ≤ ((w0 : ℝ) + (w1 : ℝ) * mag s + (w2 : ℝ) * (mag s) ^ 2) *
        (entries.map fun e => ((e.ordSize : Int) * e.tot : ℝ) * pairVal e).sum :=
      mul_nonneg hw_nn hsum_nn
    linarith
private def DM : Nat := 10000000
private lemma target_pack_sound (canonMons : Nat → Mon)
    (h0 : canonMons 0 = ⟨[], [], []⟩) (h1 : canonMons 1 = ⟨[0], [], []⟩)
    (h4 : canonMons 4 = ⟨[0, 2], [], []⟩) (h7 : canonMons 7 = ⟨[], [0], [2]⟩)
    (s : Spin) (hs : ∀ v, ‖s v‖ = 1)
    (hVal ubVal : ℝ) (scale cUb cE cH : Nat)
    (hScale_pos : 0 < scale)
    (hcUb : (cUb : ℝ) = -ubVal * (scale : ℝ))
    (hcE  : (cE : ℝ) = 30 * (scale : ℝ))
    (hcH  : (cH : ℝ) = 12 * hVal * (scale : ℝ))
    (sosP sosN sosBd : Nat)
    (hsos_pb : PackBounded sosP sosN sosBd)
    (hsos_nn : 0 ≤ evalPack canonMons s sosP - evalPack canonMons s sosN)
    (htbd : max (max cUb cE) cH + sosBd < B144)
    (hge : slot B144 (cH * powB144 1 + sosP) 0 ≤
           slot B144 (cUb * powB144 0 + cE * powB144 4 + cE * powB144 7 + sosN) 0)
    (hL1 : unpackL1 11 ((cUb * powB144 0 + cE * powB144 4 + cE * powB144 7 + sosN) / B144)
                       ((cH * powB144 1 + sosP) / B144) ≤
           slot B144 (cUb * powB144 0 + cE * powB144 4 + cE * powB144 7 + sosN) 0 -
           slot B144 (cH * powB144 1 + sosP) 0) :
    ubVal ≤ energy hVal s := by
  have hcUb_lt : cUb < B144 := by omega
  have hcE_lt  : cE < B144 := by omega
  have hcH_lt  : cH < B144 := by omega
  have hp0 : powB144 0 = B144 ^ 0 := powB144_eq 0 (by decide)
  have hp1 : powB144 1 = B144 ^ 1 := powB144_eq 1 (by decide)
  have hp4 : powB144 4 = B144 ^ 4 := powB144_eq 4 (by decide)
  have hp7 : powB144 7 = B144 ^ 7 := powB144_eq 7 (by decide)
  set tgtP := cUb * B144 ^ 0 + cE * B144 ^ 4 + cE * B144 ^ 7
  set tgtN := cH * B144 ^ 1
  have htgtP_pb : PackBounded tgtP tgtN (max (max cUb cE) cH) := by
    have s0 := slot_single B144 1082 cUb 0 B144_pos (by decide) hcUb_lt
    have s4 := slot_single B144 1082 cE 4 B144_pos (by decide) hcE_lt
    have s7 := slot_single B144 1082 cE 7 B144_pos (by decide) hcE_lt
    have s1 := slot_single B144 1082 cH 1 B144_pos (by decide) hcH_lt
    have s04 := slot_add_no_carry B144 1082 (cUb * B144 ^ 0) (cE * B144 ^ 4) B144_pos s0.1 s4.1
      (fun k hk => by rw [s0.2 k hk, s4.2 k hk]; split_ifs <;> omega)
    have s047 := slot_add_no_carry B144 1082 (cUb * B144 ^ 0 + cE * B144 ^ 4) (cE * B144 ^ 7) B144_pos s04.1 s7.1
      (fun k hk => by rw [s04.2 k hk, s0.2 k hk, s4.2 k hk, s7.2 k hk]; split_ifs <;> omega)
    refine ⟨s047.1, s1.1, fun k hk => ?_⟩
    rw [s047.2 k hk, s04.2 k hk, s0.2 k hk, s4.2 k hk, s7.2 k hk, s1.2 k hk]
    split_ifs <;> omega
  have htgt_ev : evalPack canonMons s tgtP - evalPack canonMons s tgtN = (scale : ℝ) * (energy hVal s - ubVal) := by
    have s0 := slot_single B144 1082 cUb 0 B144_pos (by decide) hcUb_lt
    have s4 := slot_single B144 1082 cE 4 B144_pos (by decide) hcE_lt
    have s7 := slot_single B144 1082 cE 7 B144_pos (by decide) hcE_lt
    have s1 := slot_single B144 1082 cH 1 B144_pos (by decide) hcH_lt
    have s04 := slot_add_no_carry B144 1082 (cUb * B144 ^ 0) (cE * B144 ^ 4) B144_pos s0.1 s4.1
      (fun k hk => by rw [s0.2 k hk, s4.2 k hk]; split_ifs <;> omega)
    have s047 := slot_add_no_carry B144 1082 (cUb * B144 ^ 0 + cE * B144 ^ 4) (cE * B144 ^ 7) B144_pos s04.1 s7.1
      (fun k hk => by rw [s04.2 k hk, s0.2 k hk, s4.2 k hk, s7.2 k hk]; split_ifs <;> omega)
    have hEp : evalPack canonMons s tgtP =
        (cUb : ℝ) * evalOrb s (canonMons 0) + (cE : ℝ) * evalOrb s (canonMons 4) + (cE : ℝ) * evalOrb s (canonMons 7) := by
      unfold evalPack
      have hcongr : ∀ k ∈ Finset.range 1082, ((slot B144 tgtP k : Nat) : ℝ) * evalOrb s (canonMons k) =
          ((if k = 0 then (cUb : ℝ) else 0) + (if k = 4 then (cE : ℝ) else 0) + (if k = 7 then (cE : ℝ) else 0)) *
          evalOrb s (canonMons k) := by
        intro k hk; have hk' := Finset.mem_range.mp hk
        rw [s047.2 k hk', s04.2 k hk', s0.2 k hk', s4.2 k hk', s7.2 k hk']
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hcongr]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hsum_ite : ∀ (j : Nat) (hj : j < 1082) (c : ℝ),
          ∑ k ∈ Finset.range 1082, (if k = j then c else 0) * evalOrb s (canonMons k) = c * evalOrb s (canonMons j) := by
        intro j hj c
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_range.mpr hj) hm
      rw [hsum_ite 0 (by decide) cUb, hsum_ite 4 (by decide) cE, hsum_ite 7 (by decide) cE]
    have hEn : evalPack canonMons s tgtN = (cH : ℝ) * evalOrb s (canonMons 1) := by
      unfold evalPack
      rw [Finset.sum_eq_single 1]
      · rw [s1.2 1 (by decide), if_pos rfl]
      · intro k hk hne; rw [s1.2 k (Finset.mem_range.mp hk), if_neg hne]; simp
      · intro hm; exact absurd (Finset.mem_range.mpr (by decide)) hm
    rw [hEp, hEn, h0, h1, h4, h7, evalOrb_one, energy_eq_evalOrb, hcUb, hcE, hcH]
    ring
  rw [hp0, hp1, hp4, hp7] at hge hL1
  obtain ⟨_, hadd_ev⟩ := packBounded_add canonMons s htgtP_pb (packBounded_swap hsos_pb) htbd
  have hdiff_nn := evalPack_L1_nonneg canonMons h0 s hs (tgtP + sosN) (tgtN + sosP) hge hL1
  rw [hadd_ev, htgt_ev] at hdiff_nn
  have hsub_nn : 0 ≤ (scale : ℝ) * (energy hVal s - ubVal) := by linarith
  have hscale_posR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hScale_pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hsub_nn hscale_posR)
private def b6  : Nat := 64
private def b7  : Nat := 128
private def b8  : Nat := 256
private def b12 : Nat := 4096
private def b24 : Nat := b12 * b12
private def b27 : Nat := b9 * b18
private def b48 : Nat := b24 * b24
private def decodeFinList : Nat → Nat → List (Fin 12)
  | 0, _ => []
  | fuel + 1, x =>
    let d := x % 13
    if d == 0 then []
    else if h : d - 1 < 12 then ⟨d - 1, h⟩ :: decodeFinList fuel (x / 13)
    else []
private def decodeMon (code : Nat) : Mon :=
  ⟨decodeFinList 6 (code % b24), decodeFinList 3 ((code / b24) % b12), decodeFinList 3 ((code / b36) % b12)⟩
private def canonMonsPack : Nat :=
  0x8407600001b09e07600001b09e04200001b08404200001b05104200002809204200002806b04200002808602800003505202800003503602800003508402800001b04302800001b03602800001b03600e00003503800e00003505100e00002808400e00001b04300e00001b03600e00001b01c00e00001b08802800000108402800000108400e00000108602800000105202800000103602800000103600e0000010a20280000010a602800000105002800000105000e00000103802800000103800e00000108c02800000101c02800000101c00e0000017ca2160000004e360c00000006007800000e7142160000007bd2090000006512160000006512090000008652160000007a13680000007132160000006d160c00000064f36800000071236800000082360c00000083160c0000006fa16000000064420900000065f20900000082f2b20000007141600000006dd2b200000006002a00000e7be2090000006de1600000006511600000006350b70000004e31600000004e30b70000008311600000006d11600000007131600000006df1600000006372090000006e016000000059b2090000006c32b20000007ca1600000007b020900000086516000000088d16000000071f16000000066b20900000072516000000064520900000072116000000004602a00000e7891600000004e51600000006371600000003911600000006291600000003851600000002db16000000061b0b70000003770b70000002250b70000008911600000005b52090000002172b200000008b04200002808b04f00002808707600002808701b00002807a08300002806001b00002806000e00002808807600002808803500002807b08300002806e03500002806002800002808404200002808403500002804308300002805d04200002808604f00002808601b00002805208300002806c04f00002803608300002808c07600002808c0420000280050010061cf08c04f00002808c01b00002808c0350000280030020057e807e083000028002001003f7b0460830000280020010061cf0460760000280620420000280050010050a504601b00002804600e00002805408300002800b0020061cf05407600002807004f0000280020010050a5054035000028003002002cff04602800002801c08300002800a0010057e801c042000028005001002cff01c03500002800400100246a0380830000280020010057e803804f000028002001002cff03801b00002800200100246a0a304300000e07c04300000e06008400000e05f08400000e08904300000e04508400000e04608400000e09604300000e08702900000e06007700000e06002900000e06002800000e08b03600000e08602900000e0a103600000e08703600000e04408400000e03708400000e08504300000e05e04300000e08503600000e07a01c00000e009005002c4908b01c00000e00700200573200a00900128a09401c00000e00b005002c4907901c00000e0090040023b40a501c00000e00300200573200c00900128a04607700000e009002002c4906204300000e0a101c00000e00900200573200b00500128a06001c00000e00700500128a08701c00000e00500200573200900500128a04501c00000e0050040023b404601c00000e06207700000e00b002002c49006005001bc807a02a00000e09402a00000e007003004f4600b005001bc804602900000e003002002c49008005001bc804602800000e03807700000e0090020023b400900200250603804300000e0050020023b400500200250603802900000e0030020023b400300200250608501c00000e00b00200573200a00300128a04401c00000e005003002c4900500300128a03701c00000e0040030023b400400300128a06001b00000e06e02800000e08403500000e08701b00000e07b02800000e08601b00000e03801b00000e0020010023b400200100250600400100250604601b00000e002001002c49006001001bc808c01b00000e00200100573200a00100128a05402800000e005001002c4900500100128a01c03500000e0040010023b400400100128a00200100128a06003600000104603600000105f08400000104508400000108702900000106002900000108b0360000010860290000010a103600000108703600000104408400000103708400000108504300000108503600000107a01c00000108b01c00000100a00900016009401c00000100c00500016007901c00000100a00300021600a0030001600a501c00000100400100060c00c00900016000a00100016000a00100036800a00100060c04501c00000100500300021600500300016006207700000100c00100036804602900000100400100036803807700000100a0010002160090020002b20380430000010050020002b20380290000010040010002160030020002b20020010002b208501c00000100c00100060c00900400016004401c00000100500300036800500400016003701c0000010040030002160040030001600040010001600a604300000108807700000108804300000106e03600000106e02900000106008400000106001c0000010a60360000010880360000010a203600000107805000000108a0430000010a101c00000100b00500036800b0050001600a601c00000100600100060c00b00900016008701c00000108601c00000108c01c00000106208400000104605000000100600100036808801c00000100900600016005301c0000010060050003680060050001600a201c00000100800100060c00b00600016005201c00000100600300016006d01c00000100800500036800800500016000600100016004608400000104601c0000010380840000010380500000010060010002160050030002b203801c00000102a05000000100800100036806e02800000108403500000108601b00000103801b0000010020010002160040030002b20040010002b200200100036808c01b00000100200100060c00900200016005402800000101c0350000010030020002160030020001600020010001600890430000350a304300003507e05300002800b005004f4606204600001b08b04600001b00b007002cf207c04600001b009007002cf206106d00002806f0530000280a506000001b08909400001b08b04400001b07a08500001b07b06d00002807c05300002809806d00002807d09400002807c04400001b09604400001b0a502900003509f0770000350a503700001b09308500001b09904400001b09408500001b08b02900003508507700003508b03700001b07908500001b09604200002807c04200002809804200002809407600002807c04400000e09604400000e07e04200002809802a00000e00b009001bc807e02a00000e00a0040050a5009003003f7b007005004f5300000036373b00c004004f53000000480cdf00c0040050a500a004004f530000003cb8250070050050a5009005003f7b007005004f4600000036372e007005003f7b07a08300001b08b04200001b07d04f00002809704f00002808904200001b06008300001b0070020050a509604200001b07c04200001b09507600002809804f00002805307600002807a04f000028009001003f7b08b03500001b07908300001b0a103500001b05f08300001b0a101b00003508b01b000035007002004f5308703500001b04508300001b08701b000035005002004f53005003004f4607e04f00002806204200001b078042000028005001003f7b007003002cf204608300001b05e0420000280050020050a509408300001b09904200001b06f04f00002806d04f00002808504200001b04408300001b0040020050a507c04f00002806107600002805e04200001b003001003f7b09308300001b0a503500001b08501b0000350a501b00003508503500001b03708300001b004002004f5309800e00002800b009001a7607a00e00002807a02800000e09802800000e09400e00002800b005001a7609402800000e007001004f4607e00e00002807e02800000e08b01b00001b07708300001b0a501b00001b09108300001b09802800002809207600002807e02800002809401b00001b09104200001b06001b00001b05d04200001b07a01b00001b07704200001b04601b00001b005003002cf205302800002804404f00002807a02800002807804f00002809402800002809204f00002806d02800002805e04f00002807703500003507901b00003504303500003504501b00003502903500003503701b00003507800e000028005003001a7604400e00002802a00e00002808501b00001b07703500001b04401b00001b04303500001b03701b00001b02903500001b07800e00000e04400e00000e00500300094c02a00e00000e00a005004e9d008006004f4600c007002c490000003be0e2007005004e9d00a005004f46009006002cf200000036368500a004004e9d00c004002c4900a00600245d000000464de500a004002c4900800600245d0000003af92b007005002c49009005001bc800a005002c49007005001bc80000003b01c000c007004e9d00a002002cf200a005001b1f0000003af096007002002cf2007005001b1f00000029f17f00c004004e9d00a00200245d00a004001b1f0000003a8105005001004f46009001002cf2009005001a76000000354590007001002cf2007005001a7600000029f0d6005002004e9d00a002004e9d0000003ca645007002004e9d004002004e9d00c002004e9d00000047faff008003004f46006003004f4600b003004f460000004259e0009003004f46000000370526003001004f4600c002002c4900000040925e007002002c4900000029e8ea00a002002c49000000353da4004002002c49005002002c490000001e9430006003002cf200000040ac1d009003002cf20000002a02a900b003002cf2000000355763005002002cf20000001e9cc5003001002cf200a00400245d00000034df3d00600400245d0000001e35c900400200245d0000001882d7009001001bc8005001001bc80000001dbcfa003001001bc800a002001b1f0000003a08df005002001b1f0000001db50e004002001b1f000000180ab1005001001a760000001dabd0008006001a7600a0050011e10000003ae758009006001a760070050011e100000029e84100a00200230b00a0040011e10000003a77c7009001001a7600900300094c00000034554400400200230b000000187999009003001a7600000034666e006003001a760000001e9387003001001a7600000012571600a0020011e10000003998a50050020011e10000001d44d40040020011e1000000179a7700300100094c0000001177f4000000188ac30000001268400000000c45bd00000006233a07804300000105e04300000100800500061902a07700000100400100061904302800000100800500020902a01b00000103700e0000010040010002090040010000b703800e0000000a304300000108904300000109604400000106007700000108507700000108b02900000105e07700000109402900000107904300000104507700000100700200061904407700000107a02900000105f04300000100500200061909f0770000010a502900000107902900000103707700000100400200061909802a00000106204300000104607700000107e02a00000108701b0000010a101b00000108b01b00000100a0060002090a501b00000108501b00000100a00200020909802800000107e02800000105302800000100a00500020906001b00000106d02800000104401b00000100500200020904601b00000107901b00000107703500000100a00400020904501b00000104303500000100600400020903701b00000102903500000100400200020907800e00000104400e00000102a00e00000100a0020000b70040020000b706001b00000004401b00000003701b00000007800e00000004400e00000003700e00000002a00e00000009804300000109407700000107b04300000105307700000100800700061909604300000107c04300000106007800000107c04400000100600500061909207700000109802900000106f04300000107b02900000109803700000107a03700000100600200061907d04300000109502900000109403700000100800200061907e04300000100a00900020909402a00000109502800000100800100061907a02a00000107b02800000100600100061907e02900000100c00900020907902a00000107702800000100200100061908702800000109401b0000010060050002090a102800000109801b00000100c00500020908b02800000107a01b00000100b0060002090a502800000107801b00000100900200020907e01b00000100a00300020905301b00000107b01b00000100c00600020909501b00000100c00a00020906d01b00000105101b00000100600200020909402800000106002800000100b00500020907a02800000100b00900020904602800000100500300020907902800000107803500000100900400020904502800000104403500000100500400020900300200020902a03500000100400300020907700e00000100a00100020904300e0000010050020000b700600100020902900e0000010030020000b70020010002090090020000b70060020000b70050030000b70040030000b70020010000b708501b00000009401b00000006e01b00000005301b00000009501b00000008b01b00000008702800000007a01b00000006002800000007a02800000007b01b0000000840280000000a501b00000007801b0000000a502800000005101b00000006d01b00000004302800000006d02800000003602800000002903500000008400e00000007700e00000005000e00000004300e00000003600e00000002900e00000001c00e0000000090050002160090030002b20050010002160030010002b200000001c79000900200003500600200003500500200003500300200003500400100003500200100003500700500061900b00700036800a00400060c00b00300036800a0050002160000000488a90090030003680070050002160000000339f600c00400060c00a00400021600000004108300900500020900700500020900500200060c00700200060c00000005671500400200060c0000000476c900700100061900500100061900300100061900b0010003680030010003680000000248f400a002000216000000040fcd00500200021600000002518900400200021600000001d963005001000209000000046d8b00000001d02500c00a00002800c00900002800b00900002800a00900002800c00500002800b00500002800a00500002800800500002800600500002800a00200002800900200002800600200002800500200002800400200002800a00100002800600100002800400100002800200100002800a00600060c0090050004110000000422ff00700500060c00a009000368000000042b9400600300060c0090030004110090060002160000000421ad00800300041100800600021600000003b21c00900100036800900500016000700100036800900100021600900300016000700100060c00000004f78400b00100060c0000000519d800500100060c00000004186200300100060c00000004073800900100060c000000043ab600500100041100000002c9af00b00100041100000005001900300100041100000002b8850090050003680000000339e900700500036800000004190b0050010003680090030002160000000410760060030002160000000252320030010002160000000169d2009001000160005001000160000000023fb600300100016000000001609400000003fdfa00000002af4700000002484b00000001d8ba00000000e86e00c00900001b00b00900001b00a00900001b00b00600001b00900600001b00800600001b00b00500001b00800500001b00600500001b00a00300001b00600300001b00500300001b00400300001b00a00100001b00600100001b00400100001b00200100001b0000000048b90000000061cf0000000036e60000000057e8000000003594000000002cff00000000246a00800600020900a0050001600000000487f300900600020900700500016000000003394000a0020002b200a004000160000000047f5e0090010002090090030000b700000004068f0040020002b200000001e1f80090030002090000000407e1006003000209000000025a1e00300100020900a00200016000000003fea300500200016000000002405f00400200016000000001613d0030010000b70000000157ff00000001e14f00000001692900000000f1030000000078dd00500300000e00400300000e00a00200000e00900200000e00600200000e00500200000e00400200000e00300200000e00400100000e00200100000e0000000025060000000057320000000034de0000000023b400000000128a00700500002800900500001b0000000050a500900500002800700500001b000000003f7b00a00200003500900300001b000000004f5300900300000e00300100003500000000245d009001000028000000004f46005001000028000000002cf2003001000028000000001bc800900100001b000000004e9d00500100001b000000002c4900300100001b000000001b1f00300100000e00000000230b000000001a760000000011e100000000094c00500300000100400300000100a00200000100900200000100600200000100500200000100400200000100300200000100400100000100200100000100000000060c0000000004110000000003680000000002160000000002b20000000001600090030000010000000006190030010000010000000002090000000000b700400100000000300100000000200100000000000000003500000000002800000000001b00000000000e000000000001000000000000
private def canonMons (k : Nat) : Mon :=
  decodeMon (getNTree 48 k canonMonsPack)
private lemma canonMons_0 : canonMons 0 = ⟨[], [], []⟩ := by decide +kernel
private lemma canonMons_1 : canonMons 1 = ⟨[0], [], []⟩ := by decide +kernel
private lemma canonMons_4 : canonMons 4 = ⟨[0, 2], [], []⟩ := by decide +kernel
private lemma canonMons_7 : canonMons 7 = ⟨[], [0], [2]⟩ := by decide +kernel
private def mkFin12 (x : Nat) : Fin 12 := if h : x < 12 then ⟨x, h⟩ else ⟨0, by decide⟩
private def decodeKey (code : Nat) : BasisKey :=
  let tid := code % 32
  let a := mkFin12 ((code / 32) % 16)
  let b := mkFin12 ((code / 512) % 16)
  let c := mkFin12 ((code / 8192) % 16)
  match tid with
  | 0 => .one | 1 => .z a | 2 => .zz a b | 3 => .rw a b
  | 4 => .z3 a | 5 => .z2z a b | 6 => .zrw a b | 7 => .ztri a b c | 8 => .zrwt a b c
  | 9 => .iw a b | 10 => .ziw a b | 11 => .w a | 12 => .zw a b
  | 13 => .z2w_s a | 14 => .z2w_e a b | 15 => .zzw_e a b | 16 => .w2wb_e a b | 17 => .wwb_t a b c
  | 18 => .ww a b | 19 => .zw2_s a | _ => .zww_e a b c
private def dirEdgeTree : Nat := 0x3b000eb9000e00dc0d80000d74000033032000031000c2fb80b40000b00000aea0290289e60000009409230008a10000000200007de00075c6c00006990000006170160000005544c04804404000003c000e00d3002c000000a240200007006140000004003002001000000
private def dirEdgeIdx (u v : Fin 12) : Nat :=
  getNTree 6 (u.val * 12 + v.val) dirEdgeTree
private def triIdxNat (k : Nat) : Nat :=
  (if Nat.blt k 355 then (if Nat.blt k 189 then (if Nat.blt k 54 then (if Nat.blt k 34 then (if k == 32 then 0 else 0) else (if k == 34 then 1 else 0)) else (if Nat.blt k 56 then (if k == 54 then 2 else 0) else (if Nat.blt k 82 then (if k == 56 then 3 else 0) else (if k == 82 then 4 else 0)))) else (if Nat.blt k 198 then (if Nat.blt k 191 then (if k == 189 then 5 else 0) else (if k == 191 then 6 else 0)) else (if Nat.blt k 201 then (if k == 198 then 7 else 0) else (if Nat.blt k 227 then (if k == 201 then 8 else 0) else (if k == 227 then 9 else 0))))) else (if Nat.blt k 527 then (if Nat.blt k 382 then (if Nat.blt k 356 then (if k == 355 then 10 else 0) else (if k == 356 then 11 else 0)) else (if Nat.blt k 499 then (if k == 382 then 12 else 0) else (if Nat.blt k 501 then (if k == 499 then 13 else 0) else (if k == 501 then 14 else 0)))) else (if Nat.blt k 825 then (if Nat.blt k 681 then (if k == 527 then 15 else 0) else (if k == 681 then 16 else 0)) else (if Nat.blt k 995 then (if k == 825 then 17 else 0) else (if Nat.blt k 1139 then (if k == 995 then 18 else 0) else (if k == 1139 then 19 else 0))))))
private def triIdx (a b c : Fin 12) : Nat :=
  triIdxNat (a.val * 144 + b.val * 12 + c.val)
private def triPos (x a b c : Fin 12) : Nat :=
  let (s0, s1, s2) := sort3 a b c
  let p := if x == s0 then 0 else if x == s1 then 1 else 2
  triIdx s0 s1 s2 * 3 + p
private def chA4p : ChannelData where
  hGens := fun | ⟨0, _⟩ => ⟨11, by decide⟩ | ⟨1, _⟩ => ⟨44, by decide⟩ | ⟨2, _⟩ => ⟨31, by decide⟩
  hChi  := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1
  hWords := [[], [2], [0], [2, 0], [1, 1, 0, 1], [2, 1, 1, 0, 1], [1, 0, 1, 1], [2, 1, 0, 1, 1], [1], [2, 1], [1, 0], [2, 1, 0], [0, 1], [2, 0, 1], [0, 1, 0], [2, 0, 1, 0], [1, 1], [2, 1, 1], [1, 0, 1], [2, 1, 0, 1], [1, 1, 0], [2, 1, 1, 0], [0, 1, 1], [2, 0, 1, 1]]
  cosets := [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  cosetMult := 6
private def chA4m : ChannelData where
  hGens := fun | ⟨0, _⟩ => ⟨11, by decide⟩ | ⟨1, _⟩ => ⟨44, by decide⟩ | ⟨2, _⟩ => ⟨31, by decide⟩
  hChi  := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -1
  hWords := [[], [2], [0], [2, 0], [1, 1, 0, 1], [2, 1, 1, 0, 1], [1, 0, 1, 1], [2, 1, 0, 1, 1], [1], [2, 1], [1, 0], [2, 1, 0], [0, 1], [2, 0, 1], [0, 1, 0], [2, 0, 1, 0], [1, 1], [2, 1, 1], [1, 0, 1], [2, 1, 0, 1], [1, 1, 0], [2, 1, 1, 0], [0, 1, 1], [2, 0, 1, 1]]
  cosets := [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]
  cosetMult := 6
private def chD5p : ChannelData where
  hGens := fun | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨30, by decide⟩ | ⟨2, _⟩ => ⟨31, by decide⟩
  hChi  := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1
  hWords := [[], [2], [0], [2, 0], [1, 0, 1], [2, 1, 0, 1], [0, 0, 0], [2, 0, 0, 0], [0, 0], [2, 0, 0], [1], [2, 1], [1, 0], [2, 1, 0], [0, 1], [2, 0, 1], [0, 0, 1], [2, 0, 0, 1], [1, 0, 0], [2, 1, 0, 0]]
  cosets := [⟨0, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩]
  cosetMult := 5
private def chD5m : ChannelData where
  hGens := fun | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨30, by decide⟩ | ⟨2, _⟩ => ⟨31, by decide⟩
  hChi  := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => -1
  hWords := [[], [2], [0], [2, 0], [1, 0, 1], [2, 1, 0, 1], [0, 0, 0], [2, 0, 0, 0], [0, 0], [2, 0, 0], [1], [2, 1], [1, 0], [2, 1, 0], [0, 1], [2, 0, 1], [0, 0, 1], [2, 0, 0, 1], [1, 0, 0], [2, 1, 0, 0]]
  cosets := [⟨0, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩]
  cosetMult := 5
private def chsD5p : ChannelData where
  hGens := fun | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨30, by decide⟩ | ⟨2, _⟩ => ⟨31, by decide⟩
  hChi  := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => 1
  hWords := [[], [2], [0], [2, 0], [1, 0, 1], [2, 1, 0, 1], [0, 0, 0], [2, 0, 0, 0], [0, 0], [2, 0, 0], [1], [2, 1], [1, 0], [2, 1, 0], [0, 1], [2, 0, 1], [0, 0, 1], [2, 0, 0, 1], [1, 0, 0], [2, 1, 0, 0]]
  cosets := [⟨0, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩]
  cosetMult := 5
private def chsD5m : ChannelData where
  hGens := fun | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨30, by decide⟩ | ⟨2, _⟩ => ⟨31, by decide⟩
  hChi  := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => -1
  hWords := [[], [2], [0], [2, 0], [1, 0, 1], [2, 1, 0, 1], [0, 0, 0], [2, 0, 0, 0], [0, 0], [2, 0, 0], [1], [2, 1], [1, 0], [2, 1, 0], [0, 1], [2, 0, 1], [0, 0, 1], [2, 0, 0, 1], [1, 0, 0], [2, 1, 0, 0]]
  cosets := [⟨0, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩]
  cosetMult := 5
private def sec0p_keysTree : Nat := 0x14f685bd2174e85d39d4d685b52174c85d31d0b284ac2130a84c29d09284a42130884c21ce76859ba16e685b99ca72849aa12a684a99ca6e839aa0ea683a99ce548513a14e485391ca508412a10a484291ca4e8392a0ea483a91cc36858b216c285b09c832848a2128284a09c82c830a20c8283209c6368589a166285989c6328489a126284989cc148503214c085301c81084022108084201c80c830220c8083201c41485012144085101c41084012104084101c1566055940f6603d940d6603594076601d94036600d94174605d140f4603d140d46035140546015140146005141126044940b2602c94092602494072601c94032600c94130604c140b0602c1409060241405060141401060041416e605b9414e6053940ae602b9406e601b9404e60139416c605b1414c60531408c60231402c600b1400c60031412a604a9410a6042940ea603a9406a601a9404a601294128604a141086042140c8603214028600a140086002141666059941266049940e66039940a66029940266009941446051141046041140e46039140a46029140046001141626058941226048940c26030940826020940626018941406050141006040140c060301408060201404060101401640051001240041000e40031000a400210006400110002400010174305c8c152305c0c150304c0c16e30538c12e30438c16c30530c12c30430c0ec305a8c14a304a8c10a303a8c0ca305a0c148304a0c108303a0c0c8302a0c16630518c12630418c0e630318c0a630218c16430510c12430410c0e430310c0a430210c06430588c14230488c10230388c0c230288c08230188c04230580c14030480c10030380c0c030280c08030180c04030080c176205d08154205c88152204c8817020540813020440816e20538812e2043880ee205b0814c204b0810c203b080cc205a8814a204a8810a203a880ca202a881682052081282042080e82032080a82022081662051881262041880e62031880a62021880662059081442049081042039080c42029080842019080442058881422048881022038880c22028880822018880422008881602050081202040080e02030080a020200806020100802020000801610050401210040400e10030400a1002040061001040021000040000
private def sec0p_kt_1 : Nat := 0
private def sec0p_kt_z : Nat := 0x602c14090401c0c050200c0401
private def sec0p_kt_zz : Nat := 0x2d5c6e371b8dc6e371b8dc6e3712c962e371b8dc6e371b8dc6e3712b958ab71b8dc6e371b8dc6e3712a14ca451b8dc6e371b8dc6e3712813c9c4d265c6e371b8dc6e3712592892482391ae371b8dc6e371229108642209007f71b8dc6e3711f0f4783b1d0e47037b8dc6e3711b0d46833190c4602f175c6e371168b0562a148a04e2612892e3711188842200f8783a1c0d86833710c05c2c150a04c24110803c1c0d
private def sec0p_kt_rw : Nat := 0x4e5c6e371b8dc6e371b8dc6e3714da6ae371b8dc6e371b8dc6e3714ca612f71b8dc6e371b8dc6e3714b2552893b8dc6e371b8dc6e37149245208f475c6e371b8dc6e37146a31168a44a22e371b8dc6e37143a190a8441a090371b8dc6e371401fcfc7d3e1ecf479b8dc6e3713c1dcec753a1cce471385c6e371379b8da6c359a8d2683399ae37132990c66230980be5e2e970b771
private def sec0p_kt_z3 : Nat := 0x5429d4ca55228d44a15027d3c9d
private def sec0p_kt_z2z : Nat := 0x8fc7637198bc56271187c36170983c1607017fbf5f6f97bbd5e6f177bb5d6e973b95c6e16fb75b6d96bb55a6d167b3596c963b1586c15faf576b95bad566b157ab556a9
private def sec0p_kt_zrw : Nat := 0x9047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa
private def sec0p_kt_ztri : Nat := 0xb6da6cb61aed66ab51a6d268b419ece66b3196ca64b21
private def sec0p_kt_zrwt : Nat := 0xb85bedd6cb5daad167b3592c762b057ebd5cadd6ab157ab552a752a853e9d4ca5d2a9147a35128742a04fe7d3c9dcea71379b4d26732984be5d2c95caa5127934924722
private def sec0p_keyToIdx : BasisKey → Nat
  | .one => getNTree 9 0 sec0p_kt_1
  | .z v => getNTree 9 v.val sec0p_kt_z
  | .zz u v => getNTree 9 (u.val * 12 + v.val) sec0p_kt_zz
  | .rw u v => getNTree 9 (u.val * 12 + v.val) sec0p_kt_rw
  | .z3 v => getNTree 9 v.val sec0p_kt_z3
  | .z2z u v => getNTree 9 (dirEdgeIdx u v) sec0p_kt_z2z
  | .zrw u v => getNTree 9 (dirEdgeIdx u v) sec0p_kt_zrw
  | .ztri a b c => getNTree 9 (triIdx a b c) sec0p_kt_ztri
  | .zrwt a b c => getNTree 9 (triPos a a b c) sec0p_kt_zrwt
  | _ => 369
private def sec0p_orbRepsTree : Nat := 0x24521552a53a5d2e16c200f070340200
private def sec0p_orbSzTree : Nat := 0x78141e0f018060f0780c1e0f0301801
private def sec0p_toOrbTree : Nat := 0x73d69d4cd4cc75d6bd42d42c5fd55d38d38c61d57d2ed2ec6fd47d20d20c5bd33d22d22c46d32d21d21c65d49d16d16c51d35d18d18c48d34d17d17c71d3dd0cd0cc5dd29d0ed0ec3cd28d0dd0dc6ed1fd0bd0bc5ad1ed0ad0ac67d3fd02d02c53d2bd04d04c3ed2ad03d03c64d15d01d01c50d14d00d00c76b76a72b72a74b74a6eb6ea70b70a6cb6ca68b68a6ab6aa64b64a66b66a62b62a5eb5ea60b60a5ab5aa5cb5ca58b58a54b54a56b56a50b50a52b52a4cb4ca4eb4ea4ab4aa46b46a48b48a42b42a44b44a40b40a3cb3ca3eb3ea38b38a3ab3aa36b36a32b32a34b34a2eb2ea30b30a2cb2ca28b28a2ab2aa24b24a26b26a20b20a22b22a1eb1ea1ab1aa1cb1ca16b16a18b18a14b14a10b10a12b12a0cb0ca0eb0ea0ab0aa06b06a08b08a02b02a04b04a00b00a6e96495a95094693c93292891e91490a90096c76265a85085865874c74e74e64c64274474464264063a63863873a73673283062e62e73072882c72c62472662672462072262272061c61a71a61c71671861871661461071261271060e60c70c60e70a70a80860670660870460270260470080070066e26c46426235a55a25055835845024c44e44e34c34624244444434234033c23a33833843a43643253223032e32e43042852c42c32822442632642432042232242031e21c31a41a31c41641831841631431421041231241030e30c40c30e40a40a50a20830640630840430240230440050040030026e16415a15014613c13212811e11410a1001000
private def sec0p_poTree : Nat := 0xf156911e2a9221e53e4478a6489e14b910f28f223c51244f0a1489e140911e27f22784fa443c9dc88f13a913c271223c4de44789b489e12c913c257223c4aa44f094488f127911e24d223c48e443c91489e14090bc27f21784fa42789ec84f13a9085273213c4e242f09b484793590bc25921784ae42f095484f129909e251217849a423c92c84f122908524321785a154f0b3aa9e166553c2caaa7859154f0b1aa9e162553c2c2aa7857154f0adaa9e15a553c2b2aa7855d5478ab2a8f155553c2a0aa7853d54f0a72a9e14d553c296aa3c5295478a4aa9e144553c286aa7850954f0a0aa9e13f551e27caa3c4f554f09c2a9e137553c26caa784d554f0982a9e12f553c25caa784b554f095aa8f12a551e252aa7849154f091aa9e122553c242aa3c4295478822a8f0fe551e1f8aa783915478712a9e0e0551e1b8aa3c36954f06c2a9e0d6551e1a8aa3c3395478652a878c8553c188aa78301543c5f2a9e0ba553c16caa1e2d15478582a8f0ac550f154aa785a152f0b3aa5e16654bc2caa97859152f0b1aa5e16254bc2c2a97857152f0adaa5e15a54bc2b2a97855d5278ab2a4f15554bc2a0a97853d52f0a72a5e14d54bc296a93c5295278a4aa5e14454bc286a97850952f0a0aa5e13f549e27ca93c4f552f09c2a5e13754bc26ca9784d552f0982a5e12f54bc25ca9784b552f095aa4f12a549e252a97849152f091aa5e12254bc242a97843152f0852a4f10954bc210a97841952f0822a4f10354bc204a97840152f07f2a4f0fd54bc1f8a93c3ed52f07d2a5e0e454bc1c6a978389527870aa5e0e054bc1bea97837952f06e2a4f0db54bc1b4a93c36552f06c2a5e0d754bc1aca97835552f06a2a4f0d354bc1a4a978339527866aa5e0ca549e192a93c321523c63aa5e0c454bc186a97830152f05faa4f0be548f17aa9782e952f05caa5e0b654bc16aa93c2d1523c59aa5e0b0549e15ea9782b1527855aa4f0aa548f152a93c50d3af0a1274f1414ebc27e9d3c4f93a789ea74f1374ebc26c9d3c4d53af091a74f1224e9e2429d3c3213a7863a75e0c44ebc1869d783013af05fa74f0be4e9e17a9d782e93af05ca75e0b64ebc16a9d3c2d13a7859a74f0aa4e9e1529d062813a3c4fa74789e4e8313a9d784fcba789f174f13d2ebc2465d3c488ba7890975e0ba2ebc1725d782d8baf05a974f0b42e9e1665d3c2a8ba7854974f09e2e8613a5d0f198ba062e975e1642e3c2c65c78588b8f0b0971e1442e3c2865c78508b8f0a0971e13f2e1e27c5c3c4f4b8789c171e1362e1e26a5c784c0b8f097971e12e2e3c25a5c784acb87895170f1292e1e2485c78488b87890970f10c2e1e2165c78420b8f083971e1042e3c2065c3c408b87880971e0fe2e3c1fa5c783e8b8f07c971e0da2e3c1b25c78360b8f06b971e0d62e3c1aa5c78350b8f069971e0d22e3c1a25c782e8b8f05c971e0b62e3c16a5c3c2d0b87859971e0b02e3c15e5c782b0b8f055970f0aa2e1e1525c3c298b87852971e0a12e1e13c5c3c274b8784c970f0852e1e1085c3c20cb87841170f06d2e1e0d05c0f19cb87831170f05e2e1e0ba5c0f170b8f0b396cf1662d9e2ca5b7858cb678b116cf1612dbc2a05b7853cb6f0a716de14d2dbc2965b3c528b678a496de1302dbc25e5b784b8b6f09696de12b2d9e2545b3c4a4b6f09216de1232dbc2445b78484b6f08116de1012dbc2005b783fcb6f07f16de0fd2dbc1f85b783ecb6f07d16de0f92dbc1c45b78384b6787016cf0df2dbc1b85b7836cb6f06c16de0d72d9e1ac5b3c354b6f06916de0d12dbc1885b7830cb6f06016de0bf2d9e17c5b3c2f4b6f05816de0af2dbc1585b782acb6785516cf0a92dbc14a5b3c288b6785096cf09f2d9e13a5b3c264b6784b96cf08c2dbc1145b1e224b6784316de0842d9e1065b1e208b6784096cf0762dbc0ea5b781c8b6783896c3c702d9e0c65b78188b6782f96de05e2d9e0ba5b3c170b61e2d96de13f081e27c103c4f420f091840f122081e24210782e820f05c841e0b6083c16a103c2d0207859840f0aa081e152103c27820184e840f06d081e0d8103c1a4207834040786608030ba103c17020782d8403c1a080182010785901ef0b183de16207bc2c20f785101ef0a183de14207bc2820f784fc1e789f03cf13d079e2700f784d81e789a83de13007bc25e0f784b81ef09683de12b079e2540f3c4a41e789203de122079e2420f3c4301e788583de10807bc20e0f784101ef08183cf102079e2020f783f81ef07e83de0fa07bc1f20f783681ef06c83de0d807bc1ae0f783581ef06a83de0d407bc1a60f783481ef06883de0ba07bc1720f782d81ef05a83cf0b4079e1660f782c01ef05783de0ac07bc1560f3c2a81e785483cf0a6079e14a0f782841e784f03cf09d078f1360f3c2641e3c4c03cf09707bc10e0f782181ef04283de084079e1060f3c2081e784083de06d07bc0d80f781a41ef03403c786707bc0c60f781881ef02f83de05e079e0ba0f1e1701e782d83cf054079e0780f3c0ec1e781d03cf039079e0420f3c0701e1e0d83cf015079e0220f3c0401e1e0783de167071e2cc0e3c5941cf0b1838f162071e2c20e785401cf0a7839e14e073c29a0e7852c1c78a5038f149073c2600e784bc1cf097039e12d073c2560e3c4a81c7894839e124073c2460e784881cf090839e102073c2020e784001cf07f839e0fe073c1fa0e783f01cf07d839e0fa073c1f20e783881cf070838f0e0071e1be0e783701cf06d839e0d8073c1ae0e3c3581c786a839e0d2073c1a20e783101cf061839e0c0073c17e0e3c2f81c785e839e0b0073c15e0e782b01cf055838f0aa071e1520e782941c7851038f0a1071e13e0e3c2741c784c838f098071e12e0e782301cf0450387889073c10c0e782101c78418387882071e1020e781d81cf03a839e072073c0e20e1e1c01cf031839e062073c0be0e781781c782e838f05c070f0b60e3c1501c7829038f044073c0840e1e1041c781e839e03b071e0740e1e0e41c781c038f02b073c0540e7809c1c78130383c25071e02c0e780541c7809039e011071e0200e3c03c1c1e07038f14306bc2840d3c5041af09f834f13e069e27a0d3c4dc1af09b034f13506bc2460d3c4881a7890834f0c8069e18e0d783101af061835e0c006bc17e0d3c2f81a785e835e0ba06bc1720d782d81af05a834f0b4069e1660d3c2a81a785483430a0069e13e0d3c2781a184e834f075069e0e20d3c1c01a7836835e06c069e0d20d781a01a7833834f06606860ba0d3c1701a782d834182e069e0540d3c0981a78128347824069e0420d780801a780e835e01c069e0360d3c0681a3c0c8343010069e01e0d3c0381a0c06834f14300bc284013c50402f09f804f13e009e27a013c4dc02f09b004f13500bc246013c488027890804f0c8009e18e017831002f061805e0c000bc17e013c2f802785e805e0ba00bc17201782d802f05a804f0b4009e166013c2a802785480430a0009e13e013c27802184e804f075009e0e2013c1c0027836805e06c009e0d201781a0027833804f06600860ba013c17002782d804302e009e054013c098027812804f024009e042017808002780e805e01c009e036013c06802780c8043010009e01e013c0380218068041804008f006011e008020c00804f122000a242003c2a8007854800309d00030ba001e170003c2d8001810000f01e001e0380018068003001000040000
private def sec0p_toPairTree : Nat := 0x9c3fb70e09c43b6fe09c30270d09c3bb2fd09c4f670609c4b66f5e2c4b630509c5762f409c1c270909c23bef7dbc3ecf0c09c5acefcc6c3ecb0c00c5acafc00c57271296c165af4d1c0c03149cc0e72f100c4c031297c1a5ef5f1c24031190c2642f800c42a70e00c3ea6fe00c38030d00c32a2fd09c28030b00c2a2efa00c24030800c1e2af709c14270682c120af309c08270388c0622f000c18030500c120ef300c0c030200c0606f009c00030000bfe02eef6b83da9cf3b93cea0f5b8fd69fefb37be89f1b3fc68becb4bb28ee8b9ba2a2eab9faaa3e4b779299e6b6f9a97e2b678a95dfbb37ea8e1bab86a6dbb536e90ddb5b7692d8b1f6283d4b2b5286d6b2f5a87d0b134280d2b0f4a7fccb5b3292cfbab3ea6cabb32aa8c6b531a90c9b672695c2b570a91c5baf16a7c0baf02a7bcb56f291beb62fa94b8ba2e2a4bbb72ee98b6ba2daa4b2b46ca8db5b72d698aeb9abaa2b1b76c699acb9eb2a3a8b4aa28eabb6eae97a4b3a928aa6b8a9a9ea1b8a869ea2b7e8a9b9eb3a7a8a9bb2e6e879db12768096b1e5a8398b2a628694b0e527f90b3e428b92b924aa08db8e369f8fb823e9c8ab362a8987b261e8589b0a267e82b1a0a8284b26128580b0a027eef8f7b241db90f4a3bc690ef244b2902a2419e8fa523b8a8f6023aec82b89bdec8934a21d86db6200cc83ba210cf71b59bac2837aa11c571f51b9c071eedc0ea712e212d480eda12b288ec5c1ae70eba10d6812a224ac846b1c4ef81b99bfdb83349b2c6832f9bcb2826adbf9d6ce6e049b6ea75fd9680261b99880e59b6946ca4207e4707760ed06cf25bdbc836d5c0a882a2a069488625b18780a1db8897f211b8827fe09b58480a0220807f201b1ef20fb150ec21f88ecec5cb6c89d25bf60e5d851b4881cc553a156cf3d758e9c62270953ea55f14f6d43a300f6bc22aecefea3cee158d4526d958b25c6c886b13c2b8f2ae55b594aa85cab157ac3cea087ef53398eedb54b48e1c654af8ebb253eacee9e21274e29b52a6ce99d50e5946983a261499639650e194206414de43c37554d038b24ecbc54ed4efa8542294c945be2883893821d488739e25428439e0945823921148805ba0142803820080ef11fb04bdb1374845c6136f04eb212aa04b9e12250458a11e00448003876fc1dbf476fe1dbec26fc09bf426fe09bed4af552bcd4af452bc942f550bcd42f450bc826f709be14af709bd94afe52bf54afcb3bec52fe14bf452fc14bec76f41dbd476f396bc942f01dbc476f09cbbc52f514bd052f314bc876f71dbe142f790bd942fe50bf542fca9bec02fe00bf402fc00bec26fa14be802fa00be402f814bdc02f700bd826f409bd426f382bc94af009bc426f088bbc02f500bd002f300bc802f114bc002f000bbd42ee14bb802ee00bb7dadef6a6bcee1f3a77d6e1f5a77beccefa23c6ccf1a23b2d0eca33a2e5e8a87aae5eaa8792dae4a5b9adae6a5b8ad7e2a4f7ee9dfa9786e9e1a976ed3dba3f76d3dda3f62c5d8a0752c8d4a135ac8d6a1342c1d09f74ac1d29f732d3cca3f3ee9cfa972ae9caa971ad3c6a3f22d7c8a4f0ad3c2a3f16e9c5a9702e9c0a96f2d3bca3efad7bea4ee2e5b8a86eedabba5adae5b6a86cad0b2a32d6dab5a5abae5aea86c6dab1a5ab2e5aca86a2d0a8a32aedaaba5a92cca4a229ae1a6a7686e1a1a768adea2a6a7acc9ea226ec89ba1276c19d9f65ac596a0662c898a1252c1949f642cc90a224ae192a7636e18da763ade8ea6a2acc8aa221ec887a1226c1899f60ac582a0612c884a1202c1809f7be3cec8ff6e42d08e71a42bc90aca3fa88fe7a3c948e62a3c808e7b208e26efb222d087f61b4d87fb320be883f3dc5d66df0a0bea83f15c5d46df01c5bb6fae1c2b883f5201b683eca22b16fab9c2ae83f5a01a888ab20fac70a9205e66fb6e0bd26c31a0bbe6eeca08ab6fa75b09b8066db79d7ee59fe986de6201966d251b09081791bedd82f41b0c86eef20bb56faa2088a816521f896c21e01876de25fb846de09fe826d212018087e01fb806c3bc82ec53bb085e23abb170db223416dd838f6144d01ff3151e85573cf4d639b1888c2547a955c53d350e6c03d2f088bb3b6e0f1b85575147b6556c970b2216c4edae3c6b955d651ea170ac556b0f1a8216914be63b76d51d237f1951be3aac94eab3b678829d37e6d479b39a75419651260e69851e58e39437e507f9052f90eddd54740dfc83aaf151b53b6a14e8a52e516d8a20a24df8751e1ce68950610e68251208e38451e016d8050600df801ffbc46ec1276c4cd010f184cbc132c849a812678469410e28468010e000d01bb006eb01ba806e901ba006e701b9806e500bb002eb00ba802e900ba002e700b9802e501b9006e301b8806e100b9002e300b8802e101b8002e000b7c02de01b7406dc01b6c06da00b7402dc00b6c02da01b6402d900b6002d701b5806d501b5006d300b5802d500b5002d301b4802d200b4402d001b3c06ce01b3406cc00b3c02ce00b3402cc01b2c06ca01b2406c800b2c02ca00b2402c801b1c02c700b1802c501b1006c301b0806c100b1002c300b0802c1f6aebda6a01b03ce7bf5af3d66eefabbbe5001affc677ecadbb261e8adfa26301afbaa7301af79271e6ac79a56e2aeb8a6a00b037e7be1af3866edbabb6e5000aff7677d8adb6261d4adf526300afb5a7300af74271d2ac74a5601af3327901aef3e6c01aeb2a7cc6ab71a4e01ae7266701ae30a6501adf167401adb027501ad6f25fbfac2fe5400af2e27900aeeee6c00aeada7cb2ab6ca4e00ae6d66700ae2ba6500adec67400adab27500ad6a25fabac2ae5401ad2925c00ad29a5c01ace865a00ace8e5a00aca7a5801ac66e6f00ac6766f01ac25a5d00ac2625d00abe525201aba427800aba4a7801ab6366800ab63e6800ab22a4c01aae1e4a00aae264a01aaa0a4800aaa124800aa60246ef8c39a36db8c34a36c68bafe34b28baae349e8e252328a8b2022aec7ab89a3db87bbe1ed867761eacc7e3a1eccf69759abc27bba9f2c56b7519fc06beeda5ea6aee1f8d47b2d9fab2872c5ade867eb9eed67cb1a1cac7d2b1afef7939999db7934999c678afd97b278aad979d69e6df09b69e75f09679a619b9879a599b94657c5f6e46a775f6d06a725a1bc7a2d5a1a87a229e08a86a25938777a1d938977a11918277209918477202188076a018fef1dbb130e61f388d2db5b36c76ef5b360ccd84c3487ccc4fba132cf35358dac61d30934ea4e314dcd433b00debf1eaecd4ea36ae13ed44cad940b25aac874b1373a0ceae4d35938c65aab13aac37aac7aef4ab98c8db4ab48c8c64a2fcc6b24a2acc69e1fa74d69b4da6cd69d4da592c9832a612c9632a50c4941e3c53ce4363753cd036324d0bc4bad4d0a84ba29268a5a228728930a1d248730a25248430209228230211228059a0120802fa0070ef0eb9840db0eb4840c60e2fc3eb20e2ac3e9e10a503c8a0da00348003006a801a9c06a601a9406a401a8c06a201a8402a800a9c02a600a9402a400a8c02a200a8406a001a7c069e01a7402a000a7c029e00a74069c00a70029b00a68069901a60069701a58029900a60029700a58069500a54029400a4c069201a44069001a3c029200a44029000a3c068e00a38028d00a30068b01a28068901a20028b00a28028900a20068701a18068501a10028700a18028500a10068300a0c028200a040680019fc067e019f40280009fc027e009f4067cf69a4067b019e80679f59b40678ef93c0677019d80675ec9800674e89880673019c80671019c0066fe6954027ce29a4027b009e80279e19b40278db93c0277009d80275d89800274d49880273009c80271009c0026fd2954066e019b4066c019ac066a019a40668c6934066701998066501990066301988066101980065f01978065dbf94c026e009b4026c009ac026a009a40268b2934026700998026500990026300988026100980025f00978025dab94c065c0196c025c0096c065a01964025a0096402580095c06560195402560095406540194c02540094c02520094406500193c02500093c064e01934024e00934024c0092c064a01924024a0092406480191c02480091c024600917be2fe68d76e2fd28d71a2dbf8ceca2dab8ce7a37948c62a2b808a7b1e9e268b6e1def877619cd87a731f7e87af3da4d66ab09edea7c715acd467b01aebb693a9aab87df51ebb67e6ca1bb16b3a19eae7b759f1c686eb1f3ac6bbbde3e66636de3d266319e1bf65ac9e1ab65a75a69b7be6da69d7be59e59866a61e59666a5194f17d791a8dd7d741a8c9682f1e7b5682a1e78a77e2a198964a1ddd8764a25dd8464209db8264211db8085e01d98063bbc75ec4bf987be23476d6bdb1d7bd6bd832f612fd21ef313de84c73cd3d63671873c24cfa937c536f50cdc0376fc79bb34fa8d9b84f75131b64fec969b21cec4dbe8336b933d64df1969ac4e6b0ddab1e7bd29e631f6d29d231f1927bf316c927ab316787d9d3566d359b3567535964ae60c9984ae58c99430e5077f14ef90d7dd4ef40d7c933ef12db533ea12d8a49629678a1c624c18748e1cc18948e10bf8248608bf8448601658047e00bd801bfbc39e60ff6c39d20ff1837bf0f6c837ab0f67841940ee2835800ce000b0990c16440590c164208900264108904223f0790c0e440390c0e42069001e41069041a3f098f4163d058f8163c078f40e3d038f80e3c048f40a3d028f80a3c05904124004904123f039040a40029040a3f0490c0a43029100a420890c06440190c06420690c02440090c024201904024100900023f088f4063e018f4063c068f4023e008f4023c068ec0a3b028e80a39088ec123b048e81239038ec163b038e80e39078ec063b018e80639098ec023b008e80239098b8262d098c0262f088b8222d088b0222b088c0222f068d01a33078d01e33068d81a35078d81e35068c81a31078b81e2d078c01e2f068b81a2d068b01a2b068c01a2f088d02233098d02633088d82235098d82635088c82231058c0162f058b8162d048c0122f048b0122b048b8122d028d00a33028d80a35038d80e35038d00e33028c80a31038c00e2f038b80e2d028c00a2f028b00a2b028b80a2d048d01233048d81235058d81635058d01633048c81231088e02237068e01a37048e01237028e00a37008e00237018d80635008d80235018d00633008d00233008c80231018c0062f008c0022f018b8062d008b8022d008b0022b068a81a29088a82229028a80a29048a81229008a80229088981a27068982227048980a27028981227008a00227008980225ec75b898cda85bba16d862f61d6cc763a1d6cf633598dc275b15d7c5637098bc0636ed8cea636e1d8d475ad9d8b285ac58dae62eb9d6b175f1a16ac75eb18dee757998ada757498ac6756f98ab2756a98a9d6366dd79b63675d79675a618b9875a598b9462a41d8e463649d8d06363d8cbc75a358ca875a29d58a85a2189867521989887521189827520989847520215807520189ee1b3b11ce61b788bbda593686cee59360bad8473486dcc47ba11ccf2ef58bcc61b3091cc547714bcc22eb00bcbe1b6ecbbea2f2e11ed4472d91eb2592c86cb12f2b8baae472c51dc6592b11dac2f2a86dee46f98b9da46f48b9c646ef8b9b246ea8b99e1ba74bc9b4766cbc9d476591c982ea611c962ea50b9941b6411ee42f2491ed02f23cbbbc47234bba8472291b8a592286c882e2191a862e2211a842e2091a822e2111a8058e011a802e2006bee0c39831da0c34831c60c2f831b20c2a8319e0ca50318a0c2002f800289e242688c9a242688822230989022240888896242488c9224248881a23078901a240688892212088482202087c9a21228848a202287c86212388486202187c16240488c1224048880e240288c0a24028887e241e8907a231e8888e242288c8a242288886242088c82242088806240089002230088896211f8807e211f87c9e211e8807a211e87c1a21028840a200287c22210488412200487c0e21058840e200387c1e210188406200187c26210088402200087c261c0986c261e09874221c0886c221a08864221e088749e1c2786c9a1c2686c9e1e278749a1e268749a1a268641e1c0786c1e1e078741a1c0686c1a1a068641a1e06874961c2586c921c2486c961e25874921e24874921a24864161e05874161c0586c121e04874121a04864121c0486c8e1c2386c8e1e238748a1e228748a1c2286c8a1a228640e1e038740e1c0386c0a1e028740a1a028640a1c0286c861c2186c861e21874821e20874821c2086c821a2086492182485c9a182685c82182085c8a182285c7a181e85c7e1e1f8747a1e1e8747e1c1f86c7a1c1e86c7a1a1e864061e01874021e00874061c0186c021c0086c021a008641a180685c22180885c0a180285c12180485c02180085c2216268581a16248581216228580a16208587a151e858021600857b1d0e36041a14088536181d874335d3ce7433981cd62309d0c574f1588c26070188ba606e588b974ee9d0b774c0a14b1622b981ae742c5d304852b1d3ac62291c9a65d699c9a45d681c9a25d689c9a05d675889b74e6d889d74e59d09860661d09660679759174e4d889374e45888e60631d08c60639d09e7240214885d619c9865d621c9845d609c9825d611c90084e01c9805d7b862ec4479862e32bf695eda18b495ed82bf6111d218b3518ce44738afcd2df1862c24471518c52df08afc02def862ba2bee4b7b9462e911b7462c95eb218ac4b7ae2beb911b1462a95eac462b0b7aa18a9105a628e9905a428e8105a228e8905a028e78619d2de6d189b2de75189644660af9844658af9e28e5062914624cb79346244b78e2be31118c2be39119e416295e8a18a20a38641618a38841610a38241608a384416015d8041600a380187b826e609b6826d209b1826be09ac826aa09a78259409a282680096000915848561115840560f01848061101840060f14848521114840520f00848021100840020f15838560d15830560b14838520d14830520b15828520a148245208158105603158085601148105203148085201158005200147fc51fe01838060d01830060b00838020d00830020b01828020a0082402080181c56060181806050081c5206008180205018100603018080601008100203008080201018000200007fc01fe017f455fc017f005fb007f451fc007f001fb017e805f9157e055f7017e005f7157d855f5017d805f5017d005f3157c855f1017c805f1157c055ef017c005ef007e801f9147e051f7007e001f7147d851f5007d801f5007d001f3147c851f1007c801f1147c051ef007c001ef157b855ed157b055eb157a855e9157a055e71579855e5017b805ed017b005eb017a805e9017a005e70179805e5147b851ed147b051eb147a851e9147a051e71479851e5007b801ed007b001eb007a801e9007a001e70079801e51579055e31479051e31578855e11478851e11478051df1577855dd1477851dd1577055db1477051db1476851d90179005e30079001e30178805e10078801e10078001df0177805dd0077801dd0177005db0077001db0076801d90176005d70076001d71575805d61475801d61475451d40075401d4ec73f89840174c01d3d860361cf1574855d1cf61759820174805d1c56175182c061eed85ea60851d21474451cf01742c585e860801d20074401d00073eb1871573b997d1473b497d15736fd7c14736ad7c9d5e055cb9b5e051cb1572a61761472a5976945d005cee45f401ced05f7257c01736d57c0073401cc1472625780172e1d780072e11760172a09760072801c9007220174ef19fb110e41ab88b2db58b6c67ef58b60aed8443406acc44fa112cf2cf58b0c61930913ea44b14b3d42c300b5bc192ecb3ea2c2e113d444ad916b257ec864b12cfa0b0ae44f5912a857eb116ac2d6a064ef43b98abdb43b48abc642efcaab242eacaa9e18e74a69b4226ca69d42259069829261069629250a294183c50ee42af750ed02af24aabc42ed4aaa842e290a9457228638929a1d088729a25088429209068229211068057201048028a0060ef0af902edb0af402ec60a2f028b20a2a0289e09e50248a09e0024800202dc70171c05c6017142dc40171005c30170829c70071c01c60071429c40071001c3007082dc10b7002dbf0b6f829c10a70029bf0a6f82dbd0a6f429bc0a6ec05c10170005bf016f801c10070001bf006f805bd006f401bc006ec2dba0b6e42db80b6dc29ba0a6e429b80a6dc2db60a6d829b50a6d02db30b6c82db10b6c029b30a6c829b10a6c005ba016e405b8016dc01ba006e401b8006dc05b6006d801b5006d005b3016c805b1016c001b3006c801b1006c02daf0b6b82dad0b6b02dab0b6a82da90b6a02da70b69805af016b805ad016b005ab016a805a9016a005a70169829af0a6b829ad0a6b029ab0a6a829a90a6a029a70a69801af006b801ad006b001ab006a801a9006a001a7006982da50b69005a50169005a3016882da10b68005a1016802d9f0b678059f01678059d016702d9b0b668059b0166829a50a69001a50069001a30068829a10a68001a100680299f0a678019f00678019d00670299b0a668019b006682d990b66029990a6602d970b65829970a65829950a6500599016600199006600597016580197006580195006502d930b64829930a6482d910b64029910a640298f0a638059301648019300648059101640019100640018f006382d8d01634298d00634058c0162c018c0062c298a006282989006240587e25fc058800623617f0061c2d85016142d86016182d82016082d830160c057f0a61801860a61401850061005810a60c01830a6080182006040180005fc2d7d0b5f8297d0a5f82d7c0b5ec297c0a5ec057e015f4017e005f4057c015ec017c005ec017a0b5e02d790a5e029790b5dc2d760a5dc29760a5d02975015e40578005e40178015dc0576005dc0176005d40174005cfb866ec43f9066e22b76961da19b4161d82b7610fd019bc915e845784b4d72d31c65c24531114c42c708b1c02daf069f52d3acb4de4575115b6466cd60b3196c0b1ae2c6b914b04531d60ac45eb0b6a81a7b90de72b3690dd32b31d0cbe2a6cd0caa2a67868f12b3910ddd2b3410dc9432f0a9b5432a0a9942a250689042648a79242640a78f29635078d2963d078a40e295b8a17e20a78642618a78842614a58341e0ca58541e015b8040e00a18017fb82ae40ab682ad00ab1c29bc0b6cc29a80b6782c940b228238008e0007275c89971265c89970085c42572085c82170255c89171245c89170065c41d72065c81970245bc816f205b8816d265bc896f225b8896d215bc8d6f215b8856d055c81171045c81170035c80971025c809701f5c879721e5c47970235c88971225c88970215c88171205c88170015c80172005c40170255bc7d6e1f5bc7d6d275bc796e1e5bc796d065bc096f025b8096d085bc116f045b8116d035bc156f035b80d6d075bc056f015b8056d095bc016f005b8016d095a82569095b0256b085a82169085a02167085b0216b275a89d69265a89969275b09d6b265b0996b265a09967075a81d69075b01d6b065a81969065a01967065b0196b255a89569245a89169255b0956b245b0916b245a09167055b0156b055a81569045b0116b045a01167045a81169235a88d69235b08d6b225b0896b225a88969225a08967035b00d6b035a80d69025b0096b025a00967025a80969215a88569215b0856b205b0816b205a88169205a081672459891652659899652059881652259889651e59879651f5b07d6b1e5b0796b1f5a87d691e5a879691e5a07967015b0056b005b0016b015a80569005a80169005a001670659819650859821650259809650459811650059801650859099640659091640459089640259081641e58c79640059001630957c196006578215e245801d5f05588155f0458011610857c8d62065848960055840960025840d620357c096202578216120580195f21588115e205880d6124570995b26570915b20570895b22570815b095847d620758479620457c7d600257c79601e56c05620158401620058405600157c01600057c795c00578215b06570195b08570115b02570095b04570015d00570015bee153b0ffe61538c990656b68540856b6099d83ff4854cd40b38ffce26734a0c615308ffc540b14a0c226700a0be152e899b9282e502ba3fedd020256ac854b1282b899ae3fec5020456ab102ac282a854a43e2988da63e2908da03e2888da23e2808d9e14a74a09b40a6ca09d40a58ff9826660ff96266788d941524502932824d029128238998c3fe30998e3fe78f80056a28548823618f88623620f88423608f88223610f80056600f8802360052ee0639818da0634818c6062f818b2062a8189e05a50188a06200168001855581555c55561555405580155c05560155451581455c51561455401580055c01560055455541554c55521554451541454c515214544555014540514f14538554a1552455481551c514a1452451481451c55461451851451451005540154c05520154401540054c015200544055000540014f00538054d15530054c0152c014d14530014c0052c054a0152405480151c014a0052401480051c0546005180145005100543155080542015040143145080142005040540014fc553e154f4053e014f4553c154ec053c014ec053a014e45538154dc0538014dc5536154d40536014d40140004fc513e144f4013e004f4513c144ec013c004ec013a004e45138144dc0138004dc5136144d40136004d45534154cc5532154c45530154bc552e154b4552c154ac0534014cc0532014c40530014bc052e014b4052c014ac5134144cc5132144c45130144bc512e144b4512c144ac0134004cc0132004c40130004bc012e004b4012c004ac552a154a4512a144a455281549c51281449c51261449455241548c51241448c55221548451221448451201447c052a014a4012a004a405280149c01280049c01260049405240148c01240048c05220148401220048401200047c051e01474011e00474551c01470511c00470511b14468011b00468051600464051800460011700458551315448551515450051301448051501450050f1445451141444c51121444005110045401140044c01120044401100043c550e15434510e14434550b15430510b1443055091542051091442055061541c51061441c510301438050d00438010d01430050b00430010b0042851050142405080042401080141c05060041c01060041401040040fbc59ec3fb905de22700502db1640102d826360fed01745501154033c9dd626b1856014040500c5277509ac027ef056bb277a89a144045100143f804ffb215ac49de826801010040000ff003fab09fa815854fde625450fdd225454fcbf25050fcab25278559d24054fa9b24050fa153e6608e143e6588e942325051013f79095003f74095c925004fcb525000fc003ec50f88a1562490013ea1c90003ea108e013e6088e003e400f8003de008c80147bc1de40876c1dd0087181abc06ac81aa806a78199405628198005600050b3d804f6013d404f40b3cc04f3013c804f10a3d800f6003d400f40a3cc00f3003c800f10b3c02cef0b3b82ced0a3c028ef0a3b828ed0b3b028ec0a3ac28ea013c004ef013b804ed003c000ef003b800ed013b000ec003ac00ea0b3a42ce80b39c2ce60a3a428e80a39c28e60b39428e50a39028e30b3882ce10b3802cdf0a38828e10a38028df013a404e80139c04e6003a400e80039c00e60139400e50039000e30138804e10138004df0038800e10038000df0b3782cdd0b3702cdb0b3682cd90b3602cd70b3582cd50137804dd0137004db0136804d90136004d70135804d50a37828dd0a37028db0a36828d90a36028d70a35828d50037800dd0037000db0036800d90036000d70035800d50b3502cd30135004d30134804d10b3402ccf0134004cf0b3382ccd0133804cd0133004cb0b3282cc90132804c90a35028d30035000d30034800d10a34028cf0034000cf0a33828cd0033800cd0033000cb0a32828c90032800c90b3202cc70a32028c70b3182cc50a31828c50a31028c30132004c70032000c70131804c50031800c50031000c30b3082cc10a30828c10b3002cbf0a30028bf0a2f828bd0130804c10030800c10130004bf0030000bf002f800bd0b2f004bc0a2f000bc012ec04ba002ec00ba0a2e400b90a2e000b8012d428b6012dc00b7002d800b50b2cc04b30b2d004b40b2c004b00b2c404b1012b428b4002d028b3002cc00b2012bc28b1002c428b0002c000af002b800ad0b2ac2cac0a2ac28ac0b2a82ca90a2a828a9012b004ab002b000ab012a804a9002a800a9002a02ca60b29c28a60a29c2ca50b29028a50a29028a20a28c04a70129800a70029804a50129000a50029000a30028800a1ee160049fe416388970128368580028360970027f40580b274049d0b278049ec715c2c9a012682c9b0126c0497bc170289e00278289d00274009c01266cc570a26c009b0a268009a0026400980025ea05c0b2542c960a25428960b2502c930a25028939e16c04960125400960025404940124c00940024c00929416c2c900b24428900a2442c8f0b238288f0a238288c0a23628500124404900024400900123c048e0023c008e00234008c0022e0050ee073901cda073401cc706ef020b306ea0209e07e501f8a05200148001024890522814890522020860921c2087082141c89032280c890322018860721c18870621424830520c1484052081c830320c0c840320810830220c0884022081487042181087042140c8702218088702214108902224088a0222020890122804890122018890022800890022004870021c0086002142083012100483012081883002100083002081881022040880021fc2081042041080041fc0c81052040c80031fc1c81012040480011fc2481002040080001fc2474091cc2476091d42074081cc2072081c42076081d4187a061e41c7a071e4187c061ec1c7c071ec1878061dc1c74071cc1c76071d41874061cc1872061c41876061d4207a081e4247a091e4207c081ec247c091ec2078081dc1476051d41474051cc1076041d41072041c41074041cc087a021e4087c021ec0c7c031ec0c7a031e40878021dc0c76031d40c74031cc0876021d40872021c40874021cc107a041e4107c041ec147c051ec147a051e41078041dc207e081f4187e061f4107e041f4087e021f4007e001f4047c011ec007c001ec047a011e4007a001e40078001dc0476011d40076001d40474011cc0074001cc0072001c41870061bc2070081bc0870021bc1070041bc0070001bc206c061b4186c081b4106c021b4086c041b4006e001b4006c001ac2464061941862081881c69071901467051901065041982064021a81866031a414660219408660319c0c640219c086208198146906190106a041880c6a031982063061a01863081a01063021a00863041a02466011a81c66001a81064011a40864001a400680119c04660019c00660119404640019400640018c00620817c18600617c20600417c08600217c10600018400600017c205309158185a0615c18540614c2054071701c5608168145905158105704160105308158085d061600c5c05160085a0215c0858031640c560216408540214c2058051701856041741054031740c580416820550616c18550816c10550216c08550416c005e09160045d07160005d04158045c02158005c0016c005a0116404580016400580115c04560015c00560015400540014c20500614418500814410500214408500414400520014400500013fb817e607b6817d207b1817be07ac817aa07a78229407a28178004e000309134144e05134144c08128244b0812c2049071340c4e031340c4c061281c4b0612c18490911c14470512014460711c0c47031200c460411c08470212008460512c104a0412c10490312c084a0212c084904134084d02138084c08134044e01134044c06134004e00134004c0112c004b0012800490811c04480111c04460611c00480011c0046061140845021100843081141045041101043031141445031100c43071140445011100443091140045001100043090e02437090e82439080e02037080d82035080e82039060f8183d070f81c3d06100183f071001c3f060f0183b070e01c37070e81c39060e01837060d81835060e81839080f8203d090f8243d08100203f09100243f080f0203b050e81439050e01437040e81039040d81035040e01037020f8083d02100083f031000c3f030f80c3d020f0083b030e80c39030e00c37020e80839020d80835020e00837040f8103d04100103f05100143f050f8143d040f0103b08108204106108184104108104102108084100108004101100043f00100003f010f8043d000f8003d000f0003b010e80439000e80039010e00437000e00037000d80035060d01833080d02033020d00833040d01033000d00033080c01831060c02031040c00831020c01031000c80031000c0002f090a01829060982026070b41c28050ac1428040a4102a080a0082e060a80c2d050a80829020a80c2b030a0082b02098202a050b41828040b81026030b80c2a0809c182c0609c202c0409c082c0209c102c090a8042e070a8002e040a0042d020a0002d000b0042b010a8002b000a80429010a00029000a000270009820230609018230809010230209008230409000250009000230805c241a06078181b060601817080601c2007068201e05074141a0406c101c0405c201a02084181c03080141c02078081b020700c1d03068081d020600817080701420060681021040600c2103070101e08064181f06064201f04064081f02064101f00088241c010841c1c00084101a01080081a00080001f00078041d01070001d00070041b01068001b00068001900060001708050181506050201504050081502050101500058001500050001308040181106040201104040081102040101100048001100040000f80009cc0e69039300e4c035d40e6b039080e420357c0e55038e00e38035840e57038b80e2e035bc0e47038800e200356c0e33038880e22035180e32038840e21035940e49038580e16035440e35038600e18035200e340385c0e17035c40e3d038300e0c035740e29038380e0e034f00e28038340e0d035b80e1f0382c0e0b035680e1e038280e0a0359c0e3f038080e020354c0e2b038100e04034f80e2a0380c0e03035900e15038040e01035400e14038000e00035d80c7602dc80c7202dd00c7402db80c6e02dc00c7002db00c6c02da00c6802da80c6a02d900c6402d980c6602d880c6202d780c5e02d800c6002d680c5a02d700c5c02d600c5802d500c5402d580c5602d400c5002d480c5202d300c4c02d380c4e02d280c4a02d180c4602d200c4802d080c4202d100c4402d000c4002cf00c3c02cf80c3e02ce00c3802ce80c3a02cd80c3602cc80c3202cd00c3402cb80c2e02cc00c3002cb00c2c02ca00c2802ca80c2a02c900c2402c980c2602c800c2002c880c2202c780c1e02c680c1a02c700c1c02c580c1602c600c1802c500c1402c400c1002c480c1202c300c0c02c380c0e02c280c0a02c180c0602c200c0802c080c0202c100c0402c000c0002db80a64029680a50029180a3c028c80a28028780a14028280a00029b0086201d68095002560075802130084e02138074c01d08084402110074201d00073a01ce00738020e80836020c8093001cb8072e020c00828024b0082c01c90082601c98082401c80082201c88082001c70071a02068071c02058081801c60081601c50071002048071202040070e01c30080c01c38080a02028090801c18080601c20080401c08080201c10080002400080001db8036c01590036201168065a00d40065801160055000d30054e01538044c011180342015100544011080440010f0033a010e00438014e80536014c8063200cc0042e010b80530014a0062c014b0042800c90052601098052401080052201088052001078031c01068051a01070051601460041801458041401050031001448041201440040e01030050c01038050a01428060a00c20040601418040801410040201408040401400060001400040000db8026400968025000918023c008c802280087802140082802000080001
private def sec0p_rm_chA4p_tree : Nat := 0x2b56b54ab56b54ab56b54ab56b54b162c57b162c57ab56b54b162c57b162c57ab56b54b162c57b162c57ab56b54ad56ad4ad56ad4b162c57b162c57ab56b54ad56ad4ad56ad49f3a9d2a74a8d0a3427cea74a9d2a3428d09f3a9d2a74a8d0a3427cea74a9d2a3428d0a3428d09f3a9d2a74a8d0a3427cea74a9d2a3428d09f3a9d2a74a8d0a3427cea74a9d2a74a9d2a3428d09f3a9d2a74a8d0a3427cea74a9d2a3428d09f3a9d2a74a8d0a3427ce9b366cd9b366cd9b366cd932254a91265cb99325cb993244c992e5c9953264b972a4c897325cc97325cc992e64b97325cc912e64b99325cc972654c97325cc97325ca9322144850e2c28b0e2428d1a3c7851a3478f0e1478f1a3448b0a3c78d1a2c4870a3478d1e3478d1e1478d1e3468f1a3c3851a3c68f1e3478d122c28f1a3c68f1a3c68b121c283060c183060c183060c181
private def sec0p_rm_chA4p (a : Fin 369) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0p_rm_chA4p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0p_rm_chA4m_tree : Nat := 0x1222000112400011240001222000162c58a152a5499222000152a549962c58a1124000152a549962c58a112400000244400022480162c58a152a54992220000022480002444000004070f1a3050b120000f1a4070b1230500003c6901c2c48c14000101c3c68c142c48c142c480004070f1a2c48c140000f1a4070b1230500003c6901c3050b12000101c3c6901c3c68c142c480003c6901c2c48c140000f1a4070b1230500004070f1a3050b1200000000000000000000000000000000000182880e1430710003880a18000101c30500000060e1440610143880a1c3050e184000a203070e14406000038610144060e14000000000000000000000002021018002081840000184020800000101820200000000818108082010600201060808304100000210103060420200000030410084040c0800000000000000000000000000000
private def sec0p_rm_chA4m (a : Fin 369) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0p_rm_chA4m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0p_rm_chD5p_tree : Nat := 0x498f262c793262c98f262c793262c38705fc38705fc38705fc98f262c98f262c9931e2c98f262c98f262c9931e2c3830dfc3830dfc38705fc38705fc38705fc38705fc38705fb96ef5db96ed59bd76e5bb96ef5dbd76d59b96ef5db96ed59bd76e5bb96ef5dbd76d59bd76e5bbd76d59b96ee5bbd76f5db96ed59bd76e5bbd76d59b96ee5bbd76f5db96ed59b15ec57b15ec57b15ef5dbd76e5bb96ed59bd76f5db96ee5bb566c57b15ec57b15ec57ad5ab56ad5ab56ab5ab55a34a850a546a51a54e8d4a74a9d2a7528d4a14e951a942a539d3674d9d3674da7529d4a34a8d29b529d4a74a8d2a33a84d9d3674d9d3674f9d363c98f2a447912a4c7992654b8f2664b952e3ca97324cc911e5ca933244c971e2c48b122c48b121cb992e64995265448f325cc972a4ca9316447891624589162458d16243850a142850a142830a14181
private def sec0p_rm_chD5p (a : Fin 369) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0p_rm_chD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0p_rm_chD5m_tree : Nat := 0x14004c000284c013005000026500122200011240001222000130050014004c01426000130050014004c0142600011004801200440122200011240001222000112400012220000c144070b120000f1a3050b124070f1a0000b123c68c14000101c2c48c143c6901c0000f1a2c4901c0000c142c48f1a4070c14000101c3050f1a0000b12305101c3c68b120000000000000000000004070f1a3050b12000101c3c68c142c48000000000000000000000000000000000000000000600000000a002801014008001c00700180000e00300000040000000000000008001c0060014000002000700180050000000000000000000000000100000000000040000200200020020006000030008000000c002000000400000000000000000020006001000200000001000300080010000000000000000000000000000000000000000000000000
private def sec0p_rm_chD5m (a : Fin 369) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0p_rm_chD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0p_rm_chsD5p_tree : Nat := 0xb0030000182c00c002c0001630009140000a1200009140000b003000c002c00b180000c002c00b003000c160000a0024009002800a1200009140000a1200009140000a1200004042030302000070a0c084041c2880c00003021c28404000080c1010302203070a000070a0c0880c0000404101080c1c28302000080c101070a00003020c0870a20304040000000000000000000001c2880c0c08404000080c1c284040c080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def sec0p_rm_chsD5p (a : Fin 369) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0p_rm_chsD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0p_rm_chsD5m_tree : Nat := 0x386ce1a356edd9b86ce1a356edd9b264c173264c173264c17376add9b76add9b870d9a386ce1a386ce1a376ed59b260c973260c973162bd6b162bd6b162bd6b162bd6b162bd6a74aad4a74a8d0ab52a13284cb152c54911274aad4a74a8d0ab52a13284cb152c549112b529d2ab528d0a74aa132c54b15284c9112b529d2ab528d0a74aa132c54b15284c911203c80f203c80f203cb152c54a13284c9112b52ad4a74a9d2a3427ce9f3a7ce9f3a7ce9b386ce1b386ce1a386cc802a00016005c0150000c002c00a802e00b8000580180060014245091424509003000c002c00b122e00b802a00a802800893224c893224c013222c00c1a005801c0060f003400b004000e00306801e0078016007002000800182840a102840a1018010004000e003840c1e007801a006801400587121c487121c480121c283080c203080c202080c080
private def sec0p_rm_chsD5m (a : Fin 369) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0p_rm_chsD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0p_wits0 : List Nat := [0,0xf0,0x1e0,0x2d0,0x3c0,0x4b0,0x2d0805a0,0x34880690,0x3c080780,0x870,0x960,0x52880a50,0xb40,0x61880c30,0x1e0,0x2d0,0x3c0,0x4b0,0x870,0xd20,0x960,0xe10,0xd34,0xf00,0xf14,0xff0,0x10e0,0x11d0,0x11e4,0x988,0xf28,0x1040,0xb40,0xe4c,0x960812c0,0x52880a50,0x9d8813b0,0xa50814a0,0xac881590,0xb4081680,0xbb881770,0xc3081860,0xca881950,0xd2081a40,0xd9881b30,0x61880c30,0x1c20,0x1d24,0x1e28,0x1f2c,0x1e00,0xff081fe0,0x20e4,0x10ea821d4,0x22c4,0x11da823b4,0x24a4,0x12ca82594,0x2670,0x13b002761,0x2878,0x14b482968,0x2a58,0x15a482b48,0x2c4c,0x169e82d3c,0x2a30,0x16f882df0,0x159082b20,0x2ef4,0x17f282fe4,0x1860830c0,0x31b0,0x1950832a0,0x19de833bc,0x3494,0x1ac283584,0x1b468368c,0x1c20,0x1d10,0x1e00,0x1ef0,0x3750,0x20d0,0x3840,0x22b0,0x3930,0x2490,0x3a20,0x2670,0x2c10,0x2850,0x2a30,0x3b10,0x1e0083c00,0xff081fe0,0x1e7883cf0,0x1ef083de0,0x1f6883ed0,0x1fe083fc0,0x2058840b0,0x20d0841a0,0x214884290,0x21c084380,0x223884470,0x16f882df0,0x4560,0x4664,0x4768,0x486c,0x4920,0x250884a10,0x4b14,0x25f884bf0,0x4ce0,0x26e884dd0,0x4ed4,0x27d884fb0,0x4740,0x2850050a1,0x519a,0x294085280,0x5370,0x2a3085460,0x5550,0x2b2005641,0x5730,0x2c1085820,0x2c8885910,0x5a00,0x2d7885af0,0x2df085be0,0x5cd0,0x2ee085dc0,0x2f5a85eb4,0x5fa0,0x304886090,0x30c286184,0x3750,0x20d0,0x3840,0x22b0,0x3930,0x2490,0x3a20,0x6270,0x6360,0x6450,0x2ee0,0x6540,0x6630,0x31b0,0x6454,0x3480,0x6720,0x6810,0x6636,0x6876,0x6744,0x654e,0x348086900,0x10e0821c0,0x34f8869f0,0x11d0823a0,0x357086ae0,0x12c082580,0x35e886bd0,0x366086cc0,0x36d886db0,0x375086ea0,0x17e882fd0,0x37c886f90,0x384087080,0x1950832a0,0x38b887170,0x1ab883570,0x393087260,0x39a887350,0x3a2087440,0x3a9887530,0x3b1087620,0x3b8887710,0x3c0087800,0x78f0,0x7a08,0x7afc,0x7bda,0x7d50,0x7da0,0x3f4887e90,0x7f80,0x403888070,0x7cb0,0x40b088160,0x8250,0x41a008341,0x8458,0x429088520,0x8638,0x438088700,0x5190,0x43f8087f1,0x890c,0x44e8889d0,0x8b10,0x45d888bb0,0x8d0a,0x46fd88dfa,0x8e9a,0x47c588f8a,0x907a,0x48b58916a,0x9240,0x499809331,0x94c0,0x4ad8895b0,0x96a0,0x4bc889790,0x9880,0x4cb889970,0x9a88,0x4da889b50,0x9420,0x4dd089ba0,0x4e4889c90,0x4a8889510,0x5cd0,0x2ee085dc0,0x4ec089d80,0x9600,0x4f3889e70,0x4fb089f60,0x4b78896f0,0xa050,0x50a08a140,0x51188a230,0xa320,0x52088a410,0x52808a500,0x52f88a5f0,0xa700,0x53e88a7d0,0x54b08a960,0xa9ca,0x555d8aaba,0x55c88ab90,0x2670,0x2c10,0x2850,0x2a30,0x6270,0x6360,0x6540,0x34d0,0x6368,0x3200,0x672c,0x2ef2,0x56408ac80,0x13b082760,0x56b88ad70,0x14a082940,0x57308ae60,0x159082b20,0x57a88af50,0x58208b040,0x58988b130,0x59108b220,0x59888b310,0x5a008b400,0x5a788b4f0,0x1b3083660,0x5af08b5e0,0x19c883390,0x5b688b6d0,0x5be08b7c0,0x5c588b8b0,0x5cd08b9a0,0x5d488ba90,0x5dc08bb80,0x5e388bc70,0x4920,0xbd74,0x7fd0,0x576a,0xbe74,0x4740,0x2850850a0,0x7ad0,0x5fa08bf40,0x5730,0x2c8885910,0xc044,0x60908c120,0xc224,0x61808c300,0xc404,0x62708c4e0,0x51e0,0x442088840,0xc620,0x63888c710,0x9650,0x4fd889fb0,0x5d20,0x4ee889dd0,0x9a10,0x64008c800,0x5382,0x64590c8b3,0x8980,0x65188ca30,0x8b18,0x655d8caba,0xcc2a,0x66838cd06,0xcd70,0x67288ce50,0x5fc4,0x67a08cf40,0x5370,0x2a3085460,0x64508c8a0,0x8ac0,0x68108d020,0x460088c00,0x88e0,0x68888d110,0x451088a20,0x64c88c990,0xd214,0x69788d2f0,0x69f80d3f1,0xd4d0,0x6ae08d5c0,0x6b808d700,0xd7a0,0x6c488d890,0x6ce88d9d0,0x6d8b8db16,0xa6f0,0x6dd88dbb0,0x6e788dcf0,0x54680a8d1,0x3b10,0x6270,0x6ea08dd40,0x168082d00,0x6f188de30,0x6f908df20,0x70088e010,0x70808e100,0x70f88e1f0,0x1860830c0,0xe2e0,0x7db4,0x79e0,0x71e88e3d0,0x8264,0x41aa88354,0xc5e4,0x726a8e4d4,0x9434,0x4e5289ca4,0x8610,0x72d88e5b0,0x439488728,0xd4e4,0x6aea8d5d4,0x73668e6cc,0x1ba8001e0003e80000073c80e79106ea0007d000f000000,0x1ef0807951d1003a2041ef000794,0x1f68806a51d2e03a5c41f68006a4,0x1fe0806e01d4c03a9841fe0006e1,0x2058806071d6a03ad44205800606,0x20d0806401d8803b10420d000641,0x2148807471da603b4c4214800746,0x1dc403bc4077888ee21,0x1e0103c3c078788f009,0x1e3d43ccec799d0f1eb,0x1e7a43d5447aa80f3d3,0x1eb603da407b488f5b1,0x1ef0c3df9c7bf30f787,0x1f13c3e2707c4e8f89f,0x1e5a83ccd4799a0f2d5,0x1f3623ebc47d780f9b0,0x1f6983f34c7e690fb4d,0x1fa703f4e87e9d8fd39,0x1efd63f8587f0b8f7ea,0x1fece3f4987e938ff66,0x200283edd87dbb90015,0x201dc3da787b4f900ef,0x80e8101d1,0x8174102e9,0x81ee103dd,0x825d104bb,0x831890630,0x834010681,0x83b8814a1210c04218483b8014a0,0x84aa10955,0x8520816812166042cc4852001680,0x861710c2f,0x82c88186121a204344482c801860,0x871410e29,0x878c90fe1027b043f8009ec90f18,0x889391126,0x223d244b60896c911e8,0x8a2291444,0x22972456a08ad4914b8,0x8b4e1169d,0x8bd8852840154014a140550917b0,0x8c8011901,0x23322465b08cb691990,0x8d8091b00,0x236e2470f08e1e91b70,0x8eb591d6a,0x23cb647bf88f7f91e5a,0x904a12095,0x2425648368906d9212a,0x911312227,0x2461648ea891d59230a,0x925b124b7,0x93089248e026c04923c09b092610,0x938092700,0x24fe24a1e8943d927f0,0x950292a04,0x255824ad1895a392ac0,0x963112c63,0x25b224b868970d92d90,0x979412f29,0x261124c398987393088,0x98d0131a1,0x250a44ca40994892853,0x933081ae4267504cea4933001ae5,0x9a410154126c024d8009a4181540,0x9b2a13655,0x26e8c4dd109ba293747,0x2f5a80c81270b84e1742f5a00c80,0x9c9413929,0x2563c4e8509d0a92b1f,0x949a81ba9276584ecb4949a01ba8,0x9dff0172127b024f6009dff81720,0x9f3093e60,0x27e2e4fc549f8a13f16,0x28036502f8a05f9401a,0xa0fd941fa,0x285ae51054a20a142d6,0x28996515b8a2b7944ca,0x28dc251fe4a3fc146e0,0xa43c14879,0x29280528c0a51894941,0x29722532a4a65414b90,0xa6a814d51,0x29bb453b28a76594ddb,0x2a0d254564a8ac15068,0x1338001e00041000000a8c01518104ce00082000f000000,0x21c0805c92a4e0549c421c0005c8,0x2238805f02a6c054d842238005f1,0x16f8807302a8a05514416f800731,0x1dc4055500aaa08ee21,0x1e010558c0ab188f009,0x1eb604038080708f5b1,0x1f5423ea8c7d510faa0,0x2ac703c3e0787c95639,0x2aee23e1e07c3c95770,0x1fff83f35c7e6b0fffd,0x1e9843d5547aaa0f4c3,0x250804a11,0xac1215825,0x854890a90,0x2c2d0585b,0xac9215925,0x2850050a1,0x23a00087001310003c0acf8159f108e80026200438000f0,0x5fa40bf49,0x81d881b312b5c056b8481d801b30,0x2c9105923,0x2c1080c312b7a056f442c1000c30,0xae6a15cd5,0x2bb8a57ad0af5a95dc4,0xaffa95ff4,0x2c12a58610b0c296094,0xb18b96316,0x2c6ca59150b22a96364,0x2958052b1,0xb2c09167802620459e4098896580,0xb33896670,0x2cec25a0b0b41696760,0x9e5013ca1,0x254e24e9009d2092a70,0x2fac85f58,0x2d2824ddc09bb896940,0xb51e16a3d,0x260225ac00b58093010,0x2a4d0549b,0xb63085472015e0151cc057896c60,0x68de8d1bc,0x233c25b398b673919e0,0x683c0d079,0x239b2471188e2391cd8,0xb72d96e5a,0x2de965be80b7d096f4a,0xb870170e1,0x2e4365c9c0b9389721a,0x30f6061ed,0x2e7f65cd90b9b2973fa,0x64500c8a1,0xb5e905488014bc15224052f96bd3,0x29b80096e0140800498ba351746b0a6e00281004b700126,0x65420ca85,0x23834470608e0c91c1b,0x8d1c818b12eae25d5c08d1c018b0,0x64cc0c999,0x2d97c465208ca496cbf,0x688c816f92ed125da20688c016f8,0x8c2f01bd12ee6c5dcdc8c2f81bd0,0xbc0217805,0x2f1e85e790bcf2978f5,0x2f5c05ef40bde897ae1,0xbe7897cf0,0x2fb4c5f690bed297da7,0x2fda25ff04bfe017ed0,0xc06c980d8,0x302c860950c12a98165,0x3070261264c24c18380,0x30b9661aecc35d185ca,0x6e540dca9,0x296d261da4c3b414b68,0x292d062184c43014969,0x311e862780c4f0988f5,0x1d88001e00043800000c55818ab1076200087000f000000,0x1de2055500aaa08ef11,0xc5d018ba1,0x83c210785,0xc64818c91,0x816001a4031b0063604816081a41,0x87fa10ff5,0x871e812d531d0863a14871e012d4,0xc7f698fec,0x320ca59c90b39299064,0x9aa79354e,0x2654a49d9093b2932a4,0xc8a019141,0x22b24456008ac091593,0x89d081889324b26496089d001888,0xc9b819371,0x3284c65090ca1299427,0x32a5a5fe74bfce1952c,0x195f0,0x196e0,0x197d0,0x198c0,0x199b0,0xcd5099aa0,0x19b90,0xce4099c80,0x19d70,0xcf3099e60,0x19f50,0xd0209a040,0x1a130,0xd1101a221,0x1a31a,0xd2009a400,0x1a4f0,0xd2f09a5e0,0x1a6d0,0xd3e01a7c1,0x1a8b0,0xd4d09a9a0,0xd5489aa90,0x1ab80,0xd6389ac70,0xd6b09ad60,0x1ae50,0xd7a09af40,0xd81a9b034,0x1b120,0xd9089b210,0xd9829b304,0x1a130,0xd1109a220,0x1b3f0,0xda709b4e0,0x1a8b0,0xd5489aa90,0x1b5d0,0xdb609b6c0,0x1b7b0,0xdc509b8a0,0x1b990,0xdd409ba80,0x197d0,0xddb81bb71,0x1bc88,0xdebc9bd78,0x1a518,0xdf349be68,0x1bf30,0xe0101c021,0x1c11a,0xe1009c200,0x1c300,0xe1f09c3e0,0xe26c1c4d9,0x1c5c0,0xe3581c6b1,0x1c7f0,0xe44c9c898,0x1c9d0,0xe53c9ca78,0x1cb6c,0xe62c9cc58,0x1cd4a,0xe71d9ce3a,0xe7959cf2a,0x1d02e,0xe8859d10a,0x1d1f6,0xe9759d2ea,0x1d3ee,0xea659d4ca,0xeae11d5c3,0x1d6a0,0xebc81d791,0x1d88e,0xecc19d982,0xed399da72,0xedb19db62,0x1dc50,0xeea09dd40,0xef189de30,0xef909df20,0x1e010,0xf0809e100,0xf0f89e1f0,0x1a4f0,0xd2f09a5e0,0xdf209be40,0xead89d5b0,0x1e2d0,0xf1e09e3c0,0xf2589e4b0,0x1e5a0,0xf3489e690,0xf3c09e780,0xf4389e870,0x1e960,0xf5289ea50,0xf5a09eb40,0xf6201ec41,0x1ed20,0xf7089ee10,0xf7809ef00,0x1eff0,0xf8709f0e0,0xf8e89f1d0,0xf9681f2d1,0x1f3b8,0xfa649f4c8,0xfacd9f59a,0x1c98a,0xfb549f6a8,0xfbbd9f77a,0xed309da60,0x1f868,0xfca89f950,0xfd259fa4a,0x1fb3a,0xfe109fc20,0xfe8d9fd1a,0xff089fe10,0x1ff00,0xfff41ffe9,0x10068a00d0,0x100e8201d1,0x202b6,0x101d5a03aa,0x10251a04a2,0x102c820591,0xd09801c2004ce00078103382067134260099c00e10001e0,0x103b084471410a08214503b004470,0xd4d082df14128082504d4d002df0,0x4146082c810590a0a31,0x4184a834010680a0c24,0x41c0a83b810770a0e04,0x107e8197d003c00078a001e0197d003c500780001e020fd1,0x10874a11d815cc0847645730a10e8,0x109649a60805640698241590a12c8,0x42720852010a40a1391,0x42af4859a90b35a157b,0x42ec0861410c28a1761,0x43268868a10d14a1935,0x43682870210e04a1b40,0x43a42877a10ef4a1d20,0x43db087f210fe4a1ed9,0x1106c0690644354886ad106c86907,0x4455e88e7911cfa22ae,0x448ec8959912b3a2477,0x44cde89d7913afa266e,0xebdc0276e450848a10cebdc8276f,0x4525c8a879150fa292f,0x456188b0011600a2b0d,0x459e08b78116f0a2cf1,0xead81d5b1,0x117691be4003fdc6f9040ff7a2ed3,0xd2f082b494254084a84d2f002b48,0xd27801e0e054b000f3917e122fc3349e00a9600f07003ce,0x11852230a5,0x463348c66118cca319b,0x119448b7c9466f08cde519440b7c8,0xf43c1e879,0x468dc8d5611aaca346f,0xf34c8339946c908d924f34c03398,0x11b9f0ba9e4705c8e0bd1b9f8ba9f,0x11c9223925,0x474008ebc11d78a3a01,0x477e08f3411e68a3bf1,0x47ba08faf11f5ea3dd1,0x11fd023fa1,0x48124902412048a4093,0x48308909d1213aa4185,0x121ba24375,0x488a09150122a0a4451,0x48c7091c912392a4639,0x49038924312486a481d,0x1250624a0d,0x4961292c2d258524b08,0x125ed24ce80d7b4933a435eda4bdb,0x126dd24dbb,0x49d92873c10e78a4ec8,0x127cb1ca980474c72a6411d3a4f97,0x128492519815ce4946645739a5093,0x1293e2527d,0x4a6b094d6929ada5359,0x4a894954e92a9da544b,0x12b1d2563b,0x4ae40960292c05a5721,0x4b1ec967a92cf5a58f7,0x4b5c096f412de8a5ae1,0x12e6025cc1,0x4bb5097a612f4ca5da9,0x4bf1c981f9303fa5f8f,0x4c2e098971312ea6171,0x131ad2635b,0x4c86c994993293a6437,0x4cc3c99c493389a661f,0x4d0009a3c13478a6801,0x1d6a0,0xebc89d790,0x1d880,0xecb89d970,0x13514a6a28,0x26ac0,0x135d8a6bb0,0x13678a6cf0,0x136f9a6df2,0x26e80,0x137b8a6f70,0x1383827071,0x27150,0x13920a7240,0x27330,0x13a10a7420,0x13ab0a7560,0x13b2ba7656,0xeb500267004cfc007813b78276f13ad40099f81338001e0,0xebe582761450608a0c4ebe502760,0x13bf0844804f1a09e3453bf004481,0x452428a8411508a2920,0x13ce89d99a052a07666c14a8a79d0,0x4f5649ee813dd0a7ab3,0x4f9329f6213ec4a7c98,0x4fcee9fda93fb5a7e76,0x500a0a050140a0a8051,0x50462a0c814190a8230,0x50868a1495429228435,0x50be4a1b814370a85f3,0x50fa2a23014460a87d0,0x51364a2a814550a89b3,0x51730a32214644a8b99,0x51aeea3a394747a8d76,0x51ea0a41014820a8f51,0x52278a48c549182913d,0x5262ea501d4a0329316,0x14a8c0727b52bfca57fd4a8c8727a,0x14b7d0762952f90a5f254b7d87628,0xec90028780511400b594c5ba98b63b2400a228143c002d6,0x14ce50b50153542a6a814ce58b500,0x5370ea71e94e3da9b86]
private def sec0pSpec : SectorSpec where
  n := 369; K := 14; P := 790
  dN := 9; dK := 4; dP := 10; dKN := 13
  isImag := false
  hasLoc := false
  keys := fun a => decodeKey (getNTree 18 a.val sec0p_keysTree)
  keyToIdx := sec0p_keyToIdx
  orbReps := fun o => let v := getNTree 9 o.val sec0p_orbRepsTree; if h : v < 369 then ⟨v, h⟩ else ⟨0, by decide⟩
  orbSz := fun o => getNTree 9 o.val sec0p_orbSzTree
  toOrbRep := fun a =>
    let v := getNTree 12 a.val sec0p_toOrbTree
    let o := v % 16; let g := (v / 16) % 128
    (if ho : o < 14 then ⟨o, ho⟩ else ⟨0, by decide⟩, if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩)
  pairA := fun p => let v := getNTree 27 p.val sec0p_poTree % 512; if h : v < 369 then ⟨v, h⟩ else ⟨0, by decide⟩
  pairB := fun p => let v := (getNTree 27 p.val sec0p_poTree / 512) % 512; if h : v < 369 then ⟨v, h⟩ else ⟨0, by decide⟩
  ordSize := fun p => getNTree 27 p.val sec0p_poTree / 262144
  toPair := fun o b =>
    let v := getNTree 18 (o.val * 369 + b.val) sec0p_toPairTree
    let pc := v % 1024; let g := (v / 1024) % 128; let sw := (v / 131072) % 2 == 1
    let gFin : Fin 120 := if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩
    if pc == 0 then (none, gFin, sw)
    else if hp : pc - 1 < 790 then (some ⟨pc - 1, hp⟩, gFin, sw)
    else (none, gFin, sw)
  chans := [(chA4p, 25, 5, sec0p_rm_chA4p), (chA4m, 11, 4, sec0p_rm_chA4m), (chD5p, 37, 6, sec0p_rm_chD5p), (chD5m, 10, 4, sec0p_rm_chD5m), (chsD5p, 6, 3, sec0p_rm_chsD5p), (chsD5m, 28, 5, sec0p_rm_chsD5m)]
  wits0 := sec0p_wits0
  wits1 := []
  wits2 := []
private def sec0m_keysTree : Nat := 0x55a80f6a035a8076a00da8174a03d280d4a01528014a044a80b2a024a8072a00ca8130a02c28090a01428010a05ba814ea02ba806ea013a816ca0532808ca00b2800ca04aa810aa03aa806aa012a8128a042280c8a00a28008a059a8126a039a80a6a009a8144a041280e4a02928004a058a8122a030a8082a018a8140a040280c0a02028040a05d241729054a4170905424130905ba414e904ba410e905b2414c904b2410c903b2416a9052a412a9042a40ea9032a41689052241289042240e89032240a89059a41469049a41069039a40c69029a40869059241449049241049039240c49029240849019241629050a41229040a40e29030a40a29020a40629010a41609050241209040240e09030240a09020240609010240209
private def sec0m_kt_iw : Nat := 0x209f8fc7e3f1f8fc7e3f1f8fc7e200fcfc7e3f1f8fc7e3f1f8fc7e1f0f4787e3f1f8fc7e3f1f8fc7e1d8e872383f1f8fc7e3f1f8fc7e1b8d86a34199f8fc7e3f1f8fc7e190c4602f170b4fc7e3f1f8fc7e160ac54291409c4c7e3f1f8fc7e128904622108803e1e3f1f8fc7e0e870361a0c8602e160a9f8fc7e0a04c24110803c1c0d0602cfc7e05024100703014080301004007e
private def sec0m_kt_ziw : Nat := 0x3e9f0f67a3c9e0ee763a9d0e672389c0de6e369b0d66a349a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642
private def sec0m_keyToIdx : BasisKey → Nat
  | .iw u v => getNTree 9 (u.val * 12 + v.val) sec0m_kt_iw
  | .ziw u v => getNTree 9 (dirEdgeIdx u v) sec0m_kt_ziw
  | _ => 126
private def sec0m_orbRepsTree : Nat := 0x210080200
private def sec0m_orbSzTree : Nat := 0x1e0183c1e
private def sec0m_toOrbTree : Nat := 0x7637237436e37036c36836a36436636235e36035a35c35835435635035234c34e34a34634834234434033c33e33833a33633233432e33032c32832a32432632032231e31a31c31631831431031230c30e30a30630830230430036c16205a25025805814c14e14e04c04214414404204003a03803813a13613223002e02e13012822c12c02412602612402012202212001c01a11a01c11611801811601401011201211000e00c10c00e10a10a2080061060081040021020041002001000
private def sec0m_poTree : Nat := 0x3c1c8847837908f06c211e0d6427817c84782f109e05d211e0b6423c16884f02c909e058211e0ae423c1508478291087851213c09e4278134843c26109e04a213c090421e11c847822908f043210f084427812804f024008f047011e084020f02c040601009e07100bc0de01781b002f035005e05a00bc0b2017816002f02b805e05600bc0940178120027823805e04500bc086013c108027815004f029009e050013c0480278068043c0c009e00e013c00c0278010043c0100bc0dc00781b400f036001e06b003c0d4007817800f02d801e059003c0ac007813c00f026800f04c003c08a007810c007821000f03e001e078003c0c400f017800f02b003c052003c06c00f00d001e017001e02c000f054007804001e007001e008007800c007801000f001000780000
private def sec0m_toPairTree : Nat := 0xf6a40363d6a77c601afd93ba2780d601abcd278a90058e1a9b71802bec4ed49e015802ae94901a8034c069634501a2034006780ce019b7f2002a005300a565140288050009e0138026d5c801980130065804b0094032402480c80090011c0630046018a011402200c3008603080210041ec6802036e077c00101b0d331d7435cf39ac7f09b7538c541a86b010dd9cea3f70eb51a8080b27f6283a0d5736d6718cfc0405621ef63cc636d8e918c6617e5ec9855979d3b36de6ceceb7966530666194b19942de2e790f6eb9d03d926ef19da9ba86714be29f4495875d0e562574214825b0452116c03d8059004c25f84c0087e10f822013bf267e4f009a0133e077e0f0019f833e06804afc91f92c0248048f816002bf048008f811f91bf2380450089f913e038006fc0a0013e027e42fc8601040207e40f891e933d207a44f479e8fc01e803efc79f8f3e0180010005f803f007c0cf421e813d047a00f7b148080067810f00406c2903019ca42406692c25208031490300c0240c02e490200ba52020009e589209015ca40c0023c0101584a911d303a647480e811d103a247400e74903009b241202594818098520802781848093240c0244902008c520602394cf230079100e191c3038847080e091c103844600ee011c00314002ae805d0ab90172280055c00b8156e02dc5000a3a007428e401c8a00147000e051b8037156c2ad455a0ab3156402d805a80b4016602c851b0a35146828cc5190036006a00d00198032156228c45580a30145e2ab85170aad145a28b00588031016000c001780ae005c02b4016802c140002005000a00010028005558aaacf1fac3405580aac51fa837008dd8fea1a28ac51500800153623fa06802b005400a404056111551cc2c514690b154f7e28513d58a9d0c2a966c30a25154930105124b04940402a39058028d0179228053da8a004e0098511c486014b0e18012c204014904100120023004500082d085a00b3e16782ce80a10140027c04f009d0a42148028f851e0a3a0084010001f003c00742ce009c0a00166c04d859a013414002cc80990a380070280051b0036146800d05000a3200642cc05180b2e145c28b00980030025c00b80160b2a14542ca05140a26025400a80940028004c04880800124004804000110b1e023c2c800900b1a02342c7008e0a001440008050f001e0200280050e001c14340068500010014002c5858c0a1614302c505890a141424046008b0018002c04500890014002400405860b0e141828385850b08141428205020a06021c0430007000c021404200050008000c0010001
private def sec0m_rm_chA4p_tree : Nat := 0x289121c38512243870a244870e144890e1c3870a244870e144890e1c289121c38512244890e1c289121c38512243870a244870e14000000000002041830204183000c1810200003060408000001040410083020c2020808083020c0020808203020c0800010104040c0830200000
private def sec0m_rm_chA4p (a : Fin 126) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0m_rm_chA4p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0m_rm_chA4m_tree : Nat := 0x80e182800e20286001c4050c004070c1430500203850c003880a180071018280101c4070c1400710143000e2028600203860a00000000000004042030208184000c201040000406080800000084040c104020c1820804083041000206042030210100001008304101030200000
private def sec0m_rm_chA4m (a : Fin 126) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0m_rm_chA4m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0m_rm_chD5p_tree : Nat := 0x48b121c589122c587122c487162448b161c589161c489162c4871624587122458b121c2850a1428b1624487162c4890e142850a140000000000000000000000000000000000000000000000000181060418106040000000000000010000000000000004000418106041810600181
private def sec0m_rm_chD5p (a : Fin 126) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0m_rm_chD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0m_rm_chD5m_tree : Nat := 0x3080a003860a203800a1c3001014307100038510003050e2030010183800a184070a0000000000080e18280101c3050000000000000200001000600100000c0020004004000c0000200200060000000000000000004000c0020004004000c0020004000000000000000000000000
private def sec0m_rm_chD5m (a : Fin 126) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0m_rm_chD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0m_rm_chsD5p_tree : Nat := 0x50c1200589142c600122c500182848c1600589180050a182c4801828580122458c1400000000000b1824500182c5090000000000008400001820e0420604202830c0c288041c00608043801014000000000000002870c2008304100080c1c284040c080000000000000000000000
private def sec0m_rm_chsD5p (a : Fin 126) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0m_rm_chsD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0m_rm_chsD5m_tree : Nat := 0x893223c9922450a10224c88f26489142840991263c8922850910264498f2248a14244070e1c387142848910264c8911e3468d1a345000e2000a002400b14006001800580120038c002800800302020808202080860018005001400080160058012004830e0418106041810614181
private def sec0m_rm_chsD5m (a : Fin 126) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec0m_rm_chsD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec0m_wits0 : List Nat := [0x1ba8001f4003c00000073c88e79006ea00078000fa00000,0x1ef0007941d1023a2001ef080795,0x1f68006a41d2e23a5c01f68806a5,0x1fe0006e11d4c23a9801fe0806e0,0x2058006061d6a23ad40205880607,0x20d0006411d8823b10020d080640,0x2148007461da623b4c0214880747,0x1dc423bc4477880ee20,0x1e0123c3c478780f008,0x1e3d63cce8799d8f1ea,0x1e7a63d5407aa88f3d2,0x1eb623da447b480f5b0,0x1f3603ebc07d788f9b1,0x1f69a3f3487e698fb4c,0x1efd43f85c7f0b0f7eb,0x1fecc3f49c7e930ff67,0x2002a3eddc7dbb10014,0x201de3da7c7b4f100ee,0x83b8014a0210c24218083b8814a1,0x8520016802166242cc0852081681,0x82c80186021a224344082c881861,0x878c10fe0027b243f8409ec10f19,0x223d044b64896c111e9,0x22970456a48ad4114b9,0x8bd8052850154214a100550117b1,0x236e0470f48e1e11b71,0x23cb447bfc8f7f11e5b,0x2461448eac91d51230b,0x93081248f026c24923809b012611,0x24fe04a1ec943d127f1,0x255804ad1c95a312ac1,0x25b204b86c970d12d91,0x261104c39c987313089,0x133800208003c000000a8c09518004ce000780010400000,0x21c0005c82a4e2549c021c0805c9,0x2238005f12a6c254d802238805f0,0x16f8007312a8a25514016f880730,0x1dc4255504aaa00ee20,0x1e012558c4ab180f008,0x1eb624038480700f5b0,0x2ac723c3e4787c15638,0x2aee03e1e47c3c15771,0x1fffa3f3587e6b8fffc,0x23a000988010e0003c0acf8959f008e80021c004c4000f0,0x81d801b302b5c256b8081d881b31,0x2c1000c302b7a256f402c1080c31,0x2bb8857ad4af5a15dc5,0x2c12858614b0c216095,0x2c6c859154b22a16365,0xb2c01167902622459e0098816581,0x2cec05a0b4b41616761,0x254e04e9049d2012a71,0x2d2804ddc49bb816941,0x260205ac04b58013011,0xb63005473015e2151c8057816c61,0x233c05b39cb673119e1,0x2de945be84b7d016f4b,0x2e4345c9c4b9381721b,0x1d880021c003c000000c55898ab00762000780010e00000,0x1de2255504aaa00ef10,0x816081a4131b0263600816001a40,0x871e012d431d0a63a10871e812d5,0x320c859c94b39219065,0x2654849d9493b2132a5,0xd0980267003840007810338a067034260070801338001e0,0x103b004470410a28214103b084471,0xd4d002df04128282500d4d082df1,0x4146282c85059020a30,0x4184883405068020c25,0x41c0883b85077020e05,0x107e8997d003c500780001e0197d003c00078a001e020fd0,0x10874211d915cc2847605730210e9,0x109641a60905642698201590212c9,0x42722852050a4021390,0x42af6859ad0b352157a,0x42ec2861450c2821760,0x4326a868a50d1421934,0x43680870250e0421b41,0x43a40877a50ef421d21,0x43db287f250fe421ed8,0x1106c8690744356886a9106c06906,0x4455c88e7d11cf222af,0x448ee8959d12b322476,0x44cdc89d7d13af2266f,0xebdc8276f450868a108ebdc0276e,0x4525e8a87d150f2292e,0x4561a8b005160022b0c,0x459e28b78516f022cf0]
private def sec0mSpec : SectorSpec where
  n := 126; K := 4; P := 88
  dN := 7; dK := 2; dP := 7; dKN := 9
  isImag := true
  hasLoc := false
  keys := fun a => decodeKey (getNTree 18 a.val sec0m_keysTree)
  keyToIdx := sec0m_keyToIdx
  orbReps := fun o => let v := getNTree 9 o.val sec0m_orbRepsTree; if h : v < 126 then ⟨v, h⟩ else ⟨0, by decide⟩
  orbSz := fun o => getNTree 9 o.val sec0m_orbSzTree
  toOrbRep := fun a =>
    let v := getNTree 12 a.val sec0m_toOrbTree
    let o := v % 16; let g := (v / 16) % 128
    (if ho : o < 4 then ⟨o, ho⟩ else ⟨0, by decide⟩, if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩)
  pairA := fun p => let v := getNTree 27 p.val sec0m_poTree % 512; if h : v < 126 then ⟨v, h⟩ else ⟨0, by decide⟩
  pairB := fun p => let v := (getNTree 27 p.val sec0m_poTree / 512) % 512; if h : v < 126 then ⟨v, h⟩ else ⟨0, by decide⟩
  ordSize := fun p => getNTree 27 p.val sec0m_poTree / 262144
  toPair := fun o b =>
    let v := getNTree 15 (o.val * 126 + b.val) sec0m_toPairTree
    let pc := v % 128; let g := (v / 128) % 128; let sw := (v / 16384) % 2 == 1
    let gFin : Fin 120 := if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩
    if pc == 0 then (none, gFin, sw)
    else if hp : pc - 1 < 88 then (some ⟨pc - 1, hp⟩, gFin, sw)
    else (none, gFin, sw)
  chans := [(chA4p, 5, 3, sec0m_rm_chA4p), (chA4m, 4, 2, sec0m_rm_chA4m), (chD5p, 6, 3, sec0m_rm_chD5p), (chD5m, 4, 2, sec0m_rm_chD5m), (chsD5p, 6, 3, sec0m_rm_chsD5p), (chsD5m, 10, 4, sec0m_rm_chsD5m)]
  wits0 := sec0m_wits0
  wits1 := []
  wits2 := []
private def sec1_keysTree : Nat := 0x3dd44d7512cc44931155bc476f15d3c454f155b4436d15d34414d144ac472b14c2c450b11bac44eb144a4432914c24410910b2440c913d9c436712c9c432715b9c4ae714a9c4ea713d14414512c144105153944ae5142944ea51358c47631248c472315b0c48c314a0c4c831598c52631350445411240445011530448c1142044c811510450411055c0156f055b80f7003dbc0f6e035c00d6f035b8077001dbc076e00dc0036f00db8016d05d40174f05d380f5003d3c0f4e035400d4f0353805500153c054e00540014f00538014d044c0112f044b80b3002cbc0b2e024c0092f024b8073001cbc072e00cc0032f00cb8012d04c40130f04c380b1002c3c0b0e02440090f0243805100143c050e00440010f00438010d05bc016ef05bb814f0053bc14ee02bc00aef02bb806f001bbc06ee013c004ef013b800ed05b4016cf05b3814d00533c14ce0234008cf0233802d000b3c02ce0034000cf0033800cd04ac012af04ab810b0042bc10ae03ac00eaf03ab806b001abc06ae012c004af012b800ad04a40128f04a3810900423c108e032400c8f03238029000a3c028e00240008f00238008d059c0166f059b81270049bc126e039c00e6f039b80a70029bc0a6e009c0026f009b8006d05140144f0513810500413c104e039400e4f039380a500293c0a4e00140004f00138004d058c0162f058b81230048bc122e030c00c2f030b80830020bc082e018c0062f018b8002d05040140f0503810100403c100e030400c0f0303808100203c080e01040040f01038000d05db0156c04db0116c03db00d6c02db0096c01db0056c00db0016c05d30154c04d30114c03d300d4c02d30094c01d30054c00d30014c05cb0152c04cb0112c03cb00d2c02cb0092c01cb0052c00cb0012c05c30150c04c30110c03c300d0c02c30090c01c30050c00c30010c05bb014ec04bb010ec03bb00cec02bb008ec01bb004ec00bb000ec05b3014cc04b3010cc03b300ccc02b3008cc01b3004cc00b3000cc05ab014ac04ab010ac03ab00cac02ab008ac01ab004ac00ab000ac05a30148c04a30108c03a300c8c02a30088c01a30048c00a30008c059b0146c049b0106c039b00c6c029b0086c019b0046c009b0006c05930144c04930104c039300c4c02930084c01930044c00930004c058b0142c048b0102c038b00c2c028b0082c018b0042c008b0002c05830140c04830100c038300c0c02830080c01830040c00830000c005ac014b004ac010b003ac00cb002ac008b001ac004b000ac000b
private def sec1_kt_w : Nat := 0x58281208038180a04018080200
private def sec1_kt_zw : Nat := 0x4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c
private def sec1_kt_z2w_s : Nat := 0xa64f2591c863f1d8dc662f1589c
private def sec1_kt_z2w_e : Nat := 0xacd5aa750a6d268d43a04f6733699cc25b299348e411d8cc5a271086c260d03803f5f2f679bc1dae97338dc0dd6cb59a6d066b258cc3602f572b659ac15aa95328d409d
private def sec1_kt_zzw_e : Nat := 0xad55ea951a752a8f44a0cfa75379a4c65d2a93c92431e8d45e29118742a0f0480bf9f4f77a3c5dcea73b91c2de6d35da8d1673298ec460af974b75a2c55caa53a91429e
private def sec1_kt_w2wb_e : Nat := 0xadd62ab52a7d2e9145a14fe77389acca5f2b94496451f8dc622b1287c2e1105813fdf6f87abc9deeb74395c4df6db61aad267b2d90c5612fd76b85aac95eab54295449f
private def sec1_kt_wwb_t : Nat := 0xc8e4f2f8dc7e5b138bcae0f0b94bddff2579bee2af17ac3dceef90b8dd71170b961ad76fc75a6db84b45ab0367b75facd6cbe586cb8cafd8f055eb0602bb64bb572c574
private def sec1_keyToIdx : BasisKey → Nat
  | .w v => getNTree 9 v.val sec1_kt_w
  | .zw u v => getNTree 9 (u.val * 12 + v.val) sec1_kt_zw
  | .z2w_s v => getNTree 9 v.val sec1_kt_z2w_s
  | .z2w_e u v => getNTree 9 (dirEdgeIdx u v) sec1_kt_z2w_e
  | .zzw_e u v => getNTree 9 (dirEdgeIdx u v) sec1_kt_zzw_e
  | .w2wb_e u v => getNTree 9 (dirEdgeIdx u v) sec1_kt_w2wb_e
  | .wwb_t a b c => getNTree 9 (triPos c a b c) sec1_kt_wwb_t
  | _ => 408
private def sec1_orbRepsTree : Nat := 0x2b89f4f275380f070341800
private def sec1_orbSzTree : Nat := 0x783c1e0f0180c1e0f0180c
private def sec1_toOrbTree : Nat := 0x6d96c95995894c94d94e94f94294394494593893993a93b93793692e92f93093192d92c92492592692792092192292391a91b91c91d91691791891991091191291390c90d90e90f90b90a90690790890990290390490590190097687677667287277267487477466e86e76e67087077066e56c86c76c66886876866a86a76a66486476466686676666456286276265e85e75e66086076065a85a75a65c85c75c65a55885875865485475465685675665085075065285275265054c84c74c64e84e74e64a84a74a64684674664884874864654284274264484474464084074063c83c73c63e83e73e63c53883873863a83a73a63683673663283273263483473463252e82e72e63083073062c82c72c62882872862a82a72a62852482472462682672662082072062282272261e81e71e61e51a81a71a61c81c71c61681671661881871861481471461451081071061281271260c80c70c60e80e70e60a80a70a60a50680670660880870860280270260480470460080070060056e17637626e47237437427226e37027036e26c36416446c26836a36a26826626436426636225a45a16236025e25e36035a35c25c35a25045825835015625425435635225035025234c34e34e24c24614a24a34644634834824624234434424224023c13c44033e23c23c33e33a23823833a33633243213623233433423223022e22e33032842c32c22812a22822832a32432622632422032222232021e11e21e31e41c21a31a21c31631821831621421411441431031221231020e20c30c20e30a30a40a10a20820630620830420230220430040030020016e06405a05004603c03202801e01400a0000
private def sec1_poTree : Nat := 0x3c63ab878c6d70f185ae3c3095c7860eb878c1571e181ae3c3015c3c5bab878b6d71e16cae1e2d75c785a6b878b45707967ae0f2cd5c3c596b8f0b1d70f162ae1e2c15c3c57eb8f0af570795dae0f2b95c786553ef0ca27de18b4fbc3149f786253ef0c427cf1874f9e30c9f786153ef0c227de1834fbc3049f3c6053e78c027de17d4fbc2f89f785e53ef0bc27de1754fbc2e89f785c53ef0b827de16d4fbc2d89f785a53ef0b427de1664fbc2c69f785893ef0afa7de15e4fbc2b89f3c4e13e7897a7cf1254f9e2449f783ed3e787c27de0f54f9e1de9f3c3ad3ef07427de0e54f9e1c49f3c3613e786927c78cf4fbc1909f783093e3c5fa7de0b84fbc1649f1e2bd3e785427cf0a24f8f13e9f786553cf0ca279e18b4f3c3149e786253cf0c4278f1874f1e30c9e786153cf0c2279e1834f3c3049e3c6053c78c0279e17d4f3c2f89e785e53cf0bc279e1754f3c2e89e785c53cf0b8279e16d4f3c2d89e785a53cf0b4279e1664f3c2c69e785893cf0afa79e15e4f3c2b89e784ed3cf09c278f1374f3c26a9e784c93cf097a78f12e4f3c2569e784a13cf092a78f1244f3c2449e3c4853cf08fa79e0fb4f3c1f49e783e13c787ba79e0f54f3c1e89e783c93cf077a78f0ee4f3c1d69e3c3a93cf074279e0e74f3c1ca9e783913cf071278f0e14f3c1be9e783613c786ba79e0d24f1e1a29e3c33d3c3c67279e0c84f3c18e9e783093cf060a78f0bf4f0f17c9e782e13cf05ba79e0b24f3c1629e3c2bd3c3c57279e0a84f1e14e9e782893c7850a78f09f4f0f13c9e786553af0ca275e18b4ebc3149d786253af0c4274f1874e9e30c9d786153af0c2275e1834ebc3049d3c6053a78c0275e17d4ebc2f89d785e53af0bc275e1754ebc2e89d785c53af0b8275e16d4ebc2d89d785a53af0b4275e1664ebc2c69d785893af0afa75e15e4ebc2b89d784ed3af09d275e1384ebc26e9d3c4d93af09aa75e1344ebc2649d784c53af097a75e12e4e9e25a9d784ad3af095275e1284ebc24e9d784953af092274f1234ebc2449d784853a7890275e11f4ebc23c9d783ed3af07d275e0f94ebc1f09d783dd3a787b275e0f54ebc1e89d783cd3af079275e0f14ebc1de9d783b93a7876a75e0eb4ebc1d49d3c3a53af074275e0e74ebc1cc9d783953af072275e0e34ebc1c49d783853a7870275e0df4ebc1bc9d783613af06ba74f0d64ebc1a49d783453a7868274f0cf4e9e19c9d1e3353af064275e0c74ebc18c9d783093af060a75e0c04e9e17e9d3c2f93a3c5ea75e0b84ebc16e9d782d93af059275e0b14ebc1609d3c2bd3a785727478ad4ebc1509d7829d3a7853275e0a24ebc1429d3c2813a784fa74f09e4e8f13a9d3c5d53878ba270f16d4e1e2d89c785a538f0b4271e1664e3c2b89c3c33d387867270f0cd4e031989c7832138f063a71e0c64e3c1849c7830538f060270f0bf4e1e17c9c3c2f5383c5e271e0b84e3c16e9c782d938f059271e0b14e3c1609c3c2bd387857270f0ad4e0f1589c3c27d38784f270f09d4e031389c3c5d41e78ba03cf16d079e2d80f785a41ef0b403de16607bc2b80f3c33c1e786703cf0cd07861980f783201ef06383de0c607bc1840f783041ef06003cf0bf079e17c0f3c2f41e785e03de0b807bc16e0f782d81ef05903de0b107bc1600f3c2bc1e785703cf0ad079e1580f3c27c1e784f03cf09d07861380f060c01e3c1283c781a078301e0f786541cf0ca039e18b073c3140e786241cf0c4038f187071e30c0e786141cf0c2039e183073c3040e3c6041c78c0039e17d073c2f80e785e41cf0bc039e175073c2e80e785c41cf0b8039e16d073c2d80e785a41cf0b4039e166073c2c60e785881cf0af839e15e073c2b80e784ec1cf09d039e139073c2700e784dc1cf09b039e135073c2680e784cc1cf099039e131073c2600e784bc1cf097039e12d073c2580e784ac1cf095039e129073c2500e7849c1cf093039e125073c2480e7848c1cf091039e121073c2400e7847c1cf08f039e11d073c2380e783ec1cf07d039e0f9073c1f00e783dc1cf07b039e0f5073c1e80e783cc1cf079039e0f1073c1e00e783bc1cf077039e0ed073c1d80e783ac1cf075039e0e9073c1d00e7839c1cf073039e0e5073c1c80e7838c1cf071039e0e1073c1c00e7837c1cf06f039e0dd073c1b80e783601cf06b839e0d6073c1a40e783441cf068038f0cf071e19c0e3c3341c7866039e0c8073c18e0e783181cf061039e0c1073c1800e3c2fc1c785f038f0bd071e1780e782e01cf05b839e0b6073c1640e782c41cf058038f0af071e15c0e3c2b41c7856039e0a8073c14e0e782981cf051039e0a1073c1400e3c27c1c784f038f09d071e1380e782081c783e838f079073c0ee0e3c1c01c7837039e051071e0a00e7813c1cf027038f04a071e08a0e781101cf021839e042071e07a0e3c0e41c781a8387831071e0600e780b01cf014838f025070f0480e780841cf00e038781b071e0340e3c0501c7808038f00f070f01c0e786541af0ca035e18b06bc3140d786241af0c4034f187069e30c0d786141af0c2035e18306bc3040d3c6041a78c0035e17d06bc2f80d785e41af0bc035e17506bc2e80d785c41af0b8035e16d06bc2d80d785a41af0b4035e16606bc2c60d785881af0af835e15e06bc2b80d784ec1af09d035e13906bc2700d784dc1af09b035e13506bc2680d784cc1af099035e13106bc2600d784bc1af097035e12d06bc2580d784ac1af095035e12906bc2500d7849c1af093035e12506bc2480d7848c1af091035e12106bc2400d7847c1af08f035e11d06bc2380d783ec1af07d035e0f906bc1f00d783dc1af07b035e0f506bc1e80d783cc1af079035e0f106bc1e00d783bc1af077035e0ed06bc1d80d783ac1af075035e0e906bc1d00d7839c1af073035e0e506bc1c80d7838c1af071035e0e106bc1c00d7837c1af06f035e0dd06bc1b80d783601af06b835e0d606bc1a40d783441af068034f0cf069e19c0d3c3341a7866035e0c806bc18e0d783181af061035e0c106bc1800d3c2fc1a785f034f0bd069e1780d782e01af05b835e0b606bc1640d782c41af058034f0af069e15c0d3c2b41a7856035e0a806bc14e0d782981af051035e0a106bc1400d3c27c1a784f034f09d069e1380d782081af040034f07e06bc0fa0d781f01af03d834f07a06bc0f20d781dc1af03a834f07306bc0e20d781c01af037034f06d06bc0d80d3c14c1af029035e05106bc0a00d7813c1af027035e04c06bc0960d781281a7824835e047069e08c0d781141af022035e04306bc0840d781041a781f035e03d06bc0780d780e41a781c035e035069e0680d1e0c81a7818834f03006bc05a0d780b01af014835e028068f04e0d3c0941a7812035e02106bc0400d780741af00e034f01b069e0340d1e0601a780a835e014069e0220d780401a7807834f00e068f01a0d3c5d41878ba030f16d061e2d80c785a418f0b4031e166063c2b80c3c33c187867030f0cd06061980c7832018f063831e0c6063c1840c7830418f060030f0bf061e17c0c3c2f418785e031e0b8063c16e0c782d818f059031e0b1063c1600c3c2bc187857030f0ad061e1580c3c27c18784f030f09d06061380c060cc187819030f03106060600c780b418f016031e029063c0500c3c09c183c13030f025061e0480c7808418f010031e01d063c0380c3c06c18780d0307819061e0300c0c03c187807030f00d06030180c3c5d40078ba000f16d001e2d800785a400f0b4001e166003c2b8003c33c007867000f0cd0006198007832000f063801e0c6003c184007830400f060000f0bf001e17c003c2f400785e001e0b8003c16e00782d800f059001e0b1003c160003c2bc007857000f0ad001e158003c27c00784f000f09d0006138000c0cc007819000f031000606000780b400f016001e029003c050003c09c007813000f025001e048007808400f010001e01d003c038003c06c00780d000f019001e030000c03c007807000f00d0006018000600c003c010007801000300000
private def sec1_toPairTree : Nat := 0xedd4bb352d9d476351ccd54535814d5fa354c2d54035800d5fab5414d58535514d50535314d48535100d58035500d50035300d480351efd38535014d3c534e14d371b4c14d30534b14d226f4714d1c534696d0c534514d105343f1d38035000d3c034e00d36f34c00d30034b00d28034900d221f4700d1c034682d0c034500d10034300d080341f6cebdb02f6aabcf3df3c17ceadf5cf7d705f5ab7bf29efbc7be99f1ca7c6f1f1a67be35eccd3b2fceca93a336e8bfba2a6eacdbaafeeaa9b932ee4bdb929ee6cbb9af6e6a7b9238e2ce78b01e2aa77f3edfc1b7eaee1cfb8706e1abb6f2adbbcb6e9addcab76f2dda6b6e36d8ccf62fbd8a8f5335d4bf752a5d6cd75afdd6a97432dd0bd7429dd2cb74af5d2a774237cccdf32ffcca9f3f3ccfc133eaccad032b08caac31b28c6bc31a98c9caf26f3c9a6f1a34c2cdf0affc2a9f173cc5c1316acc0d030308c0ac2f328bcbc2f298bfcaefef3bfa6ef234b8ce2e300b8aa2ef3bbbc0eeeabb6cfedb07b6abecb27b2bbeca97b5cb2d6f4b5a72ca33aece2bb00aeaa2c73bb1c0ec6abaccfeb307acabea327a8bbea297abcb2aef4aba72a233a4cc692f9a4a869b32a6bea9aa2a1cc286f8a1a828f2fa3bde8e9f9ec9a7aee9ea5a7a329bc966eed9ba5677249dbb2769496c8a5aea96a4a632398bae629394c8652e994a46523190cc642f990a864b3292bea4aa28dcc236f88da823f2f8fbde3e9f8ac9a2aee8aa5a2a3287c961eed87a56272489bb2269482c8a0aea82a4a132384bae129380c8602e980a460231ef1e7d9e6f64fbbe11f37a7d5e9f5507cd41ef757c52df1757bd2dec783907ce4853b138e878ba9e2ea4eba13ae64cb91dae44cb99dae24f76e12db1eb89e5e150b7d42df7ab85eadb75b752edd75b6d2ed084f6137d877f407bd64e75139d478759e1d24c741d9d04c749d9cc78f3de8cf503313bc61e32944ca7b31a10c675325d7c94bf192cc278f15e8c5503093bc0512f078bc84301ecbf4bef12cbc752fdd7bb4fee13cb8792ede7b67aeca0fb21ded943b274ed5d8b54c2c92bb14feb93cae792c5e7a883eb1ebac50ea077ab4c2a12ba874eadd8a47769936a677a9135a17728d33a376e85349e1da792a9e74a7a0e9d4a26dd19b4a675d09673a61279873e59269449650759483651cd9077649369277a41358f4ce35dc8d4d23ddb8a74a2a0e8a1da292a894a21dd1874a625d08449e09ce8249a11cf8083601cd804960075ef0f79040db0fb403fc60f2f03cb20eea03b9e0ea50398a0ea003901d00073f00d00033f01cf8073d01cf0073b01ce0073701cd8073500cf8033d00cf0033b00ce8033900ce0033700cd8033500cd0033301cc8073100cc8033101cc0072f00cc0032f01cb8072d00cb8032d01cb0072b00cb0032b01ca8072900ca8032901ca0072700ca0032701c98032601c94072400c94032401c8c072200c8c032201c840321f6c6bdad6f69c80720f3b9fce8ef5c73d6daf59e3bf0eefaf3be4a01c7fc6e3f1a1fbe22ecc5bb2cdec993a317e8b3fa26701c7baadfeaa00071de4b77927de6c479ac2e694f9a2ce2c6b8ad6e29c80320dfb9f7e8ee1c7386dae19e36f0edbaf36e4a00c7f76e3dda1f6e22d8c5b62cdd89935317d4b3f526700c7b5adfd6a00031dd0b77427dd2c474ac2d294f4a2c01c7332e5cca2c071bcfb633e7501c6b2ae8caa431b0dc6aeb1a4701c6726d3c99b71a1f01c630ad1c29a80717c5b83168201c5b02e1c0a100715bcb2ef261bfc42fec0bf942fe2900c72e2e5b8a2c031bbbb62ee7500c6adae8b6a42cb0db2aeaca4700c66d6d3b59b6ca1f00c62bad1ae9a80317b1b82c68200c5ab2e1aca100315a8b2ea261abc42aec0ab942ae2901c5292c8a49700314a6b229a5c01c4e86c6a19640313a3b1a8e5900c4a7ac49e95a7a3001c466edb9b9e803119db6e767a01c425ac996978031098b26625e00c3e52be94936522601c3a42e490a24030e92b924a8901c3636d48d9bc030d8fb523e6f00c322ab88a9122a1c01c2e1eb687904030b89ada264101c2a0ab4828f8030a84ad2123e00c2602b2808ee0218ef19bd9a6f63fbbdfef3727d5acf5413cd21ef5e3c518f1703bcd0ec65b9870e6823b0eee8667a9b6ea43ba0f1e636b91b3e442f9982e23fb6dfedb19b89a6e14137d21df72785acdb5e37518dd7036cd0d282360eed865b4870d643b50f1d466759b6d236b41b3d042f4982cc71b3da9cf407311ec618f2924ca73319fbc65d725a0c93e318cdc267315b9c544708f4c0452fc6dbf81701bcbf35ef0ebbc64efd7fbb406e11eb871aeda9b6732c9fbb218ed924b25d6d5a0b53e2c8cdb1446b8f4ae672c5b9ab816b1bcac452ac6dab35ea0eba864ead7fa463298e4a663290e4a16268ce1a362684e19e1d278de9e61a7a0c9d4226db09b42275b09664260e89864258e894352506a9480a517c9070e491b9270e411b8f3ee35a38d3ee3da38a5ca29f88a18228ca8931a1d6e8731a256e8430e096b8230e116b807d2016880302005cef0ab9834db0ab4834c609efc31b209eac319e0e2502e8a092002001c20070700c20030701c18070501c10070301c0006ff01bf806fd00c18030500c10030300c08030100c0002ff00bf802fd00bf002fb01be806f900be802f901be006f700be002f701bd806f500bd802f501bd006f300bd002f301bc806f100bc802f101bc006ef00bc002ef01bb802ee01bb406ec00bb402ec01bac06ea00bac02ea01ba402e901ba3dad5f69c406e701b9bce8d01b97d6d9f59dc06e4efaefbe4901b8c06e2f1a1bbe2101b87b2ccec98c06e0e8b3ba26601b7c06deea9fc06dd01b73927c01b6f9ac1e694b9a2b00ba38ad5e29c402e700b9b7e8d00b9786d9e19dc02e4dbaef6e4900b8c02e2dda1b6e2100b8762ccd898c02e0d4b3b526600b7c02ded69fc02dd00b73427c00b6f4ac1d294b4a2b01b6806d9cca2806d801b5f3e7401b5806d5caa3c06d4c6ae71a4601b4c06d2c99b31a1e01b4406d0c29a406cf01b3b168101b3406ccc0a0c06cb01b2af26001b26febfbf93efe2800b6802d9b8a2802d800b5eee7400b5802d5b6a3c02d4b2ae6ca4600b4c02d2b59b2ca1e00b4402d0ae9a402cf00b3ac68100b3402ccaca0c02cb00b2aa26000b26aebfab93eae2801b2006c7a496c02c800b1e9a5b01b1806c5a196002c600b168e5800b1002c39e9567a2f01b0806c19b9e402c200b06767901b0006bf9697402c000afe625d00af802bd94932522501af006bb90a2002bc00aee4a8801ae806b98d9b802ba00ae63e6e00ae002b78a90e2a1b01ad806b58790002b600ad6264001ad006b3828f402b400ace123d00ac802b1808ea0217ef197d9a5f63f7bdfdf3723d5abf540fcd20ef5dfc517f16ffbccfec657986fe681fb0ede8663a9b5ea437a0f0e636791b2e442b9981e23f76dfddb19789a5e140f7d20df72385abdb5df7517dd6ff6ccfd281f60edd8657486fd643750f0d466359b5d236741b2d042b4981cc7173da8cf403311dc618b2923ca72f19fac65d3259fc93df18ccc266f15b8c544308f3c044efc6cbf81301bbbf35af0eabc64afd7ebb402e11db8716eda8b672ec9fab218ad923b25d2d59fb53dec8ccb1442b8f3ae66ec5b8ab812b1bbac44eac6cab35aa0eaa864aad7ea462e98e3a662e90e3a16228ce0a362284e09e1ce78dd9e6167a0b9d41e6daf9b41e75af9663e60e79863e58e79434e506994806517b9070a491a9270a411a8f3ea35a28d3ea3da28a5c629f78a17e28c9893161d6d87316256d8430a096a8230a116a807ce0167802fe005bef0a79833db0a74833c609afc30b209aac309e0de502d8a08e001f01ac006af00ac002af01ab806ad01ab006ab01aa006a701a9806a500ab802ad00ab002ab00aa802a900aa002a700a9802a500a9002a301a8806a100a8802a101a80069f00a80029f01a78069d00a78029d01a70069b00a70029b01a68069900a68029901a60069700a60029701a58029601a54069400a54029401a4c069200a4c029201a44029101a40068ff69c0068e01a34068c01a2c068af59d8068901a23be4801a1c068601a17be2001a100683ec988068201a07a26501a00067f019f8067d019f0067b019e80679e69479a2a00a40028fe29c0028e00a34028c00a2c028ae19d8028900a236e4800a1c028600a176e2000a100283d8988028200a07526500a00027f009f8027d009f0027b009e80279d29474a2a019e00677019d80675019d00673019c80671019c0066f019bb1a45019b4066c019af1a1d019a80669019a0066701998066501990066301988066101980065f01978065dbf93afe27009e00277009d80275009d00273009c80271009c0026f009baca45009b4026c009aeca1d009a80269009a0026700998026500990026300988026100980025f00978025dab93aae2701970065b01968025c0096c025a0196406580195c0259009600257009580255009527a2e0194c065201944025300948025101940064f0193802500093c024e00934024c0092e522401928064901920024a0092402480191c06460191402470091802450091002430090a2a1a019040640018fc024100900023f018f8063d018f0023e008f4023c008ec023a008e60216ef193d9a4f63f3bdfcf371fd5aaf540bcd1fef5dbc516f16fbbcceec653986ee681bb0ece865fa9b4ea433a0efe636391b1e44279980e23f36dfcdb19389a4e140b7d1fdf71f85aadb5db7516dd6fb6cced281b60ecd8653486ed643350efd465f59b4d236341b1d04274980cc7133da7cf3ff311cc61872922ca72b19f9c65cf259ec93db18cbc266b15b7c543f08f2c044afc6bbf80f01babf356f0e9bc646fd7dbb3fee11cb8712eda7b672ac9f9b2186d922b25ced59eb53dac8cbb143eb8f2ae66ac5b7ab80eb1baac44aac6bab356a0e9a8646ad7da462a98e2a662a90e2a161e8cdfa361e84df9e1ca78dc9e6127a0a9d41a6dae9b41a75ae9663a60e69863a58e69434a506894802517a9070649199270641198f3e635a18d3e63da18a5c229f68a17a28c8893121d6c87312256c843060969823061169807ca0166802fa005aef0a39832db0a34832c6096fc2fb2096ac2f9e0da502c8a08a001e098d02633078d01e33058d81635058d01633088cc2234028e00a37038d80e35038d00e33028d40a36068cc1a34048e01237038e00e37098c82232078c81a32058c81232038c80a32018e00637008e00237048cc1234028cc0a34018d80635008d80235018d00633008d00233018c80232068c41e31088c42631028c40e31048c41631018c402310987c261e0987426220988426200887c221e08874221c0886c221a088882221088802219068a41a280689c1e29078a01e27068b01a2b068a81e2c078ac1e2a068981a25068901a230787c1e1e078741e22078841e200687c1a1e068741a1c0686c1a1a068881a21068801a19088a422280889c2629098a02627088b0222b088a8262c098ac262a08898222508890222305888162105880161f05878161d04888122104880121c0486c121a0487c121e048741219028a40a280289c0a2c028ac0a2a038b00e2b038a80e29038a00e27028980a25028900a23038880e21038800e1f038780e1d028880a21028800a1c0286c0a1a0287c0a1e028740a19048a412280489c122c048ac122a058b0162b058a81629058a01627048981225048901223088c0222f088b81a30068bc1a2e048c0122f048b80a30028bc0a2e008c0022f008b8022d018b0062b018a8022c008ac022a018a406280189c0229008a002270089802250089002230188806210188002220088402200187c061e01874021f00878021d00870021b008680219068601a170685822180885c2216028600a170285812180485c1216008600217008580215ee177d99df63d7b9f5f36f7d59df53d7cd15ee5bfc515f16f7b8c7ec6379867e67ffb0e5e8637a9adea417a0e5e634791ade44179979e23d769f5da177899de13d77d15df6f7859dda5bf7515dd6f768c7d27ff60e5d86374867d641750e5d463759add234741add04174979cc6f73d9dcf3d73115c61772915ca6f719f5c65bf259dc93d718c7c263715adc541708e5c0416f867be7ff01adbe346f0e5bc636f979bb3d6e115b86f6ed9db66f6c9f5b2176d915b25bed59db53d6c8c7b1416b8e5ae636c5adaa7feb1adac416a867aa346a0e5a8636a979a460e98dba660e90dba060e88dba260e80db9e1c678db9e60e7a099d4166dad9b41675ad9663660e59863658e5943465067947fe5179906f64915926f641158f3d6359d8d3d63d9d8a5be29f58a17628c7882f61965862f62165842f60965822f61165807c60165802f60059ee087982bda087482bc6086f82bb2086a82b9e0d6502b8a086001d09840260f078401e0f05848161105840160f0883c2210028500a13038480e11038400e0f028440a120683c1a10048501213038500e1309838220e078381a0e05838120e038380a0e0185006130085002130483c12100283c0a1001848061100848021101840060f00840020f01838020e068341e0d08834260d028340e0d04834160d01834020d097ec25fa097e425fe097f425fc087ec21fa087e421f8087dc21f6087f821fd087f021f5068141a040680c1e05078101e03068201a07068181e080781c1e06068081a010680019ff077ec1dfa077e41dfe077f41dfc067ec19fa067e419f8067dc19f6067f819fd067f019f50881422040880c26050981026030882022070881826080981c26060880822010880021ff057f815fd057f015fb057e815f9047f811fd047f011f8047dc11f6047ec11fa047e411f5028140a040280c0a080281c0a06038200e07038180e05038100e03028080a010280009ff037f80dfd037f00dfb037e80df9027f809fd027f009f8027dc09f6027ec09fa027e409f50481412040480c12080481c12060582016070581816050581016030480812010480011ff08830220b088281a0c0682c1a0a04830120b048280a0c0282c0a0a00830020b0082802090182006070181802080081c02060181406040180c02050081002030080802010080001ff017f805fd017f001fe007f401fc017ec05fa017e401fb007e801f9007e001f7007d801f5067d019f3067c821f4087cc21f2027d009f3027c811f4047cc11f2007d001f3007c801f1ee11fd95bf629c21eef3593d55bf529fccbcee527c4bcf1593b885ec55f984e067bfb09ee855fa961ea2d3a09ee62339161e42d3994ee229c19eeda11f895be129f7cbcdf593855bda52774bcdd5936885087bf609ed855f484ed62d3509ed455f5961d22334161d02d3494ecc5933d5bcf29f30bcc611f28bcca59011eec6527255bc929f1885c255f1561c52d3089ec02d2f84e027bf0161be232f09ebc55ef94ebb29ee0bcb8592ed5bb659009eeb211ed8bcb2526d55bb529ec885b12d2b89eae55ec561047beb161ac2d2a84eaa232a09ea855ea94ea45469892a65469092a05468892a254680929e15678929e54401f09d2d26d619b2d275619655e609e9855e589e94232504e007be514e9059248bc9259240bc8f29e355b8d29e3d5b8a52401ee8a11e2885881fe1946861fe2146841fe0946821fe1146007b60146801fe0044ee02f9812da02f4812c602ef812b202ea8129e06650128a02e0008017b005eb007b001eb017a805e9017a005e70179005e30178805e1007a801e9007a001e70079801e50079001e30078801e10078001df0177805dd0077801dd0177005db0077001db0176805d90076801d90176005d70076001d70175805d50075801d50175005d30075001d30174801d20174405d00074401d00173c05ce0073c01ce0173401cd0173005cb0172805c90172005c70171805c50171005c30170805c10170005bf016f805bd016f005bb016e805b9016e005b7016d805b5016d005b3016c805b1016c005af016b805ad0073001cb0072801c90072001c70071801c50071001c30070801c10070001bf006f801bd006f001bb006e801b9006e001b7006d801b5006d001b3006c801b1006c001af006b801ad016b005ab016a805a9016a005a70169805a50169005a30168805a101680059f01678059d01670059b01668059901660059701658059501650059301648059101640058f01638058d006b001ab006a801a9006a001a70069801a50069001a30068801a100680019f00678019d00670019b00668019900660019700658019500650019300648019100640018f00638018d01630058b01628018c0062c018a0162405880161c0189006200187006180185006100183016080581016000182006040180015fc057e015f4017f005f8017d005f0017b005e80179015e00577015d80178005dc0176015d40574015cc0175005d00173005c80171005c0016f015b8056d015b0016e005b4016c015ac056a015a4016b005a80169005a00167005980165ef133d95cf62a005640158fd55ef52abccb9ef533c4b50158bbc8aec55b985301587b09de85600560ea2c3a09fe6240055fe42bf9950e22a00164db133895ce12ab7cb90058f855edb53374b50058b6c8a00587609dd855b4853d62c3509fd45600160d2240015fd02bf495001578055dcf2a730b8c612728bb01570055bc652c055ac92931887015640558c52c708a0c02cefc520155c0556bf23ef09a01556fd4fbb2a6e0b800578015d00570015bb2126d8bbb252c015ab5292c887b12c6b8a00056401580055c0156ac2ceac52ab23ea09a00556ad4f0155298980055290980154e8c960054e84969e15a78930054801519d2b405509b2b401500153e60990053e58999422e504d00538014d0153248b70053240b78f294054b8d294014b0052801498a1222886892080548872080148842000547822000147005180145801fa0043ef0439817db0434817c6036fc16b2036ac169e06a50118a032000701510054300510014301508054101500053f014f0053b014e8053900508014100500013f004f8013d004f0013b004e80139004e00137014d80535004d80135014d00533004d00133014c80531004c80131014c0052f004c0012f014b8052d004b8012d014b0052b004b0012b014a8012a014a40528004a401280149c05260049c012601494012501490052301488052101480051f01478051d01470051b01468051901460051701458051501450051301448051101440050f01438050d01430050b01428050901420050701418050500490012300488012100480011f00478011d00470011b00468011900460011700458011500450011300448011100440010f00438010d00430010b0042801090042001070041801050141005030140805010140004ff013f804fd013f004fb013e804f9013e004f7013d804f5013d004f3013c804f1013c004ef013b804ed013b004eb013a804e9013a004e70139804e50041001030040801010040000ff003f800fd003f000fb003e800f9003e000f7003d800f5003d000f3003c800f1003c000ef003b800ed003b000eb003a800e9003a000e70039800e50139004e30138800e40038c00e20138404e00137c00e10038000df0037800dd0037000db0136804d90136000da0036400d80135c04d60135400d70035800d50035000d30034800d10134004cf0133800d00033c00ce0133404cc0132c00cd0033000cb0032800c90032000c70131804c50131000c60031400c40130c04c20130400c30030800c10030000bf002f800bdee12c04bbf629804bc012e404b8f52ac04ba012dc04b6012d7b889012cf9c54012d3b09c012c404b0012cba0a2e724404af012b804ade229800bcda12c00bbe12ac00ba002e400b8002dc00b6002d76889002d3609c002cf4c54002cb50a2002c400b0d324400af002b800ad012a804a9012b004abc712804a6012a004a70129404a40128f1c8801280049f0128804a101272f85101278049dbe238049b012680499002b000ab002a800a9002a000a7b312800a60029400a40028ecc880028800a100280009f00278009d00272a851aa238009b0026800990126004970026000970125804950025800959e15c00940024c00920124404900024400900123c048e0023c008e00236505000230008b0122804890022800890122004870022000870021800858a11400840120c04820020c0082012040480002040080001fc007e001f60042ee03f9c18da03f4c18c703af815b303aa8159e06e50148a0260006091e02477071e01c77051e81479051e01477081dc2078021f0087b031e80c79031e00c77021e4087a061dc1878041f0107b031f00c7b091d82076071d81876051d81076031d80876011f0047b001f0007b041dc1078021dc0878011e80479001e80079011e00477001e00077011d80076061d41c75081d42475021d40c75041d41475011d400750918c24620918424660919424640818c20620818420600817c205e08198206508190205d061b4186c061ac1c6d071b01c6b061c0186f061b81c70071bc1c6e061a81869061a018670718c1c62071841c66071941c640618c18620618418600617c185e06198186506190185d081b4206c081ac246d091b0246b081c0206f081b82470091bc246e081a82069081a020670519814650519014630518814610419810650419010600417c105e0418c106204184105d021b4086c021ac0870021bc086e031c00c6f031b80c6d031b00c6b021a80869021a00867031980c65031900c63031880c610219808650219008600217c085e0218c086202184085d041b4106c041ac1070041bc106e051c0146f051b8146d051b0146b041a81069041a01067081d02073081c81874061cc1872041d01073041c80874021cc0872001d00073001c80071011c0046f011b80070001bc006e011b4046c011ac006d001b0006b001a80069001a000670119804650119000660019400640118c046201184006300188006100180005f00178005d06170185b06168205c0816c205a02170085b02168105c0416c105a00170005b00168005908118244908128204709130204909128204b08120244b08130204506148184f061381c51071481853071501851061401c5306150184d061281847061181c4907128184b071301849061201c4b06130184508138245108148204f09150205109148205308140245308150204d05130144904128104b04118144b041301047041201049051281045021480853031500c5102150084f021380c5302140085103148084d02128084b031300c49021300847021180c4b02120084903128084505150145104148105304138145304150104f04140105105148104d08158185706158205704158085702158105700160005700158005501150045300150005301148045100148005100140004f00138004d01130044b00130004b011280449001280049001200047001180045081081843061082043041080843021081043001100043001080041ee02b9813da02b4813c602af813b202aa8139e07250138a02a0005090f0243b070f01c3b050f8143d050f0143b080ec203c02100083f030f80c3d030f00c3b020f4083e060ec183c04100103f031000c3f090e8203a070e8183a050e8103a030e8083a01100043f00100003f040ec103c020ec083c010f8043d000f8003d010f0043b000f0003b010e8003a060e41c39080e42439020e40c39040e41439010e400390909c242609094242a090a424280809c20260809420240808c2022080a82029080a02021060c41830060bc1c31070c01c2f060d01833060c81c34070cc1c32060b8182d060b0182b0709c1c26070941c2a070a41c280609c18260609418240608c1822060a81829060a01821080c42030080bc2431090c0242f080d02033080c82434090cc2432080b8202d080b0202b050a81429050a01427050981425040a81029040a010240408c10220409c1026040941021020c40830020bc0834020cc0832030d00c33030c80c31030c00c2f020b8082d020b0082b030a80c29030a00c27030980c25020a80829020a008240208c08220209c0826020940821040c41030040bc1034040cc1032050d01433050c81431050c0142f040b8102d040b0102b080e02037080d81838060dc1836040e01037040d80838020dc0836000e00037000d80035010d00433010c80034000cc0032010c40430010bc0031000c0002f000b8002d000b0002b010a80429010a0002a000a400280109c042601094002700098002500090002300088002106080181f0607820200807c201e02080081f0207810200407c101e00080001f00078001d08028240d08038200b09040200d09038200f08030240f080402009060581813060481c15070581817070601815060501c1706060181106038180b060281c0d07038180f07040180d060301c0f06040180908048241508058201309060201509058201708050241708060201105040140d04038100f04028140f04040100b04030100d050381009020580817030600c15020600813020480c1702050081503058081102038080f030400c0d02040080b020280c0f02030080d03038080905060141504058101704048141704060101304050101505058101108068181b06068201b04068081b02068101b00070001b00068001901060041700060001701058041500058001500050001300048001101040040f00040000f01038040d00038000d00030000b000280009080181807060182007040180807020181007000200007000180005080081803060082003040080803020081003000100003000080001
private def sec1_rm_chA4p_tree : Nat := 0x4e9d3a752ad4ab52ad4ab52ad4ab4e9d4ab52ad3a756a55a956a55a956a55a956a55a956a55a956a55a94e9d5a956a55a956a53a7325caa546852a3427ce9b3e74d93325caa546852a3427ce9b3e74d93325caa546852a3427ce9b3e74d93325caa546852a3427ce9b3e74d933e74d9f3a6cc972a951a14a8d0933e74d9f3a6cc972a951a14a8d0933e74d9f3a6cc972a951a14a8d0933e74d9f3a6cc972a951a14a8d0934a8d0a54684f9d367ce9b325ca934a8d0a54684f9d367ce9b325ca934a8d0a54684f9d367ce9b325ca934a8d0a54684f9d367ce9b325ca93061c2891e3c891163458d0e0c4851e3c8911a2c68b0a24187224478f163458d1214383224478f1a2c68b162c68d06143891e3c891162c68d0a0c487224478f1a3458b0e241851e3c8911a3458b121c283224478f1e44791163458d0614389223c88f163458d0a0c4871e447911a2c68b0e24185223c88f1a2c68b121c283020408102040810204081
private def sec1_rm_chA4p (a : Fin 408) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec1_rm_chA4p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec1_rm_chA4m_tree : Nat := 0x2c60a972a5cb182a5cb180000b182a5c0003058b953058b952e54c162e54c162e54c162e54c160000c162e54c162e54000000001424409911e3860a1a2c4800000013223ca1220345891c305000000013223ca1220345891c30500000001424409911e3860a1a2c4801c3050d1624000005091026447801a2c48e1828000004c88f28488001a2c48e1828000004c88f28488001c3050d1624000005091026447802848813223c70c143458900000002644794244068b123860a00000002644794244068b123860a00000002848813223c70c1434589000000000000000c14407041008300000000a18388060420200000000e20286020c1040000000101c3050808181040420300000000c14407020818400000000e20286061008200000000a18388080c1010000000101c3050c20287041008300000000e14406020c10400000000a1c30806042020000000101838508081810000000000000000000000000000
private def sec1_rm_chA4m (a : Fin 408) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec1_rm_chA4m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec1_rm_chD5p_tree : Nat := 0x76eddbb7ef5dbb76edfbd7ef5dbb7afddbb7ef5fbd72e5cb972e5cb97ef5fbd76eddbb7ef5fbd76eddbb72e5cb972e5cb972e5cb962bd6b76acd8af5aad4a76ed59a562bd6b15eb5bb566ddab356a53a562bd6b76acd8af5aad4a76ed59a562bd6b15eb5bb566ddab356a53a56ed59b15eb5bb566ad4a762bd6a562bd6b76acdbb566c57ad56a53a56ed59b15eb5bb566ad4a762bd6a562bd6b76acdbb566c57ad56a53a54684fa3427d1a13e8d09f4684f9d6ed59b76acd8af5ac57ad56a53a56ed59b76acd8af5ac57ad56a53a54684fa3427d1a13e8d09f4684f9d1e54b913654b992664d8d2a3c8972a6cc971a6cc932e447952e64d952664d8d225ca8f325ca9b1a6cc933654b991e64d912654b8d2a6cc97323c89b1a5ca932e64d9536447992654b8d325ca9b226cc8f1a5ca93121c487121c4870a1c48b326cc9b2a5ca971a3c8933664d992e54b95264478d0e243890e243891624385060c183060c183020c181
private def sec1_rm_chD5p (a : Fin 408) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec1_rm_chD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec1_rm_chD5m_tree : Nat := 0x3060b970000b972e5c0000000c180000c1800000002c54a962a58b1500000003060b9700000003060b972c54b152a58a962c54b151c30514244068b120000026447801c3050d1624a12204c88f00000001a2c493223c70c140000028488001a2c48e18289911e509100000000264478d1624a1220000001c305001a2c493223ca12203860a0000000284880e18289911e000001a2c4801c3051424409911e34589000000000000000000000000000000000002848813223c70c143458900000002848813223c70c14345890000000000000000000000000000000000000081801004205001838004000030220284001c30008000010618382001440000100800c0c10700202800e0420600144000008180021c3040a00008000c10006144020e0000600042000a0c108001c30000100800000000000000000000000c2028704100830000000101838508081810000000000000000000000000000000000000000000000000
private def sec1_rm_chD5m (a : Fin 408) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec1_rm_chD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec1_rm_chsD5p_tree : Nat := 0x2e60c170000c172e600000000b980000c1700000002a58b152c54a960000000305cb9800000002e60c172a58b152a58a962c54b151c30514244068b120000026447801a2c48e18289911e5091000000001a2c493223c70c140000028488001c3050d1624a12204c88f0000000264478d1624a1220000001c305001c3051424409911e345890000000284880e18289911e000001a2c4801a2c493223ca12203860a000000000000000000000000000000000002644794244068b123860a00000002848813223c70c1434589000000000000000000000000000000000000008180100420500183800200004041c3030020280080000106183820014400000c1000a10088001c3000e042060014400000818004202830c00007001008006144020e0000600042000c100870020280000c1000000000000000000000000a1c308020c1040000000101838508081810000000000000000000000000000000000000000000000000
private def sec1_rm_chsD5p (a : Fin 408) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec1_rm_chsD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec1_rm_chsD5m_tree : Nat := 0x78ede3b7ef5e3b76f203e7ef5e3b7afddbc80fa03e74e9d3a74e9d3a80fa03e76f1dbc7ef5fbd78ede3b74e9cb972e5cb972e5cb962bd6b76acd8af5aad4a76ed59a564c173260b9c3668e1b3458a942662bd6b76acd8af5aad4a76ed59a564c173260b9c3668e1b3458a94266ed59b15eb5bb566ad4a762bd6a564c17386cd1c3668c982e58a94266ed59b15eb5bb566ad4a762bd6a564c17386cd1c3668c982e58a9426488902444812224091120488901e70d9a386cd19305cc982e58a94266ed59b76acd8af5ac57ad56a53a54684fa3427d1a13e8d09f4684f9d1e54b913654b992664d8d2c409182c70d181c70d142e447952e64d952664d8d2460b103460b1c1c70d143654b991e64d912654b8d2c70d18344091c1c60b142e64d9536447992654b8d3460b1c2470d101c60b14142050814205080c2050c3470d1c2c60b181c409143664d992e54b95264478d0e243890e243891624385061018406101840410181
private def sec1_rm_chsD5m (a : Fin 408) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec1_rm_chsD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec1_wits0 : List Nat := [0xf000000,0x5a1,0x691,0x781,0x438000f0,0x12c1,0xa51,0x13b1,0x69000104,0x12d4,0x15a5,0x14b5,0x1695,0x1785,0x1965,0x1875,0x4b000118,0x1a69,0xa78,0x14c8,0x16d4,0x1b59,0xc59,0x1906,0x7080012c,0x1a7c,0x15cc,0x13ec,0xe10001e0,0x1fe1,0x2761,0xff000690,0x3c14,0x3df5,0xadac,0xe894,0x3fd5,0x2990,0xea74,0x41b5,0xb00a,0xec54,0x2008,0x133800208,0xf00003c0,0x15181,0x4499,0xaeca,0x15388,0x2e19,0x2bc0,0x15478,0x3d2c,0x43bc,0xac94,0x152ac,0x16f800731,0xf4d1,0xf89f,0xfa71,0xf49e,0xf98d,0x15451,0x15727,0xe10001e0,0x3c01,0x1fe1,0x3cf1,0xe88002d0,0x6901,0x21c1,0x69f1,0x23a1,0x6ae1,0x2581,0x6bd1,0xf00003c0,0xac81,0x2761,0xad71,0x2941,0xae61,0x2b21,0xaf51,0xf78004b0,0xdd41,0x2d01,0xde31,0x22b000870,0x4a11,0x50a1,0x250800a50,0x29d74,0x29e65,0x29f55,0x2a031,0x4de5,0x87f1,0x2a125,0x2a225,0x2a320,0x2a3fd,0x50c8,0x23a000988,0x249000960,0x159f1,0x11699,0x2a4eb,0x1653b,0x5489,0xc8b3,0x16bd3,0x2a60c,0x2a6fc,0x2a7c4,0x2a8a1,0x2c1000c30,0x2a99d,0x13747,0x1734d,0x2aa81,0x2ab75,0x15bd1,0x168f7,0x1ba8001e0,0x3de1,0x3ed1,0x3fc1,0x40b1,0x41a1,0x4291,0x6900,0x6a05,0x21d5,0x23b5,0x6af5,0x6be5,0x2595,0xac80,0x1c2a003c0,0xb041,0xb131,0xb221,0xb311,0xb401,0xdd40,0x1072004b0,0xdf21,0xe011,0xe101,0xe1f1,0x30c1,0xae64,0x1162003c4,0xb5e8,0xb8dd,0x33bd,0xb224,0xb7ed,0x368d,0xb4f4,0xb6fd,0x1ca2002d6,0x717a,0x6eba,0x7447,0x6ea6,0x754b,0x7086,0x745b,0x7537,0x7357,0xaf5e,0x1d1a003ce,0xbb92,0xb9ae,0xb8ea,0xbc7f,0xb706,0xb40e,0x1252002dc,0x7810,0x2ff0,0x3590,0x7731,0x762c,0x7284,0x6f9c,0x101d0,0x10771,0x10fe1,0x10860,0x10a41,0x5284,0x10b30,0x10591,0x1248e,0x10d10,0x3c8200d34,0x7ea5,0x8355,0x3f5201590,0x8085,0x8805,0x404201680,0x8175,0x9345,0x40ba01950,0x18cb8,0x10e28,0x10680,0x18e71,0x110f9,0x2ac7e,0x2ad51,0x113c9,0x13240,0x19231,0xe40c,0x413200e4c,0x3eda00f14,0x2ae41,0x2af6d,0x2b03a,0x2b111,0xe5ed,0x9cb0,0x2b201,0xbf6c,0x1169c,0x10954,0x16531,0x28d20098c,0x3fca00ff0,0x2b2f1,0xd13d,0xc9be,0x17613,0x11a5d,0x139cc,0x17521,0xd04d,0x9f80,0x2b3e1,0x2b4ea,0x2b5de,0x2b6ba,0x2b7aa,0x2b8aa,0x853a,0x2b986,0x2ba8b,0x2bb7c,0x2bc56,0x2bd5a,0x2be36,0x2bf26,0x2c02b,0x98f4,0x2c106,0x10c56,0x124b6,0x10c2e,0x12571,0x134aa,0x19168,0x13561,0x13c26,0xcab0,0x13ce1,0x12c3a,0x2c20a,0x2c2e7,0x16a16,0xc7d4,0x2c3dd,0x8180,0x492a00d40,0x3e62011e4,0x2c4c1,0x9bc0,0x8720,0x2c5bc,0x9e90,0x8bd0,0x2c6ac,0x2c7b1,0x2c89a,0x2c97c,0x2ca84,0x2cb74,0x2cc50,0x13290,0x13744,0x13a14,0x12852,0x12b1e,0x4dda0159d,0x2eea00c34,0x4f420168d,0x4dda8159c,0x4f428168c,0x2cd3a,0x1455a,0x12751,0x2ce21,0x2cf16,0x2d006,0x2c5b1,0x2d0fc,0x168f1,0x2d1e1,0x12a21,0x2d2dd,0x2c6a1,0x188dc,0x2d3c1,0x2d4b1,0x14461,0x2d5a6,0x2d001,0x2d691,0x189d0,0x2d790,0x1338001e0,0x4381,0x4471,0x2df1,0x161c002d0,0x6cc1,0x6db1,0x6f91,0x2760,0xad99,0x2969,0x2b49,0x2d00,0xdf20,0xe01a,0xe200,0xb5e9,0xb7c9,0xb138,0x3399,0xb4f9,0x143c002d6,0x6dba,0x358f,0x32a6,0x727f,0x152c003ce,0xba9e,0xb322,0x7811,0x7631,0x2fe0,0x4a10,0x23a000870,0x23b400960,0x159f0,0x103b1,0x11678,0x15ae0,0x5821,0x5472,0x15bd0,0x2d884,0x2d974,0x2da64,0x2db40,0x2dc45,0x2dd21,0x2de10,0x2df15,0x2e010,0x2e0e0,0x24a400988,0x50c9,0x50a0,0x286400a51,0xbf69,0x880e,0x5fb40168b,0x5939,0xc940,0x2c9c00c30,0x2e20c,0x2e2fd,0x2e3c4,0x2e4a1,0x2e5cd,0xe4de,0x2e68b,0x2e7ad,0x2e884,0x2e961,0x10980,0x52b0,0xbf48,0x11761,0x18f8c,0x2ea54,0x2eb31,0x12961,0x1394e,0x13b08,0x5ee1,0xca3c,0x13838,0x12f00,0x2ec40,0x2ed21,0x808e,0x28d700d3a,0x3d7c00ffa,0x2b2fa,0x2ee1e,0x2ef0e,0x2efea,0x9e8f,0x970c,0x2c6aa,0x5dda,0x89d6,0x2d1e6,0x2ca7f,0x2f0f4,0x2cc4a,0x594a,0x549a,0x5922,0x16bc1,0x2a0800996,0x2bac00b40,0x17431,0x11886,0x13680,0x1770e,0xd14a,0x9d9a,0x1761b,0x11a66,0x2f1e4,0x17531,0x2f2d4,0x2f3c0,0x2f4a4,0x2f590,0x2f694,0x2f784,0x2f860,0x2f960,0x2cb5c,0x2fa3c,0x2fb44,0x9aca,0x2fc20,0x60b4,0x8bc0,0x2fd10,0x2a4400a5e,0x11c18,0x11948,0x16bd2,0x16cbe,0x2fdf0,0x19410,0x2fee0,0x2ffd0,0x300c0,0x682401959,0x689c01686,0x2a4480a5f,0x689c81687,0x301ba,0x302aa,0x30391,0x30490,0x11b21,0x30571,0x11941,0x18701,0x30661,0x14bec,0x2b3e8,0x30758,0x17616,0x188d6,0x30846,0x2d2d6,0x14b00,0x189cb,0x1d88001e0,0x6cc0,0xb040,0xde30,0x18ba0,0x102c0,0x10e00,0x18d80,0x7ea4,0x413200d34,0x3d0e00f14,0x2ae40,0x2ee15,0x2dd35,0x2efe0,0x9bb5,0x9530,0x2c5b0,0x106a8,0x11009,0x18c90,0x10ef1,0x16649,0xc6de,0x3093b,0x12689,0x131da,0x13380,0x718e00e4c,0xe40d,0x8354,0x720601591,0x11580,0x72f601950,0x17d90,0x301bd,0x2b200,0x30750,0x11491,0x30a27,0xcaf801c20,0x19aa1,0x1a221,0xcd5001fe0,0x30b11,0x30c01,0x30cf1,0x30de1,0x30ed1,0x30fc1,0x310b5,0x311a1,0x3129d,0x3138d,0x1bb71,0xd09802670,0xccd801e00,0x20671,0x31471,0x3156b,0x3165b,0x1be41,0x1d5c3,0x22ed3,0x31741,0x31831,0x31921,0x31a11,0xd4d002df0,0x31b0d,0x31bf7,0x31ced,0x31dd1,0x31ec5,0x20941,0x31fb7,0xd09801c20,0xcbe801e00,0x20670,0x20761,0x211b8,0x20850,0x1a9a1,0x1a5f2,0x20940,0x320a1,0x32191,0x32280,0x32371,0x32461,0x32550,0x32641,0x3273c,0x32820,0x1bb70,0x1a220,0xddb881fe1,0x1bd79,0x1ce3a,0xdebc03fcb,0x1be69,0x1d791,0xdf3402df0,0x32910,0x32a00,0x32af1,0x32bea,0x32cda,0x32dcb,0x32ec0,0x32fb0,0x330a1,0x1b4e8,0x33181,0x33279,0x33360,0x33451,0x33549,0x33636,0x33728,0x1f689,0x1d97e,0x33818,0x33909,0x339fc,0x33af1,0xe6a503756,0xde44022ba,0x33bda,0x33cca,0x33dba,0x33ebf,0x33f98,0x3408a,0x34176,0x1f776,0x34266,0x3436f,0x34450,0x3453a,0x1aaa2,0x22ec1,0xeb500267e,0xd28c02a30,0x276f1,0x277ee,0x25178,0x278de,0x1d2e6,0x3462b,0x34720,0x34811,0x34901,0x349e0,0x34ae0,0x34bd0,0x34cc0,0x34dac,0x34e9c,0x34f91,0x35076,0x35170,0x35260,0x35350,0xdf2001fee,0x23198,0x23558,0x22ed2,0x2346e,0x35430,0x35520,0x35610,0x35700,0x357f0,0xfa6404299,0xfb5403fc6,0xdf2081fef,0xfb5483fc7,0x358ea,0x359da,0x35ac1,0x35bc0,0x35ca1,0x35d91,0x23551,0x35e91,0x35f71,0x3606c,0x36158,0x36248,0x34626,0x36336,0x36426,0x36516,0x36610,0x366fb,0xd0ac02670,0x20fd0,0x220b1,0x210c0,0x1d791,0x212a0,0x36809,0x368f9,0x36a10,0x36ad9,0x36c5a,0x36cb9,0x1bb70,0xd12402761,0x1c527,0xda8402968,0x1d655,0xd55c02b48,0x36d94,0x36e99,0x36f7e,0x37079,0x37164,0x37259,0x37321,0x37410,0x37529,0x37642,0x3770b,0x24e2d,0x377f9,0x378cc,0x379d9,0xda0c02878,0x37ac9,0x37bb9,0x37c9c,0x37d9b,0x269d6,0x37e89,0x3801f,0x38069,0x22831,0xd46c02a58,0x22fd9,0x38180,0x250a9,0x279e9,0x38249,0x38310,0x38429,0x38519,0x38609,0x386ee,0x387e9,0x388d9,0xd30402b20,0x24ae0,0x24ea0,0x212c9,0x21d19,0x389c9,0x38abb,0x38ba9,0x38c99,0x38d89,0xf1f403688,0xf35c033b8,0xd30482b21,0xf35c833b9,0x38e7b,0x38f69,0x39059,0x39149,0x39211,0x39329,0x21de1,0x39419,0x39509,0x395f9,0x396e9,0x397d9,0x23669,0x398c9,0x399b9,0x39aa9,0x39b99,0x39c89,0x34260099c0133800208038400078000f000000,0x40ec0111c02238005f1,0x353400b7c016f800731,0x39d51,0x39e49,0x39f41,0x3a021,0x3a138,0x3a228,0x3a2f1,0x3a3eb,0x3a4e1,0x3a5c1,0x3a700,0x3a7f0,0x3a89d,0x1d4d48e797,0x3aa79,0x3ab73,0x3ac61,0x13b8c9518f,0x3ad49,0x3ae31,0x3af2b,0x1176995478,0x118cd8faa0,0x11a3795770,0x37c820b8640ff78069f,0x11aac8f879,0x3b021,0x3b10b,0x3b1fd,0x3b2e1,0x3b3d9,0x3b4c9,0x3b606,0x3a201,0x3a7ab,0x3b6a9,0x3b7a1,0x3b881,0x3b97b,0x3ba61,0x3bb51,0x3bc41,0x3bd41,0x3be21,0x3bf1f,0x1e0148ed39,0x3c0f9,0x19c1c8ea67,0x3c1f1,0x3c2db,0x3c3d3,0x3c4b9,0x3c5a7,0x3ad40099f813880021604ce000780010400000,0x4efc011204228a005f8,0x13d598fc83,0x4efdc114442238805f0,0x13dd090069,0x13b7895220,0x13c6f15400,0x13dd59006f,0x3c6a1,0x3c793,0x3c8c3,0x3ca00,0x3caf5,0x3cb69,0x3cc81,0x3cd49,0x3ce11,0x3cf01,0x3ad41,0x3d09c,0x3d0e1,0x1e9140fb41,0x3d2d3,0x3d3b3]
private def sec1Spec : SectorSpec where
  n := 408; K := 10; P := 856
  dN := 9; dK := 4; dP := 10; dKN := 12
  isImag := false
  hasLoc := false
  keys := fun a => decodeKey (getNTree 18 a.val sec1_keysTree)
  keyToIdx := sec1_keyToIdx
  orbReps := fun o => let v := getNTree 9 o.val sec1_orbRepsTree; if h : v < 408 then ⟨v, h⟩ else ⟨0, by decide⟩
  orbSz := fun o => getNTree 9 o.val sec1_orbSzTree
  toOrbRep := fun a =>
    let v := getNTree 12 a.val sec1_toOrbTree
    let o := v % 16; let g := (v / 16) % 128
    (if ho : o < 10 then ⟨o, ho⟩ else ⟨0, by decide⟩, if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩)
  pairA := fun p => let v := getNTree 27 p.val sec1_poTree % 512; if h : v < 408 then ⟨v, h⟩ else ⟨0, by decide⟩
  pairB := fun p => let v := (getNTree 27 p.val sec1_poTree / 512) % 512; if h : v < 408 then ⟨v, h⟩ else ⟨0, by decide⟩
  ordSize := fun p => getNTree 27 p.val sec1_poTree / 262144
  toPair := fun o b =>
    let v := getNTree 18 (o.val * 408 + b.val) sec1_toPairTree
    let pc := v % 1024; let g := (v / 1024) % 128; let sw := (v / 131072) % 2 == 1
    let gFin : Fin 120 := if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩
    if pc == 0 then (none, gFin, sw)
    else if hp : pc - 1 < 856 then (some ⟨pc - 1, hp⟩, gFin, sw)
    else (none, gFin, sw)
  chans := [(chA4p, 22, 5, sec1_rm_chA4p), (chA4m, 12, 4, sec1_rm_chA4m), (chD5p, 32, 5, sec1_rm_chD5p), (chD5m, 12, 4, sec1_rm_chD5m), (chsD5p, 12, 4, sec1_rm_chsD5p), (chsD5m, 32, 5, sec1_rm_chsD5m)]
  wits0 := sec1_wits0
  wits1 := []
  wits2 := []
private def sec2_keysTree : Nat := 0x5d5d16f745b5d1677458dd001735d5514f545355145545055001534c4d12b344a4d1273448cd001334c4510b144245105144045001135bbd14ef43abd0e6f4393d000f35b3514cd432350c2d43035000d34aad10ab43aad0a6b4292d000b34a2510894322508294202500093599d12674399d0a674189d0007351151045439150a454101500053588d12234308d08234188d0003350051001430050801410050001305dc81752055481732054c8133205c48151204c48111205bc814f204bc810f203bc816d20534812d2043480ed20334816b2052c812b2042c80eb2032c80ab205a48149204a48109203a480c9202a480892059c81472049c81072039c80c72029c80872019c81652051481252041480e52031480a52021480652011481632050c81232040c80e32030c80a32020c80632010c80232058481412048481012038480c12028480812018480412008480012
private def sec2_kt_ww : Nat := 0x26a592c964b2592c964b2592c962612d2c964b2592c964b2592c962512490964b2592c964b2592c96239188a444b2592c964b2592c962190882401fa592c964b2592c961f0f4783b1d0e52c964b2592c961c0dc6c351a0cc64964b2592c96188c05e2e168b0562a4b2592c96148a04e2612890462210a592c961007c3c1d0e06c34190c05d2c960b054281309044200f070341896058281208038180a04018080200
private def sec2_kt_zw2_s : Nat := 0x48229087e3c1c8d86630168a84e
private def sec2_kt_zww_e : Nat := 0x4aa51269248a3d1c8d4622d128843a190a8341205007f3e9f0f67a3c9dcec753a1cce270379b8da6b351a4d06732990c6623097cbc5d2e16cb2582b958aa5329144a04f
private def sec2_keyToIdx : BasisKey → Nat
  | .ww u v => getNTree 9 (u.val * 12 + v.val) sec2_kt_ww
  | .zw2_s v => getNTree 9 v.val sec2_kt_zw2_s
  | .zww_e u a b => getNTree 9 (dirEdgeIdx u (if u == a then b else a)) sec2_kt_zww_e
  | _ => 150
private def sec2_orbRepsTree : Nat := 0x9e4e018080200
private def sec2_orbSzTree : Nat := 0x780c030783c0c
private def sec2_toOrbTree : Nat := 0x7657257456e57056e46c56856a56456656446255e56055a55c55a45855455655055255044c54e54a54654854644254454053c53e53c43853a53653253453242e53052c52852a52842452652052251e51e41a51c51651851451441051250c50e50a50a40650850250450050046e06c26406215a35a05035815825004c24e24e14c14604224424414214013c03a13813823a23623233203012e12e23022832c22c12802422612622412022212222011e01c11a21a11c21621811821611411401021211221010e10c20c10e20a20a30a0081062061082041022021042003002001000
private def sec2_poTree : Nat := 0xf088279e10a4f3c2049e784013de071279e0e04f781bc9e783693cf06b27bc0d44f781a49e783413cf064279e0c44f1e1849ef02f13de05c278f0b64f781609ef02b13c7855279e0a44f3c1409e3c2793cf06127030c04e781789cf02e138f05b270f0b44e781609cf02b138f055270f0a84e3c13c9c0c27139e05801bc0ac033c15406782a00cf04f018609c030f03406060180cf089013c10e0278214047842008f083013c10202781fc04783f009e06b013c0d402781a404f034009e067013c0cc027816004f02b008f055011e0a8027814804f028008f04f011e09c023c11c047817808f02e011e05a023c0b004780a008f00f010781c023c020047802008f0030107804027820c02f041005e08100bc10001781fc02f03f005e070009e0de01781b4027836005e06a009e0d2017819c027833005e05e00bc0b8013c16c02782d005e05200bc0a0013c13c027827004f047009e08a013c0dc02f01a8047834009e06001780b8027816804782c009e056013c07802f00e805e01a009e032010f060027804805e008009e00a0178010027801804f0020087802013c184001830001e05e003c0b8003c16c00782d001e058003c0ac003c15400782a000f04f000609c000608400780e800f019001e030001e05c00780a001e013001e020007803c007807000f00d000f018000c00c007801000f001000300000
private def sec2_toPairTree : Nat := 0xf6900196f592ef840195ef78ec8ce88d01940193e687e67ce2900096e192db840095db78d88cd48d00940093d287d27c019201910190c683018fc677018e018d018c018bbf86bf7b009200910090b283008fb277008e008d008c008bab86ab7b018a008a0189008900889e7e01870087018600860085947a018400840183008300828a760181008101800080007f8074ef16ec60e61ae241db72db16ef72d83dd860d21acc69e861cf42d646c615c262ea65c547d43ec048bf19bb42ea46b869d461b66ab271b215b147e83eae62d665c671ac66ac48ab19ef5ce63adb5cd23ac65bbf39b25bab399e1c9d449b649b449d64965e983c985e963c94389418f168e445dd68d045c940bc5fb540a85f8a5a8a708a1489368758873689588435825782358457806e805680348012097709780877087608780875067b077b067c077c067a0679077707780677067606780675087b097b087c097c087a0879057805770478047604770475027b027c037c037b027a0279037803770278027602770275047b047c057c057b047a0479087e067e047e027e007e007d017c007c017b007b007a0079017800780177007700760075067408740274047400740073ee13ec5de617e23fda6fda13ee6fd83bd85dd217cc67e85dcf3fd643c613c25dc563c543c23bc043be17bb3fea43b867d45db667b26fb213b143ae3bae5db163c66fac63ac43aa17ee59e637da59d237c659be37b259aa379e1b9d439b639b439d63965d983b985d963b943794179067e4439267d0438f3fbc5d8d3fa85d8a598a6f8a1388338655863388558433825582338455806d80558033801109710972087108700872086f27712671277226722670266f07710772067106700672066f25712471257224722470246f05720571047204700471046f23712372227222712270226f03720371027202700271026f21712172207220712070206f246e266e206e226e1e6e1e6d1f721e721f711e711e701e6f01720072017100710070006f066e086e026e046e006e006dee06ec51e606e32b066cda06086cd82bd851d206cd54ce51ce2bcd32c606c251c554c532c22bc032be06ba2bb932b954ba51b754026cb206b132ae2bae51b154046cac54ac32aa06a44aa61fa64aa41fa04aa21fa24aa01f9e049d329b549b329d549651982b9851962b9e1f940691549332935491328e2b8c518c2b8e519e4a006c8a06881f864a861f884a841f824a821f844a006b804a801f8004016a15690169156801680167016615650165156401640163006a14690069146800680067006614650065146400640063156215611560155f155e155d016201610160015f015e015d146214611460145f145e145d006200610060005f005e005d155c145c155b145b145a1459155814581557145714561455015c005c015b005b005a0059015800580157005700560055ef0bec50e40fe22e0154db0b0054d82ad850d00f15531552cf2fd62cc60801530152c52fd42cc031bc08bb2fea2c1453145214500151b208b12fe82c0053005200510050ac31a808154fe627144fd227154ebf26144eab269e079d22154c9b22144c154b9820144b9620941e9403014fe427004fd027c926014eb526004e004d144a8a078922014c8722004c8420014b8220004b004a0049801e80030b480b470b460b450b440b430148014701460145014401430a480a470a460a450a440a430048004700460045004400430b42014201410b400140013f0b3e013e013d0b3c013c013b0a42004200410a400040003f0a3e003e003d0a3c003c003b0b3a0a3a0b390a390a380a37013a003a01390039003800370b360a360b350a350a340a33013600360135003500340033ee0a0131e40ae2290132da0a0032d8290031d00a0b2f012f0b300130c7090b2c012c0b2d012d0129bc0e0a3000300a2f002f002e012bb3090a2d002d0a2c002c002b002a0029a80e0b270b280a270a280b260b250a260a259e0d012801270028002701260125002600250024940d0b220b230a220a230b210b200a210a200a1e0a1f8a0201230122002300220121012000210020001f001e001d800209150916081508140816081306190719061a071a0618061707150716061506140616061308190919081a091a081808170516051504160414041504130219021a031a0319021802170316031502160214021502130419041a051a051904180417081c061c041c021c001c001b011a001a011900190018001701160016011500150014001306120812021204120012001108050908060c0609060606050806070e0708080c050b05080409040a04050808020f060a030e050a020c0209020a030b0308020b02060205080a050e0608040f0406030f030a040c0807060d0607080d0407020d0207040d0010090a010f070a000f0408010e0208000e000d000c010b010a000b000a0109010800090008000700060005080206030602080304020203020204030004000300020001
private def sec2_rm_chA4p_tree : Nat := 0x793264488d1e4c9912234793264488d1e4c99122348911e4c98d224479326348911e4c98d22447932634993224478d264c8911e34993224478d264c8911e34085020c3810e0c281122458b022448b160c08b16244850e0458b1224385060448b122c48b122c08b122c48916245830224589162c48b1214381162458916245890e14181
private def sec2_rm_chA4p (a : Fin 150) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec2_rm_chA4p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec2_rm_chA4m_tree : Nat := 0x80e18280001c4050c00007101430000203860a0030500203800a180071000286001c4000c140080e004070c140000e2028600003880a18000101c30500000000000000000000004042030004103080000308041000000203040400000001030210104020c004020c10106082000004202060c0840400000060820108081810000000
private def sec2_rm_chA4m (a : Fin 150) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec2_rm_chA4m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec2_rm_chD5p_tree : Nat := 0xe9f3a6cf993a74f9f3664e9f3a6cf993a74f9f3664f9d3e6ce993a7cf9d3664f9d3e6ce993a7cf9d3664b972e5cb953e7ce9d3664f9f3a74d992e5cb972e5448d123c589163c689263479112349911e4448f224c693162488f1a4c59322242830a0c2830a0c091264498d1e34783124c893223c68f1a14589061418506141850e14181
private def sec2_rm_chD5p (a : Fin 150) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec2_rm_chD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec2_rm_chD5m_tree : Nat := 0x3080a003800c1440700002870c004000a18388000038510003000a1c40600004060e002800c2038500000000000000101c30500004070c14000000000000000020000000000008000040040004004000c000060010000001800400000080000000000000000004000c0020004000000020006001000200000000000000000000000000
private def sec2_rm_chD5m (a : Fin 150) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec2_rm_chD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec2_rm_chsD5p_tree : Nat := 0x1040200180020818400000830400200040420300001810800100041018100002020600080020c20200000000000000061008200002030404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def sec2_rm_chsD5p (a : Fin 150) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec2_rm_chsD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec2_rm_chsD5m_tree : Nat := 0xa972a4cb912c58c182848a972a4cb912c58c182848b952e4ca912c60c162848b952e4ca912c60c162848810204080e3060b162848b972a549911e3c78f1e343801024007002800816004800e006001400409002c00b001c00a003000c00203040c103040c1010018006001400504102c00b00240090018007061418506141850014181
private def sec2_rm_chsD5m (a : Fin 150) : Option (Nat × Int) :=
  let v := getNTree 7 a.val sec2_rm_chsD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def sec2_wits0 : List Nat := [0x38400078000f000000,0x1e00805a1,0xff080691,0x1e7880781,0xe791,0xe881,0xe971,0xea61,0xeb51,0xec41,0xed31,0x15181,0x15271,0x15361,0x15451,0x18ab1,0x8ac0021c00438000f0,0x250880a51,0x3d4b4,0x3d5a4,0x2a184,0x3d736,0x15a18,0x285080a78,0x117b6,0x16c64,0x3d7ac,0x3d89c,0x6ea00078000fa00000,0x1ef080795,0x1f68806a5,0x1fe0806e0,0x205880607,0x20d080640,0x214880747,0x15541,0x15631,0xf2d1,0xf4b1,0x100e1,0xfe11,0x15721,0xf1e1,0xfa51,0xfff1,0xff01,0xf781,0xfd21,0xfc31,0xf5a1,0x80e8012c0,0x83b8814a1,0x852081681,0x82c881861,0x18da8,0x87f0813d8,0x11306,0x11624,0x15b0c,0x294200aa0,0x16d60,0x11ce0,0x3d96a,0x3daaa,0x3dbf4,0x3dc96,0x10db0,0x924701360,0x13330,0x13ae4,0x12e42,0x16b28,0x4ce000780010400000,0x21c0805c9,0x2238805f0,0x16f880730,0xef11,0xf0f1,0xf691,0xf961,0xf001,0xf871,0xfb41,0xf3c1,0x250800a50,0x8e80021c004c4000f0,0x81d881b31,0x2c1080c31,0x3dd24,0x3de14,0x3df54,0x3e096,0x10b80,0x8b3c01310,0x190a0,0x12bc0,0x137e8,0x1310c,0x15c0a,0x2a3900af0,0x119ec,0x11b78,0x3e0f4,0x3e27a,0x3e320,0x2abdc,0x762000780010e00000,0xee21,0xc5d0013b0,0x816001a40,0x10874,0x871e012d4,0x1688c,0x1291e,0x32be0070800e10001e0,0xcd5081fe1,0x3e3a1,0x3e491,0x3e581,0x3e671,0x20fd1,0xd11082761,0x3e761,0x212a1,0x3e851,0x3e941,0x34260070801338001e0,0x103b084471,0xd4d082df1,0x3ea31,0x3eb21,0x3ec11,0x32fa0078000f14003c0,0x108ec8ae61,0xd30482b21,0x3ed01,0x3edf1,0x3eee1,0x3efd9,0x3f0c9,0x24ea9,0x3f1b9,0x1106c86907,0x3f2ab,0x2247b,0x3f39b,0xebdc8276f,0x22933,0x3f491,0x3f581]
private def sec2Spec : SectorSpec where
  n := 150; K := 6; P := 150
  dN := 8; dK := 3; dP := 8; dKN := 10
  isImag := false
  hasLoc := false
  keys := fun a => decodeKey (getNTree 18 a.val sec2_keysTree)
  keyToIdx := sec2_keyToIdx
  orbReps := fun o => let v := getNTree 9 o.val sec2_orbRepsTree; if h : v < 150 then ⟨v, h⟩ else ⟨0, by decide⟩
  orbSz := fun o => getNTree 9 o.val sec2_orbSzTree
  toOrbRep := fun a =>
    let v := getNTree 12 a.val sec2_toOrbTree
    let o := v % 16; let g := (v / 16) % 128
    (if ho : o < 6 then ⟨o, ho⟩ else ⟨0, by decide⟩, if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩)
  pairA := fun p => let v := getNTree 27 p.val sec2_poTree % 512; if h : v < 150 then ⟨v, h⟩ else ⟨0, by decide⟩
  pairB := fun p => let v := (getNTree 27 p.val sec2_poTree / 512) % 512; if h : v < 150 then ⟨v, h⟩ else ⟨0, by decide⟩
  ordSize := fun p => getNTree 27 p.val sec2_poTree / 262144
  toPair := fun o b =>
    let v := getNTree 16 (o.val * 150 + b.val) sec2_toPairTree
    let pc := v % 256; let g := (v / 256) % 128; let sw := (v / 32768) % 2 == 1
    let gFin : Fin 120 := if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩
    if pc == 0 then (none, gFin, sw)
    else if hp : pc - 1 < 150 then (some ⟨pc - 1, hp⟩, gFin, sw)
    else (none, gFin, sw)
  chans := [(chA4p, 10, 4, sec2_rm_chA4p), (chA4m, 4, 2, sec2_rm_chA4m), (chD5p, 16, 4, sec2_rm_chD5p), (chD5m, 4, 2, sec2_rm_chD5m), (chsD5p, 2, 1, sec2_rm_chsD5p), (chsD5m, 12, 4, sec2_rm_chsD5m)]
  wits0 := sec2_wits0
  wits1 := []
  wits2 := []
private def secLoc0_keysTree : Nat := 0x1610050401210040400e10030400a1002040061001040021000040000
private def secLoc0_kt_1 : Nat := 0
private def secLoc0_kt_z : Nat := 0x602c14090401c0c050200c0401
private def secLoc0_keyToIdx : BasisKey → Nat
  | .one => getNTree 9 0 secLoc0_kt_1
  | .z v => getNTree 9 v.val secLoc0_kt_z
  | _ => 13
private def secLoc0_orbRepsTree : Nat := 0x200
private def secLoc0_orbSzTree : Nat := 0x1801
private def secLoc0_toOrbTree : Nat := 0x6e16415a15014613c13212811e11410a1001000
private def secLoc0_poTree : Nat := 0x1804008f006011e008020c008043001000040000
private def secLoc0_toPairTree : Nat := 0x22035068114120150280940300500800e01372644b49412323c4648a10f214414801001
private def secLoc0_rm_chA4p_tree : Nat := 0x3060c183060c183060c181
private def secLoc0_rm_chA4p (a : Fin 13) : Option (Nat × Int) :=
  let v := getNTree 7 a.val secLoc0_rm_chA4p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def secLoc0_rm_chD5p_tree : Nat := 0x50a142850a142830a14181
private def secLoc0_rm_chD5p (a : Fin 13) : Option (Nat × Int) :=
  let v := getNTree 7 a.val secLoc0_rm_chD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def secLoc0_rm_chsD5m_tree : Nat := 0x3080c203080c202080c080
private def secLoc0_rm_chsD5m (a : Fin 13) : Option (Nat × Int) :=
  let v := getNTree 7 a.val secLoc0_rm_chsD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def secLoc0_wits0 : List Nat := [0,0xf0,0x1e0,0x2d0,0x3c0,0x4b0]
private def secLoc0_wits1 : List Nat := [0x22400490008800126002100047800850011c00258004600082000f0,0x5bc00f30016e003ce005a800f18016b003c40096000f000168001e0,0x1a5c025b006960096e01a480259806930096401c2002580069000870,0x23cc0474808f2011d0021c403fc8087000ff001e2803c00069a00d20,0x23c402d0808f000b4001ff00410807fd0104001e5002620078000960,0x1e4403cd0079000f3601e3003cb8078d00f2c01c9803ca0078a00e10]
private def secLoc0_wits2 : List Nat := [0x40401068019e004d2008f80107801a100378007c400dd0023a002de008340085002680032800840011a801bf0032c006080118801b9003cc00678013400100004180068000de8023f0041c007c000dd8023b002dc009a400ca0020c00216006f800cb80211004680060c0118001b8003ce008f80108001a00037c003f000e080242004c8007b001050019a002d40083c011a801bd0032e0070400838026500470005fc00c880209003c60068400df8023f00422009080132800fd00380007b401058019b002d6006f000cb0020e0046800990011c001c00020c005f800c800208003c4007c400c1001f000306007b000bf801ed002fc0043800be001ea004b0006e80118801bb004600082800c88020b00320005f0008200262003c0008e800dc8023b003700066801048019b00410007a80131000fa002d0005bc00f30016e003ce005a800f18016b003c40096000f000168001e0,0x1a8404008087600f0e023d003ff80875011de01e440478808f300d2e020040265007860104801fe802d2808ed0104c01e6802d0808e90096c021d803c3006a001000021d00477008f500ffc01e400478008f200d2c01e1c04120080000996023b00413807fb00b4801e6c02d0008e80096e023d003fd00874011d801a700475008f600f0401e3003fe0087100d2401ffc02d2808ee0104e023a802638078300b4401e5c0410807f900966021d40476808f500ff6023d803c18069d011d601e3403fe8087000d26023bc0413007fe00b4801e0802d1008eb0098c01e580410007f80096401e4403cd0079000f3601e3003cb8078d00f2c01c9803ca0078a00e10023c402d0808f000b4001ff00410807fd0104001e5002620078000960023cc0474808f2011d0021c403fc8087000ff001e2803c00069a00d2001a5c025b006960096e01a480259806930096401c2002580069000870,0x6ebc08b081c9e020de0744808af81c9d0249e0709c092881d1101d1e04584099f0106e02860045680a8e8124d02854058380a8c8124901e0c07278083701bae022c007270092701d13022bc07098092801d1001d1c041bc0a18011600267e049300a158115b02a380583c0a8c0124801e0e0744808ad01c9c0249806ea8092501d14020d40708808ae01c9901d140457c0a8e8124e0285604928099d8106b02a340582c0a148115901e0607274092681d13022b607450083581bab024960708c08ae81c9801d160493c0a150115e02a38041a80a8d0124b02674058280a140115801e040709c0b0701c2602c1e070880b0581c2302c14076200b0401c2001ef0049440a8c8125002a30045700a148115d0285005820099c0106801e0007444092481d10024900726408ac81c98022b007080083401ba801d1003a3c078300e8e01e0e03a28078180e8b01e0403de0078000e8801c20,0x496419d18334e0654e0cd280d258340b0673405dec19508125303a220ce8c094c832a6066880cc680d208343b067200caac0bb881d1b024920cd38195301258067440d02819cd8334b0349405de819500125203a200ca9c19a2033a2025300d0e819c88331b034800caa80bb801d1a024900cd28198d0340a0687407290198c83408064540c8cc191481ca3039320692c0d208339b067220cc640a1f8322b031b00c6ec18d881163022b20d02c1a1d8334b066360d020191581ca5066300c8c8191401ca2039300ce6819c801a4a034800c8a80c6c033180287c0c6e818d801162022b005dec19558177a065540c8cc18dd832320637405898189c01072038400ca840bb8832a002ee00c8a418d883228063600c4e00b0e01c2a020d00494c0e8d8125203a340728c08b181ca2022c4041c80e1500e920375007444092481d10024900726408ac81c98022b007080083401ba801d10,0x748c0d248343e02ef20ce7819cb8331d066800cacc094d032a1024a2069240a9a0177803208063680c8081a45034d405e140a968177102a320d0f80bbc01d22034900cc7019a08339f0672c0cac8094d832a0024a005de40c8201a4802a6a069100d35818db0320005e100a960177002a300ce780c6d0331c034880459819ca01a4e063680c6f80a1e83229022b80ce5c0c8083341034d60ce5008c0831b5034d00c8f408c1831b1028520cc740d228339f031b60693818da811670672a0c6fc0a1e03228022ba0cd000d3503396032000c6d00d3403395023000c8f008c1031b0028500cacc0bc2832b202f080c6f8191e831bf06478070f8083e0313802c1004a680a968129b02a58050f408c18143c02304041f0078a0161c026700ca840bb8832a002ee00c8a418d883228063600c4e00b0e01c2a020d0049440a8c8125002a30045700a148115d0285005820099c0106801e00,0x41e418e1832380627e05df018e08323706562058b419598177b0384e0c70c08410313e064880c6f00bc4832af0647c071100bc2832ab02c1c0c8e0189f01078063840c8d819580177d06380058b019590177a0384c0c4fc1922031c2021060cab8191f831bd02f10071140bc2032aa02c1e05df018de032360655c041d019560177e06274058a018df03233038440c7040bc4832b00647e0cab0083f8313b02f0c07104191e831bb02c160c8dc19578177d0637a05df8189d810750655a058a418df83232038460cac4191f031c002f100c4e80bc3032ad020fc07100191e031ba02c14058b40e220162c0388a058a00e20816290388003e580e1f0162603b100cacc0bc2832b202f080c6f8191e831bf06478070f8083e0313802c1005dec19558177a065540c8cc18dd832320637405898189c01072038400709c0b0701c2602c1e070880b0581c2302c14076200b0401c2001ef0]
private def secLoc0Spec : SectorSpec where
  n := 13; K := 2; P := 6
  dN := 4; dK := 1; dP := 3; dKN := 5
  isImag := false
  hasLoc := true
  keys := fun a => decodeKey (getNTree 18 a.val secLoc0_keysTree)
  keyToIdx := secLoc0_keyToIdx
  orbReps := fun o => let v := getNTree 9 o.val secLoc0_orbRepsTree; if h : v < 13 then ⟨v, h⟩ else ⟨0, by decide⟩
  orbSz := fun o => getNTree 9 o.val secLoc0_orbSzTree
  toOrbRep := fun a =>
    let v := getNTree 12 a.val secLoc0_toOrbTree
    let o := v % 16; let g := (v / 16) % 128
    (if ho : o < 2 then ⟨o, ho⟩ else ⟨0, by decide⟩, if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩)
  pairA := fun p => let v := getNTree 27 p.val secLoc0_poTree % 512; if h : v < 13 then ⟨v, h⟩ else ⟨0, by decide⟩
  pairB := fun p => let v := (getNTree 27 p.val secLoc0_poTree / 512) % 512; if h : v < 13 then ⟨v, h⟩ else ⟨0, by decide⟩
  ordSize := fun p => getNTree 27 p.val secLoc0_poTree / 262144
  toPair := fun o b =>
    let v := getNTree 11 (o.val * 13 + b.val) secLoc0_toPairTree
    let pc := v % 8; let g := (v / 8) % 128; let sw := (v / 1024) % 2 == 1
    let gFin : Fin 120 := if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩
    if pc == 0 then (none, gFin, sw)
    else if hp : pc - 1 < 6 then (some ⟨pc - 1, hp⟩, gFin, sw)
    else (none, gFin, sw)
  chans := [(chA4p, 2, 1, secLoc0_rm_chA4p), (chD5p, 3, 2, secLoc0_rm_chD5p), (chsD5m, 2, 1, secLoc0_rm_chsD5m)]
  wits0 := secLoc0_wits0
  wits1 := secLoc0_wits1
  wits2 := secLoc0_wits2
private def secLoc1_keysTree : Nat := 0x5ac014b004ac010b003ac00cb002ac008b001ac004b000ac000b
private def secLoc1_kt_w : Nat := 0x58281208038180a04018080200
private def secLoc1_keyToIdx : BasisKey → Nat
  | .w v => getNTree 9 v.val secLoc1_kt_w
  | _ => 12
private def secLoc1_orbRepsTree : Nat := 0
private def secLoc1_orbSzTree : Nat := 12
private def secLoc1_toOrbTree : Nat := 0x6e06405a05004603c03202801e01400a0000
private def secLoc1_poTree : Nat := 0x600c003c010007801000300000
private def secLoc1_toPairTree : Nat := 0x840cc1904304404c0902300800c01001
private def secLoc1_rm_chA4p_tree : Nat := 0x20408102040810204081
private def secLoc1_rm_chA4p (a : Fin 12) : Option (Nat × Int) :=
  let v := getNTree 7 a.val secLoc1_rm_chA4p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def secLoc1_rm_chD5p_tree : Nat := 0x60c183060c183020c181
private def secLoc1_rm_chD5p (a : Fin 12) : Option (Nat × Int) :=
  let v := getNTree 7 a.val secLoc1_rm_chD5p_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def secLoc1_rm_chsD5m_tree : Nat := 0x61018406101840410181
private def secLoc1_rm_chsD5m (a : Fin 12) : Option (Nat × Int) :=
  let v := getNTree 7 a.val secLoc1_rm_chsD5m_tree
  if v == 0 then none else some ((v - 1) / 2, if (v - 1) % 2 == 0 then 1 else -1)
private def secLoc1_wits0 : List Nat := [0xf000000,0x5a1,0x691,0x781]
private def secLoc1_wits1 : List Nat := [0x1a5c025b006960096e01a480259806930096401c20025800690008700022400490008800126002100047800850011c00258004600082000f0,0x3106064080c408190002f1206d7c0bc581b5d034f8069a4096a012c1,0x32ee031a40cba80c6b02d3a05b480b4f816d002b98029e00ad280a51,0x2986053500a60814d602972053380a5d814cc027d8053200a5a813b1]
private def secLoc1_wits2 : List Nat := [0x6ebc08b081c9e020de0744808af81c9d0249e0709c092881d1101d1e04584099f0106e02860045680a8e8124d02854058380a8c8124901e0c07278083701bae022c007270092701d13022bc07098092801d1001d1c041bc0a18011600267e049300a158115b02a380583c0a8c0124801e0e0744808ad01c9c0249806ea8092501d14020d40708808ae01c9901d140457c0a8e8124e0285604928099d8106b02a340582c0a148115901e0607274092681d13022b607450083581bab024960708c08ae81c9801d160493c0a150115e02a38041a80a8d0124b02674058280a140115801e040709c0b0701c2602c1e070880b0581c2302c14076200b0401c2001ef0049440a8c8125002a30045700a148115d0285005820099c0106801e0007444092481d10024900726408ac81c98022b007080083401ba801d1003a3c078300e8e01e0e03a28078180e8b01e0403de0078000e8801c200040401068019e004d2008f80107801a100378007c400dd0023a002de008340085002680032800840011a801bf0032c006080118801b9003cc00678013400100004180068000de8023f0041c007c000dd8023b002dc009a400ca0020c00216006f800cb80211004680060c0118001b8003ce008f80108001a00037c003f000e080242004c8007b001050019a002d40083c011a801bd0032e0070400838026500470005fc00c880209003c60068400df8023f00422009080132800fd00380007b401058019b002d6006f000cb0020e0046800990011c001c00020c005f800c800208003c4007c400c1001f000306007b000bf801ed002fc0043800be001ea004b0006e80118801bb004600082800c88020b00320005f0008200262003c0008e800dc8023b003700066801048019b00410007a80131000fa002d0005bc00f30016e003ce005a800f18016b003c40096000f000168001e0,0x83862d52c38760e213173282e07c3ad187330166661c120580206bdf16a96109087108870d9172222e2483b03072bd0df8a2cec836430af5d0e1d83884420e08b5490eb421ccc85ccb0b81d166621c128580306bdd1c4261c3645aa4842400ec081cafc5c898b8900df8e2cec036420af5f173282e4443ad087604081921df0c5e9a8e119164722ca2035a206ae51703e2e2483999072bf0ef861127c708d8bb410dbbe1b80857630ae670eb461d8185ccb0b91317a6a3846c2065877c1164762ca2835a306ae70e6601caf45c0e8b8901c2322ed043be08449d0dbba1b80057620ae65166661bf14599886fc7164721b77c591d86ddd087781b3a4564a0dd410e0902cec838250b3b0165101b808594506e000d9d210ea46eaa0ac81160081b218580306c840d6882bb1835a30aec415928375501e0a069010d7be2bd7435ee8af5f0d5ca2b99c35738ae651ba822b204348083c01,0x856e0daec39de830e716f202dcbc3a5b874e81684e098905a5c0259306d760b8a41872832f9067e20d0f81b0f035d1060120af18183902b310e77a0c394215a836b90e96a1d3a85bc90b72d1684a098985a5d02591061ce0cbe41b5c82e2b06c380d74c19f98343c060160af10183802b3316f200cfc43a5a8361c07fba1db4c5d320e02d1629a0a6503784023a916e5e0d0f83a75035d30eda61004870178ba510dda608fd858c10294b0e96e0d8785bc9033f3174c8380bc1fef876d11629e0a6583785023ab0e9d00d7445b968343c1c05a2e9443b68840100dda208fd058c0029491684e0c0245a128300b1629a1bb4c58a786ed107e18087a0582a82d0104c480af18131302bc40532808fd814cb023f4043d008020169402761169700c1c85a5d030700de102c60837850b180160aa0b4a01f72821c104b260acc412c882b33047520a52c11d58294905a0209d8410e081fe1,0x7c062d8ec39020df43178c82d8fc3905078a915b741e2945e2e069ff16c760f8506fa0871c916c822f0ac3c57871cd0d4702f08c3c518ad7d0e40837d041f008b6390e4101e2ac5e330b63d15b701e29c5e2f069fd1be861c7245b1c83e160f15a1c73c5b218bc290d4742f0843c508ad7f178c82d9043904078ad07bf21e2cc5e360df3915b602d8d438fe069f516c7e2f0ac3c55871cf0f1660f8386f9d8bc310d4641c70c5b198ad770e4141e2bc5e330b643178d837cec1efd878b115b642d8dc38ff069f70f1521c7345b1e8bc291be722f0c43c5883e0c0d4601c7045b188ad7515b741a8e056dc06a3a15b601a8c856d906a3007a581a8b056d60de310f14a2f08c3c538bc2116c6a1c70c5b1b871c10d4580f8206f9a8ad71178b81e28c5e2f078a10e3f82d8cc38ff0b63115b5837cd41efa869f10d3fe2b5f434fe8ad7f0d3ea2b5dc34fb8ad751bc622b5c434f883cf1]
private def secLoc1Spec : SectorSpec where
  n := 12; K := 1; P := 4
  dN := 4; dK := 1; dP := 2; dKN := 4
  isImag := false
  hasLoc := true
  keys := fun a => decodeKey (getNTree 18 a.val secLoc1_keysTree)
  keyToIdx := secLoc1_keyToIdx
  orbReps := fun o => let v := getNTree 9 o.val secLoc1_orbRepsTree; if h : v < 12 then ⟨v, h⟩ else ⟨0, by decide⟩
  orbSz := fun o => getNTree 9 o.val secLoc1_orbSzTree
  toOrbRep := fun a =>
    let v := getNTree 12 a.val secLoc1_toOrbTree
    let o := v % 16; let g := (v / 16) % 128
    (if ho : o < 1 then ⟨o, ho⟩ else ⟨0, by decide⟩, if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩)
  pairA := fun p => let v := getNTree 27 p.val secLoc1_poTree % 512; if h : v < 12 then ⟨v, h⟩ else ⟨0, by decide⟩
  pairB := fun p => let v := (getNTree 27 p.val secLoc1_poTree / 512) % 512; if h : v < 12 then ⟨v, h⟩ else ⟨0, by decide⟩
  ordSize := fun p => getNTree 27 p.val secLoc1_poTree / 262144
  toPair := fun o b =>
    let v := getNTree 11 (o.val * 12 + b.val) secLoc1_toPairTree
    let pc := v % 8; let g := (v / 8) % 128; let sw := (v / 1024) % 2 == 1
    let gFin : Fin 120 := if hg : g < 120 then ⟨g, hg⟩ else ⟨0, by decide⟩
    if pc == 0 then (none, gFin, sw)
    else if hp : pc - 1 < 4 then (some ⟨pc - 1, hp⟩, gFin, sw)
    else (none, gFin, sw)
  chans := [(chA4p, 1, 1, secLoc1_rm_chA4p), (chD5p, 2, 1, secLoc1_rm_chD5p), (chsD5m, 2, 1, secLoc1_rm_chsD5m)]
  wits0 := secLoc1_wits0
  wits1 := secLoc1_wits1
  wits2 := secLoc1_wits2
private def unpackVec (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | m + 1, x => (x % b) :: unpackVec b m (x / b)
private def unpackVecP (m x : Nat) : List Nat :=
  unpackVec (Nat.pow 2 (x % 64)) m (x / 64)
private def uV (m : Nat) (l : List Nat) : List (List Nat) := l.map (unpackVecP m)
private def certA_sec0p : List (List (List Nat)) := [uV 25 [0x32d8221c32d832d8221c1c382f6c1c382f6c1c382f6c675c5ac45ac8caf85ac85ac45a945a94854c5a945a94854ce5861b3d0,0x6cf3502106c06cf3406cf3502106c0f26f036f2700f26f036f2700f26f036f2713fa22040d9ac1dd840aa42901dd84040d9ad4af10084c3766e4ca484c3754af101bc1578b37101dec4b98,0x9801048f780426004113002091ef00824d952b3d25b093654acf496c24d952b3d25b1cae3484055484b2eba0b848d12cbae8405548c3eca828515ddcf1d08a14574c3eca8db840914dd0d8eef67d9,0x2d293713b848eb4a4dc5a526e277091cb4a6ee49272c2d29bb9249cb0b4a6ee49272c9612f98f939206b1b3e969e791ac6cf8f9392101abf01017a7af356e8405e9d01abf07ee5370706410326f019,0xa3aad61809690a3aad428eab586025a410c5a00befd7410c5a00befd7410c5a00befd7445831418f33082875414333bd428754118f3308ee434968a20a415d92668a20a4ee43492704191778ba77655685a,0xbbb4185fd38680bbb4180bbb4185fd38681f226a02db30a81f226a02db30a81f226a02db30a9040ad183158f4847e38909f05fdc47e38903158f4844d35e0279e0f8a6ba8ec279e0f844d35e0656dedc7af88968fad0fdc,0x4ce23ec52fa88c4ce23ec4ce23ec52fa88c00327e0a7f39d000327e0a7f39d000327e0a7f39d1caa8d4c03d6bf01e72a700003a201e72a7003d6bf05737f402c19aa0d0ab8d42c19aa05737f404f952dc567402e587f37dc,0x1902739b6d63806409c00c8139cdb6b1c5b91351c6138716e44d47184e1c5b91351c6138702f1d561a22590950bbb0003abb2542eec1a225915619912e5da54e815b60b97695156199160dc829751ab50fbc3141b,0x1b60244ada91ac1b602441b60244ada91ac4ea77f45229e184ea77f45229e184ea77f45229e197b29c30eed705c6b1da34cbb52346b1da34eed705c10bc46462058c01bf612862058c010bc4654732a5c65070bf44f6fd5c,0x408a0035447c40102280008114006a88f880c6bd44192ac35031af51064ab0d40c6bd44192ac352dbeb5789afbb9c449bc888c985371126f2209afbb9c051aa2415c6401039059785719004051aa243afaf4e1999ef847b2c719d,0x3d1ebf44cca9c20f47afd07a3d7e899953847129afe02281ac1c4a6bf808a06b07129afe02281ac20dfc3e04b370b0847a33416a6842211e8cd04b370b0ba661a2225cb6a3c0d8ac88972da8ba661a20eb75d315792a948dcc8d1d,0x18dd7c0666061606375f0031baf80ccc0c2c564057c124725e159015f0491c978564057c124725e012655a005b362439e6f3a10058db0e79bce805b3624fff047e59ae8cc9e0079b966ba330fff047e2386e432b7af8d42d68dd9d,0x15f365849b6903015f3658057cd96126da40c0c69ea317c9ea640c69ea317c9ea640c69ea317c9ea643b8a13d005d3d5c0370afd056414ec0370afd005d3d5c030d06c3b10ce281c3c6b13b10ce28030d06c584f2910da6346f9db51f45e,0x19002d4026470a4019002d4019002d4026470a403a5fa701138b5c003a5fa701138b5c003a5fa701138b5c00eab836801945dbc038c2b1c015640d0038c2b1c01945dbc1ed488101baa32480bedef481baa32481ed48810259a18c4dfd34577238f4ea20,0x14077e89b4a7d244406098a60519e1bf849ccf706a40c03923ba0480c1021527e16499a4000000329838c56a95900000015aa566ca60e3013a2e8002eed000000000bbb444e8b9f00000000000000000001a,0x21d64d3974a23c11f906fae5d343e1ad2d4eb612d95a0807f2327a2c31599f2574f839400000001939f4123852000000048e147064e7e0828e42311ef80000000c47bdfe0a390500000000000000000001a,0x269b4a525169f41b675d1dda1630d91a8e9355c97b2d14178fe4402812a018a81af157e00000002496fec6589260000001962493925bfb80264b73536b04000000d4dac180992e200000000000000000001a,0x87246050ffd11ae74c6c151d6985aa9b08c6df1708b9dc1477954e087580cae0c7915ae78a00000000e04a409403a280000009403a30381290c8621149651f110000001651f12a188455000000000000000000001b,0x49048024420480c247f34181f79982c02fc20e6318dc18bc43eb9e8cc18a1383ba76f8351d51800000000ae4374347b26c0000000d1ec9b82b90dd88234dfc4d5f7a00000001357de6e08d3800000000000000000000001c,0x8a6e85d72e416802efe2088f6950f742b9c441133c2922bf40f591f023b570c69702a899b060800000000ee69341ecf9a400000007b3e6983b9a4f0ec1fa0036310600000000d8c418fb07e7fc000000000000000000001c,0x8fe7ff97a3497402c0d50914869cfc230f8094d3c1d3e4a3c4acca0d58cb3e882feca0f632ca000000002b60eb80ae4b8400000002b92e28ad83aecab4a808131a39c00000004c68e7aad2a024000000000000000000001c,0x3b93a5e91ce6f1aac3d4899ce445b6899f45cb90bd05fdb9454de6180ba08c00fb5551f4ba5a00000000028414851d38100000001474e04c0a1052c55749cc3fec0bc0000000ffb030155d2740000000000000000000001c,0xa9a775110f902098693b45d72d6cb5fb564a980239162c5e904f292650d3b5cb6e4dea754eaf800000002b41d7c38825900000000e209644ad075f854ef7285509574000000154255d153bdcac000000000000000000001c,0x91bc0f4f26e562128c6680d946851433dc880ed52121bf9e4119136918ad8b718e6458c01ed1f0b000000004e5cf1c49ec654000000049ec65493973c883b51a0a4eaaf4e00000004eaaf4e4ed468340000000000000000000001d,0x5667753bc6c2e0ff7e4403512a19a509040067c06c25554bb1261bec24e2bf1ca00603771c0906000000002edea503494972000000034949750bb7a93c317a6de767d43e0000000767d43dcc5e9b880000000000000000000001d],uV 11 [0x238fd20609fe3e81f4e493b0a45793df37e77d362484df12df2c3eb4dc1d1dd97,0x3f5591c5b1fa0331ad073fbb72f20b089c42a00bcfccc2df62802f846ea195ae2d5ee69a,0x142cf160cfe7d17775b8ab6cd72f8a951edbd7a3bb5a8580a1762cd3e1a3686ab31cc21da,0x2548945d1e11a4a0cd6e47c6a2e16918ed067ad78943b0ec27eedf0f24f7e145b5123fd9d99b,0x687898ae7c0bc0838a390143c7403cad9a8079a51812d889814ea3ac434ac790dda4dd3a873d9c,0x118c54d4c61eee4db7dd12ff081235ebb134fcd4599724a09bfe58b181e804b9b85c176a77db,0x386f418752a3a2ab2ab947e6292443f4ec1ff612d041606d2eeff1aa73a2802ec61444fdab5b,0x7b682c4d3c52cc0bfe10d014797b05603f82461640a09a4602021560b3ee34451245e4d74db79c,0x8b2ee20b7481612a3b8e473a326492fdd04b1e9052ae6692814642c4aaf655ce11865c750fab9c,0xb9d1189ae091c06321eb194670f2181317d26277a98bc647c064d1614a6b3f458374298ced9a5c,0x4968d9c45dbd701a3599822415729aaaaea0c5d5c89959d18005c1dcc0f8866606e9612dbfb51b5d],uV 37 [0xdd4014e9090ac667849a9c242c10a2c3eef026e03ee30e34809860e358f2202bec76e76358bcd63407d141f401473599042dbc0b6ed136744d93136544d9728ea4a39fcc9389b3626cab32201f3767052000012,0x3340444d6ffc19d7970049c782fc2dc33af300ca62618b5e3807b32c0458dc0428591c473304529644be09c0d58c7215df50884ee04b498a0cf95a086365809931817efc2114ceb0c55b611b71fc5d7e8018ccc30507968f2436416846b2ed4402875d7057c9ec70961c1994873ff35400000019,0x934e9c38089e1c39038346e5615cf7dc70e40d0f50f68537ea00ad445c2d53f310d06dd9610cd07d70d949bb7a09382acb8635c10b014072338511788c03ef17506bd11c86c56c00f3b642c51562bd57380a3c0a0768b1838e6aa0b97ca877ef1f39f6f54e83c7709f7b3e57ab9e0b456e0e16c950000001a,0xf398e802d0f35bdcf1c09ff9222bea856f73c82e521f98e400c2175aa46612a943aa46c5fc25629f15cab01d19277087714ca9819331e80cd71b1cc05f82084b912c054577069c1111efc662a61459b8d043c50a2ca88f58a240507e917c7b315c278d77073b5d21bb74d267f6c7047a0245988300000001a,0x161cb5c5424bd9cb3f3f169a6b4041de24e59fa008541fe1ae669c0166e8c6fb9cf81bbfba36a497a46c31b4e2d2b11966846fe012ba0c5c3108044b30eb12eb10fc8560685758413694856736802aecf211a5ee0d5f4d014d72db3257532147ca541a82ae199bcec29845c0179db14848d6580f38fe09839e60000001b,0x3a8a84942f0c091f59d4c8b5f961763be47d67631b971c75811a0cea3f1146cda4ece9b2eb7669053035428657d0eeab492a5617183101cd0aa570f0be80952afc2059f3a8707050d19bcc947ab81a7a4d88e6d3c45ffd54cf59b92607b502d0cfcbe268946570862264868e140ed0d15fb105b7990000001a,0x12080c40fdbc4166a90c3a23f783109304166a91006e97ec0f39ab436506d081bd14880907fc8cbcf0421c2a485849e1c0ab18e03577c5c54230b41d5a7a41aa58b05adc0600ef1a304ab82ec06b8fa402b4ef87b7d43ca03e2e87f5fbf0745b7c87adf1a41e993ea665b8480721c791f9ded498fe374409479142e65cc0000001c,0x12cfce882ae3088d249f12e48ae6749a704692500424f2d110e84a027d1008db94789e38262471cd40b60925121f800a2752a65893aa4969e64b6cd0ab101be828e27a0600195fc00fdc0216c3734503a216c7faa3f9a773893e4117dd222339a0b8360f15c0808e30c792503d7daad0e4b6e03ab0a024ae63a0000001b,0x555be65d5c1f60b10d49262cbf25889cf05886a500401910fca6261c8a9182df1f2a1fb5eb1da21d850d921063ae840d23b5583651584de610d2e21892cb8405369789002391fc163b4007d24030de81e899047a291e05a332a57b1aaf0f24403e28928f65d504db331d32de7c46cdedcccff072fa5247dc7360000001b,0x5991010d90484433aef280d0da743ffdd0833aef241556d6496136e042585790cd1074515466c592c21008ae9b4944f12845bffad5cbfe787178694a87de94878aca484d0fc82349b70b070924135892d3008b40cbe64681da7ffc9872c84c9441148dae9a42a56f36c46904002a2354b61ac90d3b2c10391170d1d573580000001c,0x5dd623c423bc6611faf731ad16d206cf2fcc23f5ee81ae7b6b096340f80f2849c1be516a1313a2c2f400dd0a93fbf03a1c01a1893f2f3d71dfa025439c02ef735a03986800f77afe88ab05395ab8d12159e78c09f19980380a7e4d71709c5fdc88509bf04115e456c800c4757b5d6c7502bdb4382ebbf1c03d64c00d230b820d79c980000001d,0xfb6a2f80920cd96d212688b0aa5ce9dfe056d212648888c98163781ca334c9cc6fec440f1bc217d66c40263c3f03d05c8888b16aaab7714c1f99194393cce83d1923c39017ec4a92b9174dd9cc589a99003dc55847b019d968af500250d5896974e00e3dfdc093047c4735f684ee733d98dbc9c2df168038cb3191bf7f6c0000001c,0xa4db29d19b339100ac3907bc3910c78406d00ac38c212947cb1f1bf857db16157b547c0fd33a9ba0b9187d36d646e847fcb2600b37be036c93eb65c5ab0624e4b8d30d98a0708065aa281fc51c459ea0c8a08705d2804c8d3151453665f81a46dcec23e0a242aca0b8b3632c82e127d46350e2cd5f239449bac6570a5e100000001c,0x482d0680d39f0c53a40ec02d85090d852f6ca7481d615ddab81478e8e8b8803b05fa53346b8c5ab065d3d6871bc66c020e2922c9aae26f82b32817eb5600430dfc094ed64090a3c1003c0a5409619d8180f4d905b3a31962dfbc42e55146b85adcf229d3d5113f2f78199c4b158efb5309beba433e159d0800d76a1cd5ccf481680700000001d,0x5cb502c3b14d70901e180081842c03e43d35203c2fe25b2d1729a721100646f602ae98f4458b83421cd47980ada9311bd70820917e6e16bbc1484b139d002300de1a807d70c0be498ad4532db12cffc0552e220dcc425066989c90431e789bfcc2b14e5f02196785f46096cf5fc1677421b903a8678f3c9e2f20c60ddad5b22a316700000001d,0x2e9c30851137d23db66fe020479b865363587b6cdfa08a99861fea9c701135400292df2a2637f0c2f1c97d9009705c0f796184e9b387c4840d60df2839874fbb2c175660c17e9d011029c4c28686bde679dae528ea1d0895098649b558704e4a3e70946ae306b1463c313d65a85d97d0095a82a0027dec0f632fc80947df41733ae080000001d,0x7ff86bc0aab0f20ac8ad2c023a83d0e718bb02b22b4c0b8eb430336c26511c7d5f441a07ae031399a8074cb23095ea9e8151bf6b06c5a4188770d1d15e6fc4c14b76950af38f880f0814c1083b2a14a49f4b1224f7201716d4d098589b037550df280f99544f08e84217bb3640fc9273a76a80f8751f0ef35e4dcd84eedc4608f4d1a8b32060d00000001e,0xa76dc104abddb61e0240d0b6b840802a788c3c0481c2ed13a3314816492fa3580980c97037189232220f7600c5a9442e5c59213c86dc317512395858c40288b9741df06b0363da8b85884db0dd4c23a1665208191b1b4c7cf62206e784941a041d93647b76956a958c52a3863ac53af059570cc874e01bd9d319f00a14e95193447700000001d,0x1790cf0e93cd64942d5dcf4c80992f74da4942d5e05683abacdf4bed1516745d5a87b1219f799dadb3985b8618015bd4f8add91eb653d97cc10e2a8627ce10f6a9d8e1da2d10b26578f7bfb5d2deb0fb4942cf82a958c3886a334c0aefddc9b1b3042b2686c5c5f98cd7c0a320e3d92c9193131cdddfd03cfbb6130ea8e40000001c,0x16e02781df80743555487054a1ed8150e6f46aaa9105e68de32a42ea101a9f3f96aef10624b2a9314285b9350d317133256205536b4cd508c3b97ac4a983ebf8140aa8baa004f1d880d18da820be2265e12ef315043d9a8794534c7f4e1e09d1daf3a016d918a1197410fdd17ec95fd416f11ce1b73130054f517041c5800a46dc0080000001d,0x17792e03d88d7ce3e9a09033befb0ddc3065c7d341413cc680230d0150d327ac1420677e10f669066e18962888c3bc2fe13fe235cd3b5868116008003a0009ffd407d6d9b00b5e9107fd04cd3f88c08036be0903c36da0d51aaac269876203ae945e0da6070637baec1812ec47c5a9a8c6370b185beb3d8785e9d226d9ed46120d1180000001d,0x138e25416e574586768be1005eb5c20f5f55f833b45f1008322bd1451a8540a09f4d412ff07100551e7c0e7dad8a16d885a88e949a887f334b24f800ef6004104bc04f04a880965b5c04850c6408846050552bc32823244ff000f5bec18c19fdc2c1bedc04febf04228ed9080dd89ce85df25c4914ec41d162e09162a08f2edd5bbcd81599d9b7d802813000000001f,0x143f400021244b40ef7f724020db8d403a5ce680ef7f72800483e5c2d0180c40c1253ac1152907409c42e8c2e6c267c227952b0ab1448f818f637947ccf160803118adc09278a10070401b00887bc980c4feee83d8faa8c057631ac102b8bbc319070f019ce2b4804464e502323b3a00005a3746f4661d8001c314854b4248c1e14799e2c5fe92447bcb29566af7cf0000000020],uV 10 [0x150b511a0bf4ac374824995c5e2fa3c2092cd12bc04d94a6d68e228525e53d9,0x70cfc78ab7abc1b4cd06de13c1587d34f22c8d7844daf51af86f1b006315ccd9,0x2aee139149052a8f335491104e80a04337626f78c32323aef6c4ba9d504a6f685b,0x14f1d945bc032e9f5c0f6050ffb0ee09664bbb1e824e4d53b027a4c0519562e20ba5b,0x1c3b849a86b24c00c11162da4f42c77db878104389e42e78dfca9f373563ea4eafc1b,0x1873292806a92646f2c8346614554632db30ed16e3c7661efc863ce28209b13b3700115c,0xcf7d0f8f3ddf09092ada3c4eee30934e28cab1166cf0423e4a772e481f864f5c2140c9c,0xb4a861816252b0573cc0a32c7d9009988de9d5de94c4df5b0800e11c6e413c198a9c1645d,0x6d90570b3b0ef54d44ab4abfda45e7d2ac47af5d54e4a3f2ac28f8a98aac41308b3641c,0x10bf05503a05f94245e6a88f588d72aeb66f636ca30429e4b1e381a8ef21b90bf6c8dff71d],uV 6 [0x87a2fcea7a7f948154b4b236d0513fb93a7c22d8db,0x65cb8007dd3abad20cef6b0486bf944b1370c71b,0xd1e4db881b8bb8fffb5e72443d5c9e349cdf11026dc,0x2f2b5c26292be329f9ad68488e3960356c63459,0x4db1f60fb6d43c0890de3eb83e5037708795ee311b,0x99259fcf7cc0887d52f1d83fc31ccac74c273c5ec9c],uV 28 [0x33768c24c21a2bc5559fb5e48f00ded72d51f0684fc071ead426534cc1a15d04a08b1265bb841e196a5c02e351c323b6101c4237322a87961ac8e806923954f3df41fda38375debc3cdda4275f2af79bb434e8753b272959,0x438830897ebd80828d9a1af274c8e93d7914841d079feae04eca1c22ea198ebf38106f141a1c7d1b846ed210b1b2683cfc5db10bc9f8133afe857200707c764c0d76298425bc80bedf89334015a35af6743afbaa394cb3803abbce106aa39b,0x3f496a89c165a0bcfa1813b46fc7ec1b699042700067e108ed5ff8027c84990c3f5010a6d92508fa00116edaa4c4532a5c164bd703ac07eccf019ed6b0334aba04018a081123b2a93ede251ca40686bb9cd28436a97e09f3280198e1d837db,0x7bc8481e5db3f2757b3e227ff6c9da3cf535435906f83c273cfdf08f45a1b725b480adc0d8330e60885a7d650ee099521af3f6f2f9d80a16060b81ddd04147361c729512966640c35c172e3924cf09a0443c5e9633addb522c559c9b800c5b,0x6ef23c375169f15368ded4cb9745383c0acee1930e5f9be247796d121a381ba5e77419ba0a09583e04c60a59fd6b5e50bc179690e83c067b6c8fbb1e6029f40826e395c643f40012e5911f43f3a511a00c05d6e422f4b0a10e9b484ba3075b,0x5f6ee248db9b7849e28841487d5ca71a49538fb3f40a79e28431db082e881047c111e02db57101feb1b80bceae8b94601cb44d0f9932a52c25038cdb855b203be3c3910244f40018405fefa174e6fd48800273d93bcd15204820ac69c460cec809f9c,0x2c2512017b2307120679004dc7f805f76a7098b670c08846ba86ceab483074efc1b587dd1544a998f3d5550192d4e41b283fb43ea6bfcbee9c5021dae9a4894db40db1d710b36e6740e92bec083fdf90a5a50782f28f140a326b82e4c90e080339908f556c5d,0xc00d66360ea891bdc3446277564bd094d3b024024a2c664331be29c5de1ae83b4e1be243c1545eed8c78e11abbea5c0dce09a3dbcb30a920b30d66c0e4469e1e212149c4eb532d7aae0f46aedb63fad0b9b173b24f06aa82eafeaad0ca989b,0x226b3032d3e800d9eb3c57df75039ca01839b1ea402cbd28d3a0898e1ac5e8a0cdbac86f3105b9cd4d08fff82cf309a8401e1f1c0435a981ba42991b0b3442cb9784aeee408442a037a69fd0cb20d4f86e4ab7241a12b98e22e8cad154fd8306a21c,0x1898fb81635ef3153fb1100ef4b64232d980b405ce813bb938822aff8c7100e2207f404c0e77dd284bc9694c58d860091db2052781725c3408cc8fc95ae273f1153a29b2706105b8063ab2f4863991d1286f4d94288deca5e93c852db25a075c7c9083aeb85d,0x29b0af618d44c61b55b860399814c5540f0ae795a2e1ecfbc80a1f605c65ddd188b1520a221d61925de3add065f7ae1471701070d5d487e2757804c340004d43ef01ed32580bf02b1b0815a8614fed9268c422d779dd347848d64ac6431a2eae3413430bbc5d,0x8fd52136848c0a2fb7b07aaa4a824ff1d8564cefe1f10f2d81188fc4250f18a1730dfc2c8a4de855b4174dff7ea0073d5b534d09bd3b0c7ffd3cc619c24d72a0802340b85b131e48bdbf605844a6d40416ab9c4980cc6d1aff91f5c07a122377c14478dfdd,0x302a52800d0aa602ae907c039c616c095586f85ae2ab203d247ea2b8b2dec0eef4a58cb7202f03e0292e270566dc21f67da1978e83a125483fa51f991581037d2801b96453068f728604432e4854aa0af03b09b0f49188c60447eab3c123e63351b943db09744e342a47ef5df,0x245d45801f4180c040f02e002ca14900566bee81131526801dc19d409d29410031501e00571003404e9fb0c13419858011ab6d00c87c0540b6c6948198b2eac003da2c001cd85a00063ba8c011d3c7449be022044076b1005be1d707751424c2a0b52040cd746ece7061ee60495cd6a0,0x2d349904b70090f0830ea84ba3c10111b9036330452d440a66e01dbf5021d381eb870193470db2593819aefae36c76954819a441252760a5f50d5ae29cec8f3c05b24207e576669c31b5f43e21b2f953d7,0x2c6f3e36ba842a547b8a93dcca4619c13fc4c04ae692487dc03c08da88ebe11b2d7ecdf68cc5590b2833c110d2e2b8ebc7045ffb5a0267190ed47b80f8d0610f8443102a2311f04a8dd7b89e99c0dbad312dd5ec333eed19,0x70cec049fa382356d1022f2c409c78a0215ea85235e01b75fe883f0e932177f9084b414014148a2ad216205a19715451ce761e4357ec4074f1fc210fd40bd38ac3e408c00dec103d0022099e55005a1b22219ae8068fd203ab0c9a,0x109ad800ad2449c53a0312ae9791d1c3b1abf819fb7fda771a514350fed37d0aed8f822310b385ce3cba0a3eba0d09377a9442b9924c8e02138fd0b4f36c35c15c07c05a6282c245c9a673132997904005dffd5904760b9341fd415a,0x89a7f00d6aa3f89bae3e3b75209157c149041bf6384965a80d6f2c023092808756a21e6bdc530c8388eb103930d29f5bfdf139b668b462275287c29c70f2a62a32399ddcf85e4177e98d52664868f3c8a9301e94dc202010f8f66c4596509b,0x198905ebe5e6e52e3a0ac4c27d28060fd60574d1b0bb9c9c73f1dd83dd6150704f0311c432475166dc810a71068e97c4a6c3f34cd43cd48ccf40c0377632cd6fc4dc0d69768f302744c552998ca273bec51fc4dccae81b573218e7ae00ab85b,0x77338a848fa88acada850006d7584a5cc04a8c108c3cee1cc11977b8011ccd085b7e0c2774fb8e33ba5c23db58ccd7d09d3f48816c9f0624b6332f80a4181c709b1301098294a6b27bc398aed8837e00c670647c5d1b241260686c5efbbb8d463a11c,0x9ad9f2039428d1d64411817c2650862596c6f03c4431196b9780e2780e154e828a9440078ed1ca69faec3521d692a34c60f02599a18fc170800f7fc3ddba744f2550c6416a0d3e478a9bf5a81c8a78278c4b5202d3d54ed35a07b89baa15d5c13805c,0x781f9b0c35d29b0f7fb244adbc3c2ee2160b8f580021479a570b457060de5f807e0ebcb14e040f09ea64882b348d71fc08c53eba5b90da4d29ae9900ce7794b7fa44814e1224ac0e71445fd6b4a7714006a5632c713efe576699d88843e1530b2badc,0x4dc40d49107b5c8640ff43bedfd030e80141fb16b867b39d01e6add0006a5f08709ea43f6b36ced4bd7c40c3710c7b2c04033e0dc07400e4105babd72ab1340a1c1f657c0fc5799df042d49a705a2a57ce9614ec4946ec8c99db04692c8bceb2d1ddc,0x22cf31430827ff14375e089283c408c0bd6e098b7a212297ce1894e3c81e942881b5b081012503e1a42016c5e606481081bc6444a170cc599224e1c2a06293708c22e1c2c90abfba10c0f5ca34e696e0ad1afc14b5723cab30bd830626a209e2db58b0d957dd,0x266120c839482d7a5010c42a94e85423fbc594eba0de47e4cb5e69d0f2e472d05e4b64ffa189e182c5f612629ed3754dfd8bacaeb74c15284200c40703551828cac68b58e8abe678b3dc02c35476959026916dded5289d509299289593d294e771e9c,0x1896ef20329dbd4180eef0044da2082b0c66b016b7b4c371743d2667f4381ac094b0d85a268093cf0701db708c4d5588b2d9d8618b19f362634b2e101985134039142380fc5a9a05c5aef804d32732c9b87e14c8734100bed77520b4c16b9e38db59ac0819e59e09bde,0x5dc9a68048f61003e9332201d2f5ac098689800762cf404826d4c3476bfb8161ae440b0c3472062798382713ddf82eea2de19fb4be4103a42d048926b8003837df800e1e65008afaaa005b60dc831f37484fbf34b4a6dca262884d71440843f9d336c8d149e65a854a7d7301f]]
private def certA_sec0m : List (List (List Nat)) := [uV 5 [0x1689c3fed1387fda270ff00000000000001b,0xdc4bc1010334496ef29bb75116fdfd8,0x5736010304b3d964662c70bd01073f09da,0x4b89302c77a57ccaaccae71a5bc22f165a,0xf570b8585792e92010ebc040a066582b9b5c],uV 4 [0x1cf0f614599edaa92bfc444858,0x268eabbba35817d982719c9235a,0x173e8c748d93db0ab2e49b5e4e5a,0x301f93c9ebc36b5d3a2fa3ce1965b],uV 6 [0x20871033a6bcaa352c6c0215d203435700328f11a,0x21bc220cdc4bfe71b610091083f850b75b2aa5809b,0x47ee35107311256525778196043856b151ab0ff405c,0xede9f4fcafa588602ba5559f517bcb4b3d8e93d75c,0x30a06ee11884fe8df807ddbe8479952da5250743cd09d],uV 4 [0x312b732880f7c01a7c0f6a97,0x19d753ead51b0d53bcca7875c85a,0x2b60d6eacdaf6b91159db1bd7145b,0x11931e0c3861e928f062979ea968cdd],uV 6 [0x11b81e52bcde6d5904c4b7a3475c5fa45354eed9a,0xbead8faebb0e167d4b20a42d4fa2cb79c4c4ef3bdb,0x113864b0aa48973c11644e981afad9a7090651fc035c,0x6724a6f14c2d4c0e195219810,0x16b112c92dd1c5008ec907c3cc032414967c7a11a,0x1a2128e548e93900d957a83c5e88234b1ecfcb921b],uV 10 [0x259676c5116b606eef1040ab3e3075a9c4842501a5829718f607128828fbcf0be620adc,0x37426dd45c4416f8510e05a0baa1fceb1cda2014521b797d0fa78e436788866ee505b,0xb9bd3786506f086a5a26a15f4fce1bd7ca0272e7e7502e68ed2175adf306e5f61686809dd,0xaf664b44b60a34ed3775d4a636b192d65ada4d4b85082347e4ea14f904167c28bcdf31c,0x1b446d6a0172ce18494fabff3d384e99ed25e156e84986eeed54d9ee9297bf217a01789c,0x3067ed522b2abb50608084e2d7ddb7418fbc87851510d09c8286c98ec002d8,0x1bc5cfe10d08687b122801c7d5f7dc455c1e35ef5389408d75e47b1870e269b74dc1b,0x2b605a43cf7cac47d711c7d74ce491f618d3e7335c6ac83fceec5b6e034352c5a35845c,0x3cc7528041d6f80cb84b80307e6724f782807a21275841d31db1ecb8418b38298b6c62a9d,0x3c6e1b01eaecaa0f7c65a51147616071791b8de7b8c41fa5db6236226f2cff80682310aadd]]
private def certA_sec1 : List (List (List Nat)) := [uV 22 [0xa85748a85748a857487fa78cf7c76cb637e87fa78cf7c76cb637e87fa78cf7c76cb637e98b841cb55ca51e9810b55ca51e981187d4411e9810b55ca6a379e43052718,0xdd3182ee98c1774c60a4cf2023ccfd5810b89099e404799fab021712133c808f33f56042e2441330c023e41cca3b8c08f907328ee33326350ca3b8c08f9073c3d5c94937699,0x1ebf6707afd9c1ebf670609334fee885589673c1824cd3fba2156259cf0609334fee885589673c44b349487759d040889487759d0408895d846d5040889487759d9a36e39d56805a,0x9622f812c45f02588be210072f40765f619246a5080397a03b2fb0c923528401cbd01d97d86491a982062207d023c02d27481f408f00b49d20adca1a42d27481f408f0077dbe666c38c1b,0x14767ea51d9fa94767eaf148a59662951067626fc52296598a54419d89bf148a59662951067626e8011f82451ba0b168502451ba0b1685065308c4b168502451ba12834d330ed609a,0x3ead6483ead6483ead64819aba4c1052ed04ddd58419aba4c1052ed04ddd58419aba4c1052ed04ddd5860b39f6885e60241ac186885e60241ac1869b7200001ac186885e6024990d5100af5421c,0x2c5bdc82c5bdc82c5bdc82ee5b20f7522dc1a2dee82ee5b20f7522dc1a2dee82ee5b20f7522dc1a2dee94e1e03cdb1d6116e0a56cdb1d6116e0a56f50a1a196e0a56cdb1d6107cf38b86d8f631c,0x2d6a3ac2d6a3ac2d6a3ac08c5eeca01850672ad91808c5eeca01850672ad91808c5eeca01850672ad919f700b912c6828d3a356ed2c6828d3a356edb8395ad3a356ed2c6828d114d78039b3a35c,0x2b6bb2815b5d940adaeca012db0d323e3b30ac5ca68025b61a647c766158b94d004b6c34c8f8ecc2b1729a63a3493120f69d87e14726483da761f851c9927159087e14726483da76df054a3a1905cf5d,0x2e053000b814c002e05300068c9402ac7a17103bb5d001a32500ab1e85c40eed740068c9402ac7a17103bb5d0146c15a19250e1869645c219250e1869645c217a5920069645c219250e18f4da3a8bf24c92de,0x11dd90af51553ae792c946ec01762c2bfc490d09300eb5e88f180f787b801a7f6cc637900000002cb49c38b2883bcb8878e11c000000805d381e2dd40000000000018,0x4905915775552299f8110cae940aa61021eae680c5dee01b826491fef31b66db8078aeb0529ac800000004010902f106402435505f6693000000060ac5e0c88bac0000000000001a,0x1684e1d4ad676879e88801188686061d87eb411c20279f0323a2cc74ee00de2c30a7a69999c0b400000003c0d1b42f13c93be3cc036ac6600000000f313700529f00000000000001a,0x7f5239058c620d241622b1cc3c638910128459a5c0cb43a60b9c909021d7ccd150bf3b0233f5e00000001331ba83702e92505b806098d700000012f3784706ee4c0000000000001a,0x1f5d3b404b10510daded8f1f81316f3e02369463c3fa376080dff83682cec395894036bf0a1b389cb00000004b56bf02035a89cb21944c47818000000221d0b9df0f91d00000000000001b,0x2662ac3039170d415b0a12fe051eb995e63c3615bf1eb1291261c2d97ed8b59fad59b59698449c3400000005b31250878faa3a7013d16cb8600000001c57b83c74795400000000000001b,0x9eeb8487e7d3befd67338efcbcb2e46ac88a8269cb3dc423024d094861d543bf65bd9017a60320a0100000010a21a0c5c0d1d2138d161a8938a00000001c2f8c429f2de00000000000001b,0x4a1dedc44a85ad3e4e018824e3e19f2dc307e7ad4a336f59117fcb2a05564620fd79e116ae59ee80800000016e5e7884c5ca2c1f26a33d06932000000280eddf334a67900000000000001b,0x6b78d4c846ae654a1b0b8b167209a0c52e0c260c83a18bb6c20978532b1c292cc4b5f1a6dfcd1815e0000000935521d9f9bb5af99284167ad7000000028b60b31587bf700000000000001b,0xedfc6f0c4e6764522bf0c6a4d369f150550303ac783ece4a46be7e15261e50456fdd870ad0e75ebc71200000000663f6910b29cd81b3aa905b52a2400000015fae56502f423c00000000000001c,0x2a18cb02722d003c2f3561e6ddff4319aca04c2e1c42495afc04997a33e4ec9b0611841206677bed324187000000006b986e9103a36e09176d5065c64a00000001ed91494239d5c5000000000000001d,0x3b0463c180f9aca627fd858a1c810ee2904ace2dd419c4e458c3bb81bd03d187db9c64fab24ee2041e7c0000000325b7bf7e9e981148230bee7d4fc0000000dfbd6f1c44d69400000000000001c],uV 12 [0x1816a0008605f8b6798179380624edcdf0d25b8930876d9bb72d1,0x17461499c790c96cf4b5d4ec629c62946678b943a051764992a19c024af9d4c870d58b318,0x4beb8698c51094da1730e879c06d16b717dacec0e80291c30f70537d5a01a053077ea6109a83c1a,0x1119592a63d0a3ede48048a451290937957ce3878ef4d7b686097475ea1f2b83cf81c891c5af0da,0x382bfb3c14272b8755e20f8fca4ac2664453730c9dc9e887a62bd55a9a90b2118c886f540c01251a,0x2a244bf9882a9d49eea924e3a4a1c75cff888a67f05b9abe8f3b2f86cc4ca83bea2816adf084b31df5b,0x134c1ee8ec043d303e4ffc91f8642e998309438d3868231c1a584f192cffd299d0d7546ffe29e118a1b,0x87bd688191239c24f7db464f6161749259471c10a050e79295f2c85ce5428e600f5e24b99cb843350aadc,0x6d0bd6413e86a4379ac6dba28eb05b2e9302b3c598a95ee708dd82462cb5cd11c569b580faf9109706e9c,0xc27f89008828306f50520ace7cc125398f4098e2a38741f404f0fddc33f2499ef6db7007e1a450e67005c,0x9d1ae188c72af00e3047e315365521f98745eaa0c4e36538ce8e35a566fdd606aa5526d49f2d3074c97dc,0x2d262083b9b274457160103696575c03c0c8939c19d0f777672d1a6d03a0132eb837e03246f436ed8ac1c],uV 32 [0x7781d81b5a60ea4cc02d46cbc1d488cff743b6fe71c4102cf4100199f2c9f1c2173f58e8d107b48a40547e3affa090c502686b54ed93a73f2c84d0ad821c737e00ac56cd8c441b90559ebd901f05047410ae5faa91371c06d71844697,0x10aa19e4ab3acc460fe6f0ba274dc7c415c385deaacf99e28385a2065f55acc95308bd22c921b7c4b15f829e780679a8c820629776dc416f7b028ef5821ce105f3c1988590cbd29705cc3492ebe57b1cf2c9bf180994399cfd064c06babc21a3d8,0x8ff9a94596318824d930fc78187653e40b98a6c5c663e0ba18886076a009096d56339993749b3cc45097110376019858c1e3fb2853cf8855114e450cf832c514d8237acf02471d8125185065c3f86ee5fe427d7a47f34f3286de88119ee38a9f7cc51da006650805a,0x1b501c475f1940e1a8b23cc2c0cef15c297c280230e235037c3471aebe13b279483ee0aa3d9735727e4805ea33c5fed581809c488ece351d930403952f81ebdcfc02a09b2920ef49ece400051b60b53fdc243c3080662330de4d306a3efae28fd1c180aa71e0d531a,0x1d43d796ab06904704540c9199d2dc2c935c16c8b7e4e370e05903368d322b85e22f621f50592bd2d4e7e0b1d13d03e4ec0175424d347a737916407322ac6e4ea65054f7e04d98247672650708f0c3214fa37fafe08cb2d81241b7487ea403e9a38c04990d05bf511a,0x9ff71cc6323761be6bda2c992bc1f509a83850b30af28ba5a7985c0901bf00baf49706bb7402517f022d45b0433dbe0649e3e10d51c0406f4e15034b706d057e2c09efc29e33f03d9890079ecf217bddf00cfa4306b2e623b5aada0bb2b7026ca12081c69d004fec2031f3b1b,0x286648610a7413971c818ca6ef1868f9606abacddea7990e5ca50c8dc2927c8cd9c447dd6a78c91d434ae23a3b11bbbc75074ca58aad41ab2327545fd8874bc9c6ca377aa229d7586bad9c11faa804927cd2fafaf967951b303a0e458a0285b71c1019b80b2026101a,0x2c301fc0d64c4c448271e428524520564b89f3ab339c37e862f09787576f207064df12ade887e1d11ce5d3558e893271a8ca60584379877e3bdc8adfc81b2f832260bc2444de9c8459d4722a301c0ee3b302a6a1620e5a1625393f24a46ad81abf391a824d90ed9b9a9481409b,0x6989f3c19ac3140b732fc4d0e428102e444a5a3eb451142547a11484051735879656e03f2b1dc0f72be868c84e06c3109553aa38931a6ad0b96ade61cf53008726a3c40401a81ff0ea4960d7b01e1138c1dae51839e31dc0efa3b8946797400438b84f989b5216f96807be44026b753dc,0x184ef6b09a9c384bbc585130ef1e400797603b4abd4cd363ac27e2e942acc1789419e9805b170c3efdcc4103c8e0866eec054845785ffb18861fc14aa02a9bc89768cc79c41d4aba31c8b8068b84a7bf3c3394640542a7e0fc92a9501e5f2c12a408498d4ab1a4d475c4e1d7798693555c,0x256769729e847443a29e26228f7d0f56fea32a95c3f0113a3a5d00ca43df28525a0b08befc23aff29ae47cfd01bb09ccac77c8b015e449a1a5288a7307710518d0671d08a12674afb4c4b3195afe37cfc243f4a13cf777158b8765c1cbd2385bbecca78e4cc2388d1963582fdb,0x6ae5f461ba0942f0cc046340f5042c979d70a6c95125a2500cf4764782d391879e0c4398be28ac1560104a66d8454ec1865effe944ddc101a1e9ed5a89c647e17590dad47ade03edc85b78f44307108ca7ef4a4180c61547e20a747ac74014cbbf4c2f2b94783de70162de206ee56a5c,0x450122823ad0581b356b04f8c7ec48840086e87628346afd47ee35b1c3bb52ccf4a0b8cfccec0c5b21348ee5b448f74b5e5e9ba2f7019f48a6d8676cd478f11191af86f73bd09a5d188d1365340f285503ae94b00b905c18211765268e7748fdf0cc919034c39d1cc41e6268897ec0b5c,0x448bd0a079a26b10d074c032c387c3ec4f3e2dc2f2d0fdc8b707924bd84828a6e517680313e07229165bb08cde957c2feefde14f9bce1785e82006f3b1eefaaf510b02ef6021b19e09a6485a2c80ac741a932517d3f3d009bc35c1466140ee478639597323cea4b4581856867053ffa38d1ff1b1d,0x11b4ce81ddf9880713e0d0861305c49212bc728be61147d07a8f2340896e113a002191b802a7d880b17e29d30526683eac1ad63c5706972678cc94ce973395c8641b0bc6c06b5e2703264f0a01d5333267211c8a491c782957d6637c89c366db1c986e8243468fcf30675b9820cc44931feab6e5d,0x9600c220de9da0fdd4f18468d4a012a4abe5f971a226c3b4c0145e07c1d32fbe20ada5f0e6b07f05776eb40bf7510349a4a100012fea3075f5cbf5e5eb070372e2a676788373c5e886337107b005ac63f1bb500b7b09013af7acdcafa39072ce59c511a36c75bc06c3136b29020875d851526c1d,0x31f47500da68ea092dd69803d2dcc2c0c9b617aab590deeb3c042dd0086233d7c28807580d16a271a08c6d411ee2ca620ebc607c794d8d512bc0ff89473ea49ae134c2c8d12fd91a0704cec26e8fa8c3503269879c4f0c30a8a90a377f944c1b16c518909d5962f33e79a5a6702bd28e86d8e651d,0x6d00eb035fd1981185b2b038b85b804123bf02f00c2c14c061003f72e102f85da10bed72c420f30fc0b4c365423611dc0149a208388808328ef3bc01289b6a06702a2c017ae1d0617a7bcb7419271968abc09b5fe4923e707d412cd6290d15d02ece0c9ca0b3bed5dd397a3a1780bb48052985a0673e6fde,0x56a010606b71f40e2fcc98bab03702e51d22966fad12d308a98a021cd504e1fd8de683be06e386410b68e221c3f53a0810dd0384dd6306b736e40c22b98285450d3efefa40b21c4a40695cfebe0359b91946410ee55cdc2c377884354e5394f5a0e28c77f5d45f1b506e8aad504f35228c604d69d,0x115b05801b257d400f891f0114103c1dfcd690508390ca346b8b01735e342935a702b8519244080f292102a7dc44b38032063048c881591e1678467ae769baea1ef16d07af579c07c6ff00057157a11c4e0705685dd30581648016c985a020357206e1bda14b63066c512803d1c7be7044118c0f515ef139e,0x4dde3400bbf5cc0329433c0901eadc04ed1a303ac424d003b24f401fbac083973dbf84a02991028169945a0c638029af55f080b425106f3a2b6033675041e7a1b928384b9c03c6d3060d6cc0542af92ea802e0b541700443413858c4c67c42b81829f7fa30cddec0205596dc35aa610c0da9b2b2d440e2dc4a88da5f,0x132240400f82468039c01bc03b9019001853cc820eb179c04899ba000695984190e21e410078f68061019f4937d69081177ed081812f69c03d853801f8af5ec3a9a430c785ed110184488080e6a499001ff5e6c131875a06c911f8c0441cbe06a9b1e58290b9ff41548fb5c15d724381035c9c2150797bc4b9d3c557a122db20],uV 12 [0x326a158729a05892153413f2821d903e508eb2e75975f242f9011,0x95cedcb0115dc43a801a021d7849f54bc5154918c09a8749edfd8cfdbac71947696ff3718,0xcab3577d987cccf55be0d16954bde42698b40e02684fe03052c866c7601a1d1ac0083562f34a81a,0x4aaa8fcfed55eb4eac51d2b9be1151a5047a495df448782f6778cd2cdf5ffda4129e34a92ae14da,0x28d8dc89985b6e7e8adaa014fb98aab68c021ddde2bafc601ba59bc099c700109cac2d521f4453d0d9b,0x30def3be6d631b9576f06913aee08b31db5f3d5a0a133b0263c21199b5ba8aaf78a03a54b05c40da,0x149ac3890aa7442c03fb05419e88d1703397bba3d2cd7d6bf8546c92662be10fbb0d7876e7ed074e79b,0x6a45e041db19fc0e96cce68c251a103a734a82a0116a01fd0abf9b5c969e1e8906bc2486a2c24f33087dc,0x72fa18c438c9ac91349271825446003331c1d5197cb1dc140ea6090475cf905b95fd95f36af242ea24d9c,0x6d7c82c74bd46002833e87a7140089881680987ee683feb442cb19148261fa3e38811517ff6b1737081dc,0x6bdb380414a2509ed1dda17d55dd77b50d83a79b47e773fda91695c2a2a00a8a4a36a54f5e5639f475ddc,0x3999a7004c4aa80128f62960e978d4edcd521e2ccdd2f624fe9bfccbb711dae2c4e03b4a58aa38c23be4919d],uV 12 [0x3d0b7ca5ba51beae1f85616245b73e26bd0c835344c3885584416d84a2d642dd8142a14e18,0x3431745810754f0f078013ad1bc127a3078fc14030a46902dada89a32aa26698845ef5d317d32c1a,0x36c9ba043b8c02c69666226903daefcc00db95670aa222a852eb2223361346db663579587ea918fa1b,0xd3eeb0082fb4030ca19ae67cab0921677c1e274e9cae1d785a498649d883083f271ec2707d44615c311c,0x3c7d59825627902e6ceccd825c370620bb41cb14948596255de6ff4c978cd618ba487cf4854845da9c39c,0xb6e8c603885a7032f8820cc453206d631ec03f00d80fc7df208735c2a45bc4def7f3d194c9f1b4acf10905d,0xc44cc4f67a493502250f6dd21d33b96d4efdc0bc8c11ddb556fc696d36d8c13cb96,0x126d4a0ee85dd7a14828751de426cca58b0f4017aff707d8eac0c3a7e13b54b0ff1bb02792899,0x1553e348a092248d7fb81fea3110964a9393ccccce8e976b5a9406c717e4ebb6b9fd909d2bddc1da,0x1ed4cc8c78b44571b13a197c4ce48210e958b2dca4f228ec49024604ba12178f7cd8a38826f3cc1a,0x41493e8d3453201239bd1ed7b9404a3c700ebea9e80f83803c0eeccaed3faee0ef497b3d6ea42bd39b,0x2d17f0848f67c437cc41903f38c4618c6945a48695a49c3289dd63697e4e2d0b66831d27240826a9544dc],uV 32 [0x1347bdd5a6c31d1a9591f548ab7be086fad0364d4403348234332244dd318718417f44bf669180da45934a62bb4289378535c8e52060341dfe203179b1d98df58f824de080c1037b084f64f83d241f9a1c7fa2c84886f36ba5cf4c03d7,0x201914297aeaa3f1c889541d88c49f8e0bd4d4116716ca3d978232fce35f506ab4d5d8781148b353ca0b54af0c3b0982114bc2df01c1956220a733b857f278160f3608890a138bd485737dc1ea61c2a64621860d50722b3839846a2244390e5a78900c3019,0xda48013f4a3814736112e759425498f304f21c2c5eda0e9fb50bd3528146acac607bff6b6664c7a445a16c66cc182e1630ee7d81551a932ed3a87ef17c013fda863edb705c44bcdba7a40b7f9a1652b39117621066d85d2fc91b435ac3cc7a9d8807b055044c561a,0x32828fdb5b11f1da51971076458b15c12054f20833dd16551788435cea80e1b875f1552e0046cf876caf6001a7304c9d7910e769c310a93003b23c290da80de2a543b19a4094837c595f50085a02c01bd491f9931c4ab2f40adea8c35578400f8ec84f4d102c54a35a,0xaba258946901700a53128779e8809b1df82666811c6462a85d77fc060812a863c4225701040dab6057f74979ca0b8d2d47f1c1165ab80ff0a2c0038560b92e0e6a58bc91aed588a725ba1fa3b9e0f0bcb48d48bcc0e01ca10d27000ba0b38a9494ba77d7844d32f33593e991b,0xe666a81a4b42003ace8420ec12c7e2297c31ed85079839f853200c4b4621fc1b3681c98b77bcc044958d56eba930c1944ff771281eb2b80b3cba6ea9749c83211268322585039c66e0bb93f94c4f0900b32e1d40ce31342d6e8e190a8b2822eb64074d88841cd0f5846933489dcf7fdc,0xffed4827eb85a04e685ee8b55d4e8916f1e0837a0a8385a7c75f311e5a562774b57379d83869e24887f08c001412d1848947f1adc16d07208e02ce2be02027608f0b809ccca69a177b232c9eab8c843db46e46ae5d75ff4dfe73504c3bae8b21e699ed2b6f28af372b5f2439b,0xc3835c16b4d880acaefc087be9d0270c7c3a65e18723e10cf2d59cd6acac600b4ebe10c15edc81ba594bfd62dd595cc42383eda93eb52ecb1dc14b0440f34146cff81252b504b28968b10fbd48e7ac78943c8743119e3810cd9cd4b777e04c616384c190f46dcb1fc40c55e090d5105c,0x2d252cc2d81afa038b2268dc4f13c026b6802b5d6710a6a56581c4f9acadc8a462bfb78c032a76a041daccc79c65ee5166ee601355a71ef78c600d0b6d0b6054410b8f37b004118f42f674f21a7d06a0a84a981facf284192a89c0d00b288da850b0d71c8842096ac81c22f9d081ff10091571f5d,0x6e525502e6cf7c307004833b162473423988960b981343d707b4a9e95b5ad61bed18186e4b4d8079adb0f4fa3e5093120506b0d7db4f586d335203e50fcb386d90188495bdcd3ef2b90de130d02806e398d716fc95429ad3bd160f78b5b713a86a6c4e6c76d4dc18305ff1a68d68984dc,0x3a737d479af664138a57091bbbb05389e8cf9fcfa06c60db00d71c2c2a90ee47968e907edc015aecbf5064530f871babe88f7a4197a2e9b4fa652dcfe4e8b55588e30e386a167fbc94ca4466b1c316530b342b187b1bca01b3bfe990d6b5e8e24716fb860c9134771c8b0ea2136f0f65c,0x523783c146e8ac1317b64530b650ae4babc01d1980c8b2d507dd4eac9882a1a30c247ccc3f7745b5053e9f4e1f8388bf3567c8d30613304415d4ba07e713604b8cd2c714245001a04dbb04bab2c1d970d8a5aeacb6d3948b6406d371ce0f1cd5d384b84300d98cffbc8b955a5381e359c,0x26601e123043d029fff703ebd7a014c79d6128b73b2152c7a844ad29c40260483d722a503199c18c750e248bb8d06a08e9850db60c9028bb6c9239fec16704326317ca31a4ca4bf4eb971962404a9344f0f1ca5f24da42a5424ea54f57ba9b3af62d99d03a6dd34dc2f532d804f74a6058d5895d,0xc9a0f00aca42c00b190d8374ebbc07929d23d89988689ae27850f92ecd471456b1233b303313b4294df4e1ca10526819635109519a8087af8577ff8d8121c3c884456f2e00e0fa54faf0bd84262fd25a0fae70cc998f8917928e533b915392ff91c18b94bc8fb6c92a2a4e2224a938ea8fcff69d,0xc07f9f059153ec032a09806f00d80037e0af1ebe53784b4e96200f1ee207617f9309ca89bc07fcacf43fd8d40920de923f1031c0035081e1f7f5bac61a4e798d03840c2f4e80d1146f72c33f0cf6089de94c373de4b194803edb6a191923fafa8ce21f772187621384fb8276f533c6f961a8877c5b37561e,0xd931800c875f4006b1cc602e08fac01fe1b6870c9980080d5322045075cc33f430a8166aef10086f44c3dad99482d2fbee847772680223a3c01d91a1143b0a9a309fcd33510a4b9121ba84ca0309941588b4845025b097c20f05cfe8f1ca81b8ef12e5c10cbbfa62056cae03b77361c395289a5a6f4125946f8eb5f,0x137cb303137a6f3d981886628d81dc430a8aaf26fc3c1cef484ac5722129c2558a7236086c049cb139560c63bfc77f306243163bfc7802188607daf80f,0xcf3cb53931b455b88ca0d274eaff34906100b00cac42a2d01fb8e8cd0590fd0e3025e73db88968c84b8c256aac8c8f10deed79bfdfa4246b753f8e6442d8dc77e858d885f195ac30688fbc5955eb8b1c98ab817931a85ce9ce7cb9280d9e05bd8,0x16da97a7f8be7165cf117fa5cc6c88da09a81d6f43e28c06ed9482e1246e7ec37b09e40e23d5f884e448d34616269f43de2a42d9b2ea2d7a2594157a84cc2819c624072da9315af8267fdedbb1a004ec66bac2cca9e7c2fcf0f4e5ef671207f86688e93d59,0x2e762aa244e3383dfe8e54a5cf1516e0f571526e92eb7175493040bc5345efd790793fe8190ad48e68a6a668cfe323b2a8f96dabb33581ba0f13a122799a85287220e1a0b14b9f89a61124c2c42297fe4d75f8a7810b9ac24ebc4d9c1551689f19932fe59,0xe3abe4b096d018343a848285a1db00c3065e45415e7331ae69981e13a900b0c85d3ac6a083b03c09114604d5efc777665101a24412019b0ad01c44630370967124215e740a20e74162ca71db2c781c0bdc134f25909a1541b3ba5c1ebf5e0fada9819b1f80e5d329a,0xfc9bd00ee9c514b389ee1498b409c8bc58d807b93a2b6e007bf760603f24820a2bb1e74b382c7c96caa34c29e6927f11eb64e6f3e61475668444002391caeee241b9808217fca81f47ae180dc48074152806e30990ee2c7081c8cc16cd2fc1b098a01ecc8d171b83a6756fc5b,0x3650e9016393a08bcfda0a1bf18b6ab402256a7839c1c8860267d06e378695f87cd3190384ae0e88dab2d5c9bbbd466a02dc004472648d9c6dbe03b3c2606196891488408c7cf893a294355c1e4616d93976531413677706ced8780cb8380b7a5cae8a07ba08ff806283d935b,0x142e0bb400ded8905eafc8638178c0f55938eb480b0a8624981c4a3e80a3bbbc13a1e6c244c0e8a1f844c87d53b50b76544374056080daa18484d11a56105045e42d98cb41bc042f3c2c0b39d544c6ba4c0e0e9b410eadace9f35541f6ebb42817b981149e6025d415c4ed10a4b03d3bdc,0x2d11a62950b4dd6fcbc68896db5cbaf6af69041a728218343f7b8e03cc44a94700331678978d273da96bc21d93427c9503ef9934c6764a55713ab10e73541ba6a6f685fc18188c8ceb9e10a2b9dc98915991ec98b8c57066aa93718bb95efcb0b20bd028d4103dc2dc1143451b,0xb051054634bd7c3e4f880552b4550e9f33453e652828bacc92407f3c8940d909c6353d31433e4aa3a4791636a2d57376ea7fc50bd11eef20e3de676ff749b17d5dfe4692e658c0699342a129b92fc5dd07bd64584cee0f97855dc514e86f8a79f71cf653014ac054207b0d0f51326835c,0x3d4ad681479b0a041d3b083f308e806077bc1232c7e088bd10807837e832e1222016542c00968db0d1a35b419a4b34114786b0273842077a9144109c75a26a34e3000e2d19bf6194cc1c7136463cf0338ca1f9a1e86e54428527257a52c997a41149c6dd2b5c3c985a4a5f2c1171ec8699d96685d,0x390335e00870600bbe8fc022956fc48e475a53066dd194f00500100a0c63ca76a13590d40b0f4ba075ae414000b7088820adc0b771a8a102dee47d2d625306403a5057a9e04c3cd487c6ddc23cf363800581bc83a8d3282903e487071d4b105d9b9317b75f8b1c598a2ddb3c80cbdf5a8e3efb4dd,0x65d5cd60b7181e1939bd3030caf3c316f5320dbcd3b3173eef00f585c842cbf0424fdd7c0abde200fa1ea38028c056086ac9c0488d3d8b6327d8f1f621812d240a20365e4926458945aeb29055d6a1a595a62d36d978bc2570d4a7705abef54b5ed98c4a838382ca8429dc2ab20fc232a4e0d525d,0x1c288d611ee629018ee3a8279128c20e54302591be04b3c95002f7d96805cb08a6d9b9740485c4706f9f90ca8b3f74d6993340eb014904a212aa1cb1855dfdb50811bbdfb8b26f5506eb5c707e595b15b4225693eebae8a13b2ae3dff22859241a63896de94ea45a60b4430a758a1e53e318130dd,0xd6dd72045116b8031adf0025f14382c18920057423bc95c14540c070f58546a43627f8a6e032975fc25846598a62560e044255b06918d081ec6ac615f40d9c0986100075d20250a2013a0768060b024347ac3a2bf7c048af63081a1bda3631506c28a1d8815dd94dca6b553148776499bb44b08f7cb65d9e,0x4565048013df3e0100b8240092fd5c003dd960c341e5300ebe3fc045e9ce453c72cc02207f840392887661f25fe01940fa60adcd411037f6bae259be2201dcf491184a1f110ffad97809017fb401b868f0563d66d1b51884a02ce986939a885301bd4b3e032369fc0f21edb4085927bd7ab8f4a254e931ea6d777f5f]]
private def certA_sec2 : List (List (List Nat)) := [uV 10 [0x7646b31d91acc7646b37f53c502b357620dc924a8be2520dc9242b35769b6a081a,0xe18b0b3862c2ce18b0ba6180102b388134a9b98fb723734a9b982b3881a88838da,0x4bb22804bb22804bb2280d9e75688e9cf841a8f54a6ae8aa81a8f5488e9cf84104e351c,0x882b203105640620ac80cb345697d021eb06a2ed679443b41a8bb57d021ea4109435b,0xd1bc3dcd1bc3dcd1bc3dce31da955f69d6967dc532dcc3d5167dc5315f69d68d72a329c,0x31f48e031f48e031f48e10b07212712cdd2695a2be770dc72695a2be712cdd208931fdc,0xc0d0f12d9c34aee83e000000093594e15ef46c00000057bd1b24d653b0000001a,0x22db439486ceaa18012000000003e0e6b07f5afc0000001fd6bf8f839b40000001a,0x320a684d87e975d1a71e00000003bbc88a77c48bc00000077c48c0eef22340000001b,0x575ce99908e39164dfc3a000000003c76ab904b4664000000104b46680f1dab100000001d],uV 4 [0x1ab624b8d774f9a4526970ed7,0x17437efa629ac1b8b14e1933669a,0x2a21f2c35e078e39da52f497da89b,0x21f395ad66d96cc5b15b5ef66dad1c],uV 16 [0xa3d017dc8bec3e8c8be538e20f120f0c4ce04cecc958c947eeadc225c233ee710,0x56538a0a590cc05c2e2054d1e45fa18f1a81990374994362a6d48e830a1610c4c38e8c928949e91c8bf0083e6004a26accae717da,0x16cabcd3ae3b11e033ba2032324ddf9a3a0fafd87e07b40fa0a9138ad3d25c5ca4b5598a177a9838abfb50643dd8fa2a987564f75a,0x9eb0560586b555c616fe18ad3408c906a1ed88113f92c209bbc241b5ba3cb003ca51a6a3dc2793d7a104cd1903a6961f907d4c5e334db,0xa980bbc28c02981413f30b1c87c0ed6d31b78ea6bc4776730940abc46cbc318283547c45738f021a05595b41cbc1f412ac274e8b0a821ab5c,0x329a3f3c4edbbd9d8c3410d90e007a9cf950f51399b72b86fd9591256ec65ecc65f1520fbe404bc6da693af11f0d0481485db417ae31b,0x47cdc4a6b5fadc2c2e72680d553346d2963a10aa8024632673113369c072e53c012e16e519d50a88306e7b204a4d3c79835ff3f202278f22867dd,0x31b790e0e5bbf441e8a40c00b49f5c0f1b68103871cd0004ca3514596f5830775ac1f1173609545bb40bb466eaea5ca871efe4a8481dd1813a86027de,0x49a5a2831b787f3bdd9781076c750bbe383349479251389f740ef984713d763b67d542b82ac4ade8429ee93575d964a46819f316a86114d1a8d5d,0x5b669c61d041d8803cdc4c1b0ebfd1a2bbe9d8749bf1459ad73f021cad5431ff17214c9a0b44bb22fa089956cd7a7aedf2b34fdb8298c61b2afeb221e],uV 4 [0x8f942a0977665e4d5640d60059,0x1bf8e94b9309942f23d95408cbda,0x1bdd4cc8ba2087ab3c87d10ddad99c,0x1b6faae1a6459b2294d6de6695725c],uV 2 [0x210c4c5546cc075c,0x1c882f6b8a9adda],uV 12 [0x13d6301b163400589e87486244193ce41238e1edb538b889614045d463dac40e4198d984d9d9,0x4c2da40467d3504fb1c413e8c004a6d2ddec84ae000f127204fb388860dab641863184314213cd892aa1c,0x111a146ea15116f1cf82605ad9a451c1cf832c96a0f9abd892d3ac42527df8c9fd012d5f3ac298a991b,0x1a11b302071fd514924290df7c0f4021380e7cee83814bdcbcc4b344cc28911d0431edc654eb0f50b56ba35d,0x157fcf54dc59055a466ee51770716b4c451270d8599e18dc7ccf2c6492b3433f0b2ba40800a4ae9d0a511c,0xbbc8c9c5df630e2eecb2a22a435d9a3fc05335d7af351d243082ade0a10c082cf08c7872034fca8caeacdd9d,0xbd29241a80c5520705910d0530369f952598c30e71d7c096aad502d48123b59203cf23b90b0bfda,0x381be92dd3cf14b4740474370505ec7a9f5991cd29eae0876689195757208ae5036c54a9d4645da,0x167aebd0109448343885eb648d8cebb57c65e67131b60df017825455034910875dc41304ee777e3951b,0x3657308bb03222e38588cef974075b63473b3c4cf231884ca707399540ab4ad7870a3c6dc9c516111b,0xad98cfc46d8768ddeb588882cea007577b1307f5f194b500249419bc9ed8d68fa1f693b2f6edd6331579c,0x119384a46430946259ab76286967c1f2063ad69741e2330d403844e2adc2dd54ae3f1a7b90deeb058ccf8e1dd]]
private def certA_lo_secLoc0 : List (List (List Nat)) := [uV 2 [0x3720b40bea95,0x246fc0f3744ab569f],uV 3 [0x8089da82b1340000018],uV 2 [0x19ebdb56e7d8e845e,0x69493d8f5b6a38dd]]
private def certA_lo_secLoc1 : List (List (List Nat)) := [uV 1 [0x4da58bb1d],uV 2 [0x74a37e691cc5df5e],uV 2 [0x1408cd5eb33166cde,0x16459f1cd354]]
private def certB_sec0p : List (List (List Nat)) := [uV 25 [0x2800e0a01400702707b09c1ec2707b37e40c8c23623040ccf8a702229ccfa395cfd84b,0xe2184940e200e2184942a0822082a0822082a0822095ef8558c4280b5604280558d1341156ef635156d1341f2e826a153e90,0x1627c3a7c589f2c4f874f8a0a06108282818420a0a061084e14091a45b80378a16e0091a51cf612b6ed0304ad91cf6e3f200fd033291,0x21db9905321db8876e6414c19452ebd019452ebd019452ebd035f60ea8811d0358ec11d00ea889bbb0fc1666de0fc149bbb2bb201f1103c952,0x22b441f5b422b4422b441f5b408ac013f9408ac013f9408ac013f9445d704ea480396077a4c039604ea482bdb4809949a524809942bdb41c53d0d0e74188d4,0x1fdc03cf407f700fee01e7a02ad11fc230ab447f08c2ad11fc23e2b200b1640bdf0e31702f7c0b164392309d205edec2748039231c10114fbc82add3,0x153d457990153d4153d457990885545c18c885545c18c885545c18cec450233d48b33531c908b334233d522f3d7400523b297400522f3cc92701a66e10de94,0x6a7f880ed01a9fe0d4ff101da04ebcc1fd7a13af307f5e84ebcc1fd7a02e530f81f84bfaa8b88012fea8f81f807322239070fc8988e41c073220d63d49d8b67de2d5,0x1f91ee237fb87e47b0fc8f711bfdc0c5c20e12330317083848cc0c5c20e123318e7c20d49702948393d6420a520e0d49703c29689adb81c78d026b6e03c296a9d78b2c1888222b3d7,0xa95202ce37402a5480152a4059c6e81c168c5593630705a31564d8c1c168c5593634186b48a64988657dac184f2b195f6b0a649881bb93c5c6cff420afd171b3fc1bb93c4172c22769227ab43e19,0x4762341164b0047623411d88d04592c028556b0c32cc028556b0c32cc028556b0c32cc02133fa01816c835b2240da821835b22401816c887e3620e59944de285e0e5994487e3621cae96453942686451e5a,0x13bed010c4b1013bed004efb404312c41548520cddc941548520cddc941548520cddc949e539d0e0179446f5ed0eb2e0c46f5ed0e017946ee0660b8d89cf6986a0b8d89c6ee0661e5c0b0249b3ba9fb48da,0x264a4040cc2209929004c94808198444c4aaa5253d31312aa9494f4c4c4aaa5253d3029c001544ac837e064e852220df8191544ac89872690a14fc4a62f942853f09872699290169a5028d7df95d9,0x1ba114014ad3401ba11401ba114014ad340e2494419c8fe40e2494419c8fe40e2494419c8fe40d618dc0a1535415a329029b019c15a32900a15354467a90419f880063ee06419f8800467a90464db938a92e092233b09dc,0x5a3455f4bb080344395056ec298c9c6028248aeca3680000c70c0ef800003be71c403510393c0000e510d42c0000000000010,0x31be86e590f3c0e571126486875421c017af1b225004a4df2c00000dc7c74c100001d30a37208b7010bb7800002edd6dc08000000000000012,0x10c8268363a048b72766b354bb4022d0850536f498d5d7242400000867c204500000811821a085d2e2b8400000ae10574b5000000000000012,0xc856b2c6296d914d5230ecc05614afbb13425cc6f00f5028401b00000099e0a41200000a41162678400af0c65a00000c659402bc8000000000000013,0xf48b1057db1008970864405729dc2742f235fad088d5e5f68b00a1ab970b040000000e03240c9fc8000000c9fd0380ca091cc086f1d10000006f1d22473020000000000000000017,0x4fa7eac187305586cc24e47dd65a1c6e19b45f7fe86c28b899353403e1f8736ab00000000981d016e3d00000005b8f3426073c3136301002400000004008f4c4d8b40000000000000000018,0x7ee098d3b01db8905c5d67988d201051069054db583ed0448ac68c246c846bd6700000003a38543a91c4000000ea4720e8e160ae90502b2960000000aca58eba41440000000000000000018,0x57dbdc2faef83d37611a495403f93ec3c698a3cbdb6170f701d2dc103fa86362e97500000000af71403112a00000003112b02bdc682499de02bf3c00000002bf3cc92677800000000000000000019,0x5259204d4dba1a6f0d03af5f867125066233c9dfee004317f2614bbcedd2720b57df00000000fbcc81b19080000001b190783ef31c7b76c254849f00000054849f9eddb0c00000000000000000019,0x9c58484735cc0303a402d1d590bde4cc0aa8b4020cb844590df19928a075d05a2f0ba2c000000028e82414aa58000000052a95d0a3a0a0539d1c250ae14000000942b8694e746d00000000000000000001a,0x2e78f86c34222ec144117f6f890458852504686032b3a37b3161fb312d1d065b08c20000000b0bc50b8af4e000000b8af502c2f134870cbc6bd8d90000006bd8daa1c32ea00000000000000000019],uV 11 [0x198cf18a197a51e9d79d2f31cc5c3640ccc,0x840d1ad8145c459bf27a5862f412f0c7850005b666a418f412,0x13b448bc8bb3c8bbb0a298056f46f91c6269daed7dc25e411,0x7b566f4414932b05f81407214710195468879f802d16032119803154,0x1cfc14c6611a473f945fa02b2cd9415f850a8a3d423a7a08f6052b3a1e391f757,0x352bae33b8b488f0dc000cd09744446f818c78ba686062cc42bfc4be65304df3598,0x2b0e98dac8b869a824d2d2fcac58336845d6a25383f9c39e1e9912e6eed480057,0x373c44ab46d8f7df44b92de87778c84c4640089a9875ae4d1edb782700d207f0958,0x56a201fa972415d6583c9edff7fa2cca14327e7ae4218e48f6c198499510add0198,0x58d9398329b8ac0cc0f1dbec8b0705c217e642018447614424e43d77de6bc21add8,0x154c4ed0318ad0fd6c6141cf9b55908776dc7f738208c964e2e79b7f55e29a8498],uV 37 [0x2ec9c087166698440a227a0184504134443c1c8f297a9814788c13e2b9b49bd4087d50403f09c304683c634c71e0880a066000b,0x9c034541f8d04ea0cabc3f1c06531e44811c0040a0e3a261f029c461c41fd74f9a022640f140037025e8175c3a680d5603a8978ec4bfc22a109a294bac32f39e9e38c100d6cfec82d4d7145000011,0x6fcc4972152b0318e1d29454ab167681f141323c2c3b077156f7300cc989c6074249134129807815196f83a3b1017541d40408c12581b578266601dbc2a46020947dc70a2f897a307bd674e805a5070e1000012,0x10600267511dbd060d61bc448edf03e480e3d4123cc4d6409499049002a7c91ef08dd358a4140a6082cb98a8020282c0c2ac79b003d9709d1e0e608408e04b13087da08b4828b00ae19014d80d81ccb708204a142de000013,0xfb9c077723c25092e4090151e13129903b308041686db5953e330eea47fcc3a5c8bf6877a1205ec08bef127cf0dea60b398703c857a401fe475c9839ea07431535de5395c2675687b61879400178c049846d92c488000013,0x1fe612b8413d971b5126848c9ecc0c9011b95a35739091d0533c5f02e1b3444680003b802526173c03e410bd0b24abe3df726ba58c87008118197a039f88380a08b883eab000664e55b157520efa801fc8baa074a46000013,0x711d0b9e893ad718aba229649d6c0333b115cc062901cb71ce6c3382e664fc09b70e1a48d06a367c0694992a8c078cc206854414116550afea270c8f51b9d0e129e0a1899416931ec02165aceec6870de8845752b6c000013,0x6954c39d786124c646402ff4c612503f20c64a302b28c635b4ad97819e1026fd01c6f4621b5ea8a0325481af3c69aec43e5823218afa747639c84a28afdd046cf48affcd75d4872d005eeaa3e1c27808d1cf81da7c2d06ce1220000014,0x4bba81a17e6788c115378b1f28cf1160d132076eb84d07830962321693bf2503a4e45326a4a2e5b973e0e55700393419f5f2cf74842a40a699a209900c16220d9c8532de7119303322849ec45660e5c6783e814a6ac11afe4c2c6bb6f0d60000015,0x19c638aa31a81cd356b90357af420734e01cb9829f790b48e501a450037304468b12c3729ba0c1c2d9e3390450064c388664aa06d7e1aa26740f011120f8054f1fb6007a427fa92ba592d6b41c0627f47001f1ec7e16d2ad1a6eea3009e1ebc2266b250000016,0x1598bce553dd028dfc653720461721028e0000ca9444052c1fe1f8701f880361f0aa82844190b4524dd87acf06660b382e78600a13d41d29bc5b685410c62053deac2ceff8273d98cf69640ed4e029fce5042ae80a647803cf1033f64c34c17c1b2808130b5c46c98961ef940000018,0x986ee06dc27548ec400b6874ac4a5d48ec3c365170b5db001829dcba34942a9204447e9c11bd1c4d31d853e17da367883810182f3c8084a8c412fe484c74717e463c4b0e5c556c4146d8fd2b5908aaaed4141b6069b01048f52a10704532bda080aa356cc9d45e69f9d811d40000018,0xa824147a07c995c5002d63c07b78e195c4fc2def34615d70977f28fc44382255d1e6ba04f575b4d4894c753fde4a3f584ee04c2de428757600772ff035c42d0cd4e8284f94a35a1c05413d80d19a45f56c4f8f7c9b258471049b07bba054d0c0c523e23516ec4847996965e40000018,0x54a6282516d24def32040ff081e1f8c9bde6217966017fe0b806e0ccff5320136bdd3a64a586141e45523463312197fad430fcf4ec5e46ca47f6ed2410df04124cca2dc0008e4813b8d2a0b6459151382ebe47ec19941593af13c2e75b189ad9402cb63056af4ce84c661538d7350e1d00000019,0x1708342566fe006ebc0fa55208176b400dd762e57cc61e36580535fcc7c04471a6bd2db92c05e4888c8b5f829226666d5fe85346bc15a4c404af362027c0044ae80abb4362b7dcf07c0cb856a0f87de6b2974dc133937194ddbc80d2de7a152b928bf53359047041e5902ec7ea74f3c980000019,0x673ce498baf014c0e4101e2689ee6602981c657801a0a9a12957df7436768849ea2c0d366c133ea8c4cf62a1f41494e2339086e0d0cebce02d10610da0b787d21d538d4940676c31d2706ac8f755626b7246d83a3d0ace10dc8702d86f5513a891c141d1a97600e3a2be0455900ad5e980000019,0x5d816c9d75d031fed1015ef3095d7ec63fda416c8014fbe481f12bd9a31776922a151d68fa0e36f445298c420448350ab4902bfd0c65a90e2e826a22e81d02d14e470b4483ad0f502291035c279682bc3682eaa0666a0703bb9e00e80364aa859051aec2f9cdf048811c12a49e2e9b8880000019,0x21e0c01533cb0af0f8c32b0311a68f402bc3e4075ee501b41a50068564502e6f0a9cf3008eb94188a104cdf49a2164d569be0aa0b6841c004eb61da69a849ae361c6342237c12b07034b476e91f2689ae839e05f37ae72916ebed05045e83cb47b1915d747cc53429365a52f86680d11539055a830000001a,0x354bb8139b18051b59c25faaa1e8d914146d6808828487c8dc90adc5c86987290d1be497b375433d9a6450f29208dac1cb1172c0d7a2f432c2a7041019018f66d139c2bd88337013b7cb02282463c3509074a86e09737001d6da11954aa093f3527ea750cd36681269d8b6e3c0990fc4fe13b63db0000001a,0x31dc14044db9012eda03366132101fb804bb670ff69e403b3090c586282a519f109ec9497cf2b17db410f3d8800acf36cd83050089f5102022e9015ca7c9fa3ed208766e8a94081f49aa025958a0fc445c48fd3f1021161a8bb292cfbe30547e02e0eb6dde7cc42021e3a9a6760902c33cc3740c80000001a,0x47ddac397a3400b25700fb5c82c7cc00164b04aaa3c45a05016e19646f41d23d1b340ae9ab86d8bdd22d82e2e0632730f7bc87f65dd5b2867d241e160dfa9979683faf83f4e198e36da942ea7c5c63741aed04c315a1a70f4f34014477532300f47ade547afb486565420d556f21559900000019,0x2d2f9c07b86780aa6e8800380e401a25640aa6e840dd721400cb5d4149dd2424cd05c17668902ad5e582d835e8205ae2002777040c553300e84e980169c2801f0454189c8fc014c610067de3c0a17a60008683018323384a3a5fc0200f2c1cdb57477e38cc212f18a5771c2004a92404c3b528a5eb7b460eec59e4a9db40000001c,0xb1e3803bc24802c430c03b05dc0240d1002c431001937801efaae41210f6c1d86dcc1619fdc5a6c5f43714fb0d36f770136ad3c61162380135b5c0bf50e01c7272008788f0258fcc8bbcefe40742d8c28677fc11f769015c869c12ce1c45494ab81a5502c952c65083a90f0668c144289686ae9ddf7c61c43ade8d52680000001c],uV 10 [0x76840637005185f0b0add593196f447c478f9ef9ac11,0x62db378e141e110a914626315b14f9b3a7610f17805392,0x2108a714e4e96189f281937e271f49fc6c1aab05cf6f4ef13,0xa41567cacbc7ea6b0d39cc7ea3a31305420d0157f9dbedcc36210dd6,0x323eb46140a037ae1228ec349786f4ceb47c92fe2c18f23a27758cd8c1798,0x108d2ec79c82023ad6623605032ab353a98d6484a3030967b8b16253520e98,0x19f4f14fd900d5b89e0874fb4605adb5b99882214ec8304706e9b7ddf9ed18,0x1a5764809ddf84d64831d225541035706f2a6d305bbc6e348b172dff3884d259,0x102b778559e20fbd08a2bd85340ded6c8f8be850e2703035c21ad6aacfeb58d9,0xf25c815623187206043843c1849a61420c9090bf99f542d16b639e0a98965a75a],uV 6 [0x3778418920f56a318f4e8ccdfd90975cc56,0x81a7cea0435729c01d53c367d1d02d2b6897,0x16840506f52e0b7884b2ae62b1c5b78ae2eb4d9,0xbbc2e25f9c0658c3b078d02913b939b7857,0x1c853ab89685202a3143955d242e20b9296,0x4169a2d3ae0979aeac149f398c695a68f017],uV 28 [0x6f1098a19a6cf31b3d3653196027a45f517d91a50052cdf19ec85b19975c2168dc00d8821fc70d0a180e645b4431e90171ed489dcf,0x413e1dbb44bf00567c5c34506c827c61463016003fa5032c2065944df54851cac88607243fee0abbc676f06a208fc9335695f5c3a2987ee9c469c127a0a53d2,0xdd3b87e50df9c4b158ac57ecce8521d2871123501efa538e9549502f292e49c7ea146ca82e2a101084ab109ed5310b7971507c07b6512c3a9370cb34d643b92,0x56019ab620d5343c4b040a29c39015a54d2bd1256a8d5ff505b9760b829404cfa94b6ab51468753a8608f2f6bc0eeb8e9f2287fc2d5e8bd43cc83cb2b956d849e9c653,0x3daf6197a201d3309e19494aa20f76404f0e02976c3f2487780901c2e8e45604700a5aa12520d25bbc641d29000fc70bcba8027080bfb2a6e6c07881826c58ce4ce21aee3c2c54346855,0x2bedb039823c8ac9d815f48054a59a4bead002dcc073937c09ffe46166dc0acfb87ecef4018c80f73428daf8ede9a3200670bc46d6100a6bb82bc77417e271291680a41c0c26a55cb79c456ef5d00716f80fda5d8,0x1ce3f443e07871d7d42230d0199d5de23f440b3c1c1857ac2f83e83791382f8b5449babc0b300c050b698802c76c902037fee8217f785a9a5414b3eca24d0ddf4d60681769069bc928399ce8c15c1a0dc03a41fd8,0x55067cc2b4d80bc2005c713850710431cea0019b64e03174dd5b34a86ce8863499d2d8448b67f902a8d9045b62462cfc20f8642d60fc3558e01c0bb0e423e4727f401a337171238046c3543a964478dda50e43b18,0x1d28342c207c0d9a7493bbac8a7b34399ff4af3c08226dd40f37a0ca7b65122170456ef124f0acb4d9286eb05cf78210a7718d87fa090eedf0f24144b97df4a49ca5609b412c21e865bc5b1473b58f8eff7d70a98,0x54928e41bc6c047b2c0115ff48e35d625f70013cb071182b446845890ced900fea3e45e264cc08bfa34e03712728e949ffb003636a37acbe015ee1089a2b53d3e4c2b2ee71105b6c029ef43560a04c204a50dd515a68c5d9,0x19290615117202a07a0049d782748b21641502965c10ade2941629b0546a6f3f8ee5048aa3519a0a27a82863d0b27c43fb08708004ce03cf2d81d99fd4c0003ed4662fe1111cb2f80cb5287a5c884f93682b98c8b0be2319,0x4144f0363dd804cf6702d0ba0005c00051813c247d9e11f01186de09305ad7547ef378208869008dd5e1983d541e343610e26fced491c3e5ffe17fefa7268cc2c3e0ae932c143cf30d8d1918c607d792087dee801cdb8a1021c1da,0x146ace04f740100401b40569ba41a584b0087c7c00b87a61da411c0d235286cb2bb00dd2b41f2a4a40cc89f10304e417de3b26abdc980d0f9d80a8d23054885801a15988e56739d6cf03159c0a87327548917ce618290295793af987a7e1db,0x7968f013234700c11f202310b00efc9d01990a307c43942c7c0d82749680eae2d4067f0ec23af8884a8bde9b113eb08f4784280c3cc402d35828bc5719f5c14064b448cea37284b37065ee62baa72c8e0173e20ea19b580931238291b8ddb,0x38c9a8260754e1008c1d09ec0c80280206602605e501e40c8840e054417107d0ed12ca2db66675576ffcc,0x1b88308d230008d10831e10850f331e9ac136caa8e0189d7e804500c84c09cc0af489248051d169a0211e3b9216fd475c2c27c4a673f243594bbe7d1,0x18f480380224e8054ec209a040c9173ea0ac1c6ae60b12b399bc4104473801394139c0d024780b688128401c32077d0cb2481cd811ea83ec6417561407e05406177cd3,0x11bee9d505c1c74123e0747316df52b6ee79b0019228f0a010ad016210940bab22c5f0cfa91446edc904f31120e698ec61c20d5c81dd481e358acf52159c0d70a3c1bd3,0x10e6e541607d03745f5380ce58e674073200576983c35053c801a44851898a8920bd95808ac41364d94d1cbebe8fa31534a180c9ec5c740d278807ccc95979d6a00223e44c9254,0x429e612459a66340620728c3fd470c103e1553ee183c500a26003088811495804a750244df88a7124a62774ca88407408863fe1011eda2872a4f80e499d8a029f4bc4ca74d4e8f62ee8821664846424917,0xaebfe903cf5621ea606c4c8561900b94dc1d93a45d1efc2074792effd1f685e410384149ab2d07893d85d11323487f0301d566b139fd8bde074d138c9d870031df6e40a7357e35c37c26d3b1967084cc57,0x3d9001909fbe269d249a841146849ab9787ada6f2f03b41e50990e4fe3faa31289de960c2b937b811ba9c07bb69088b9092dbe3151ff67a0ec5dc81b345b9b5ba7ae933faaa5bbee6793307ee522377ed7,0x3255ec2286801ca4d282ee5fc06d5200d861600805f278c2e00f60962272760687b98a81f1417a4329980ec42d2774ab59c061018e2770e30efcfe8ff446c0e73fa38e03514fbbd011dd6cb80dd25dd72627e248ac9771d9,0xcfaa1c3ce6ce1c79f429ae74c3c9287f96d03db9654a5dd017cd8017a9f04ca948a5e37c005da8f27778589cbcc624ae0bbbe83b48c943af785fec9028aaa1864d84402b581922227785ec8f7cb08223a92300098,0x514fb03357e909ec778bd0b50cb316a04af720f8a751459fe852819c2af26317c50d1df346cabeac4132d7b5650d0e080fe40e78ac20c429023c670d411540819622eb89117bb5280a02d497313a6a21ab230c04a72f05d9,0xa1bc4484e410853640ba78c09d1b2603ee4d1b5c8d9989fe890cfd661982d29aad1b74303d2df3b25ec671044ad604cc89020a0123219c0050a7794442038d5e4623738d29ff45c640a7c72b916bbd1250a49070b7fd099,0x173a88024eab028e12100caca8137ba502699f044818b22f92480c12ee175b8c03de006102dc3816cd933b687482bacf2186a5685e75a016bdd083a611024cbe5068af4040ba00172f2b7102cb61a2eb4acf5dc5d85aa51d9d45bda,0xb599f802522503bca1001cf1fc0cde7a0070ea1083629c24c34e023d5ed0f0a35c096bb944a9e9404e488f1e03e5c0dd8c003dec9a8237467845e479057a61a1c45a8ca70c7381211806196306339ef140e9e1b6d1aefb62b817db97c3b9b]]
private def certB_sec0m : List (List (List Nat)) := [uV 5 [0x13e234e7c469cf88d30000000000017,0x142c8756c120682cb4e,0x50c10419980b44f6cc00b3d2,0x1105f3308995b9f6be6e018ebacccd7,0xa3bfccbaf4fc691511112c87c5b0cc59],uV 4 [0x6b28c30579d0ab0f,0x1ed5f4f04c4d2a4f291,0xd350647d9fa42d560771f057,0x3d1af403503467e9fae85bf17],uV 6 [0x796008458e159b8b800055448d1ad3,0xd541e11e387d20ac688ebf1c357856a243198,0x276aed60393633c818db80385c059ddc4ced8,0x2cafc88e76b54db5ef394244a1ee5b924358b99,0xf77aa05a3c944e783810124fe70970606a7195a],uV 4 [0x3888ff4aec2f8d,0x31d19de87b4706324d1,0x3d27f7d1fa8751fe5f5539e57,0xacb3d80cb91ba4bc9a34da4bbda],uV 6 [0x63007a627b8f3288e58c464f,0x85a60a533215670b7450e28aa4d493,0x4f4b431880d1306668f937b617caecabbd36359,0x1d45e5522d0917114b,0x1e1670c2bb3c2b9ad43edf5b7a6611a3796,0x68295ca889822feed9caf156e695c389fd8d8],uV 10 [0x16f6f1a7fb517a5c08ce50fc1b9a0f757030b9ba64203660cbf595,0x4c883893a5dcd7154020947c61c5e44df27974af6b41596c302c849e33398,0x18f70ade1cbf55c8a7fb0131013e9106891b4731af901621c40a0982037358,0x1426c80de83b4c72f181ed4c969cea9193f22cda7f30f4496f1f34e055999159,0xa56379af51c8c82fa621312329a404f30ab3d957ff9c55cd38e331221b02319,0x34ea520cbde8837fe77c462c8c599b9e09fd186750,0x22dfc417d52a248fb6d8ecd6c1360b999b3e099c4f8b08353,0x17701e804c6143614681ee6e7336c140bcad115ac52783b3692629180fe3ec99,0x165babd97670db61a277047b4a1a93d1d87647df3a519a305cdfedc63e97d8,0x40fa6c0c9a1e029673a1e6e200b318011ff5d4d43b429b4f4b64ced9ed1babe7da]]
private def certB_sec1 : List (List (List Nat)) := [uV 22 [0x8ff047f823fc0b8b30288fd40171660511fa802e2cc0a23f50456c900e4d5a040393568209e0d5a04039869583c091,0x34443d110f444331b08d5dd404dcc6c235775013731b08d5dd404deb4163304480483304480480c24c804833044832b1d8f52,0x78afc78afc78afc74f1c84bf84d1fc74f1c84bf84d1fc74f1c84bf84d1fef6ef4993245cfcc993245cfccf98445cfcc9932465bade5ff54,0xcaa3d32a8f4caa3d9604ac45e341bd2b25812b1178d06f4ac9604ac45e341bd2b09851a1afe404672a1afe404672a4bf4004672a1afe40a40e24ebe196,0x19e3a1678e859e3a17fe1523e7be9ab4c1ff8548f9efa6ad307fe1523e7be9ab4c39623123f590e9fd223f590e9fd2cbd430e9fd223f59287e149b5d916,0x3fba087f7410fee8205575b94d0585f18442abadca682c2f8c22155d6e5341617c611e48f418a9f6c9a7cf62a7db269f3deb7fd09a7cf62a7db0c9a6c49fe357,0x634b0831a58418d2c2077cb6272b3d804fa3c0ef96c4e567b009f4781df2d89cacf6013e8f204282849a4f52bf02a12693d4afc0ad7e90112bf02a12693d1dfdbc04dcbfd9,0x6154646154646154641014044f0e329c56f81014044f0e329c56f81014044f0e329c56fa9940292d53e600c7b52d53e600c7b735b68600c7b52d53e703379ce3cdc98,0x1a422406908901a4224057978c951565171301815e5e325455945c4c06057978c951565171301842511d2b7ef8c361d2c2b7ef8c361d2c33efa2c361d2c2b7ef8e7e16500400381a,0x31bc2006378400c6f08043d6e00ea50c2ed979c021eb70075286176cbce010f5b803a9430bb65e727b4a221e633dc25fac58798cf7097eb162b6099c25fac58798cf70cf3d8f00a4e41b,0x2360bc4178994814c125cfef11aca74b30c6402edc0000b7831d130c5a4000050b0f280000000e,0x1f0a8e35ddbc058a30e661515dd23c1d7b1c55483d402bc375e000008c0c2e12378a04ae0000036bc29090000000011,0x463554b6a194706d4408ac02f589d5a036680dff4103c2c8d01158000003dac01380af20052c000000cc90e2dc0000000012,0x124e330920c5381db5091841cc006899665dd077d071ce0fe84a3f8000044bb8095819055d6a9000039aa4576c40000000012,0x43f9a5bba8b0e40edea17994535c49421898d20ffba1d2d1559bb9aa2000009c48416c705d820f246000004b954274200000000013,0x1f1a61ee3d74631834626d7faa060033535e98b7f42c4d7e27d79d0ed000005b1c4aa9bae620187f00000091412f35b00000000013,0x1cff934c71713c6700fff48839a42a733d0256929c2bc9fce6612cc846e1804ff480000008438086c1368af718bc540000020a081e1e5dc000000000016,0x951986b73c31cbdb90ff7b943d2768a6790499140bfeb83a4718362c995ea847f7ae1000000168e581dc8b2b6599027d6c0000004f7cacb84060000000000017,0xb17b819affc1d30981313fd2933f8e9d2503a84a188e5ccfe146c4ee134bf63a82884300000005200fd2367781d6fbc0c51c00000025f726cdee1780000000000018,0xbe50ec50ea50dacd482f12f974b19c79e7342f67399ccef8fb3954bcf45c503aaeea41180000027018e1467939f87e9c0de3cc000002712ad4ef347c0000000000018,0x8f176817b9402fd2780c0053666997032fc100b7954158d9917e8890321d5add164e79202b0000001f14778098d4c64706d0ba74680000004a1f982fc2dd00000000000019,0x20aaa82461ec34b7482ccbe01cd79a8a37eac47211a63429e4143ff049da8ca64da2b350a10000001769d2f0bf740bd88c2b0d29780000009159b6bfc2eb00000000000019],uV 12 [0x11302776641299277bcb13ba55887c56d0f28e40d,0x769434547d44ee706ba8851ce52d31bddd108e123fc583f50,0x2197846b802d0018fc402104d94118c0a8a80d0a080504d3d057012,0x3d491f7dd2d7927812281d527e87459bbd10f8521a390364f21ced2,0xeb3360dcf3d0fe68f2e045ef6afbe191bd0f09da44cd0c2063b10edf8089c015,0x28383f06e80839a5ea595950273f78a06920748bc3b8d6c293d4828a4d00a33015c86d7,0x379710ac3ae27c81a0be795a1c4f06ec9b1b0e9247bbfa5f9f30339cb6b6bc860fe417,0x98c10446ab900e0bda2a370054e9e03850a56a265407047d13556c6d3b314304c88e664d8,0x9cdc4836162425d2e08abea50cd9588e62fc3139c0f6cdd898accf6d4de870255c3dac718,0x6f1d640c34b20a0164afb3c141687ac022b2a923f67852fc787916422b2d810cb5b285c94659,0x2c01cc1b94fc153fb321e46fc9c436a36b7ad26de3409dc71458188435c2ae637af656aab9d9,0x234c5e10f72f0e602d055cc2630082617c0e02f4cbfbc422e4e455fcb5d19238f5a82dc65499],uV 32 [0x85c138408074ce451d234ff0428008b187f5ab040112c9f09a940575d1905340a6310c045f859fc20d01305de4786598c,0x96d954c22854e2ca90bc853533503832743c722718e7704a8338228c544174c28c0c800441d296d122b01c72a56b5f0ca03d023b088caaf4e,0x876172292122153e13c704dd94da41f814d20858951a2891345322e077e060883a00277025711dc0be040a04a0b3509770030c59211c1101ec1ea086782ded11f144db0d1,0x14f7a87a8c68760038413d41a19802741427023730b9e41bdd0733453fc059ccad031b46404101c120688a2324409a1216d4850409c840bb9435a0c3ac12aa41f020ea8859596faf92,0x2c23555b3d2da037b886de005accf3532cec8273c1125a5cf30473913c61124819d00cb7449b855b7440042a124ce640b3d0fc1d02e3407b0214bc39c2088b038fe099ac47685942d2,0x2d870897605eae10ba4670489ba410c70443e0b17a029a5146dedcd8415c903e0b03b242272c725b9363c0186225b840d7003cdd0607c23480913e057e35833618790a7f35ac6707a504c7153,0x3085618006f1036736812165ee5462658aef0968e32b630b414e5929a47216a1705f242b9c962a7115659d2a5fc51f4516c10c570db1006052f85911cf530d00efb0786819f1206f12,0xa9fb469c1ca398019b8cac0855e304d2dc81f5f0c1fa84ab741909c6060cd422c715e5325d198cd83c26e36d781a724642ec408f069c482497c2fd0c2d974be5c8ef1507a0c4771c4e3f509bf6f0bd394,0xa6371abf06a1cb724a8162890a5f3660e87e3f64bdd30d150a5982a61b57a86585a4f6a959231f688935dc38d8b675d9afdca27a05506839e4014850755b1128e06699488fa8de7a24ac5c4f80d8d8414,0x139de12bc138877441081ed25c6a2ae0b47e7dc2ec2853cb402e7ceebefb20970bcee3c5287c8b947413f27cd65286ca6ea42d3635a36250a416139b38e693d05ead4628982c13307658a2909a00ce1c7b2be43f6194f3a096,0x22d28a07c2051a64c8b08fa45ee2a98ce251d16720f46b4cb70d075ca506cd7c58ec999f86605ca2837ea985dec24410859cf2c3096fee27ad1cf884b12cf5643f23e244ec41d460a809095ac4fc172988120c7924bcc174e3ce90e457,0x2f508c6628091d74b502090076898405a7b4f39a705ee14808e3a56bbfb40075b01ceb28e069385cf9102edac8002ba00fe159d0dd450c82400525b4a315c8b3f87404bfcc99da3401a35cdafd5f014328ac53bc60e2b40830d00034b80107858,0x7a2fb81b68c825d2ec24f94c84b7d8c3595c5829c4bcf5c043426485d698819810c871dd183560a7893704f32ed5a979738eff45ae091add007aac68071fc03d883d4be8bc265530479ed4cc39dcbfa9f46ec0b4375e65661a485ecf71da0d358,0x460b141191e1129fcc0b7e5ac1eb24a3228050289bd81d5a2c662e762618f300b2c7820be0829ab04645bc217627b3093bf88306bdf5cac70c80e904ca7f4114e6a308d9d24a80511dc7c03755d82d6bd0b29cd8868e1bc146d308a569f0b810a1cc297d9,0x9eb77cbdaed03426f424ab5043d02610381cbd437430871a52c4882e7cd41caad5344d1994f5f03f45c0433cf9b965e4428aa93c5cbd8ed220fbfe4340e025c875e55143dc2aff787a37a5b85b58d6fd55c48b72d1687263165854a0eda724a18,0x7a8bee1b124d0581b68dcbe401c5dbc4ce7b138a0e408ac1c026c1265550ab051b173f304515ebdc81f8e4535fa658f0c20dce823a9dc75a4ac00090f1dec28e7a65984b8740d6e11c61f8093626313a75b1bd389c09115c3623017076407b8e8134e4459,0x11d6f6048692411fb4304873b81d92ac05a0cac49052102ce13c7fccbe2019910016a3c16a65a4385887173bab0261ef11dfe6ec3669bd742a55c62afa418ca0303c49e3283be203aa0900033c180ac6ce127635c040b1b9077b9c03e3770d7881436288943b2ab9a,0x137bb422747908fff3016925405e9fc9f8bcc31b86c040c338e9e972bd999908b3c9b0e05b5b0cc804fd0940a72019b94d284829778f12e13a7ec58eec1598d101b2d3684cadf34888dcb440e922b0cd145589f409531e0c9c4b4a246d6131f1bafcdc599,0x29b47c023454c27c4c40e0d9640b514f03df4c82ec919047c25ca80c35163098827646a10eb000d743f90319658131f683b5c82083516c0f7efbc1d9e06167b9ac1d0f5106d3ddc2ce9b122cf2dc464e087d4bb06b82f960a13252e32a3e57e18ac8bd58faecaf31a,0xfa47102314f601c3a4604c471c07318601727d412cf2a203d9ea80a49cd93c121905433ee0c049305ce2260cdfb8b022f6e60d4eaf575a947405e9b806bb144197de680cb307054781a08aee0e332e2500de6a00dea3337ff35c633ca9b4100c0d88b02430edb6069491c59b,0x271d4c03aacc0068c9c0072917404af0c4121badc18769ec019bf3011fe9a829b107c090d5b82f60fe429bac0c256b65402e72842f9b260ae0a0e8bb18fb00ec3c0c2a3810c3cf2cbc1f396a0596a09848047d40cf83846752f5168167287a555b46702c4840d91987de75da7584d45c,0x1baf680477d0c02d6a58017837c00b6bc827c0be4000d5680689a3437c9edc0c5b7800525134c3847f8111ab60212beac10cae18046f26429ec52ca5db97030950d014b2c9828e67541c8168870bd41c20ecfbca4fd9c8734bb60a4a0eb0296fa844ae45df38f40e40a03b383212825c],uV 12 [0x1c398219842242ee58030cd702503143bc540c,0x127acf95326c0efd59656b6090622f8e1c0e3f489a4a08f,0x255886589f540470ae28bb4d5edc9a5599693362d515e1050,0x2286d0a3f31b9f3967809a42f5259bfa07eccdfca34164addd551e92,0x31eddc0da137f24a9cc1c1242800d8a30fe184a452f2b00e021ff092,0x1569c62bcef9aae76702cfb3b4da07aa8e9e2cc6e447a497901be819c703d4,0x62d0b95e58911f0d21eeb21087ed8fda6d46e5b33b38701424613d1cc03a8de213f517,0xdf0d384e4b11355d8f98822a8558b0fa6c4c616c498d1411880182c640852d90bbe157,0x8224c048f3dcb50bd1e3a5d6d292443055cc617bf0ecccd426e498685b0616f1e5cc2cf18,0x1d8af01ae2550757d9b4a79fc6418a403f9a38261741b4f5a868d4b0c315ac0c3ad91328d3d9,0x5ddaba2545880d134c208048c1f78fe1e654b1de2262631c5839c51b76066d21ea76bebae459,0x9c82303cf25c207dcb23f9b78952f8402769d091d90c15c9e12fa11eb20d4a09ae962d01d0599a],uV 12 [0xca58fa18a3603584d7aab5010817ec08780400050029cf,0x3d0d396ed567bc3dfb01cd837950993a0475082d550bf0c79e1436d2,0xd191c81854486093eee829eac2cbb0c51c019e7ef93fa871ed8ff15d67a14,0xcc6e88fcb110c73e12306847c05103d91c59ee8a265300135db9ebccd25fe5e05fc057,0x1ae73c10a08c847b9078b7f76cfd8451e0f84a9bae1e02846625746351d43d62043f213d8,0x1d002608f62f01ea5026f00c867cb3c025e0e3021300804be28a6e93300c2b5df4b2b23fa5d9,0xc2275280515d4a0541d7b217c25d6db18b,0x182159c2d0394a0c1adbe24172bc4e5ab4774ca174ad95e46e51bf92,0x2558e3e36ec53cba0e3919a46c30f2ad2e06dd50840564e441c8c353879174a55,0xb3ea848c70dccc060c162890c74ba60b44e39d3a906404dcf10d6606cf9501f7a16,0x208d9c34ac181a94b96694bc06a9a82b02464432480ac7c42c715c90fcf8ea987c47e8f98,0x10881c0d5fd70ec0521252b2c1a19362fbc6d3b4b6b05474e95daf50829fa369ad3d46b9a959],uV 32 [0xc211461bbcb848ee48405f892489a7742e7a7e0ba63cd45312946c688229986342205985f0a8f0a0432bb7093d83b8b3329baeb0d,0xb688521c51c85134f6a810181042ab44016046d73560193046182cd817381ae411806444175c13b41d18134031b428a82a8031dc5ae419f00de85f04097415390,0x21a53470c366c313b8136a241781ad108d08aee109480099e556b0425701a4835331f604147403ac45b41029b0424e03ca48a470d75d17f20607478682742039d79c7e40e4a07fc52,0x2689c6ab6d42742660403940428c1d7d20e3035ee03e8c4b810f104260d1c1c057170199439643edac096b013ac31f70ad1029fb18af0041705bb0dcc302dfc26d8024a81dd710ae92,0x48b50b314014ce41a142690874a02ef9018c800cca2992f1741e2b399fd920aafa07f143320c627597e4f00572399acdcea066b10761c0e9c8538c285e31056210f8831e2175a35a7319480d3,0x51bb1941a49621904ce1abdcc978ec3fa41a2095531bd2eb51b1efc23a54541c44d36bb6a91c6cf1220e4aca6c39660bdf7ca67106f3d8181f871684cd3f59a3dcfd970a19eccc829caf287c3d115ce54,0xa2312860d5c10453e2e05d808caa86b52d1a20a60158802d29f09c2e103f8e2395eac78d6bb3732e0323f81d7500d95d1730ba513c8aa2a4a0c1735b8450342557ae691e8023c140f50357586d6355be09732109fe6707633e2109e97,0x5320220e6e20de9a28c18fd94351214bf7081d44af552275158bc373e6d5314151a74f534ca489d0d9af9f99e6195e3d7d1b3c103d2945b4b050d53c078cc00325a2a596a461c5eb9bc49b922301f08bc80fa31b54163b783909f4bd7,0x2365844e5df40d47505c09681529609b8244388ec0246c518d0bcd2281040bbac0063b050f0db120b69438c03df101b858078285951855d7343285905b8c143037446d181591d04850d4f48a5343827b8ca8b140192aa4b4bee889e3853454218,0xd7ee78d31f58017c71597e6c99234c902dd4f7077487c654a81ab4bd8944a3de748164751a8fc4a74e294bb221512e5204d761761b2c6b16f4ddf2e85fbfa2b3c87cfe4549a6228c8bd6c12bf1e3afec2a58d209a24bed38b06c6d31d8f42ab58,0xea5b43e1d8608773c8e0b5842814e23345ec02e9e8048617d3c9bfa561ceb0a9f23ad332887d4ca09a4fec15ce1a03b810057956d590d7333fe8d0d2a0d176bb5e6f1c4631cb29105964c376ae8c8ffda491da63b3b5843d32003df56f0e44f80ff424d9,0x22a8c102dec02551e837dccc292c36645b9702ef618066ce85300a081ff0d1126adaf0203c8db020001361102888222eec0b3ae38002b5a109bbe9756421a1b38d3275787992ebab52d151ea3a015f68cc1bfa621e9fde303bc34078eb469cb8cef26419,0x20f3c00359bc8060a92096016c00ee82124c228088f4207057f82e3dab33001f40fd9bd24c01c88bee0a07daca412dd911676114703afc11904387121d3333f4a4773b1304b34a4ab6e85639801ce96833407f6277acb3a30aafb1955e22827a7f18267e9d801ea1a,0x1eae2001f8960210cd038051c257ffc75b3a479f44585921b0e35046914605084883412c1b261bc72718dd7160e099e0ce6fc8df40fdea2875c56a11717fee4430007bacbc0f24226b504951e30355a633ad1a77de15a54e7b71f79c4d84169bec9225119,0x6e8eb81015d50016674060c65001fdee865861c1f9c1480335f101a283e8704ad401cc4423126790a9e1c81b55c76002fb8620fbf74ef484cbd1f82302fd3f42fac2d08b781d0cd835514b6a501f43aa0810f63888265e22f45de1614818f077e4a412ca43d4da8712282c9b,0x91245029690a00e61520c0b7bc093eee8a785c10eb20b800ec5f8206d5e02376b204067ca4dc8eac5426ff0286caf037466c39be6406a11f085a645e23270e435ce05c288c3591910634e976800ceb5b1af9d5b12a1cb30e71bc246544ccc72d0078a3d4f434ee0b2d02d41b,0xf4a7d0ee56d4a8242b01e4298df1ac26d1f88a4ba1bc4a9362e83948f1315aa5847425c62e424a02085e5a60b,0xccd1b280b9d0c5918b009fe50438adfc11d8b0860dac7fb9be6c7cf8256c45ec7ccd17683ca8a5c02920410c8ec4c8c4066823ddc0f443cca9000e58aa997d710,0xb2f61ea517cc0947d01ec5be604a6a313459b64c36995ca058502205b0b49a883f1ceb20cb9312432fbd4375c0bda01b29bfc832c8a2d07d280a700927638c80b470c9b91,0x66d31e0ec0e15113b42a8e1272c76b90b2bcba3f06570629b3fefc726a01b102e0156be4205703c88ecdf2d6b00fd6026ec82a62146cf3f015a9d29a12889489e8885d0037801f012,0x1594196a11213705150cf5a810f1a1489634f404d830ab8f04e2014d205805ab7f850cbc68980bd90e143c11daa47dcc1b548448818e542369c75af059342797e05a70850da0e4a0a3e02dce13,0x690ddca2580a3282bbd141121f170bc78329fcd0e50d031539c2fce98c58da07bf01b2c551688b50c8a3337c1e27738726f07a7709b0c205391667910c82424476754e9ec4dd1334aaeeb8953,0x282fe80514f841a99871c8d3fc4d6bf0657561bc7d87debe325cb392593aa5f59dcb64f0297aa7507b64057d80b0ac12d01795fc8c5708c098e514158192b19aa5ac7cc40708e611c5e4201dddcadc0c1850d85c95,0x1c8f676bb259753b227bc4b02aa06113c7e92e0a3a8cc6ddf030740af1434cb1943aa074193402aacc54317c61d3a92a17228bba3725914bacf1c3cb09eda71245e8518afa83f84a37068317299054f2d957c4933c28ebd96,0x1703af82679a10ac70c7dadd00b48cc0b1e79286db44cfc7c40ee882e7f907597a46230990270590fbac0838a6c6fef086bf78e5f9b000d08e8465b0426dab8199a6c317b9c6311cc27da686a5988dd86b4215efc1362b0591d4875793106adb18,0x1bdf006e89f10d0c2043bb5c59c0b60c984bab30be94ecac4b614fb075418ea05c5b1caa4398c7f4e0453b1101905483cb7698458638236e360a671da9d168bdf4004c3594b58fd2a251555345ea165b0c977cb2bf82480e03423d157,0x55c1d03b1e90158cdc2cc4f09152e6314dbcac72600762ac6e98044019844ddd78a7f5c8d24b25894c8865c3d60dd96c02dcc36f7178c0b015831adc16452450fcf0fa2109964b702aadd0cb35d38c80a80bf42913471c5f6ee047e654a0c5dd8,0x15557e179af00ddd0800ffe18373f3a56730e235271888f86c1ca89e445e79132aae93274c485ed0a2f9bea243d2e878f92934915a6a750212464b8cb7ec8730ffa88293d62dcc0b5a04c034061e7c877befd2cf3cb9b8c7b4a9a3a2a1d1bcfd09f1831d9,0x35810c045be90c95ae81bade00af5ac10eb492df05f00c25881aa48c44cb0400c36b0800b506d0d3435b88704266b02c6441502fb0781f9551aba0a20ee2547b8d26048c71b6ba7b2986a4bb2e82b4efafe244f6c02f746baa872d146853ab28441a02819,0x41cd07092109417b11c07e788c081f20060b9ec98fcfe003a6248492f82ce3a98067ed5395d158c3fa4e1df0788038b1a31e41e98114e442f24784f3d3537af45806d9ee02719a42127f6470a120a7661c1fa4c367b652810327bc94bee25d942c9287cc4a5bdd19a,0x1155d5065eac40696af034ebf40332521936300dee58c002ba84353169277f8e003144f251943c75e160598529800df3005ef73d896554c82c55808372c0a76ef872d35a1aa0fd4b16c5120c979cb3e49927faff925418929d129cd3a96064902fd885137db4fe05a,0x4fb4d8008d5300f3a4c00cff640221a18e89081034c06c063d51c5b24d703354d004b7f426dab8f0216097093adf9056090225cdc4831adb014a38bb25f9ef81a87ed4393d3c89e0fc5377074a2303e15a55309077a44d2725ec610fef747d68b7f5c3844416c4a32494a15b]]
private def certB_sec2 : List (List (List Nat)) := [uV 10 [0x3fe80ffa03fe82ade832b7404a67c8e404a432b7e5ad92,0x53a0053a0053a030c06c294f081d0ce56d881d0c294f0301ed4,0xefb143bec50efb140e67088b0bb383c3fc64a5383c3c8b0bb1002316,0x76a60aed4c15da98290960614e53fcb9bcc5f31bf2e6f314e53ef0c19d7,0xa3169ca3169ca3169cb4bfcdbf5f5029172ae1ef9c291729bf5f51b49d998,0x626ac5313562989ab1532f544df91652a52c16cf00b4a94b05df91654cc3aad9,0x403471c43a78000359433b400033b8d6520000f,0x226683659e99ff0000089991e5f80000797ee2668000012,0x479484fb04737b40000010cc911ab90000011ab8f433218000015,0x2975834c3ccbe546e8000002a7ff010f5c80000010f5cba9ffc20000017],uV 4 [0x148eb5ca1890f4d,0x2f137f8bcf2980b4a51,0x1a83b1d4f605f2fea8e694,0x227ba954e75a41b3d163a4c418],uV 16 [0x8381e458c2bc704dc1819a1c5982e488892eaad52d48ae00c,0x18c40b24467444008e51540422ac8600412c489815188044696425dc44ce81690,0x11ecc3435556551d148ba6c9166404d7155e449f608f1c3fe3149e93f760a2800b84671852,0xbbb9050a92522e3bf0c923dcaed80224092271410388097105e0081a5475786f7a072d8288593,0x3075b7750aa7b61001c6c7694024730ae4d224bfb6ec5a01baba2bc5a296b32d47567f0dadb53,0x572de12993c7c1fa05814495b131b8678ad156270f4060d962a9ed8bc4e100b58fad86e55e42cfd165038bc96,0x17dada54f8924c237088167e40c6134a1c1e2186d3602c1a74ba9b4071ae371edcc886da47e693fbc40d3cc292380a2436919,0x7a3ab84ba27d223d3c0c108744ee062f14a9a62b043992e0249f22905025461af02f8f32fa61ac3c8753b400a93614bfee599,0x14a06b0005c8c08f5cf608e994405c6248b23f9e095da5604bad387d6a8b0725e1e1a878ec05a429a12972782770f321b80c61c34cfdb,0x5f72250e2d25a05f53744298e59b98b7fd33f1eb0cadfea03452e817feaa063e86104cf3d80d4dba46030cf8c9585807a241a4284a51b],uV 4 [0xf112292052aea4e,0x2b0d5bd81257f599fd1,0x4164caaf565ded9aa0094,0x29bce942468665ee001954417],uV 2 [0xe3934c6531d5,0x5d2944b5e6d5],uV 12 [0x1740784001c27844ab961c172e2290f0212c20aab0c74f,0x82872b3cd6a3e8770940295428b209d8a29348304987f740cbba35fd93,0x5061642f1835337a923f42f5016ff8e32d3548f3306498aa47975a2bc9c1e195,0x630c1cda3f6c1960a5110c3127258a628d8c0d296915fce09a0f68154bc4abce4d587d358,0xe73a26150c5b57077196944d5902684c9f49a6c9d94841fa79121b9b5f7cc00518dbcc9d8f99,0x10346e032b1df12631c05ec0d2220d7ddd3dfe54fa464f89e2e6140a593653cfc154dfabb33f3c1a,0x42cc0cb83de0294c14ac5c551b940cc95ab0af4414ab07310,0x8be3171d27eaca33150a05833ac5a7f0dfa0c77cdf4729d0c56a137be68755,0xaf9309203791414af03f96bffba484e3272c1711d0e82103e5b84aa7a40e1c95,0x229d9f87536c6d4820c61700f7789eebc4e1eb6603d73082ed02897d9c31b6ac3456b57,0x811ad24ed5a72bd4abab904a54ee7bf85a51d782f12b672d2163bbb2948e31b032f8636e3259,0x1023b5a316fa18a05c604d27ff9df8d8cac86d00d84a913738e1039b6b1216b3956567cc20434eda]]
private def certB_hi_secLoc0 : List (List (List Nat)) := [uV 2 [0xe1f23fb90,0xd3cbbf958b96],uV 3 [0xede01a94ac0fe0000001b],uV 2 [0x6cff079dc7d5,0x39cac09d51]]
private def certB_hi_secLoc1 : List (List (List Nat)) := [uV 1 [0x9127d96],uV 2 [0x9556baaad2],uV 2 [0x4ec496041d3,0xe4fe000d0]]
private def certC_sec0p : List (List (List Nat)) := [uV 25 [0x7cc1a81f30f983502121b208486c82121b22320d986ee7891bb8d987d030c1d50c307d059846c5580d,0xa9101d00a900a9101d00eec21e00eec21e00eec21e11b5434100a1c98fc0a1c34113e1cc9533490c9513e1d57546885c8dd0,0x48f1c14ad923c72478e0a56c70cb105c81c32c4172070cb105c84890825c94582e0f26a160b825c94889b8122c88454048b0889baada8045c812e2d3,0x5b85231575b8516e148c55c07d78d43007d78d43007d78d43137c408a5c69803091c698008a5c10d715513b8581551010d7bfc415658a0b512,0x13720e275004dc8026e41c4ea00aa0e0433002a83810cc00aa0e0433019ee78cae340d4a04ecde035280cae3479bc06bcec020bf1af3b079bc00f70b4b9965218b15,0x6d74047f901b5d00dae808ff2014df4982330537d2608cc14df498233e91f6077f3443f80883eb10fe0077f3442f401d6806b2fc075a0042f408705b17e980269115,0x1db746398c0076dd00edba31cc60184f20622920613c8188a48184f20622920f3ee606c9104dc091622c313702406c91068d4e089840376fd622610068d4e00aa700e4b031f338d7,0x1858d2a0e321858d061634a838c8804ba0109ec804ba0109ec804ba0109ed202f42412f86979f3532506979f2412f89be2f11f6fd81c3311f6fc9be2f68840065d452a1ba16,0xc79b6623440c79b431e6d988d11278f34e2cc9278f34e2cc9278f34e2ccabffce2f1b3c00dec0f133400dec2f1b3c96503449e6d305df449e6c96503245fb218b1f9ba1956,0x3a480af0dd003a48003a480af0dd006df0c46a33c06df0c46a33c06df0c46a33d0eeedc06b54c3a9e10648acc3a9e1006b54c740f192dee9da28ee12dee9c740f18aac9a02fdfaadf31718,0xce2140932a03388506710a049950850d282447421434a0911d0850d2824474527b60c555816d1084d610c5b4420c5558033b7208441e218f6021107833b721c3b0b31db999407217,0xb6d3c022d9e802db4f005b69e0116cf4083f8a02877fa020fe280a1dfe8083f8a02877fa01da8b001e771c0c724c057eb7b031c93001e771c3849df825f1c51ce60de097c7143849df89fcd45057525110eb131b,0x47e8037f5d8011fa0008fd006febb033eb3c5a892a0cfacf16a24a833eb3c5a892a21777401a34d042738a35fe34109ce281a34d10147145faa97402b4617eaa5d01471527efff06581429d79cd9,0x89f400bc8aac0089f400089f400bc8aac02f5e7800662bc02f5e7800662bc02f5e7800662bc033b190020e6e005672ac0b820a005672ac020e6e03fd94903be591844a0cf03be59183fd94900ed12c8f9d630e08e4651c,0x14cbc3819910f406a9212b303b75825bb178880736c45578852c000004355404d38000004d3d0d5601b2a0380d00000380e06ca98000000000000013,0x94c2061a6c1383c8affc411a097ddcde860103d4850ad50370b2f5c000001207c6109c0000184280481f887864116f00000045bce1e1a00000000000000014,0x87149485c0dd8d0f5dacdae7cea9e847d086b8b4c30e0fe25615bcc0000011ebc242a40000090a9847af015860b724800002dc9145618c0000000000000014,0x1aec71fe6ee136a43ab37aa8940cc38e317943edb004169c5e656423d7000000726009690000000968fd9c97ec597e42305e000002305dd65f8e00000000000000015,0x38da30745b264fbbc1971313647c232c46ca214175d0510f6075129372580000000d143c0f4180000003d05f3450e8abae7098f2400000263ca2aeba4000000000000000016,0x5d0821044b00afa7c00533d602dcc3a55fc1e2420353a70430f1c0a372049d60800000004532008d01000000023404c114c6c0a5e101ba1600000006e856429782c0000000000000000018,0x118c9c44cc28f12a986708a42ddd6c1cdfa07005bc1ae36c3d567c03f85d5ab870000000195c9018ac5800000062b15c65722c91ccdc69ad5c000001a6b5824733900000000000000000018,0x51b21441ffb2208d606d03815ffdcc58afd10bbb0518b9ac89f162504342d810000000ba5e00ccb70000000ccb6e2e97740ef9b93a33e0000013a33e43be720000000000000000017,0x539ec81bf77c0609d856a3ac12a5001c54a0df7a6471a91c4712c4aaa9024d1a600000000aa01c08663c0000002199002a8088c73d002ab420000000aad06f1cf40c0000000000000000018,0x425810a18d480ade5d05936a8d7670c19c5c42d49f0180adc89a5b708ccb60a7c1970000000322c643948300000003948318c8b1a83268a84b39a30000004b39a58c9a29600000000000000000019,0x3fff103395340c36940b0d86844c6ec26c3ce2e7f29178eaf1092e506eedda2798cf00000004f07d04bdce60000004bdce613c1f2c672cb45352e30000005352e519cb2ce00000000000000000019],uV 11 [0x22b42116397cf6813f74b36907225210f8156009b8f,0x2b44ce61dc37c3080de8adde48a5dc3c7506252c1090e3574465f6d4,0x428a66757f57460aa000f94e0099f2d8b1925db166485380856813,0xd8dfefe30110b5704d42f0303ec5b5d035285059524052a540247c4340356,0x70660b3841741ca3c54e5f4a62081f3bb3ddb4ca4ee33523e47faf32585ad6,0x2801ad9a74b3a568c0e21877c4b53f43b75c3990917711855ee92281765bd6,0x1715d6b3e7600a2b988ecbbd8ef272354cc9f56200f4e6121bd921fa8e362f3d7,0x6dc1cc45569751e1f115d5c6b829230329d5ecd1c70a4ba7c82a8c6fde796,0x14029111fbac33dfb050b88d7ab23434a1b60dcd6c0b34887be210562860684d7d8,0x123285f7758719ab25822205c45f22bad9061b8c1505e39855796b159b9598d7,0x1a454f0c4ac4065470967a9149ae8c99b6405ea37c23a210a39d9424e6bb4a1f418],uV 37 [0x10f038102d466246ec0b6124c09301f04170da02ab1328c04299f40e3d4cfb40aac2dc1565ac031e0d07001c7bf0d3c4631a1c98f82a846a2c42fd0190df540000e,0x2c284d3e1a9c01ad85d20353605fb1d500093c03ce03ad1bea8510873320fc82771864ec3f180aff0732004240a600ad80a45952a0605a1c0804ce1166022d55bf32f2085090ae1e1fb44f44800011,0x13f9c808d11d6c103805931c8eb592b3222d683718c3a3d8e92fb390612e522c09097695ea283f3a0da1194c40188062b6edb259038e30cfc89ec602078037b41317026bd0c361b06c96279e1e28fd0ea0a9fa6a3be000013,0x57d808bb81551dc5383c945ed551e05d060b3e0049a4475e50d11345f080aa502b291cb2a9f7d52012750229ec8da002a030384a5197483c7846b00c59f38b7e5056cec9c79c20f3c72c80a4c30428606115e3de6c0ff304fbdc000014,0x479216ccdb262058fe15bdf1b261cae7507028c6b50caf2ecf45fe4d8b06e1780edbc8dbe6c4b802ffb49a854f0630775a0b57478b460475e455dd51b9ac435c44aa70e9ff09ed4c316cf1a2b0319c00749cf72204265d4bfd0000014,0xb35e821d503c6e013e2a86c3bc78dbe581b33cf1b836e50d628c4364c0f6561457c002596274776232b03bd5cb5bae58c560b1a6005ae80e346073f3010c018d2c42b9ca170f04b15615258825d47a6eeb196fd80501cbd2641bd3c459158000015,0x2113cefe5e9b1a3282d0060dbd363481a9fb30aa008e5fc0923cc44c433f6b91f734c7bc64d39bc110a0e4ff0d4e2e20a3822c4e02563c5d7a87ec9724e70195791d592637a874cc7183ef00416244eab71a180489c7946eae369fd888fb0000015,0x2d74e1290f6289d42092395358c513a62b15407b528e0f50a64881b0c924daeaae61c7b7c2158cc35dfdacea00175183b0308945581a970427965ee2c2355c8fbd8557f5601521243bf08eccc3c570b280004c0dab53392db26179213aed50000015,0x243af455ebb030a14e734e15a98c0c28600393c2b9a30a01f0e889c10d62c8e41f02bb34eb9cb1ec1fe6727e0af130163ac0047c06ca77161ff9ba7f31038b01759b3e31946f89b770d10a5ea80bc848480a23ae96452dbc5b2a9d683271265216fe6f0000016,0x185d801d60599a3db0e014615fa50cd1ee036a6612e29e1334d0a98ba0263874bbb6e382eac72eba07efd84f5e6e53e6c43f9c482afd42109dc24bfbd6f7dc0474c40a8770088fac9c794a9087804fcc05419d42ba4869204c00b4e655e53cda36582c57c1bb6d20000017,0xe98c82df9fc1776ec2ba7a04686cc1776f00a42fc44eb402003742dfb4c591cf84879c40490041a99e8888942aaae2c1d87101847f05c74101dd0c01e37349714103b57c474bbfc9ece8ce0da8833739c33b450164b6021a8706f78cc6b1a40ad66e4a84a3c0fcdb04f04540000018,0x8314a0775239893880a1c46a20ef4c49c38cf7a41d51103209ed25d7b86607d219fdc15d8c0daa7605e2913ad9b817bfc41fb4fa0724130f61845f4dabb905928b1948d1c485148c3ca85b0b58c01ad663b3e10260974a0d8b4437b4a481fcbe2f18450e42b28da0000017,0x2354219545fe5ac071c136013ad4b2d60406e1d73c9ce6069a60403211d85b303c2669ff0d1738cc0eafa492dc6e03562c67d558ddb3321b4161a1ae9050cf91af9835abbc2438b1b62b83c60570b2e125300706dfc4e7c08506ee42166ba225ed80679d440c23e0000017,0x14328c46ca91026eac3d461c5c26d1026eb074a360a3b61cd97d1c40ae7093213058c1203692506d4e580c16d43c723050c8b8a56b00691be44524dc2c500cdd90400ba3d43c4f150de2fd1e56acd2f0811b7fe88cd88029c3fec03a6c0d9cec4b6640d0d3f8086bc02a1aac0000018,0x24c6742ea02814e5600bfd150d384ac29cabe1311ae20dd0f81a43b43e28dc25726728477b031c39816872240370ca0899d83eca8c261e8e15769c064af90063af40f9370031cb00133a7892b390da2bbe1020dc19326787c9b501c96c89bc21b06dbf6173d4108ef1da0d3c6f21171c00000019,0x234ac1ab6a130ad5c20c85c2b439130ad6033b61ca1735001a96deec02c60871207a3100a380892f6a01325a05fbc0c1d7e3c89b0ed048750777d0c61cd21e9018c94fb507ad65d2a42a920d7ae4c7520e1c3ac1d07fc549a4c912818487ef52b9d65a70398228e18acc66c0000018,0x35e7403e40b629fea800c67781d1a8053fd4e235886279f208d2faacc8bae035516a01dd2b84a146c4d080a01f7ed04ebd307587cc0b804015de1807c5660e6da1241211a0dd7280dcf1ba212de8c414f82612332b70f18b542dc386aaee2939c18b4c98efe11d1a1568014bc1033d6500000019,0x1271c0635dc42a3a700f5898053b308547501acd5c1817678b0d92022b0662da8c7126aa018179ecbc7190278c6562df0001e7d3c38842424539021b0a0070c60919ef0e3bc1ef204acf846c3f42048c837408716d626166a8581da007c0526d0dfda789c7098942038139fe0310fb180000019,0x7390c06fdb81174e405bf8605b81ac22e9c60eecbc2571f181834ec22e81237a89044b2101259e4c5e977c2906e566914006e779c272a7614f31f12ed118f3bfc6615f7841780c14442e163b748f24f7826d06b2e466295631e892bcc5abbe5f01cf7a1495d3eddafd2349cbc8387d680000019,0x14e36002d99b0abcdbc1fc59411c8cf42af370023ef241b0edf029d68019883f0478a28b53fb805358d44c117b04f5690632c39085297810a1700ab3f84133e0a03bb6244aa3b40d2219c1a2e721670550122c80015eb6cf0dcbc1f25abc044a099bbc5a14a9e0f032c68c15723008cc5f0aff7690000001a,0x437a4867e81c4fb9d01f04341efbf84fb9ccbc9da5cf2b4c7eb0b0e6d2605c561c4ee9e0d8301181c800249c4cb70d720314793786609363ec0a75f0a3b61f328eb20d8a5ca4226f1af81079379ea313c3e55f4c2431a452758cb4f850ca674a29dc1d9c4bd0223500ab09040000018,0x1bd870043d37810b2d900565d402b5e7c08596d0120f300b292e00b196802e7b8c01156501001750238ffbcf6465b8447c902acdd9e03926dc11fca28376bcf00c7cf811d181cb22f120080b3a0b6ca2c0502ce42f979a07892e0036aa3e32f82b8991d0bbfb636705ec0b835f0856fd913b055cd9735a07f40000001b,0x1581bc00260880c10690024d57002107e40c1068c02441300c6940801c979c03dc25006e70401bb999807dc35c3c4464c0976b702f5191c004150c01c2dd0033b8dc0320fc0027e06c0c7624002dfaac0178b1048257ec40c70bc379663c507df4c45b98dc3f3cfbd5c9fc8098a3740785d7013c30ed8b4cb1fb87f79d40000001c],uV 10 [0x613ee2ecfc4afe112ae24b2f6a7cce2778e1aa883f5c65ed3,0x410dc8f3fd886606bb98821e4633e0d3e4a515227906e4dd3,0xa9009b37e1cddb0cd0cc36358147c1870629ea58dca32d1dc54,0x131eec66b9bc49e014db7c4682bc37c17c7503355b3c2a092fbaba8d6,0xd264501548193f3545ab7337dd2266455578b5851d57600dd64ae9397,0x575de09dbe316d56b9306f00425873769d42feb8210ebb5f71b9256f1d7,0x8d4a683dbedc8b5a2076b09482fe0052ddb12a72fc6307ff44a5f047c3518,0x944e9c107d4c07ea2e83ce0d0a83c08a0e95327f31119d1c26c140dcb0dd8,0x369e441804ecdf3ddcf078bcaabd5f0bb9883c4bd0417a92115832ead23d8,0x2f26f898c43073e37076da16162c341d4e5d8ae6fe680df417d5b7fcd3868d9],uV 6 [0x21dcf953b6dcb5b846f08d4704f0449f7d6,0x19c39b3fb13fb2893739aca48fdd4772916,0x630b983d36a07fafaeb4476c4eea15abda158,0x3340a2976cdab62eaadc0ace1c451d2d5,0x11bbdc72c68c2fc2e6e7dec4d477b2c7a16,0x22d3a670b3a09769bb4e5fb3d3f75565d917],uV 28 [0x57580da4051f34f3d1513856cac4cd80ec2c488625f244f82006eca9252f57120faa18ac1c33169a02da40df7c6318138c025b82814c30531515c69483adad2,0x33df8566ac5c3b00405c5172186b281c520468802b6d0f55b012fc02584448a9509c1cccd29c9fec3af700e1ac5f68408b80b605c9aed9661b1268485fbff20bfc1493c2e0414,0x5098864ee70c2258e73bc3af3c66cdd0c403a9b0fcba4001c19830999c7ccbc23d16fc7783e342458bbc3dd181909c1901883de5ca3dd6cf89b30c7ca1247100880da274457fdcdb3e15,0xf62430b99235e8c1bb1e10555fc8b980477285dcb0fccb49af632e48ba16d807f55639d50114b19355b05cbd6a00502583918b96d5a34f4f89f28fc14605a19ec00b749f4e1b8d753c15,0x28b120169330182022c22707864f0331970b7c6e1ddf70035101434a01318e6019d9c484a218924d42289727dec01582a06949508b3761044880b0f01febfb02157608f24c9dd480254701375be5707197,0x2c3401b290c1b2b30f03dc226701cc5bc888980bce6d87d673c9f41cf1743891cc153f6125d04f171c86f8acff27d307d419cd9c1df7cc8c11bf4d24cd907c38a8c25d3b87952dcf8d2f8b18d96,0x3fcda40f46c7847b3f56dc3558f7f610c105f27e8bd1306d438d22ca1a7fefdf90d6a2ba9a36d198089d5d4c2de091cf2004a3b411e39dbebb8ba977d45d54b4b4fdcd47cb6255caec9061b52d6,0x4daba8806ed49349100476fc7aea026fe93026360c0c20d02762ccbb860c257c34878518562b406045a8524888b7fdac210cc40c51d03579d0079d2c623df028f4acb9382c9ef574194fe99e29e0213ed04a56c58,0x32e79073d4bc1139f036261430e64048f8b04863c0274b843bec0018015450186030be9c9a29a44e6ab1b8830fd903d01e086ca74ee03098206766ec24225c92048006acf03a77605a3e6c0eed4c2298a04d5c058,0xe382021cc5185ac204f1101d1d833956f4bd24e18e0e03a938b76f0871a19e60c9160eee02c52cb37807cf8363ca53ade0037442d640ed5bbc02a53d043cc1c17f80223e18cd9d9f68db3bdd110bb7cd7,0x47004479dd886764680b4c906be61db5f9f0351340a938fc5777d21fc5e01fd1c261e0cc8bef8c3e431c3cb6f087c3041bb46c0dce302cd3d008883df0bb208b4f7c65f21f23ba34561940e3f5391a635277703d8,0x1e342c3a32000dcfe80f1660278bcc3a8250417dd0568ec8d1881c45b42ceb7710b721f01787d060f9544c0770aa0195fa6781eb5ff333611d2fafacb9444931fdaced7b7d2bc48cbd1ce21306e06e2d04f65c618,0x1a74301425b005ee0b00f48e00050470647a44260b8c219e0b02515b428116d026a37c1da16e0547a594f284dc69f18c3b396841e2b7b031bc9030d0de01ebd2c6728ab1b07569c7f45f29ba88042d18bfee2e90859a674aafb91a,0xd8e20016065c02903bc000261c015d7380adbdbc00d23ec019897000ab59c065bf6000ea48c015905401be16006833fc006c1c000f1bdc0d12e1005c213c15275dc038f0808f7380c96def0c524a33ce81be105d3e4a0b80176183344eb61d0afdc,0x2800dd7068629d8a0180c604a637c80828088006e1efc18b897c2e20ce4062801430f380834b51180431c037f136f37a03b950a70f,0x1cf00d1a52985025eb08c9784e6707a588cc0c34d9231bc10a713a380686a230f0174bc682f07586003eb122880195e412e89a833ddb8b25bc7d01c528c31566dca553,0x120b424e88b9d881db3c3b3702bdecaf5ec4ae84bb760f26359bb4159e5cc2ee9b67cdc7b83fb0401b59c0b3d810e6c12300e515c241800bb908d94c3a6601a37000020000494,0x1fc13079a6d7259001aab008d6815db54c2d0f132aa00d0171480f0635c01554908d7252d0570e925982553c3c6db0f74e42558b19026c1823401dcac3902803bac00c0cf1fde903496c1d65f16,0x236766eb251bbedc094920e5e5c58ba337bbe3a1dc833bf808c5c0d835a05e8cdd8309ddda32e9a38ec1044d2806a8d0aa2402b19cfe3002fd791318f13a3189ad1e55680479f1d013455,0x960ab350ceebb6c71275901abd32947205706f2125ec12bef1f13101774446c430541e31dcb00d5c24777ea1f753f207bd13712d348f50156300cf29060730034df053cc635eab824b1c1483496,0x3a7078a95b44290e22553ec9ce9d07db6807e8044c79a018b9b01fa2e051d8022778c3b8d50f03ec33c9f6e79b6c0347f02f6210081c8132abd6a045a234503dabcc6fde8dbac0244f34c1399bc57a8017,0x531fb95dccbb8a1be262bf84827195caf80d9b6e29ffbc16b64091afb1198c820f974031c01538d71f04828ab70c6cb741d173310cc28bc474405f708a0dcb2a4efe01d7dc8223daf4d6f2443dea22ec57,0x2b2b002af690de6e100a105c0a652c34822c36cdc81847f0391a4c23df1c7e43c4490c3c3a85fc2b08ed0e4bf25c66d0a47e7c8a524465a9b4dfcf0cb827d4317dc82bda4071d07c501420620eb04630dc9cf39d8,0xc125819020c75c11618ef7c26ad98de624058573864c3862b9c1d34fa2b5904342f9c9217a6b8fe83aa60d0648d8442c38419710a88821a881d349072b7d0b38ff405f5a0232ed3bfb986621ad7b6bcfd7,0x5947e066e03caf19f061aee0d53bac2955f45ee64067684046fc685f9ffc3834e8daa23cad82385ad0bd73ba9f3f361cabba4c0654706a222c0a3df055f8fc2db1003c0e6c35224c49ee20864a4c26f91c57257d8,0x5da1c803fc47f879c4d06f07904041e1b1077016d9e4b007c231cb0be347f4f0e1e05fd12686c1dedd44741c09f55c07896e88885304a8740dce4fb399d6c899de49bb4d5fe420cdeab2d5c2b8c95cbdd4ef46d8,0xb10fc00ecec01b161e007c19809fa1301993ac14e69708a3550059ff411d00701604bc177b99803d0f32228f5035d5281e17e6010f9ca028e6300a7dd80422d2820d738370ebe9256ed50512fc964571aa408b4ccb290f7191f2da,0x82ed5800010100fff36018febc0a1cdb001e36005c0ef020f5d8813120508a505004287ec23941682d1490131475a0c683a4377c8580c92fd8256e6701f15c60f242a482282c86fbba93a11b1e28387fc5a64d9c0ec5a14d5c7e959f8639b]]
private def certC_sec0m : List (List (List Nat)) := [uV 5 [0xb1db8ec76e3b1db8c000000000016,0x20a4d70def62e649074d0,0x13d020a43cf571f418802cafd3,0x62598aa10e98bd442146d576792d6,0x82762dc2ed62f80411898ffe560457],uV 4 [0xb2fa2a9477a4559e11,0x148ddf4d583fd98be4b53,0x224814457246c5d77d414,0x363cf34135ccddaaf09ddbd6],uV 6 [0xf29491451fafe88d91407ac0a772d3,0x15054cce606e64d360590842666023d48c17,0x4c39d01c32c877265459b2dc32254e8ace818,0x94f8448d7c7c66ce6eabb80202c4a0a23be18,0xa0fe9c109dfd0f7d5e72b6a3dcd39c005d2d8],uV 4 [0x4502f97669b70c0f,0x1ac862a090580f823063d4,0x23d002a4df8337c546a0c2257,0xaf129820004c9ae82fa6f135d9],uV 6 [0x117bc2b3918eff9e59187763da5d2,0x36d5521e39375f48d8d848604e238d14,0x15062e0cfe5f369a7074f791e0bc46e1bf2658,0x19a14bd3b8a24833bfccd,0x1836b9cb79ffc83f2bd98dccf04d2,0x106afda90a0d55fd7559a5c175594014],uV 10 [0x461eb62d58fae7d0116b450439a10294a2ff4b63c728cd840ef615,0x1032e020a9800606202e657c1d8e8c704c311503526b6b7c45675c2fd2f18,0x7865969e06ce47e4bf9d1d0383ed20b7728cf14639e16b038b02b603997,0x1d6994ad602c3b8fd09abe21862060d7328d541c92f8832c84ffda773ce58,0xb38651b2f70c12c4c9cdcfcc6163fc08fa57620e344939e51a8d14082f18,0x2b2f140af34dac0218ddd1b0e310aa225f1b85bd849b7d2,0x1ee4200a174172c703c0a08023339c18190f53e0247575cdc13cc5d6,0x23942e240f10cca5003977480c8a0144a9d59b25e0a00b106a8e9f2f717,0x8e9fdc98975c9ec04d4f0b7c9a96a4abdbbd39694ebccf1d1612a45f8a7d8,0xe05b30c93b80baf0f1d042b0f37cf4eebc8d5f879f120b5d8248ac967bdd8]]
private def certC_sec1 : List (List (List Nat)) := [uV 22 [0x84a42129084a41325515cb30eb04c954572cc3ac1325515cb30eb1892d2f1ed32842f1ed32846447132842f1eefe210c0312,0x31abef1abef1abec7c3a07a1d44385c7c3a07a1d44385c7c3a07a1d44385d690408c1ecb87688c1ecb87689fff0b87688c1ecae3ec0cd114,0x10abc0855e042af08943c2bff22311311287857fe4462262250f0affc88c44c68b8219831115118660c44544648887115118660c462c0e5648115,0x4189aa0c4d50626aed1597f7802a65f9da2b2fef0054cbf3b4565fde00a997efab7e879b2c03a9a1e6cb00ea6a2626003a9a1e6cb3e3ce07d0315,0x8f08023c2008f086c8a70aa1e00fb8e9b229c2a87803ee3a6c8a70aa1e00fb8ea2c74530520c10ecb30520c10ecb42ca7c10ecb30520c68bcb439bcd6,0x1ecd603d9ac07b358077e3734746c4e650c3bf1b9a3a362732861df8dcd1d1b1399438de0a8e06afc14454381abf0511511ef26014454381abf24b0f4588e5d7,0x1b390c1b390c1b390c405c406dd74c08fb40405c406dd74c08fb40405c406dd74c08fb40cb0e9c105250d8777c105250d8777e2df8e0d8777c1052506309000ebe318,0x12b25c12b25c12b25c12f45450202dd513b012f45450202dd513b012f45450202dd513b25023a080b53ce666ac80b53ce666ad34f25ce666ac80b53c2cc7bce1a63d8,0x2488d01244680922340a033b2d6815823d2b01406765ad02b047a560280cecb5a05608f4ac3585c594e6fec42f8f0539bfb10be3c1c019cc42f8f0539bfbb382581f56a319,0x7a81b01ea06c07a81b001ffe82e38da0b5a28c007ffa0b8e3682d68a3001ffe82e38da0b5a28c004a511bfb2dc970ea71bfb2dc970ea72f4ef5c970ea71bfb2dd659db7d927261a,0x2fb41f3821031534110c531147304288cf779c1862ecf8c8000031bc3c4055907e5400008438479c000000010,0x40f68a44e49900cba5070004611d01f60598318b409c22c21820a55400000120fc2313850a803448000002c06010cf00000000013,0x4289ef9361d0858fb07133f007a5de2de0a9010d537655a40f0a1126c000001945c161a93d8407b620000069e81b0db00000000013,0xa778c0fe512f288793c0508c8f77a89055dacedd0e0f42e33ab8c282d2a00000156f9000e949287d98d1c000033376988e2c00000000014,0x17bec86875d266cc363880a58ac0dec00684c742f4776fc9cbd6d7df76293670000017924c1c732333cc00d378000003f8305618c000000000015,0x75473256bdd537b657b032e581aec7b1166041849c0445999bfe5119a16527300000290c782c1a200d9b2c2f00000010943746b03000000000015,0x15958728021172a08112a201bda308c084bcb91135f50427483c08506345b0fb9240000011a290c72c74f2b411f4e8000000b0441c19b9c000000000016,0x4cf2465dfcb0ef9f80c388b14c0c24271683b26005f4d72ade3c269e51055384c16ef00000007faf4390c215789109f9e8000000c1e78aeeea00000000000017,0x613f80dc02067a0381005169e7b23a10bc0a69f35ba6c3ba6b00267540c68f9e9e5300000025426d7a8398442c410271a000003764040a1bb00000000000017,0x34637a37f950c336a02210c6ba4b63e57dc4a5943f6e402489265b619c99be3c3b5180000014b2260e5cf94abcb71046fe000001496719017bf0000000000017,0x131b9c0d80b80b35c82857ad93f7900f6ff81fa0e02b22cc8826b0116da2d1a97d2f2d4c000000f5fc6857da9cd8cd1c242c6c000000f80e203a5e9c0000000000018,0x12d61c163e3c5228c055c8805e89cc423b0c3a1abcebf28113f270375b6d1ad155a36ec4000000911c0f0fa5c16b3b72f959240000002c993db43ebc0000000000018],uV 12 [0x15db039977b0bf9636a21066b876cd2c41f16ed6364e,0x92078a4cff110603876a47ceb3cb01dcae81a2210c518650,0x2138722441ae82052fc05d590a070a5f41522c0a6204c8c1bd261f4493,0xa42b4557d834bc0922a25b365bd6406eebef2c1146e80b4090f799cb058d4,0x49d003a886bdf6405e18c916288ad52087688e083c0e5700d71f0f63b80d4c15,0x2e08e7073d4083d36244a441687929fefc075a4073ca879c4116be9c355f000a8dd6,0x257031a89b408aa0aeed8e93ef432b2ccf968c6cebd28b9bad3f1a0398737ca0b96,0x1c6ad81e2e21dc7c8d2ab2050e83112d730f08c626dca9d6cc7d9d8b8281a2c63745d7,0x61c318c43a80fd096be3519b4a4a063ea4b42e726d3a211c4ba191f7f6a716059f0617,0x109bbb04c9780dad1fe371bc0b7928de85fdc926e563a31a6cd285fed01600e32f426d7,0x304798499b9017b2b819f2e95caf3049491d9b7f51257a9090a430dd0105029cdaa9d68d8,0x4b6d03adde449394ca04bb9cb60001d9ff02928619cc069b5567d0318369372acacda118],uV 32 [0x5e601cf0b36027091e06f43368595c2a5801b200e26e92bd85cf308034246d99d083fc05ed439b0114612a42c03eb86d8a6d6453cd1327401510d29cf,0x5afed0ab03801e061e34e110c0e91907401dae3516a51e09d80907a03d80ab80af1c30b8133506fc034e0095827503ec98c1500d963b9b78d384c102fa021fa17973af9d1,0x1f9ffc44780b79e0ce504a3d92f8f0af7098200224c084947bf66591595c8a8bdb008f5c1c670803e3b4731893e73818167615fde452021a94005ca387b14270e3ca183718839eb26c8983d653,0x1bafe76df0c12946c6dc3c4140aabc429d4964fc1eab4321a1b4a802cc70186800f4080f84c25e88089f04c41c2a5ec6c6642aa9841c601673c166500cecc7e3b06ff9c185ac053f040a0015f646dd014,0xca1502802c732f422268655985de8cc6c60e5e24ad0905f32cd70b90c8fcb0c3c05d6c2a0686e4f81e6241d33072f3cf1e206e87c037f84a1f02939068410f7efcce1c494c900ec3e0945c3c3712d1154,0x2870002cb1c7b9ccb189c8874cd814cc6340a7cd8777e40de4c06cfe255219d9fc3916c37e0c79d582d0291d73844f8cbbd8896d2c3f7c8435f834b7cbe87c989890796038664e2a3fb8a9055cfdad0f14,0x2f684026356a67fd3e58864bec18558a4bb587020b23b083f11d859da0da40da6c31a906c2cc0bb984f3c0f84ccb13ed6f86c8e8c097dc84565c3bcc0992b8df2092afbc782a0e2d52fdd8c04c3c17d594,0x2ae20595ac206c51e0f94a577a454aa4e36b2265806c7b87bc2f1e7a71a362ce16162285855548a38dfc5eb80ac9b7284960bf38c201f05e1f30cc5f019ffc695e020e44103fe0063403d325076b1053718d09d15,0x68a46248c806ad203a0f452134f0a80501c6641bc1e0245100f0020931af50d81cbe92024910df776029aee96f5f9b6d560049a70db7c0518990c14601c6800a40c80da8c013b8ccd0f71cf57c3a4381112ec086fc0a8bad6,0x382b38284d529e838231c1a19b94d10c05ebb10e9d5db3c20e996c47cb600009c1d24b16821873b6c3c04a89dc78708a7c818c356485d1a530475f8112be3051d2412d941fe7406647009494c01ffd178f6c3b4134a11816,0x1c36ad03e89518515899ac343a0660e29e43376de12347422e578a549c04a5a03b3990d46b40a57540f745689a32c2202033b4a90649aa1e59d05635405ca4426729e050c380b23c27f4cb0c9e8637b9d019d4b06f65f1f9bd53c164d7,0x6737709ffa2406cf6530cd0b122f952aa31606c4126f0c5559c2d425307dd9e716e6a00d8e0eabb072de281d72fc23164495a734aff9c1295f07d85c1b55eb12c0124c729c29b93a5ae25bf1e902bcedc17f219a13cc028b18196eed7,0x413530170e5c2c45804158dc06d34c83512c4806ac2c26d09f346c1dc09c12a45c52e2687594088361e03802adf228d855faaa90e97c76e0b0027afc76a63cbe589c896fb0c7254033bd0846a9abe3ba2c058040ab98e102b11c1730a873f3458,0x18e2fc24834c357ed016cbac6650cc903610019b308fb8c441f86c1ec71c7ef08c8b7bd109122c91a7ca6b03c927f70d436a02d846e4d2586c382c8c49d30c0a60b1157a301ea75039a570a8298099448c7a75485bd5d1203b0c3cc94d2fee918,0xdde805420800b68103c678c269edc6fbfdcd0d00c156e1c63e0709b78c01b251c249c9cee056cc1f54c933f203c5b9158b40bc9ca7898bc802b68e4238b31c2d51ca3f5943c046c0616d4225bf12c1622f826e012a08c1e72300087a002a6358,0x31340055b22c25aad8136bbc1eda2cbe4088cd546019c34db6ff8c825ab41e736046a60c7d6f140ee67c52c7a238241018842c4a8070ac11ccd1adcddac5f027b2a01c04685dc4042f82d0dcb57dd4d420ecb9f1357aaced8dec38f3c91cc2ed8,0x818100172d7402ccec325cdc005f3c9b29d0e0941c5034bc1d4b1ce79080095efe424c8d8ad3acbfd228aa8701468f317cdaf3bf1ac59b39b0fe0e40346ddc37cb51a2fbac998a54308078b586f2ffb3b2030e4e48c79cf2824c456a555b13c18,0x17dfae01870b0583cb011308c0a2af430c8860fe700014acb852450a7f39f704285b8f64ead0fbb0010186206184b8b91eb06df4e05079e718c94d86765d0fb71ae516b2c80074183e12bc3852feb043fa26cbb930175802ef5a08ccf7c04f0980c597cd9,0xcf983039859c070bc801a86b80456f705332dc38e1f401ea2dc02928427c476815674400b98004b06531c9c26002981a086398964e1438f0cbdc01b59b07ff6ec3292291031d3c11d24b169edfc0e1e4d0b88d51c4697c25b309076fc7811a5e200953020ba7c2da,0xe3ecf00c313c0ba3a305124d002c6580303bec202a7400820d8419a98036e6e02339d7069062059e7940911750199cc02156304b5afeb2d5748c04ae6f0942c4858a60c0ffa7040ffdac1aa27a805093f3875dda14b18f1e4cae1dd39af064b9181f8cf8277035da,0xb16e002b6740076d4e006a8000010e806bd174007ae6e0303ba0385c7601ba33f002b7d8792752c10687b864a95c0337ac20ae22282fe2f31f74ecb090ef7601b576438127703edd0b1368d701ab1fd8b8b0f391d621742bcf9a1cd8b502561f9736e98c0b92aae73baae1b,0x29c17002a9d5c0199acc01a08d003c06700ca4a000a1a4100070854183847c0e572e803e955c2c4f3001110630038cf3002b66bc1527dec41f342411c0bec0e60670207b4801773ab80e60da07bc99dc2464b90251cb30704683cb5f79b442471b000689e0b98f7cc7ab9446659e571c],uV 12 [0x2c393088e5877cd97b9c0e232c88a655b38222f8d,0x60b067e10d7c09914080ddc922fc882db1c0cb8ab8b539d50,0x1284f8870cd5d609bdcfb70a96303170164a04836268ac134f3b4012,0xc860e7a572e4660b78ac05a6d21418d0d7c60b3c6271cccdf8019604195d4,0x2d348ee2fb46025789eef0827501c1dd453aa005eec7b8d03a75711648ab6fd95,0x1dc8fe5723782591b44eedd5d669e60e571bdb784ad7366e6f6844408e3c527d5,0x11562d1680ac06c5b143151769bd194e8dcaf7bdbde085cca03c419078cf308ec416,0x6a411045c64cfc88cdf68b6476f59c5a2e5ba81ea185418b81a5538cfeab79530d6,0x796060ddf0b1c21c15d41aeb81d18d53ad2442086e6e6c3e66b156ef7af28df262db97,0x1531581333f00938ff4a3cd18e1404c4e3fca8253a0fd8f2bf3347ef21d15e93f3cad7,0x69646c6c0d604bc2606c9e3c1e770425d5cc64fbd4bb28f03cba87bce33490abadedc7ed8,0x14a1880b26e407104512bebcc93cc9e0a518f2e146f8ff8b170961883d585b6fa98b0621bf99],uV 12 [0x143b06408bdbc0207c6500ea86028287ce0165c07c3026581ba11,0x2f45cdd374d46aa0871f018ab0c9e40538200f3f02b64c9b0b05fd201ad1d4,0x9732b175c7c1dfdc01c958198a004a250046aa03f232697b89f90cd8a77b5f68016,0x6058807717005f49700c3103d27581d71f4f580412e5c495dba0f8ad61336202e4f017,0x36ea8043e120819c23a86fd244d8a0b840b04d72e4d3c3a0028b243b0dc58e11ec557,0x12a2bc0b847c0c92715f8cf046d9f807c518d945302bc9e289e31e68f3bd7d4c1d91a6fd8,0x8b0383c7341c2d50b2e9cb6488417415ace4bc9680e,0x170a46547a0103b4163c4880f01a44023fa8dc25c55cacb1a1d1f6b08ad094,0x65e22526d07041d07db903917f6b457196d78b8c20216403356e2988c86c0dd5,0x1331b8f8747309f608a0862a2989d5891beb07014eca88c6464d338e022217015,0x318ac0a05230411aee94b3004020034ac0bcbd12033e0c28b10160a1b47524420eb8d7,0x4cf970f91811ad900772394263a595b85f6062b01eed527772e3b3f6dbfbad5feda4d7],uV 32 [0x10a9d9df22f58eb0bc013d707782e408df267b3dc0ac4cee914165a5654908e02ce730e020b81359dc773e8d9ec9858ebcf3a4548c5ddaa9636fcf5e4f,0x12ef830cdc99f415cad153a0e7400f4eaf7342b3917d4f724c1e11053ae113780ed110b542228267fc30fb0751c3a4a0421059770ee90841414d8c8559114300b5849d4c0b48064e52,0x88c6d199408146c7524c14fa07a99c20620708a48dc003c204677f11dfac598f0213ac239d06ec500f3c44a4e84d72004b9c308c4043707ab5022340e740c165b84c7a47fea425a720519005c6c0cec14,0x2160213a315061c0b1d4c2bd3c55c3c0233459d8073830200a47e714d2294103e0482900f63843620175d0a15ac26a88168b4341642365828ad0623788a6ec0448cdb9e4546cc44ab9358d017d24354494,0x29f402b8be037cb8d0ccc2f986196ae26b9e0633d00030e686931aeb58a4be17bb3019f7c0b9610a444c7994a3a10b0b3ca135b2d053cc1e9911ba3002119c4ffd0ce00b09408045cec59190596e1445c44c6dcd5,0x338c442a25c624b22b7b80f93bb08841c997fa52a4f4e858f4ed4d0c6f5b161ed0357c065685e5f93831add1bb3f5e2c1307935800265c49f24205a087424635f80cc1a1b0baafde2b6845063c2cbb36c3e58426b625212d6,0xa2af4080e600796d05be0a470c9f0a1f7613ad0c3cb908150c58507371adc144805609834d2a8aeb40636e3b032c667c1df20da0d7ef83e78403602e8ec3fd2816944ac7dc00bdf9d7130539b80072bcca8c6780351c015b740611dd7,0x36ad30543400091fcc705b1c443f30142c641ed63c29b460020b3ce4585054a6981f60ccbf052caca38888334c21e7905b3ac582082c2d22b8168d6442bf6831d5582a3b70fc02e40490d04dbe2e3383c067d45c04c3040a358c5e2c98d2946d8,0x8a9b190a16f006dfa6de290740e121b2a424f6982fee41c1b2a1785a82022404f21f07aee80704fd3dc1af650f9d6387e8fb2341c2dcc31166c5de57ba1a4a1a39766cc4e050c2b8c9a3b799b82ead394d8e1e1692c412690a5255617,0x3eeb185e5bf0137422c89211189a1b163720e4cc8bfff24abcf888a804362d00600b8aaa9e104a0799e91b649f10ff1f2a46c7c03ef0642857c316de20d86c2ef6c6be90f08289c9eba23d50f364477ecb8b82247c90105cea492d717,0x8c6106bfc101ea8645e759c4698cc7c8680404dd02fafcd5ea56cce7e0c54c19da232a0e7aa519f22a88fb3500f39901792c3a0455cd6a8c01e3d91e494847ea0210d112042926c2825695c6ad094dc11a995acfa8e8859c4f403325c0725f18,0xf0f600bf66e00af5383f145c15b33e1873f3054b2a018b9100dadb86cff8f0ab0188af2b9ca8fd8404f9ee06de3408d5ae06477e40b20970fa5cf8c5e5f88cfbd8b09b184fe4879db5cb43a8320247c3484de260ea0bacf73c5e416b29243376a8795719,0x7ab4c04cb990155590031bf00596a80c45b326c5b5013a8c038a02002216a00bdea0956bb4f84e5c06d08f03c7838096f50fd92ae0f3cf83e6ac496702e546266a22bf2d5a416daa7bf3c56d29e2c6fedbdfebf37dd7a1ec04a4611220182e6f9b091f19,0x163c4401e65a016c9b02a201c0ff3281aeb964c7f9881031683cc2de61570905336b0f9562976ca12bb8ff707b3ea8632066676d55a366f60f89cd1cd1bfc5cac4e4d64540139de167d2fc59a4569de2956492ee188747dae520864390c20b6712492e8d9,0x2085800a07ed008b6400134e4804c0d908b46a40300a560258bb034fd3982a3381013297048b67e006644f88565ca02a5dc227f6b7c20794012a493f05c18a603709f0514b9b042efbb04246e609851e4f816f784e390f0aa4c801cf81903d6006c557db0120c8da50b7bf1b,0x1337900161d50000e52c02170140019654097a2ac07a1de001fb5500439cc0002bdac0162a3c11f234c0c748700642c0c011074c0cb90900c3e51c0dffdd061ed93057073fc4f08800644ff2cdc72818422d3247f37a78bda8f4493f9ab0607457c5bf83591c777cda7124afb2043c1c,0xe5895a0e214712f013920f86002482581b58a68cb013342404602802ad28d91d07863dc4b30e005de8d73ea0c506a66934c3d534d,0xd3dd2da4489c9eacdf74e3a0a41432800768e000dbd080adcfd0e32c386c98b10501fc0c0c71c0cc2a646a20a401c898534cd0c3fd00b36159fcba3ccd1dcaad0,0xb7021dbc347882b9e1215a03e3a1b4ec918544f2c881c0a26fa49aac25760fbfd4905636704ac7a23377157b87535443b20290b1594231fc01aea1fcd437e2809f2823568785e1b5807a4a13,0x13531afd7f0ee066ae8c55de07343420d627fad237d8e9bc2d9ceda02d606403bab1313efda1c19cf0856f54d9662a68149800ad236a10496955de80b13b5213a648049b4261cd002ed60d16d3,0x14f2fe63314df4ad24725eb74024570067381f52ca15606e51d626b4ee960b67dcde010fd0d11b820ae845f06a836f6869f2c21c3c2b948248b80a0bc51a640ad801676c687b8781dcb692c096cc1513d4,0x13857c8ef1378fe78105a018de6c8d41412100a622c1825215f011dc259a2570e7ffedd53d2571aa3e9cc5a03deee7328711859ec0481801e7db0053a1ac7e0d48262c6e877c4618d4c490704ed97f29cafaeb9cd5,0x413d012b88007cd60ad33062d981b7800de5a0228580500891a669ca255e3159d5344a50a7fe11c8540f65cc2172d177a38c0fad28f61c2d4c802b38088c04234d40f284c2ba3b13bbfc19723c1bf7987927014ee10bb3456,0x3fd4c06e6b1fb39f9eeb6053fe5dbe803d0d60d559c97cce4837c38210e83bd452c58416ad1e2c7aad45180a18924717385229a650ad33e4d4ac08dd5a1665d30b0cf3165955e5c2f6804a52354a7830b603675d95,0x18143009912c3e70e2475a10000e98e105d46367e08af8c2f924040d300704a6494100e205225ca4007092603b7d07921bd48044168c3668897c6630a04045700efa4045690536e624d1fc04d9a835de642421e1751da1d8be88422d17,0xdf3a00f87401405e035af1843f20b8abd320766a46de07666b8ee3ac4909e443415d3c6902d4441c103707c526c450db6538216244c80f66e0864921823af8ad99e1d20d858ffb98c7b620910022c43cec51018e04343dc892f7c617,0xd739019b78c1fb01c03ca4c1330ccff87547134901422a89db5bc1be5f02c70b061412c18d30d23bd7014b8219d1afc731ae28c59c0eaeaa0419c1c7cfc6c41383027a8ac5b446008ea60a1aeb4cc1448fab6c0f2c7dc13ef882c7684636c158,0x2779881bef680955ec14d4b025cdcc8bde7155d7545b000c5ceabd1f81bc7be094ecc95cfded1c0db284aa9b043fe62ea477141ea0dca681106a2348452d9ca054756a530db28c883d90e0b1877fcbae589c839c2e55fc89aa70e743be051f8d8,0x39f5300bb6d825696c1587a02239104b911828ae200d32902c3f0c28dd30003400764b7428fa5006dba02a815018e39c5b42e00f55c0ff846ce1125d47577d31164d4fb90cc3cf1cf2769d868c4db5d7a68b8f4e9cc0861e2a2484cf8928f9418,0x36614611d1ef03ca4c037a2ac06902820d1b026a0a301e732c3b6e084a14ce072c3586f2f90903d588a68d405250391173c14f3975357e3811a323a0539e025f1283eff6f2810dbb1ad970000bc6313857de2aca1eeef0cdd3920000d2d17f7581acb8619,0x1bbab0179660062c3c005259008bf27174372c2c3cc9011031c3a9346075a6ec0179cf261263014403f22a636c0c499109510c04aee774d7a66c1d248706969b868c4bf10827607cdd1825422a0a97ddc2e7399d4d3fee1635d80993b5b5ebfac150ac48bc34b71a,0x1c7768044f53001374e009b9bc0384f20693d8f05fb66001d39fc4107f6046c6c4020584e44df2f82a789205445eb00ef1c62459c90480c380bc70bf0fae9100a3582c18a74587451992137c8e16efe7cf039300368abf19a4fd61bab03c348255c324fc82310fa69cd244db]]
private def certC_sec2 : List (List (List Nat)) := [uV 10 [0xa2300a2300a231297ac39d18a45a1d5a0ca45a039d1a7f09d4,0x265049328249941334f74001738baf80e85a62ebe000173934d0d5,0x1e79a03cf34079e680a94100ff5f005e196a79708178650ff5f0716ef17,0x2751499d452675149991bbe05b64b84b0f4f51bb84b0e05b642f6b616,0x1d0a663a14cc74299994ae7903e3d4734b93179651cd2e903e3d0600197,0x1646cf1646cf1646cf25ccf2b6f28c9bcebcf2e5141bcebcf6f28ca7fb3dd8,0x9486250fc0089000009bb213c2c00004f0b26ec7000012,0x3001e9b1ffe9c3cc00000a49cc7fac000001feaee92750000014,0x3a2bcb67f8ebce870000000ef3da0c0bb0000000c0bab3bcf6c0000017,0x4e47380e2ae018f8c000000012e8e2115eba000000115eba34ba38780000019],uV 4 [0x1b8c3c3fe0605e08f,0x17fb668c0b1fde18895c94,0x1f4e689d3c440b39ec65315,0x2f5773c3658b0bd1d3357a197],uV 16 [0x55803ac44f07cc48727190e8452c2e0095c65419d5f9f3a3ce6c8140e,0x3b5b01e184b8712f40b3325ec3c32eb3458075631847028f42ccccccc70b8bc5bfbdfff92,0x96391743b12d5026550038aafea72247e67f1d6fc0181b22991e1a2573f6a06f6f27f6e82bb93,0x190878df1fe72d7c6e5411009227a4c269d063040e067c99d2c12290672b05acac733607d63a03d654,0x678e078c785fc758b9d7d331d2e84dc6cd0680e830f486774724174a3835711d1cd49ad153b51410b36d5,0xdadb50fcd450f6b705c1f8cf68fff3276e0d06be6cb9b05bc0b8fc94f096eae358d84bca5a164cb21f6ca70bc3a97,0x84f37b782a8cc92664500e4c4060564124368116be3d3e56d8c280c5f0b560e39874ce2b95434cec36978f1fa4897,0x23194c675974e346702a4350319f10d350a5c880054be62cd40dfc1bc25c2aae4048375cd5672de4426a1ff4316914e18,0x18371c0baf3940c7cfa055ce84208e981ad08b0658fef013b31c5f490817a5360b635080598c638f092501bec605a5c411bfbdeda,0x4eae761e08df00533671fd9d9988707b9f413ec0ac8fb0874ae817edba149c15c43c67c031b45d52e06d174e55039c0730f885c9a],uV 4 [0x1441ca622c5e3ba8d0,0x292a47267f19967a500d3,0x259ad3786739e8d14d46115,0x152a660b77d898adf0800ee17],uV 2 [0xdcc27c437ed5,0x255e93c77054],uV 12 [0x1aee2369000b0b4e85760651f1e9b0b5553dc663090e0258d311,0xac284a8d3d79cf42f63dc45df7a7dec04b1f8a4d70560f60f31e0cbc0980df95,0x2aa9822953e197d5e7fa1dcf0042c759420f1b6016394c781508c38c306de188641917,0x574fc809fb7228c121e574c905bb10f6103d1bc9664458282043170176eb5e62cdcbd7,0x10db1042c78a598e29d1585bdcfdada6c8f2165e2e485dc7902581e43128052bb0e41ace18,0xee6bb055c40a45f0aa2da4261ebc8fb983a35501cc2c0317495a9dd7033fc04f58dde0e1de19,0x3b7e017930df5a0cfe811b20743831b4c03c4cf8ad8f5c4030cf1608d3,0x6ba64dffb1acf094a0fd27e02e20a43c7a0110084c03c256001b828a9f9d4,0x1945140597a51e13b4656acd5b009d482d0b37b2dfc7c1d6f729498d29a1310747d6,0xe2dca88e5123fd61882771819125c8eea8888b028e98ad5a063aa31b1735ce782ddfd7,0x49975c9922ecca4c4519d42d25430e76303e4da13e00e1317d64bd6c694f3ddb4b54d26d8,0xedfc745317d21e73ec257e0719ffa714f575e1cecbf9521b5008549823c0c544622e02541399]]
private def certC_lo_secLoc0 : List (List (List Nat)) := [uV 2 [0x3ab445c091,0x31e8587f80b681b],uV 3 [0x12816b90de000013],uV 2 [0x3a51f6d04d0d3db,0x105f3f926fad6]]
private def certC_lo_secLoc1 : List (List (List Nat)) := [uV 1 [0x49587b19],uV 2 [0x1bf5e9179af57],uV 2 [0x10e06125bca9d8,0x1bc2fe1350]]
private def certC_hi_secLoc0 : List (List (List Nat)) := [uV 2 [0x55666abe11,0x6b26d4e025f7b1c],uV 3 [0x31d7d3e4dbf0000016],uV 2 [0x709391f774fd7,0x176a9d170d2]]
private def certC_hi_secLoc1 : List (List (List Nat)) := [uV 1 [0x39163018],uV 2 [0x73c0a42c2d4],uV 2 [0x3e61b45bea55,0x56c3e101d1]]
private def certC_mid_secLoc0 : List (List (List Nat)) := [uV 2 [0x3efd612193797,0x71d50794913d9a],uV 3 [0x20605228786610000001a],uV 2 [0x106309a92918e5a,0x145e12ed8b05d8]]
private def certC_mid_secLoc1 : List (List (List Nat)) := [uV 1 [0x1f329617],uV 2 [0x27609b627183d9],uV 2 [0x1538922bdce63da,0x417f0f24e89d7]]
private def fullStruct (S : SectorSpec) : Prop := checkSectorStruct S ∧ witsOk canonMons S = true
private def runSectorStep (S : SectorSpec)
    (sqsList : List (List (List Nat))) (w0 w1 w2 : Int) (accP accN accBd : Nat) : Option (Nat × Nat × Nat) :=
  match prepSector S sqsList with
  | none => none
  | some entries =>
    let res := evalSectorLoop w0 w1 w2 entries accP accN accBd
    if Nat.blt res.2.2 B144 then some res else none
private lemma runSectorStep_sound (S : SectorSpec) (hstruct : fullStruct S)
    (s : Spin) (hs : ∀ v, ‖s v‖ = 1)
    (sqsList : List (List (List Nat))) (w0 w1 w2 : Int)
    (hw_loc : ¬ S.hasLoc → w1 = 0 ∧ w2 = 0)
    (hw_nn : 0 ≤ (w0 : ℝ) + (w1 : ℝ) * mag s + (w2 : ℝ) * (mag s) ^ 2)
    (accP accN accBd outP outN outBd : Nat)
    (hacc : PackBounded accP accN accBd)
    (hrun : runSectorStep S sqsList w0 w1 w2 accP accN accBd = some (outP, outN, outBd)) :
    PackBounded outP outN outBd ∧
    (evalPack canonMons s accP - evalPack canonMons s accN) ≤
      (evalPack canonMons s outP - evalPack canonMons s outN) := by
  unfold runSectorStep at hrun
  cases hprep : prepSector S sqsList with
  | none => simp [hprep] at hrun
  | some entries =>
    simp only [hprep] at hrun
    split_ifs at hrun with hlt
    · simp only [Option.some.injEq] at hrun
      simp only [Nat.blt_eq] at hlt
      have hres := prepSector_eval_sound canonMons S hstruct.1 hstruct.2 sqsList entries hprep s hs w0 w1 w2 hw_loc hw_nn accP accN accBd hacc hlt
      rw [hrun] at hres
      exact hres
private def checkTargetL1 (cUb cE cH sosP sosN sosBd : Nat) : Bool :=
  let tbd := max (max cUb cE) cH + sosBd
  let tp := cUb * powB144 0 + cE * powB144 4 + cE * powB144 7 + sosN
  let tn := cH * powB144 1 + sosP
  let s0p := slot B144 tp 0
  let s0n := slot B144 tn 0
  Nat.blt tbd B144 && Nat.ble s0n s0p && Nat.ble (unpackL1 11 (tp / B144) (tn / B144)) (s0p - s0n)
private lemma checkTargetL1_sound (s : Spin) (hs : ∀ v, ‖s v‖ = 1)
    (hVal ubVal : ℝ) (scale cUb cE cH : Nat)
    (hScale_pos : 0 < scale)
    (hcUb : (cUb : ℝ) = -ubVal * (scale : ℝ))
    (hcE  : (cE : ℝ) = 30 * (scale : ℝ))
    (hcH  : (cH : ℝ) = 12 * hVal * (scale : ℝ))
    (sosP sosN sosBd : Nat)
    (hsos_pb : PackBounded sosP sosN sosBd)
    (hsos_nn : 0 ≤ evalPack canonMons s sosP - evalPack canonMons s sosN)
    (hchk : checkTargetL1 cUb cE cH sosP sosN sosBd = true) :
    ubVal ≤ energy hVal s := by
  unfold checkTargetL1 at hchk
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hchk
  exact target_pack_sound canonMons canonMons_0 canonMons_1 canonMons_4 canonMons_7 s hs
    hVal ubVal scale cUb cE cH hScale_pos hcUb hcE hcH sosP sosN sosBd hsos_pb hsos_nn
    hchk.1.1 hchk.1.2 hchk.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem A_sec0pSpec : ckA sec0pSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem B_sec0pSpec : ckB sec0pSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem C_sec0pSpec : ckC sec0pSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem D_sec0pSpec : ckD sec0pSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem E_sec0pSpec : ckE sec0pSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F1_sec0pSpec : (sec0pSpec.chans.take 3).all (checkChanMeta sec0pSpec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F2_sec0pSpec : (sec0pSpec.chans.drop 3).all (checkChanMeta sec0pSpec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem W_sec0pSpec : witsOk canonMons sec0pSpec = true := by decide +kernel
private theorem struct_sec0pSpec : fullStruct sec0pSpec :=
  ⟨struct_mk _ A_sec0pSpec B_sec0pSpec C_sec0pSpec D_sec0pSpec E_sec0pSpec F1_sec0pSpec F2_sec0pSpec, W_sec0pSpec⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem A_sec0mSpec : ckA sec0mSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem B_sec0mSpec : ckB sec0mSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem C_sec0mSpec : ckC sec0mSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem D_sec0mSpec : ckD sec0mSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem E_sec0mSpec : ckE sec0mSpec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F1_sec0mSpec : (sec0mSpec.chans.take 3).all (checkChanMeta sec0mSpec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F2_sec0mSpec : (sec0mSpec.chans.drop 3).all (checkChanMeta sec0mSpec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem W_sec0mSpec : witsOk canonMons sec0mSpec = true := by decide +kernel
private theorem struct_sec0mSpec : fullStruct sec0mSpec :=
  ⟨struct_mk _ A_sec0mSpec B_sec0mSpec C_sec0mSpec D_sec0mSpec E_sec0mSpec F1_sec0mSpec F2_sec0mSpec, W_sec0mSpec⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem A_sec1Spec : ckA sec1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem B_sec1Spec : ckB sec1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem C_sec1Spec : ckC sec1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem D_sec1Spec : ckD sec1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem E_sec1Spec : ckE sec1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F1_sec1Spec : (sec1Spec.chans.take 3).all (checkChanMeta sec1Spec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F2_sec1Spec : (sec1Spec.chans.drop 3).all (checkChanMeta sec1Spec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem W_sec1Spec : witsOk canonMons sec1Spec = true := by decide +kernel
private theorem struct_sec1Spec : fullStruct sec1Spec :=
  ⟨struct_mk _ A_sec1Spec B_sec1Spec C_sec1Spec D_sec1Spec E_sec1Spec F1_sec1Spec F2_sec1Spec, W_sec1Spec⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem A_sec2Spec : ckA sec2Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem B_sec2Spec : ckB sec2Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem C_sec2Spec : ckC sec2Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem D_sec2Spec : ckD sec2Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem E_sec2Spec : ckE sec2Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F1_sec2Spec : (sec2Spec.chans.take 3).all (checkChanMeta sec2Spec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F2_sec2Spec : (sec2Spec.chans.drop 3).all (checkChanMeta sec2Spec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem W_sec2Spec : witsOk canonMons sec2Spec = true := by decide +kernel
private theorem struct_sec2Spec : fullStruct sec2Spec :=
  ⟨struct_mk _ A_sec2Spec B_sec2Spec C_sec2Spec D_sec2Spec E_sec2Spec F1_sec2Spec F2_sec2Spec, W_sec2Spec⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem A_secLoc0Spec : ckA secLoc0Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem B_secLoc0Spec : ckB secLoc0Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem C_secLoc0Spec : ckC secLoc0Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem D_secLoc0Spec : ckD secLoc0Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem E_secLoc0Spec : ckE secLoc0Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F1_secLoc0Spec : (secLoc0Spec.chans.take 3).all (checkChanMeta secLoc0Spec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F2_secLoc0Spec : (secLoc0Spec.chans.drop 3).all (checkChanMeta secLoc0Spec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem W_secLoc0Spec : witsOk canonMons secLoc0Spec = true := by decide +kernel
private theorem struct_secLoc0Spec : fullStruct secLoc0Spec :=
  ⟨struct_mk _ A_secLoc0Spec B_secLoc0Spec C_secLoc0Spec D_secLoc0Spec E_secLoc0Spec F1_secLoc0Spec F2_secLoc0Spec, W_secLoc0Spec⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem A_secLoc1Spec : ckA secLoc1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem B_secLoc1Spec : ckB secLoc1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem C_secLoc1Spec : ckC secLoc1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem D_secLoc1Spec : ckD secLoc1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem E_secLoc1Spec : ckE secLoc1Spec = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F1_secLoc1Spec : (secLoc1Spec.chans.take 3).all (checkChanMeta secLoc1Spec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem F2_secLoc1Spec : (secLoc1Spec.chans.drop 3).all (checkChanMeta secLoc1Spec) = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem W_secLoc1Spec : witsOk canonMons secLoc1Spec = true := by decide +kernel
private theorem struct_secLoc1Spec : fullStruct secLoc1Spec :=
  ⟨struct_mk _ A_secLoc1Spec B_secLoc1Spec C_secLoc1Spec D_secLoc1Spec E_secLoc1Spec F1_secLoc1Spec F2_secLoc1Spec, W_secLoc1Spec⟩
private def runMainSectors
    (s0p s0m s1 s2 : List (List (List Nat))) : Option (Nat × Nat × Nat) :=
  match runSectorStep sec0pSpec s0p 1 0 0 0 0 0 with
  | none => none
  | some (p1, n1, b1) =>
  match runSectorStep sec0mSpec s0m 1 0 0 p1 n1 b1 with
  | none => none
  | some (p2, n2, b2) =>
  match runSectorStep sec1Spec s1 1 0 0 p2 n2 b2 with
  | none => none
  | some (p3, n3, b3) =>
  match runSectorStep sec2Spec s2 1 0 0 p3 n3 b3 with
  | none => none
  | some (p4, n4, b4) =>
  if Nat.blt (DM * b4) B144 then some (DM * p4, DM * n4, DM * b4) else none
private lemma runMainSectors_sound
    (s : Spin) (hs : ∀ v, ‖s v‖ = 1)
    (s0p s0m s1 s2 : List (List (List Nat))) (p n bd : Nat)
    (hrun : runMainSectors s0p s0m s1 s2 = some (p, n, bd)) :
    PackBounded p n bd ∧ 0 ≤ evalPack canonMons s p - evalPack canonMons s n := by
  unfold runMainSectors at hrun
  cases r1 : runSectorStep sec0pSpec s0p 1 0 0 0 0 0 with
  | none => simp [r1] at hrun
  | some v1 =>
  rcases v1 with ⟨p1, n1, b1⟩; simp only [r1] at hrun
  cases r2 : runSectorStep sec0mSpec s0m 1 0 0 p1 n1 b1 with
  | none => simp [r2] at hrun
  | some v2 =>
  rcases v2 with ⟨p2, n2, b2⟩; simp only [r2] at hrun
  cases r3 : runSectorStep sec1Spec s1 1 0 0 p2 n2 b2 with
  | none => simp [r3] at hrun
  | some v3 =>
  rcases v3 with ⟨p3, n3, b3⟩; simp only [r3] at hrun
  cases r4 : runSectorStep sec2Spec s2 1 0 0 p3 n3 b3 with
  | none => simp [r4] at hrun
  | some v4 =>
  rcases v4 with ⟨p4, n4, b4⟩; simp only [r4] at hrun
  split_ifs at hrun with hDM
  · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    simp only [Nat.blt_eq] at hDM
    have hw1 : (0 : ℝ) ≤ (1 : Int) + (0 : Int) * mag s + (0 : Int) * (mag s) ^ 2 := by norm_num
    obtain ⟨pb1, e1_le⟩ := runSectorStep_sound sec0pSpec struct_sec0pSpec s hs _ 1 0 0 (fun _ => ⟨rfl, rfl⟩) hw1 _ _ _ _ _ _ packBounded_zero r1
    obtain ⟨pb2, e2_le⟩ := runSectorStep_sound sec0mSpec struct_sec0mSpec s hs _ 1 0 0 (fun _ => ⟨rfl, rfl⟩) hw1 _ _ _ _ _ _ pb1 r2
    obtain ⟨pb3, e3_le⟩ := runSectorStep_sound sec1Spec struct_sec1Spec s hs _ 1 0 0 (fun _ => ⟨rfl, rfl⟩) hw1 _ _ _ _ _ _ pb2 r3
    obtain ⟨pb4, e4_le⟩ := runSectorStep_sound sec2Spec struct_sec2Spec s hs _ 1 0 0 (fun _ => ⟨rfl, rfl⟩) hw1 _ _ _ _ _ _ pb3 r4
    obtain ⟨pbDM, eDM_eq⟩ := packBounded_mul canonMons s pb4 hDM
    have hnn4 : 0 ≤ evalPack canonMons s p4 - evalPack canonMons s n4 := by
      rw [evalPack_zero, sub_zero] at e1_le; linarith
    exact ⟨pbDM, by rw [eDM_eq]; exact mul_nonneg (Nat.cast_nonneg DM) hnn4⟩
private def verifyCertA (c0 c1 c2 c3 c4 c5 : List (List (List Nat))) : Bool :=
  match runMainSectors c0 c1 c2 c3 with
  | none => false
  | some (p4, n4, b4) =>
  match runSectorStep secLoc0Spec c4 (-50500000) 10000000 0 p4 n4 b4 with
  | none => false
  | some (p5, n5, b5) =>
  match runSectorStep secLoc1Spec c5 (-50500000) 10000000 0 p5 n5 b5 with
  | none => false
  | some (p6, n6, b6) =>
    checkTargetL1 6020326470000000000000000000 9000000000000000000000000000 10576800000000000000000000000 p6 n6 b6
private def verifyCertB (c0 c1 c2 c3 c4 c5 : List (List (List Nat))) : Bool :=
  match runMainSectors c0 c1 c2 c3 with
  | none => false
  | some (p4, n4, b4) =>
  match runSectorStep secLoc0Spec c4 48000000 (-10000000) 0 p4 n4 b4 with
  | none => false
  | some (p5, n5, b5) =>
  match runSectorStep secLoc1Spec c5 48000000 (-10000000) 0 p5 n5 b5 with
  | none => false
  | some (p6, n6, b6) =>
    checkTargetL1 60218508000000000000000000 90000000000000000000000000 105804000000000000000000000 p6 n6 b6
private def verifyCertC (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : List (List (List Nat))) : Bool :=
  match runMainSectors c0 c1 c2 c3 with
  | none => false
  | some (p4, n4, b4) =>
  match runSectorStep secLoc0Spec c4 (-48000000) 10000000 0 p4 n4 b4 with
  | none => false
  | some (p5, n5, b5) =>
  match runSectorStep secLoc1Spec c5 (-48000000) 10000000 0 p5 n5 b5 with
  | none => false
  | some (p6, n6, b6) =>
  match runSectorStep secLoc0Spec c6 50500000 (-10000000) 0 p6 n6 b6 with
  | none => false
  | some (p7, n7, b7) =>
  match runSectorStep secLoc1Spec c7 50500000 (-10000000) 0 p7 n7 b7 with
  | none => false
  | some (p8, n8, b8) =>
  match runSectorStep secLoc0Spec c8 (-242400000) 98500000 (-10000000) p8 n8 b8 with
  | none => false
  | some (p9, n9, b9) =>
  match runSectorStep secLoc1Spec c9 (-242400000) 98500000 (-10000000) p9 n9 b9 with
  | none => false
  | some (p10, n10, b10) =>
    checkTargetL1 15051060150000000000000000 22500000000000000000000000 26442621000000000000000000 p10 n10 b10
private lemma verifyCertA_sound (c0 c1 c2 c3 c4 c5 : List (List (List Nat)))
    (hchk : verifyCertA c0 c1 c2 c3 c4 c5 = true) :
    ∀ s : Spin, (∀ v, ‖s v‖ = 1) → (505 / 100 : ℝ) ≤ mag s →
      (-200677549 / 10000000 : ℝ) ≤ energy (2938 / 1000 : ℝ) s := by
  intro s hs hM; unfold verifyCertA at hchk
  cases rm : runMainSectors c0 c1 c2 c3 with
  | none => simp [rm] at hchk
  | some v4 =>
  rcases v4 with ⟨p4, n4, b4⟩; simp only [rm] at hchk
  cases r5 : runSectorStep secLoc0Spec c4 (-50500000) 10000000 0 p4 n4 b4 with
  | none => simp [r5] at hchk
  | some v5 =>
  rcases v5 with ⟨p5, n5, b5⟩; simp only [r5] at hchk
  cases r6 : runSectorStep secLoc1Spec c5 (-50500000) 10000000 0 p5 n5 b5 with
  | none => simp [r6] at hchk
  | some v6 =>
  rcases v6 with ⟨p6, n6, b6⟩; simp only [r6] at hchk
  have hwLo : (0 : ℝ) ≤ ((-50500000 : Int) : ℝ) + ((10000000 : Int) : ℝ) * mag s + ((0 : Int) : ℝ) * (mag s) ^ 2 := by
    push_cast; linarith
  obtain ⟨pb4, hnn4⟩ := runMainSectors_sound s hs _ _ _ _ _ _ _ rm
  obtain ⟨pb5, e5_le⟩ := runSectorStep_sound secLoc0Spec struct_secLoc0Spec s hs _ (-50500000) 10000000 0 (fun h => absurd rfl h) hwLo _ _ _ _ _ _ pb4 r5
  obtain ⟨pb6, e6_le⟩ := runSectorStep_sound secLoc1Spec struct_secLoc1Spec s hs _ (-50500000) 10000000 0 (fun h => absurd rfl h) hwLo _ _ _ _ _ _ pb5 r6
  exact checkTargetL1_sound s hs (2938 / 1000 : ℝ) (-200677549 / 10000000 : ℝ)
    300000000000000000000000000 6020326470000000000000000000 9000000000000000000000000000 10576800000000000000000000000 (by decide) (by norm_num) (by norm_num) (by norm_num)
    p6 n6 b6 pb6 (by linarith) hchk
private lemma verifyCertB_sound (c0 c1 c2 c3 c4 c5 : List (List (List Nat)))
    (hchk : verifyCertB c0 c1 c2 c3 c4 c5 = true) :
    ∀ s : Spin, (∀ v, ‖s v‖ = 1) → mag s ≤ (48 / 10 : ℝ) →
      (-20072836 / 1000000 : ℝ) ≤ energy (2939 / 1000 : ℝ) s := by
  intro s hs hM; unfold verifyCertB at hchk
  cases rm : runMainSectors c0 c1 c2 c3 with
  | none => simp [rm] at hchk
  | some v4 =>
  rcases v4 with ⟨p4, n4, b4⟩; simp only [rm] at hchk
  cases r5 : runSectorStep secLoc0Spec c4 48000000 (-10000000) 0 p4 n4 b4 with
  | none => simp [r5] at hchk
  | some v5 =>
  rcases v5 with ⟨p5, n5, b5⟩; simp only [r5] at hchk
  cases r6 : runSectorStep secLoc1Spec c5 48000000 (-10000000) 0 p5 n5 b5 with
  | none => simp [r6] at hchk
  | some v6 =>
  rcases v6 with ⟨p6, n6, b6⟩; simp only [r6] at hchk
  have hwHi : (0 : ℝ) ≤ ((48000000 : Int) : ℝ) + ((-10000000 : Int) : ℝ) * mag s + ((0 : Int) : ℝ) * (mag s) ^ 2 := by
    push_cast; linarith
  obtain ⟨pb4, hnn4⟩ := runMainSectors_sound s hs _ _ _ _ _ _ _ rm
  obtain ⟨pb5, e5_le⟩ := runSectorStep_sound secLoc0Spec struct_secLoc0Spec s hs _ 48000000 (-10000000) 0 (fun h => absurd rfl h) hwHi _ _ _ _ _ _ pb4 r5
  obtain ⟨pb6, e6_le⟩ := runSectorStep_sound secLoc1Spec struct_secLoc1Spec s hs _ 48000000 (-10000000) 0 (fun h => absurd rfl h) hwHi _ _ _ _ _ _ pb5 r6
  exact checkTargetL1_sound s hs (2939 / 1000 : ℝ) (-20072836 / 1000000 : ℝ)
    3000000000000000000000000 60218508000000000000000000 90000000000000000000000000 105804000000000000000000000 (by decide) (by norm_num) (by norm_num) (by norm_num)
    p6 n6 b6 pb6 (by linarith) hchk
private lemma verifyCertC_sound (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : List (List (List Nat)))
    (hchk : verifyCertC c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 = true) :
    ∀ s : Spin, (∀ v, ‖s v‖ = 1) → (48 / 10 : ℝ) ≤ mag s → mag s ≤ (505 / 100 : ℝ) →
      (-200680802 / 10000000 : ℝ) ≤ energy (2938069 / 1000000 : ℝ) s := by
  intro s hs hMlo hMhi; unfold verifyCertC at hchk
  cases rm : runMainSectors c0 c1 c2 c3 with
  | none => simp [rm] at hchk
  | some v4 =>
  rcases v4 with ⟨p4, n4, b4⟩; simp only [rm] at hchk
  cases r5 : runSectorStep secLoc0Spec c4 (-48000000) 10000000 0 p4 n4 b4 with
  | none => simp [r5] at hchk
  | some v5 =>
  rcases v5 with ⟨p5, n5, b5⟩; simp only [r5] at hchk
  cases r6 : runSectorStep secLoc1Spec c5 (-48000000) 10000000 0 p5 n5 b5 with
  | none => simp [r6] at hchk
  | some v6 =>
  rcases v6 with ⟨p6, n6, b6⟩; simp only [r6] at hchk
  cases r7 : runSectorStep secLoc0Spec c6 50500000 (-10000000) 0 p6 n6 b6 with
  | none => simp [r7] at hchk
  | some v7 =>
  rcases v7 with ⟨p7, n7, b7⟩; simp only [r7] at hchk
  cases r8 : runSectorStep secLoc1Spec c7 50500000 (-10000000) 0 p7 n7 b7 with
  | none => simp [r8] at hchk
  | some v8 =>
  rcases v8 with ⟨p8, n8, b8⟩; simp only [r8] at hchk
  cases r9 : runSectorStep secLoc0Spec c8 (-242400000) 98500000 (-10000000) p8 n8 b8 with
  | none => simp [r9] at hchk
  | some v9 =>
  rcases v9 with ⟨p9, n9, b9⟩; simp only [r9] at hchk
  cases r10 : runSectorStep secLoc1Spec c9 (-242400000) 98500000 (-10000000) p9 n9 b9 with
  | none => simp [r10] at hchk
  | some v10 =>
  rcases v10 with ⟨p10, n10, b10⟩; simp only [r10] at hchk
  have hwLo : (0 : ℝ) ≤ ((-48000000 : Int) : ℝ) + ((10000000 : Int) : ℝ) * mag s + ((0 : Int) : ℝ) * (mag s) ^ 2 := by
    push_cast; linarith
  have hwHi : (0 : ℝ) ≤ ((50500000 : Int) : ℝ) + ((-10000000 : Int) : ℝ) * mag s + ((0 : Int) : ℝ) * (mag s) ^ 2 := by
    push_cast; linarith
  have hwMid : (0 : ℝ) ≤ ((-242400000 : Int) : ℝ) + ((98500000 : Int) : ℝ) * mag s + ((-10000000 : Int) : ℝ) * (mag s) ^ 2 := by
    have hprod : (0 : ℝ) ≤ (mag s - 48 / 10) * (505 / 100 - mag s) := mul_nonneg (by linarith) (by linarith)
    push_cast; nlinarith
  obtain ⟨pb4, hnn4⟩ := runMainSectors_sound s hs _ _ _ _ _ _ _ rm
  obtain ⟨pb5, e5_le⟩ := runSectorStep_sound secLoc0Spec struct_secLoc0Spec s hs _ (-48000000) 10000000 0 (fun h => absurd rfl h) hwLo _ _ _ _ _ _ pb4 r5
  obtain ⟨pb6, e6_le⟩ := runSectorStep_sound secLoc1Spec struct_secLoc1Spec s hs _ (-48000000) 10000000 0 (fun h => absurd rfl h) hwLo _ _ _ _ _ _ pb5 r6
  obtain ⟨pb7, e7_le⟩ := runSectorStep_sound secLoc0Spec struct_secLoc0Spec s hs _ 50500000 (-10000000) 0 (fun h => absurd rfl h) hwHi _ _ _ _ _ _ pb6 r7
  obtain ⟨pb8, e8_le⟩ := runSectorStep_sound secLoc1Spec struct_secLoc1Spec s hs _ 50500000 (-10000000) 0 (fun h => absurd rfl h) hwHi _ _ _ _ _ _ pb7 r8
  obtain ⟨pb9, e9_le⟩ := runSectorStep_sound secLoc0Spec struct_secLoc0Spec s hs _ (-242400000) 98500000 (-10000000) (fun h => absurd rfl h) hwMid _ _ _ _ _ _ pb8 r9
  obtain ⟨pb10, e10_le⟩ := runSectorStep_sound secLoc1Spec struct_secLoc1Spec s hs _ (-242400000) 98500000 (-10000000) (fun h => absurd rfl h) hwMid _ _ _ _ _ _ pb9 r10
  exact checkTargetL1_sound s hs (2938069 / 1000000 : ℝ) (-200680802 / 10000000 : ℝ)
    750000000000000000000000 15051060150000000000000000 22500000000000000000000000 26442621000000000000000000 (by decide) (by norm_num) (by norm_num) (by norm_num)
    p10 n10 b10 pb10 (by linarith) hchk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem certA_ok : verifyCertA certA_sec0p certA_sec0m certA_sec1 certA_sec2 certA_lo_secLoc0 certA_lo_secLoc1 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem certB_ok : verifyCertB certB_sec0p certB_sec0m certB_sec1 certB_sec2 certB_hi_secLoc0 certB_hi_secLoc1 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem certC_ok : verifyCertC certC_sec0p certC_sec0m certC_sec1 certC_sec2 certC_lo_secLoc0 certC_lo_secLoc1 certC_hi_secLoc0 certC_hi_secLoc1 certC_mid_secLoc0 certC_mid_secLoc1 = true := by decide +kernel
end
end H1Proof
theorem OMA.solution : OMA.R_heisenberg_icosahedron_single_metamagnetic_transition_R1.H1 :=
  H1Proof.h1_of_sos (H1Proof.verifyCertA_sound _ _ _ _ _ _ H1Proof.certA_ok)
    (H1Proof.verifyCertB_sound _ _ _ _ _ _ H1Proof.certB_ok) (H1Proof.verifyCertC_sound _ _ _ _ _ _ _ _ _ _ H1Proof.certC_ok)
