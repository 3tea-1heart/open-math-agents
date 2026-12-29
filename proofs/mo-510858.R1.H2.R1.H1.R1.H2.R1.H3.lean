import OMAReductions.R_mo_510858_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_510858_R1_H2_R1_H1_R1_H2_R1_H3

open SimpleGraph
open OMA.S_mo_510858 (latticeDistance QuasiIsometricToLattice)
open OMA.R_mo_510858_R1_H2_R1_H1_R1_H2_R1

private abbrev distBall {V : Type} (G : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {x | G.dist v x ≤ r}

private theorem latticeSwap {k : ℕ} (x y : Fin k → ℤ) :
    latticeDistance x y = latticeDistance y x := by
  unfold latticeDistance
  apply Finset.sum_congr rfl
  intro i _
  rw [show x i - y i = -(y i - x i) by ring, Int.natAbs_neg]

private theorem latticeTri {k : ℕ} (x y z : Fin k → ℤ) :
    latticeDistance x z ≤ latticeDistance x y + latticeDistance y z := by
  unfold latticeDistance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show x i - z i = (x i - y i) + (y i - z i) by ring]
  exact_mod_cast Int.natAbs_add_le (x i - y i) (y i - z i)

private theorem coordLe {k : ℕ} (x y : Fin k → ℤ) (i : Fin k) :
    ((x i - y i).natAbs : ℝ) ≤ latticeDistance x y := by
  unfold latticeDistance
  exact Finset.single_le_sum (f := fun j => ((x j - y j).natAbs : ℝ)) (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i)

private theorem rankPositive {V : Type} [Infinite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hc : G.Connected) (v : V) {k : ℕ}
    (hq : QuasiIsometricToLattice G k) : 1 ≤ k := by
  by_contra! h
  have hk : k = 0 := by omega
  subst k
  obtain ⟨f, A, B, hA, _, hfb, _⟩ := hq
  obtain ⟨R, hR⟩ := exists_nat_gt (A * B)
  have hball : distBall G v R = Set.univ := by
    ext x
    simp only [distBall, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hd := (hfb v x).1
    have hzero : latticeDistance (f v) (f x) = 0 := by simp [latticeDistance]
    rw [hzero, sub_nonpos, div_le_iff₀ (by linarith : 0 < A)] at hd
    have hx : (G.dist v x : ℝ) ≤ R := by
      calc
        (G.dist v x : ℝ) ≤ B * A := hd
        _ = A * B := mul_comm _ _
        _ ≤ R := hR.le
    exact_mod_cast hx
  have hfin : (distBall G v R).Finite := finiteBall hc v R
  exact Set.infinite_univ (hball ▸ hfin)

private theorem quarticLower {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (hc : G.Connected) (v : V) {k : ℕ} (hk : 4 ≤ k)
    (hq : QuasiIsometricToLattice G k) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, c * (r : ℝ) ^ 4 ≤ (distBall G v r).ncard := by
  classical
  obtain ⟨f, A, B, hA, hB, hfb, hdense⟩ := hq
  have hApos : 0 < A := by linarith
  choose near hnear using hdense
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * B)
  obtain ⟨K, hK⟩ := exists_nat_gt (A * ((k : ℝ) * (L : ℝ) + 2 * B))
  have hKpos : 0 < K := by
    exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ A * ((k : ℝ) * (L : ℝ) + 2 * B)) hK)
  have pack (n : ℕ) (hn : 1 ≤ n) : n ^ 4 ≤ (distBall G v (K * n)).ncard := by
    let z (t : Fin 4 → Fin n) (j : Fin k) : ℤ :=
      f v j + if hj : j.val < 4 then (L : ℤ) * (t ⟨j.val, hj⟩).val else 0
    have hnorm (t : Fin 4 → Fin n) :
        latticeDistance (f v) (z t) ≤ (k : ℝ) * (L : ℝ) * (n : ℝ) := by
      unfold latticeDistance
      calc
        _ ≤ ∑ _j : Fin k, (L : ℝ) * (n : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          unfold z
          split_ifs with hj
          · rw [show f v j - (f v j + (L : ℤ) * (t ⟨j.val, hj⟩).val) =
                -((L : ℤ) * (t ⟨j.val, hj⟩).val) by ring]
            simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
            gcongr
            exact (t ⟨j.val, hj⟩).isLt.le
          · simp only [add_zero, sub_self, Int.natAbs_zero, Nat.cast_zero]; positivity
        _ = _ := by simp [mul_assoc]
    have hins (t : Fin 4 → Fin n) : near (z t) ∈ distBall G v (K * n) := by
      have htriangle := latticeTri (f v) (z t) (f (near (z t)))
      rw [latticeSwap (z t) (f (near (z t)))] at htriangle
      have hdist := (hfb v (near (z t))).1
      have hdivide : (G.dist v (near (z t)) : ℝ) / A ≤
          ((k : ℝ) * (L : ℝ)) * (n : ℝ) + 2 * B := by
        linarith [hnear (z t), hnorm t]
      have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hBmul : 2 * B ≤ 2 * B * (n : ℝ) := by nlinarith
      have hre : (G.dist v (near (z t)) : ℝ) ≤ (K : ℝ) * (n : ℝ) := calc
        _ ≤ (((k : ℝ) * (L : ℝ)) * (n : ℝ) + 2 * B) * A :=
          (div_le_iff₀ hApos).mp hdivide
        _ ≤ (((k : ℝ) * (L : ℝ)) * (n : ℝ) + 2 * B * (n : ℝ)) * A :=
          mul_le_mul_of_nonneg_right (add_le_add_right hBmul _) hApos.le
        _ = (A * ((k : ℝ) * (L : ℝ) + 2 * B)) * (n : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hK.le (by positivity)
      show G.dist v (near (z t)) ≤ K * n
      exact_mod_cast hre
    let embed (t : Fin 4 → Fin n) : distBall G v (K * n) := ⟨near (z t), hins t⟩
    have hinj : Function.Injective embed := by
      intro t u htu
      have heq : near (z t) = near (z u) := congrArg Subtype.val htu
      have hclose := latticeTri (z t) (f (near (z t))) (z u)
      rw [latticeSwap (z t) (f (near (z t))), heq] at hclose
      have hsep : latticeDistance (z t) (z u) ≤ 2 * B := by
        have ht := hnear (z t)
        rw [heq] at ht
        linarith [hnear (z u)]
      funext i
      by_contra hne
      let j : Fin k := ⟨i.val, i.isLt.trans_le hk⟩
      have hj : j.val < 4 := i.isLt
      have hsub : z t j - z u j =
          (L : ℤ) * ((t i).val - (u i).val : ℤ) := by
        simp only [z, dif_pos hj]
        change f v j + (L : ℤ) * (t i).val - (f v j + (L : ℤ) * (u i).val) = _
        ring
      have hdiff : 1 ≤ ((t i).val - (u i).val : ℤ).natAbs := by
        have hne' : (t i).val ≠ (u i).val := fun h => hne (Fin.ext h)
        omega
      have hcoord := (coordLe (z t) (z u) j).trans hsep
      rw [hsub, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] at hcoord
      have hprod : (L : ℝ) ≤ (L : ℝ) * (((t i).val - (u i).val : ℤ).natAbs : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left
          (show (1 : ℝ) ≤ (((t i).val - (u i).val : ℤ).natAbs : ℝ) by exact_mod_cast hdiff)
          (Nat.cast_nonneg L)
      exact (not_lt_of_ge (hprod.trans hcoord)) hL
    let : Fintype (distBall G v (K * n)) := (finiteBall hc v _).fintype
    have hcard := Fintype.card_le_of_injective embed hinj
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    simpa [Fintype.card_fun] using hcard
  let c : ℝ := ((2 * (K : ℝ)) ^ 4)⁻¹
  have hden : 0 < (2 * (K : ℝ)) ^ 4 := by positivity
  refine ⟨c, inv_pos.mpr hden, ?_⟩
  intro r
  by_cases hr : r < K
  · have hr' : (r : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (show r ≤ 2 * K by omega)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hr' 4
    have hcr : c * (r : ℝ) ^ 4 ≤ 1 := by
      dsimp [c]
      rw [inv_mul_eq_div]
      exact (div_le_one hden).mpr hpow
    exact hcr.trans (by exact_mod_cast one_le_ballCard hc v r)
  · let n := r / K
    have hn : 1 ≤ n := (Nat.le_div_iff_mul_le hKpos).mpr (by simpa using le_of_not_gt hr)
    have hmul : K * n ≤ r := Nat.mul_div_le r K
    have hlt : r < K * (n + 1) := by
      simpa [mul_comm] using Nat.lt_mul_div_succ r hKpos
    have hle : r ≤ 2 * K * n := by
      calc
        r ≤ K * (n + 1) := hlt.le
        _ ≤ K * (2 * n) := Nat.mul_le_mul_left K (by omega)
        _ = 2 * K * n := by ring
    have hreal : (r : ℝ) ≤ (2 * (K : ℝ)) * (n : ℝ) := by exact_mod_cast hle
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hreal 4
    have hcr : c * (r : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := by
      dsimp [c]
      rw [inv_mul_eq_div, div_le_iff₀ hden]
      simpa [mul_pow, mul_comm] using hpow
    have hcard := (pack n hn).trans (Set.ncard_le_ncard
      (show distBall G v (K * n) ⊆ distBall G v r from fun _ hx => hx.trans hmul)
      (finiteBall hc v r))
    exact hcr.trans (by exact_mod_cast hcard)

end OMA.P_mo_510858_R1_H2_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_510858_R1_H2_R1_H1_R1_H2_R1.H3 := by
  open OMA.P_mo_510858_R1_H2_R1_H1_R1_H2_R1_H3 in
  intro V _ G _ v k hc hsmall hq
  refine ⟨rankPositive hc v hq, ?_⟩
  by_contra! hk
  obtain ⟨c, hcpos, hbound⟩ := quarticLower hc v (by omega) hq
  obtain ⟨r, _, hr⟩ := hsmall c hcpos
  exact (not_lt_of_ge (hbound r)) hr
