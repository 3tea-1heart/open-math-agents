import OMAReductions.R_minc_ryser_design_minimum_permanent_R1
import Mathlib

-- Credit: @ordinarybob

/-!
# Ryser's Minimum Permanent Conjecture for the Fano Plane `(7, 3, 1)` and `(7, 4, 2)`

We prove `OMA.R_minc_ryser_design_minimum_permanent_R1.H1` by exhibiting the circulant Fano plane
incidence matrix `D3` (`per D3 = 24`) and its complement `D4 = J - D3` (`per D4 = 144`), and
showing that every matrix `A ∈ Lambda 3` satisfies `24 ≤ per A` and `144 ≤ per (J - A)`.

Because `A ∈ Lambda 4 ↔ J - A ∈ Lambda 3`, both halves of `H1` follow simultaneously. Using row
and column permutation invariance of `per`, any `A ∈ Lambda 3` is canonicalized so that row 0 is
`{0, 1, 2}`, row 1 maximizes overlap with row 0 and equals one of 4 canonical rows, and rows
2..6 are sorted nondecreasingly by binary code. A structurally recursive kernel DFS verifies all
596 canonical matrices simultaneously for `A` and `J - A` via Ryser's inclusion-exclusion formula.
-/

namespace OMA.P_minc_ryser_design_minimum_permanent_R1_H1

open OMA.S_minc_ryser_design_minimum_permanent Finset

section PermInvariance

private def compMat {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) : Matrix (Fin v) (Fin v) ℕ :=
  Matrix.of fun i j => 1 - A i j

private lemma compMat_compMat {v : ℕ} {A : Matrix (Fin v) (Fin v) ℕ} (h01 : IsZeroOne A) :
    compMat (compMat A) = A := by
  ext i j
  dsimp only [compMat, Matrix.of_apply]
  rcases h01 i j with h | h <;> omega

private lemma lambda_compMat {v k : ℕ} {A : Matrix (Fin v) (Fin v) ℕ} (hkv : k ≤ v)
    (hA : Lambda A k) : Lambda (compMat A) (v - k) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · dsimp only [compMat, Matrix.of_apply]
    rcases hA.1 i j with h | h <;> [right; left] <;> omega
  · have hsum : ∑ j : Fin v, (1 - A i j) + ∑ j : Fin v, A i j = ∑ _j : Fin v, (1 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases hA.1 i j with h | h <;> omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    have hrow := hA.2.1 i
    dsimp only [compMat, Matrix.of_apply]
    omega
  · have hsum : ∑ i : Fin v, (1 - A i j) + ∑ i : Fin v, A i j = ∑ _i : Fin v, (1 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hA.1 i j with h | h <;> omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    have hcol := hA.2.2 j
    dsimp only [compMat, Matrix.of_apply]
    omega

private lemma per_submatrix {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ)
    (σ τ : Equiv.Perm (Fin v)) : per (A.submatrix σ τ) = per A := by
  unfold per
  let e : Equiv.Perm (Fin v) ≃ Equiv.Perm (Fin v) :=
    (Equiv.mulRight σ⁻¹).trans (Equiv.mulLeft τ)
  rw [← Equiv.sum_comp e (fun π => ∏ i : Fin v, A i (π i))]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Equiv.prod_comp σ (fun i => A i ((e π) i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [e, Matrix.submatrix_apply, Equiv.Perm.mul_apply]

private lemma lambda_submatrix {v k : ℕ} {A : Matrix (Fin v) (Fin v) ℕ}
    (hA : Lambda A k) (σ τ : Equiv.Perm (Fin v)) : Lambda (A.submatrix σ τ) k := by
  refine ⟨fun i j => hA.1 (σ i) (τ j), fun i => ?_, fun j => ?_⟩
  · simpa [Matrix.submatrix_apply] using
      (Equiv.sum_comp τ (fun j => A (σ i) j)).trans (hA.2.1 (σ i))
  · simpa [Matrix.submatrix_apply] using
      (Equiv.sum_comp σ (fun i => A i (τ j))).trans (hA.2.2 (τ j))

private lemma per_submatrix_id_left {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ)
    (τ : Equiv.Perm (Fin v)) : per (A.submatrix id τ) = per A :=
  per_submatrix A 1 τ

private lemma per_submatrix_id_right {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ)
    (σ : Equiv.Perm (Fin v)) : per (A.submatrix σ id) = per A :=
  per_submatrix A σ 1

private lemma compMat_submatrix {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ)
    (f g : Fin v → Fin v) :
    compMat (A.submatrix f g) = (compMat A).submatrix f g := by
  ext i j
  simp [compMat, Matrix.submatrix_apply]

end PermInvariance

section RyserFormula

private lemma sum_neg_one_pow_subset (I : Finset (Fin 7)) :
    (∑ S : Finset (Fin 7), if I ⊆ S then (-1 : ℤ) ^ (7 - S.card) else 0) =
      if I = Finset.univ then 1 else 0 := by
  by_cases hI : I = Finset.univ
  · rw [if_pos hI, hI]
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 7))]
    · simp
    · intro S _ hSne
      rw [if_neg]
      intro hsub
      exact hSne (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hI]
    have hex : ∃ x : Fin 7, x ∉ I := by
      by_contra hall
      push Not at hall
      exact hI (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨x, hxI⟩ := hex
    let φ : Finset (Fin 7) → Finset (Fin 7) := fun S =>
      if x ∈ S then S.erase x else insert x S
    have hφ_inv : Function.Involutive φ := by
      intro S
      dsimp only [φ]
      by_cases hx : x ∈ S
      · rw [if_pos hx, if_neg (Finset.notMem_erase x S), Finset.insert_erase hx]
      · rw [if_neg hx, if_pos (Finset.mem_insert_self x S), Finset.erase_insert hx]
    let e : Finset (Fin 7) ≃ Finset (Fin 7) := hφ_inv.toPerm
    let g : Finset (Fin 7) → ℤ := fun S => if I ⊆ S then (-1 : ℤ) ^ (7 - S.card) else 0
    have hneg : ∀ S : Finset (Fin 7), g (e S) = -g S := by
      intro S
      have hsub_iff : I ⊆ φ S ↔ I ⊆ S := by
        dsimp only [φ]
        by_cases hx : x ∈ S
        · rw [if_pos hx]
          constructor
          · intro h; exact h.trans (Finset.erase_subset x S)
          · intro h y hy
            exact Finset.mem_erase.mpr ⟨fun hxy => hxI (hxy ▸ hy), h hy⟩
        · rw [if_neg hx]
          constructor
          · intro h y hy
            rcases Finset.mem_insert.mp (h hy) with rfl | hyS
            · exact absurd hy hxI
            · exact hyS
          · intro h; exact h.trans (Finset.subset_insert x S)
      have hcard_le : S.card ≤ 7 := by
        simpa using Finset.card_le_univ S
      dsimp only [g]
      change (if I ⊆ φ S then (-1 : ℤ) ^ (7 - (φ S).card) else 0) =
        -(if I ⊆ S then (-1 : ℤ) ^ (7 - S.card) else 0)
      by_cases hIS : I ⊆ S
      · rw [if_pos (hsub_iff.mpr hIS), if_pos hIS]
        dsimp only [φ]
        by_cases hx : x ∈ S
        · rw [if_pos hx]
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
          have hc : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
          have h7 : 7 - (S.erase x).card = (7 - S.card) + 1 := by omega
          rw [h7, pow_succ]
          ring
        · rw [if_neg hx]
          have hlt : S.card < 7 := by
            have hne : S ≠ Finset.univ := fun h => hx (h ▸ Finset.mem_univ x)
            have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
            simpa using Finset.card_lt_card hss
          have hc : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hx
          have h7 : 7 - S.card = (7 - (insert x S).card) + 1 := by omega
          rw [h7, pow_succ]
          ring
      · rw [if_neg (mt hsub_iff.mp hIS), if_neg hIS, neg_zero]
    have hsum_eq : ∑ S : Finset (Fin 7), g (e S) = ∑ S : Finset (Fin 7), g S :=
      Equiv.sum_comp e g
    have hsum_neg : ∑ S : Finset (Fin 7), g (e S) = -∑ S : Finset (Fin 7), g S := by
      simp_rw [hneg, Finset.sum_neg_distrib]
    change ∑ S : Finset (Fin 7), g S = 0
    omega

private lemma ryser_formula (A : Matrix (Fin 7) (Fin 7) ℕ) :
    (per A : ℤ) =
      ∑ S : Finset (Fin 7),
        (-1 : ℤ) ^ (7 - S.card) * ∏ i : Fin 7, ∑ j ∈ S, (A i j : ℤ) := by
  have hprod (S : Finset (Fin 7)) :
      ∏ i : Fin 7, ∑ j ∈ S, (A i j : ℤ) =
        ∑ f : Fin 7 → Fin 7,
          if Finset.univ.image f ⊆ S then ∏ i : Fin 7, (A i (f i) : ℤ) else 0 := by
    have h1 : ∀ i : Fin 7,
        ∑ j ∈ S, (A i j : ℤ) = ∑ j : Fin 7, if j ∈ S then (A i j : ℤ) else 0 := by
      intro i
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hsub : Finset.univ.image f ⊆ S
    · rw [if_pos hsub]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [if_pos (hsub (Finset.mem_image_of_mem f (Finset.mem_univ i)))]
    · rw [if_neg hsub]
      rw [Finset.subset_iff] at hsub
      push Not at hsub
      obtain ⟨y, hyim, hyS⟩ := hsub
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hyim
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hyS)
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (f : Fin 7 → Fin 7) :
      (∑ S : Finset (Fin 7),
        (-1 : ℤ) ^ (7 - S.card) *
          if Finset.univ.image f ⊆ S then ∏ i : Fin 7, (A i (f i) : ℤ) else 0) =
      if Finset.univ.image f = Finset.univ then ∏ i : Fin 7, (A i (f i) : ℤ) else 0 := by
    have hrew : ∀ S : Finset (Fin 7),
        (-1 : ℤ) ^ (7 - S.card) *
          (if Finset.univ.image f ⊆ S then ∏ i : Fin 7, (A i (f i) : ℤ) else 0) =
        (if Finset.univ.image f ⊆ S then (-1 : ℤ) ^ (7 - S.card) else 0) *
          ∏ i : Fin 7, (A i (f i) : ℤ) := by
      intro S; split_ifs <;> ring
    simp_rw [hrew, ← Finset.sum_mul, sum_neg_one_pow_subset]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  unfold per
  push_cast
  refine Finset.sum_bij (fun π _ => (π : Fin 7 → Fin 7)) ?_ ?_ ?_ ?_
  · intro π _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.eq_univ_iff_forall.mpr fun y => ?_⟩
    exact Finset.mem_image.mpr ⟨π.symm y, Finset.mem_univ _, π.apply_symm_apply y⟩
  · intro a _ b _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    rw [Finset.mem_filter] at hf
    have hsurj : Function.Surjective f := by
      intro y
      have hy : y ∈ Finset.univ.image f := by rw [hf.2]; exact Finset.mem_univ y
      obtain ⟨x, _, hxy⟩ := Finset.mem_image.mp hy
      exact ⟨x, hxy⟩
    have hbij : Function.Bijective f := Finite.surjective_iff_bijective.mp hsurj
    exact ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

end RyserFormula

section FastRyser

private structure Row7 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  deriving DecidableEq

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private def badd (b : Bool) (s : ℕ) : ℕ := if b then s + 1 else s

private def Row7.code (r : Row7) : ℕ :=
  b2n r.b0 + 2 * b2n r.b1 + 4 * b2n r.b2 + 8 * b2n r.b3 +
    16 * b2n r.b4 + 32 * b2n r.b5 + 64 * b2n r.b6

private def Row7.pop (r : Row7) : ℕ :=
  b2n r.b0 + b2n r.b1 + b2n r.b2 + b2n r.b3 + b2n r.b4 + b2n r.b5 + b2n r.b6

private def Row7.ov0 (r : Row7) : ℕ :=
  b2n r.b0 + b2n r.b1 + b2n r.b2

private def Row7.ofVec (r : Fin 7 → ℕ) : Row7 :=
  ⟨r 0 == 1, r 1 == 1, r 2 == 1, r 3 == 1, r 4 == 1, r 5 == 1, r 6 == 1⟩

private def Row7.get (r : Row7) (j : Fin 7) : ℕ :=
  match j.val with
  | 0 => b2n r.b0
  | 1 => b2n r.b1
  | 2 => b2n r.b2
  | 3 => b2n r.b3
  | 4 => b2n r.b4
  | 5 => b2n r.b5
  | _ => b2n r.b6

private lemma b2n_beq_one {x : ℕ} (hx : x = 0 ∨ x = 1) : b2n (x == 1) = x := by
  rcases hx with rfl | rfl <;> rfl

private lemma row7_get_ofVec {r : Fin 7 → ℕ} (h01 : ∀ j, r j = 0 ∨ r j = 1) (j : Fin 7) :
    (Row7.ofVec r).get j = r j := by
  fin_cases j <;> simpa [Row7.ofVec, Row7.get] using b2n_beq_one (h01 _)

private lemma univ_fin7 : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide

private lemma row7_pop_ofVec {r : Fin 7 → ℕ} (h01 : ∀ j, r j = 0 ∨ r j = 1) :
    (Row7.ofVec r).pop = ∑ j : Fin 7, r j := by
  unfold Row7.pop Row7.ofVec
  rw [b2n_beq_one (h01 0), b2n_beq_one (h01 1), b2n_beq_one (h01 2),
    b2n_beq_one (h01 3), b2n_beq_one (h01 4), b2n_beq_one (h01 5), b2n_beq_one (h01 6)]
  rw [univ_fin7]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  omega

private lemma row7_ov0_ofVec {r : Fin 7 → ℕ} (h01 : ∀ j, r j = 0 ∨ r j = 1) :
    (Row7.ofVec r).ov0 = r 0 + r 1 + r 2 := by
  unfold Row7.ov0 Row7.ofVec
  rw [b2n_beq_one (h01 0), b2n_beq_one (h01 1), b2n_beq_one (h01 2)]

private structure Col7 where
  a0 : Bool
  a1 : Bool
  a2 : Bool
  a3 : Bool
  a4 : Bool
  a5 : Bool
  a6 : Bool

private structure Acc4 where
  pA : ℕ
  nA : ℕ
  pC : ℕ
  nC : ℕ

private def ryserGo :
    List Col7 → ℕ → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Acc4 → Acc4
  | [], m, pos, s0, s1, s2, s3, s4, s5, s6, acc =>
    if pos then
      ⟨acc.pA + s0 * s1 * s2 * s3 * s4 * s5 * s6, acc.nA,
       acc.pC + (m - s0) * (m - s1) * (m - s2) * (m - s3) * (m - s4) * (m - s5) * (m - s6),
       acc.nC⟩
    else
      ⟨acc.pA, acc.nA + s0 * s1 * s2 * s3 * s4 * s5 * s6,
       acc.pC,
       acc.nC + (m - s0) * (m - s1) * (m - s2) * (m - s3) * (m - s4) * (m - s5) * (m - s6)⟩
  | c :: cs, m, pos, s0, s1, s2, s3, s4, s5, s6, acc =>
    let acc1 := ryserGo cs m pos s0 s1 s2 s3 s4 s5 s6 acc
    ryserGo cs (m + 1) (!pos)
      (badd c.a0 s0) (badd c.a1 s1) (badd c.a2 s2) (badd c.a3 s3)
      (badd c.a4 s4) (badd c.a5 s5) (badd c.a6 s6) acc1

private def colsOf7 (r0 r1 r2 r3 r4 r5 r6 : Row7) : List Col7 :=
  [ ⟨r0.b0, r1.b0, r2.b0, r3.b0, r4.b0, r5.b0, r6.b0⟩,
    ⟨r0.b1, r1.b1, r2.b1, r3.b1, r4.b1, r5.b1, r6.b1⟩,
    ⟨r0.b2, r1.b2, r2.b2, r3.b2, r4.b2, r5.b2, r6.b2⟩,
    ⟨r0.b3, r1.b3, r2.b3, r3.b3, r4.b3, r5.b3, r6.b3⟩,
    ⟨r0.b4, r1.b4, r2.b4, r3.b4, r4.b4, r5.b4, r6.b4⟩,
    ⟨r0.b5, r1.b5, r2.b5, r3.b5, r4.b5, r5.b5, r6.b5⟩,
    ⟨r0.b6, r1.b6, r2.b6, r3.b6, r4.b6, r5.b6, r6.b6⟩ ]

private def ryserEval (r0 r1 r2 r3 r4 r5 r6 : Row7) : Acc4 :=
  ryserGo (colsOf7 r0 r1 r2 r3 r4 r5 r6) 0 false 0 0 0 0 0 0 0 ⟨0, 0, 0, 0⟩

private def check7 (r0 r1 r2 r3 r4 r5 r6 : Row7) : Bool :=
  let res := ryserEval r0 r1 r2 r3 r4 r5 r6
  (24 + res.nA).ble res.pA && (144 + res.nC).ble res.pC

private def colOfMat (A : Matrix (Fin 7) (Fin 7) ℕ) (j : Fin 7) : Col7 :=
  ⟨A 0 j == 1, A 1 j == 1, A 2 j == 1, A 3 j == 1, A 4 j == 1, A 5 j == 1, A 6 j == 1⟩

private lemma badd_beq_one {x s : ℕ} (hx : x = 0 ∨ x = 1) : badd (x == 1) s = s + x := by
  rcases hx with rfl | rfl <;> rfl

private lemma comp_sum_eq_sub {A : Matrix (Fin 7) (Fin 7) ℕ} (h01 : IsZeroOne A)
    (T : Finset (Fin 7)) (i : Fin 7) :
    ∑ j ∈ T, compMat A i j = T.card - ∑ j ∈ T, A i j := by
  have hsum : ∑ j ∈ T, (1 - A i j) + ∑ j ∈ T, A i j = T.card := by
    rw [← Finset.sum_add_distrib]
    have : ∑ j ∈ T, (1 - A i j + A i j) = ∑ _j ∈ T, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases h01 i j with h | h <;> omega
    simp [this]
  change ∑ j ∈ T, (1 - A i j) = T.card - ∑ j ∈ T, A i j
  omega

private lemma neg_one_pow_seven_sub (k : ℕ) (hk : k ≤ 7) :
    (-1 : ℤ) ^ (7 - k) = if decide (k % 2 = 1) then 1 else -1 := by
  interval_cases k <;> decide

private lemma ryserGo_spec (A : Matrix (Fin 7) (Fin 7) ℕ) (h01 : IsZeroOne A) :
    ∀ (L : List (Fin 7)) (T : Finset (Fin 7)) (acc : Acc4),
      L.Nodup →
      Disjoint L.toFinset T →
      let res := ryserGo (L.map (colOfMat A)) T.card (decide (T.card % 2 = 1))
        (∑ j ∈ T, A 0 j) (∑ j ∈ T, A 1 j) (∑ j ∈ T, A 2 j) (∑ j ∈ T, A 3 j)
        (∑ j ∈ T, A 4 j) (∑ j ∈ T, A 5 j) (∑ j ∈ T, A 6 j) acc
      ((res.pA : ℤ) - (res.nA : ℤ) =
          ((acc.pA : ℤ) - (acc.nA : ℤ)) +
            ∑ U ∈ L.toFinset.powerset,
              (-1 : ℤ) ^ (7 - (T ∪ U).card) * ∏ i : Fin 7, ∑ j ∈ T ∪ U, (A i j : ℤ)) ∧
      ((res.pC : ℤ) - (res.nC : ℤ) =
          ((acc.pC : ℤ) - (acc.nC : ℤ)) +
            ∑ U ∈ L.toFinset.powerset,
              (-1 : ℤ) ^ (7 - (T ∪ U).card) * ∏ i : Fin 7, ∑ j ∈ T ∪ U, (compMat A i j : ℤ)) := by
  intro L
  induction L with
  | nil =>
    intro T acc _ _
    have hpow : (List.toFinset ([] : List (Fin 7))).powerset = {∅} := by simp
    have hcard : T.card ≤ 7 := by simpa using Finset.card_le_univ T
    have hprodA : (((∑ j ∈ T, A 0 j) * (∑ j ∈ T, A 1 j) * (∑ j ∈ T, A 2 j) *
        (∑ j ∈ T, A 3 j) * (∑ j ∈ T, A 4 j) * (∑ j ∈ T, A 5 j) * (∑ j ∈ T, A 6 j) : ℕ) : ℤ) =
        ∏ i : Fin 7, ∑ j ∈ T, (A i j : ℤ) := by
      rw [univ_fin7]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        Fin.reduceEq, or_self, not_false_eq_true, Nat.cast_mul, Nat.cast_sum]
      ring
    have hprodC : (((T.card - ∑ j ∈ T, A 0 j) * (T.card - ∑ j ∈ T, A 1 j) *
        (T.card - ∑ j ∈ T, A 2 j) * (T.card - ∑ j ∈ T, A 3 j) *
        (T.card - ∑ j ∈ T, A 4 j) * (T.card - ∑ j ∈ T, A 5 j) *
        (T.card - ∑ j ∈ T, A 6 j) : ℕ) : ℤ) =
        ∏ i : Fin 7, ∑ j ∈ T, (compMat A i j : ℤ) := by
      rw [univ_fin7]
      simp only [← comp_sum_eq_sub h01 T, Finset.prod_insert, Finset.mem_insert,
        Finset.mem_singleton, Finset.prod_singleton, Fin.reduceEq, or_self, not_false_eq_true,
        Nat.cast_mul, Nat.cast_sum]
      ring
    simp only [List.map_nil, ryserGo, hpow, Finset.sum_singleton, Finset.union_empty,
      neg_one_pow_seven_sub T.card hcard]
    by_cases hp : decide (T.card % 2 = 1) = true
    · simp only [hp, ↓reduceIte, one_mul, Nat.cast_add]
      constructor
      · rw [← hprodA]; ring
      · rw [← hprodC]; ring
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, neg_one_mul, Nat.cast_add]
      constructor
      · rw [← hprodA]; ring
      · rw [← hprodC]; ring
  | cons j0 js ih =>
    intro T acc hnd hdisj
    rw [List.nodup_cons] at hnd
    have hj0js : j0 ∉ js.toFinset := by simpa using hnd.1
    have hj0T : j0 ∉ T := by
      intro hmem
      exact Finset.disjoint_left.mp hdisj (by simp) hmem
    have hdisj_jsT : Disjoint js.toFinset T := by
      refine Finset.disjoint_left.mpr fun x hx => ?_
      exact Finset.disjoint_left.mp hdisj (by simp [hx])
    have hdisj_jsT' : Disjoint js.toFinset (insert j0 T) := by
      refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      rcases Finset.mem_insert.mp hx' with rfl | hxT
      · exact hj0js hx
      · exact Finset.disjoint_left.mp hdisj_jsT hx hxT
    let acc1 := ryserGo (js.map (colOfMat A)) T.card (decide (T.card % 2 = 1))
      (∑ j ∈ T, A 0 j) (∑ j ∈ T, A 1 j) (∑ j ∈ T, A 2 j) (∑ j ∈ T, A 3 j)
      (∑ j ∈ T, A 4 j) (∑ j ∈ T, A 5 j) (∑ j ∈ T, A 6 j) acc
    have h1 := ih T acc hnd.2 hdisj_jsT
    have h2 := ih (insert j0 T) acc1 hnd.2 hdisj_jsT'
    have hcard_ins : (insert j0 T).card = T.card + 1 := Finset.card_insert_of_notMem hj0T
    have hpar_ins : decide ((insert j0 T).card % 2 = 1) = !(decide (T.card % 2 = 1)) := by
      rw [hcard_ins]
      cases h : decide (T.card % 2 = 1) <;> simp_all <;> omega
    have hsum_ins (i : Fin 7) :
        ∑ j ∈ insert j0 T, A i j = badd (A i j0 == 1) (∑ j ∈ T, A i j) := by
      rw [Finset.sum_insert hj0T, badd_beq_one (h01 i j0), add_comm]
    have hstep_eq :
        ryserGo ((j0 :: js).map (colOfMat A)) T.card (decide (T.card % 2 = 1))
          (∑ j ∈ T, A 0 j) (∑ j ∈ T, A 1 j) (∑ j ∈ T, A 2 j) (∑ j ∈ T, A 3 j)
          (∑ j ∈ T, A 4 j) (∑ j ∈ T, A 5 j) (∑ j ∈ T, A 6 j) acc =
        ryserGo (js.map (colOfMat A)) (insert j0 T).card (decide ((insert j0 T).card % 2 = 1))
          (∑ j ∈ insert j0 T, A 0 j) (∑ j ∈ insert j0 T, A 1 j) (∑ j ∈ insert j0 T, A 2 j)
          (∑ j ∈ insert j0 T, A 3 j) (∑ j ∈ insert j0 T, A 4 j) (∑ j ∈ insert j0 T, A 5 j)
          (∑ j ∈ insert j0 T, A 6 j) acc1 := by
      rw [List.map_cons, ryserGo]
      dsimp only [colOfMat, acc1]
      rw [hpar_ins, hcard_ins, hsum_ins 0, hsum_ins 1, hsum_ins 2, hsum_ins 3,
        hsum_ins 4, hsum_ins 5, hsum_ins 6]
    have hsplit (f : Finset (Fin 7) → ℤ) :
        ∑ U ∈ (j0 :: js).toFinset.powerset, f (T ∪ U) =
          (∑ U ∈ js.toFinset.powerset, f (T ∪ U)) +
          ∑ U ∈ js.toFinset.powerset, f (insert j0 T ∪ U) := by
      rw [List.toFinset_cons, Finset.powerset_insert, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun U _ => ?_
          congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        · intro U1 hU1 U2 hU2 heq
          have h1' : j0 ∉ U1 := fun h => hj0js (Finset.mem_powerset.mp hU1 h)
          have h2' : j0 ∉ U2 := fun h => hj0js (Finset.mem_powerset.mp hU2 h)
          have := congrArg (fun S => S.erase j0) heq
          rwa [Finset.erase_insert h1', Finset.erase_insert h2'] at this
      · refine Finset.disjoint_left.mpr fun S hS1 hS2 => ?_
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hS2
        exact hj0js (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j0 U))
    dsimp only [] at h1 h2 ⊢
    rw [hstep_eq]
    constructor
    · rw [h2.1, h1.1, hsplit (fun S => (-1 : ℤ) ^ (7 - S.card) * ∏ i : Fin 7, ∑ j ∈ S, (A i j : ℤ))]
      ring
    · rw [h2.2, h1.2,
        hsplit (fun S => (-1 : ℤ) ^ (7 - S.card) * ∏ i : Fin 7, ∑ j ∈ S, (compMat A i j : ℤ))]
      ring

private lemma ryserEval_eq_per {A : Matrix (Fin 7) (Fin 7) ℕ} (h01 : IsZeroOne A) :
    let res := ryserEval (Row7.ofVec (A 0)) (Row7.ofVec (A 1)) (Row7.ofVec (A 2))
      (Row7.ofVec (A 3)) (Row7.ofVec (A 4)) (Row7.ofVec (A 5)) (Row7.ofVec (A 6))
    ((res.pA : ℤ) - (res.nA : ℤ) = (per A : ℤ)) ∧
    ((res.pC : ℤ) - (res.nC : ℤ) = (per (compMat A) : ℤ)) := by
  let L : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]
  have hLnd : L.Nodup := by decide
  have hLfin : L.toFinset = Finset.univ := by decide
  have hmap : L.map (colOfMat A) =
      colsOf7 (Row7.ofVec (A 0)) (Row7.ofVec (A 1)) (Row7.ofVec (A 2))
        (Row7.ofVec (A 3)) (Row7.ofVec (A 4)) (Row7.ofVec (A 5)) (Row7.ofVec (A 6)) := by
    rfl
  have hspec := ryserGo_spec A h01 L ∅ ⟨0, 0, 0, 0⟩ hLnd (Finset.disjoint_empty_right _)
  simp only [hmap, hLfin, Finset.card_empty, Finset.sum_empty, Finset.empty_union,
    Finset.powerset_univ, Nat.cast_zero, sub_self, zero_add, ← ryser_formula] at hspec
  exact hspec

private lemma check7_sound {A : Matrix (Fin 7) (Fin 7) ℕ} (h01 : IsZeroOne A)
    (hchk : check7 (Row7.ofVec (A 0)) (Row7.ofVec (A 1)) (Row7.ofVec (A 2))
      (Row7.ofVec (A 3)) (Row7.ofVec (A 4)) (Row7.ofVec (A 5)) (Row7.ofVec (A 6)) = true) :
    24 ≤ per A ∧ 144 ≤ per (compMat A) := by
  unfold check7 at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  have heq := ryserEval_eq_per h01
  dsimp only [] at heq hchk
  omega

end FastRyser

section Designs

private def D3 : Matrix (Fin 7) (Fin 7) ℕ :=
  Matrix.of fun i j =>
    let d := (j.val + 7 - i.val) % 7
    if d = 0 ∨ d = 1 ∨ d = 3 then 1 else 0

private def D4 : Matrix (Fin 7) (Fin 7) ℕ := compMat D3

private lemma isDesign_D3 : IsDesign D3 3 1 := by
  refine ⟨⟨fun i j => by fin_cases i <;> fin_cases j <;> decide,
    fun i => by fin_cases i <;> decide,
    fun j => by fin_cases j <;> decide⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma isDesign_D4 : IsDesign D4 4 2 := by
  refine ⟨lambda_compMat (by decide) isDesign_D3.1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma per_D3_and_D4 : per D3 = 24 ∧ per D4 = 144 := by
  have heq := ryserEval_eq_per isDesign_D3.1.1
  have hval : ryserEval (Row7.ofVec (D3 0)) (Row7.ofVec (D3 1)) (Row7.ofVec (D3 2))
      (Row7.ofVec (D3 3)) (Row7.ofVec (D3 4)) (Row7.ofVec (D3 5)) (Row7.ofVec (D3 6)) =
      ryserEval (Row7.ofVec (D3 0)) (Row7.ofVec (D3 1)) (Row7.ofVec (D3 2))
        (Row7.ofVec (D3 3)) (Row7.ofVec (D3 4)) (Row7.ofVec (D3 5)) (Row7.ofVec (D3 6)) := rfl
  have hA : (ryserEval (Row7.ofVec (D3 0)) (Row7.ofVec (D3 1)) (Row7.ofVec (D3 2))
      (Row7.ofVec (D3 3)) (Row7.ofVec (D3 4)) (Row7.ofVec (D3 5)) (Row7.ofVec (D3 6))).pA =
      24 + (ryserEval (Row7.ofVec (D3 0)) (Row7.ofVec (D3 1)) (Row7.ofVec (D3 2))
        (Row7.ofVec (D3 3)) (Row7.ofVec (D3 4)) (Row7.ofVec (D3 5)) (Row7.ofVec (D3 6))).nA := by
    decide +kernel
  have hC : (ryserEval (Row7.ofVec (D3 0)) (Row7.ofVec (D3 1)) (Row7.ofVec (D3 2))
      (Row7.ofVec (D3 3)) (Row7.ofVec (D3 4)) (Row7.ofVec (D3 5)) (Row7.ofVec (D3 6))).pC =
      144 + (ryserEval (Row7.ofVec (D3 0)) (Row7.ofVec (D3 1)) (Row7.ofVec (D3 2))
        (Row7.ofVec (D3 3)) (Row7.ofVec (D3 4)) (Row7.ofVec (D3 5)) (Row7.ofVec (D3 6))).nC := by
    decide +kernel
  dsimp only [] at heq
  change per D3 = 24 ∧ per (compMat D3) = 144
  omega

end Designs

section Canonicalize

private lemma perm_partition_list (U P : Finset (Fin 7)) (hPU : P ⊆ U)
    (L : List (Fin 7)) (hL : L.Nodup) (hLU : ∀ x, x ∈ L ↔ x ∈ U) :
    ∃ τ : Equiv.Perm (Fin 7),
      (∀ x, x ∉ U → τ x = x) ∧
      (∀ x, x ∈ U → τ x ∈ U) ∧
      (∀ i (hi : i < L.length), τ L[i] ∈ P ↔ i < P.card) := by
  classical
  have hlen : L.length = U.card := by
    have h1 := List.toFinset_card_of_nodup hL
    have h2 : L.toFinset = U := by ext x; simp [hLU]
    rw [← h1, h2]
  have hQcard : (U \ P).card = U.card - P.card := Finset.card_sdiff_of_subset hPU
  have hPcard : P.card ≤ U.card := Finset.card_le_card hPU
  let eP : Fin P.card ≃ {x : Fin 7 // x ∈ P} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let eQ : Fin (U \ P).card ≃ {x : Fin 7 // x ∈ U \ P} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (U \ P))).symm
  let eL : Fin L.length ≃ {x : Fin 7 // x ∈ U} :=
    Equiv.ofBijective
      (fun i => ⟨L[i.val], (hLU _).mp (List.getElem_mem i.isLt)⟩)
      (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun a b h => ?_, by simp [hlen]⟩
        have hval : L[a.val] = L[b.val] := congrArg Subtype.val h
        exact Fin.ext ((List.Nodup.getElem_inj_iff hL).mp hval))
  let target : Fin L.length → {x : Fin 7 // x ∈ U} := fun i =>
    if hi : i.val < P.card then
      ⟨(eP ⟨i.val, hi⟩).val, hPU (eP ⟨i.val, hi⟩).prop⟩
    else
      ⟨(eQ ⟨i.val - P.card, by omega⟩).val,
        (Finset.mem_sdiff.mp (eQ ⟨i.val - P.card, by omega⟩).prop).1⟩
  have htinj : Function.Injective target := by
    intro a b hab
    dsimp only [target] at hab
    by_cases ha : a.val < P.card <;> by_cases hb : b.val < P.card <;>
      simp only [ha, hb, ↓reduceDIte] at hab
    · have hval : (eP ⟨a.val, ha⟩).val = (eP ⟨b.val, hb⟩).val :=
        congrArg (Subtype.val : {x : Fin 7 // x ∈ U} → Fin 7) hab
      have heq : (⟨a.val, ha⟩ : Fin P.card) = ⟨b.val, hb⟩ := eP.injective (Subtype.ext hval)
      exact Fin.ext (congrArg (Fin.val : Fin P.card → ℕ) heq)
    · exfalso
      have hmemP : (eP ⟨a.val, ha⟩).val ∈ P := (eP ⟨a.val, ha⟩).prop
      have hnotP : (eQ ⟨b.val - P.card, by omega⟩).val ∉ P :=
        (Finset.mem_sdiff.mp (eQ ⟨b.val - P.card, by omega⟩).prop).2
      exact hnotP ((congrArg (Subtype.val : {x : Fin 7 // x ∈ U} → Fin 7) hab) ▸ hmemP)
    · exfalso
      have hmemP : (eP ⟨b.val, hb⟩).val ∈ P := (eP ⟨b.val, hb⟩).prop
      have hnotP : (eQ ⟨a.val - P.card, by omega⟩).val ∉ P :=
        (Finset.mem_sdiff.mp (eQ ⟨a.val - P.card, by omega⟩).prop).2
      exact hnotP ((congrArg (Subtype.val : {x : Fin 7 // x ∈ U} → Fin 7) hab).symm ▸ hmemP)
    · have hval : (eQ ⟨a.val - P.card, by omega⟩).val = (eQ ⟨b.val - P.card, by omega⟩).val :=
        congrArg (Subtype.val : {x : Fin 7 // x ∈ U} → Fin 7) hab
      have heq : (⟨a.val - P.card, by omega⟩ : Fin (U \ P).card) = ⟨b.val - P.card, by omega⟩ :=
        eQ.injective (Subtype.ext hval)
      have hsub : a.val - P.card = b.val - P.card :=
        congrArg (Fin.val : Fin (U \ P).card → ℕ) heq
      exact Fin.ext (by omega)
  let eU : {x : Fin 7 // x ∈ U} ≃ {x : Fin 7 // x ∈ U} :=
    eL.symm.trans (Equiv.ofBijective target
      (by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨htinj, by simp [hlen]⟩))
  let f : Fin 7 → Fin 7 := fun x => if hx : x ∈ U then (eU ⟨x, hx⟩).val else x
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · exact congrArg Subtype.val (eU.injective (Subtype.ext hab))
    · exact absurd (hab ▸ (eU ⟨a, ha⟩).prop) hb
    · exact absurd (hab.symm ▸ (eU ⟨b, hb⟩).prop) ha
    · exact hab
  let τ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro x hx
    change f x = x
    simp [f, hx]
  · intro x hx
    change f x ∈ U
    simp only [f, hx, ↓reduceDIte]
    exact (eU ⟨x, hx⟩).prop
  · intro i hi
    have hmem : L[i] ∈ U := (hLU _).mp (List.getElem_mem hi)
    have hval : τ L[i] = (target ⟨i, hi⟩).val := by
      change f L[i] = _
      simp only [f, hmem, ↓reduceDIte, eU, Equiv.trans_apply]
      have hsym : eL.symm ⟨L[i], hmem⟩ = ⟨i, hi⟩ := by
        apply eL.injective
        simp [eL]
      rw [hsym]
      rfl
    rw [hval]
    dsimp only [target]
    split_ifs with hlt
    · simp [(eP ⟨i, hlt⟩).prop, hlt]
    · simp [(Finset.mem_sdiff.mp (eQ ⟨i - P.card, by omega⟩).prop).2, hlt]

private lemma card_filter_eq_sum {S : Finset (Fin 7)} {r : Fin 7 → ℕ}
    (h01 : ∀ j, r j = 0 ∨ r j = 1) :
    (S.filter (fun j => r j = 1)).card = ∑ j ∈ S, r j := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h01 j with h | h <;> simp [h]

private def r7 : Row7 := ⟨true, true, true, false, false, false, false⟩
private def r11 : Row7 := ⟨true, true, false, true, false, false, false⟩
private def r25 : Row7 := ⟨true, false, false, true, true, false, false⟩
private def r56 : Row7 := ⟨false, false, false, true, true, true, false⟩

private lemma canonicalize_lambda3 {A : Matrix (Fin 7) (Fin 7) ℕ} (hA : Lambda A 3) :
    ∃ B : Matrix (Fin 7) (Fin 7) ℕ,
      Lambda B 3 ∧
      per B = per A ∧
      per (compMat B) = per (compMat A) ∧
      Row7.ofVec (B 0) = r7 ∧
      (Row7.ofVec (B 1) = r7 ∨ Row7.ofVec (B 1) = r11 ∨
        Row7.ofVec (B 1) = r25 ∨ Row7.ofVec (B 1) = r56) ∧
      (∀ i : Fin 7, 2 ≤ i.val → (Row7.ofVec (B i)).ov0 ≤ (Row7.ofVec (B 1)).ov0) ∧
      (∀ i j : Fin 7, 2 ≤ i.val → i ≤ j →
        (Row7.ofVec (B i)).code ≤ (Row7.ofVec (B j)).code) := by
  classical
  let P0 : Finset (Fin 7) := Finset.univ.filter (fun j => A 0 j = 1)
  have hP0card : P0.card = 3 := by
    rw [card_filter_eq_sum (hA.1 0), hA.2.1 0]
  let Lall : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]
  have hLall_nd : Lall.Nodup := by decide
  have hLall_mem : ∀ x : Fin 7, x ∈ Lall ↔ x ∈ (Finset.univ : Finset (Fin 7)) := by
    intro x; fin_cases x <;> decide
  obtain ⟨τ0, _, _, hτ0⟩ :=
    perm_partition_list Finset.univ P0 (Finset.subset_univ _) Lall hLall_nd hLall_mem
  let A1 : Matrix (Fin 7) (Fin 7) ℕ := A.submatrix id τ0
  have hA1 : Lambda A1 3 := lambda_submatrix hA 1 τ0
  have hA1_r0 : ∀ j : Fin 7, A1 0 j = if j.val < 3 then 1 else 0 := by
    intro j
    have hjlt : j.val < Lall.length := by simp [Lall]
    have hget : Lall[j.val] = j := by fin_cases j <;> rfl
    have hiff : τ0 j ∈ P0 ↔ j.val < 3 := by
      simpa [hget, hP0card] using hτ0 j.val hjlt
    dsimp only [A1, Matrix.submatrix_apply, id_eq]
    by_cases hlt : j.val < 3
    · rw [if_pos hlt]
      exact (Finset.mem_filter.mp (hiff.mpr hlt)).2
    · rw [if_neg hlt]
      rcases hA.1 0 (τ0 j) with h0 | h1
      · exact h0
      · exact absurd (hiff.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)) hlt
  let ovFn : Fin 7 → ℕ := fun i => A1 i 0 + A1 i 1 + A1 i 2
  have hne : (Finset.univ.erase (0 : Fin 7)).Nonempty := ⟨1, by decide⟩
  obtain ⟨imax, himax_mem, himax_ge⟩ := Finset.exists_max_image _ ovFn hne
  have himax_ne0 : imax ≠ 0 := (Finset.mem_erase.mp himax_mem).1
  let σ1 : Equiv.Perm (Fin 7) := Equiv.swap 1 imax
  let A2 : Matrix (Fin 7) (Fin 7) ℕ := A1.submatrix σ1 id
  have hA2 : Lambda A2 3 := lambda_submatrix hA1 σ1 1
  have hσ1_0 : σ1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) himax_ne0.symm
  have hA2_r0 : ∀ j : Fin 7, A2 0 j = if j.val < 3 then 1 else 0 := by
    intro j
    simp [A2, Matrix.submatrix_apply, hσ1_0, hA1_r0]
  have hA2_ov : ∀ i : Fin 7, 1 ≤ i.val →
      A2 i 0 + A2 i 1 + A2 i 2 ≤ A2 1 0 + A2 1 1 + A2 1 2 := by
    intro i hi
    have hne0 : σ1 i ≠ 0 := by
      intro h0
      have : i = 0 := σ1.injective (h0.trans hσ1_0.symm)
      omega
    have hmem : σ1 i ∈ Finset.univ.erase (0 : Fin 7) :=
      Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩
    have hge := himax_ge (σ1 i) hmem
    simpa [A2, Matrix.submatrix_apply, σ1, ovFn] using hge
  let U1 : Finset (Fin 7) := {0, 1, 2}
  let U2 : Finset (Fin 7) := {3, 4, 5, 6}
  let P1 : Finset (Fin 7) := U1.filter (fun j => A2 1 j = 1)
  let P2 : Finset (Fin 7) := U2.filter (fun j => A2 1 j = 1)
  let L1 : List (Fin 7) := [0, 1, 2]
  let L2 : List (Fin 7) := [3, 4, 5, 6]
  obtain ⟨τ1a, hτ1a_out, hτ1a_in, hτ1a_mem⟩ :=
    perm_partition_list U1 P1 (Finset.filter_subset _ _) L1 (by decide)
      (fun x => by fin_cases x <;> decide)
  obtain ⟨τ1b, hτ1b_out, hτ1b_in, hτ1b_mem⟩ :=
    perm_partition_list U2 P2 (Finset.filter_subset _ _) L2 (by decide)
      (fun x => by fin_cases x <;> decide)
  let τ1 : Equiv.Perm (Fin 7) := τ1a * τ1b
  have hU1_iff : ∀ y : Fin 7, y ∈ U1 ↔ y.val < 3 := by
    intro y; fin_cases y <;> decide
  have hU2_iff : ∀ y : Fin 7, y ∈ U2 ↔ 3 ≤ y.val := by
    intro y; fin_cases y <;> decide
  have hτ1_U1 : ∀ j : Fin 7, j.val < 3 → τ1 j = τ1a j ∧ (τ1 j).val < 3 := by
    intro j hj
    have hjU1 : j ∈ U1 := (hU1_iff j).mpr hj
    have hjnotU2 : j ∉ U2 := by rw [hU2_iff]; omega
    have h1 : τ1 j = τ1a j := by simp [τ1, Equiv.Perm.mul_apply, hτ1b_out j hjnotU2]
    have h2 : τ1a j ∈ U1 := hτ1a_in j hjU1
    exact ⟨h1, by rw [h1]; exact (hU1_iff _).mp h2⟩
  have hτ1_U2 : ∀ j : Fin 7, 3 ≤ j.val → τ1 j = τ1b j ∧ 3 ≤ (τ1 j).val := by
    intro j hj
    have hjU2 : j ∈ U2 := (hU2_iff j).mpr hj
    have h2 : τ1b j ∈ U2 := hτ1b_in j hjU2
    have hnotU1 : τ1b j ∉ U1 := by
      rw [hU1_iff]
      have := (hU2_iff _).mp h2
      omega
    have h1 : τ1 j = τ1b j := by simp [τ1, Equiv.Perm.mul_apply, hτ1a_out (τ1b j) hnotU1]
    exact ⟨h1, by rw [h1]; exact (hU2_iff _).mp h2⟩
  let A3 : Matrix (Fin 7) (Fin 7) ℕ := A2.submatrix id τ1
  have hA3 : Lambda A3 3 := lambda_submatrix hA2 1 τ1
  have hA3_r0 : ∀ j : Fin 7, A3 0 j = if j.val < 3 then 1 else 0 := by
    intro j
    dsimp only [A3, Matrix.submatrix_apply, id_eq]
    rw [hA2_r0]
    by_cases hj : j.val < 3
    · rw [if_pos hj, if_pos (hτ1_U1 j hj).2]
    · rw [if_neg hj, if_neg (by have := (hτ1_U2 j (by omega)).2; omega)]
  have hA3_ov_eq : ∀ i : Fin 7,
      A3 i 0 + A3 i 1 + A3 i 2 = A2 i 0 + A2 i 1 + A2 i 2 := by
    intro i
    have hsum1 : A3 i 0 + A3 i 1 + A3 i 2 = ∑ j ∈ U1, A2 i (τ1 j) := by
      simp [A3, U1, Matrix.submatrix_apply, add_assoc]
    have hsum2 : A2 i 0 + A2 i 1 + A2 i 2 = ∑ j ∈ U1, A2 i j := by
      simp [U1, add_assoc]
    rw [hsum1, hsum2]
    refine Finset.sum_bij (fun j _ => τ1 j) ?_ ?_ ?_ ?_
    · intro j hj
      exact (hU1_iff _).mpr (hτ1_U1 j ((hU1_iff j).mp hj)).2
    · intro a _ b _ h; exact τ1.injective h
    · intro y hy
      refine ⟨τ1.symm y, ?_, τ1.apply_symm_apply y⟩
      by_contra hnot
      have hge3 : 3 ≤ (τ1.symm y).val := by
        have := mt (hU1_iff (τ1.symm y)).mpr hnot
        omega
      have hyge3 : 3 ≤ y.val := by
        simpa using (hτ1_U2 (τ1.symm y) hge3).2
      have hylt3 : y.val < 3 := (hU1_iff y).mp hy
      omega
    · intro _ _; rfl
  have hP1P2 : P1.card + P2.card = 3 := by
    rw [card_filter_eq_sum (hA2.1 1), card_filter_eq_sum (hA2.1 1)]
    have hdisj : Disjoint U1 U2 := by decide
    have hunion : U1 ∪ U2 = Finset.univ := by decide
    rw [← Finset.sum_union hdisj, hunion, hA2.2.1 1]
  have hA3_r1_lo : ∀ j : Fin 7, j.val < 3 → A3 1 j = if j.val < P1.card then 1 else 0 := by
    intro j hj
    have hjL : j.val < L1.length := by simp [L1]; omega
    have hget : L1[j.val] = j := by
      revert hj hjL
      fin_cases j <;> intro hj hjL <;> (try exact absurd hj (by decide)) <;> rfl
    have hiff : τ1a j ∈ P1 ↔ j.val < P1.card := by simpa [hget] using hτ1a_mem j.val hjL
    dsimp only [A3, Matrix.submatrix_apply, id_eq]
    rw [(hτ1_U1 j hj).1]
    by_cases hlt : j.val < P1.card
    · rw [if_pos hlt]
      exact (Finset.mem_filter.mp (hiff.mpr hlt)).2
    · rw [if_neg hlt]
      rcases hA2.1 1 (τ1a j) with h0 | h1
      · exact h0
      · exfalso
        have hmemU1 : τ1a j ∈ U1 := hτ1a_in j ((hU1_iff j).mpr hj)
        exact hlt (hiff.mp (Finset.mem_filter.mpr ⟨hmemU1, h1⟩))
  have hA3_r1_hi : ∀ j : Fin 7, 3 ≤ j.val → A3 1 j = if j.val - 3 < P2.card then 1 else 0 := by
    intro j hj
    have hjL : j.val - 3 < L2.length := by simp [L2]; omega
    have hget : L2[j.val - 3] = j := by
      revert hj hjL
      fin_cases j <;> intro hj hjL <;> (try exact absurd hj (by decide)) <;> rfl
    have hiff : τ1b j ∈ P2 ↔ j.val - 3 < P2.card := by simpa [hget] using hτ1b_mem (j.val - 3) hjL
    dsimp only [A3, Matrix.submatrix_apply, id_eq]
    rw [(hτ1_U2 j hj).1]
    by_cases hlt : j.val - 3 < P2.card
    · rw [if_pos hlt]
      exact (Finset.mem_filter.mp (hiff.mpr hlt)).2
    · rw [if_neg hlt]
      rcases hA2.1 1 (τ1b j) with h0 | h1
      · exact h0
      · exfalso
        have hmemU2 : τ1b j ∈ U2 := hτ1b_in j ((hU2_iff j).mpr hj)
        exact hlt (hiff.mp (Finset.mem_filter.mpr ⟨hmemU2, h1⟩))
  have hA3_r1 : Row7.ofVec (A3 1) = r7 ∨ Row7.ofVec (A3 1) = r11 ∨
      Row7.ofVec (A3 1) = r25 ∨ Row7.ofVec (A3 1) = r56 := by
    have h0 := hA3_r1_lo 0 (by decide); have h1 := hA3_r1_lo 1 (by decide)
    have h2 := hA3_r1_lo 2 (by decide)
    have h3 := hA3_r1_hi 3 (by decide); have h4 := hA3_r1_hi 4 (by decide)
    have h5 := hA3_r1_hi 5 (by decide); have h6 := hA3_r1_hi 6 (by decide)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] at h0 h1 h2 h3 h4 h5 h6
    have hP1cases : P1.card = 0 ∨ P1.card = 1 ∨ P1.card = 2 ∨ P1.card = 3 := by omega
    unfold Row7.ofVec r7 r11 r25 r56
    rw [h0, h1, h2, h3, h4, h5, h6]
    rcases hP1cases with h | h | h | h
    · simp [h, show P2.card = 3 by omega]
    · simp [h, show P2.card = 2 by omega]
    · simp [h, show P2.card = 1 by omega]
    · simp [h, show P2.card = 0 by omega]
  let keys : Fin 5 → ℕ := fun k => (Row7.ofVec (A3 ⟨k.val + 2, by omega⟩)).code
  let psort : Equiv.Perm (Fin 5) := Tuple.sort keys
  let σ2fun : Fin 7 → Fin 7 := fun i =>
    if h : i.val < 2 then i
    else ⟨(psort ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
  have hσ2inj : Function.Injective σ2fun := by
    intro a b hab
    dsimp only [σ2fun] at hab
    by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2 <;>
      simp only [ha, hb, ↓reduceDIte] at hab
    · exact hab
    · exfalso; have h := congrArg Fin.val hab; dsimp only at h; omega
    · exfalso; have h := congrArg Fin.val hab; dsimp only at h; omega
    · have hval : (psort ⟨a.val - 2, by omega⟩).val = (psort ⟨b.val - 2, by omega⟩).val := by
        have h := congrArg Fin.val hab; dsimp only at h; omega
      have heq := psort.injective (Fin.ext hval)
      have hsub : a.val - 2 = b.val - 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
  let σ2 : Equiv.Perm (Fin 7) := Equiv.ofBijective σ2fun (Finite.injective_iff_bijective.mp hσ2inj)
  let B : Matrix (Fin 7) (Fin 7) ℕ := A3.submatrix σ2 id
  have hB : Lambda B 3 := lambda_submatrix hA3 σ2 1
  have hσ2_0 : σ2 0 = 0 := rfl
  have hσ2_1 : σ2 1 = 1 := rfl
  refine ⟨B, hB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [B, A3, A2, A1, per_submatrix_id_left, per_submatrix_id_right]
  · simp only [B, A3, A2, A1, compMat_submatrix, per_submatrix_id_left, per_submatrix_id_right]
  · unfold Row7.ofVec r7
    have h0 := hA3_r0 0; have h1 := hA3_r0 1; have h2 := hA3_r0 2
    have h3 := hA3_r0 3; have h4 := hA3_r0 4; have h5 := hA3_r0 5; have h6 := hA3_r0 6
    simp [B, Matrix.submatrix_apply, hσ2_0, h0, h1, h2, h3, h4, h5, h6]
  · have hB1 : B 1 = A3 1 := by ext j; simp [B, Matrix.submatrix_apply, hσ2_1]
    rw [hB1]
    exact hA3_r1
  · intro i hi
    rw [row7_ov0_ofVec (hB.1 i), row7_ov0_ofVec (hB.1 1)]
    have hB1 : B 1 = A3 1 := by ext j; simp [B, Matrix.submatrix_apply, hσ2_1]
    have hσ2_ge2 : 2 ≤ (σ2 i).val := by
      change 2 ≤ (σ2fun i).val
      simp only [σ2fun, show ¬ i.val < 2 by omega, ↓reduceDIte]
      omega
    have hBi : B i = A3 (σ2 i) := by ext j; simp [B, Matrix.submatrix_apply]
    rw [hBi, hB1, hA3_ov_eq (σ2 i), hA3_ov_eq 1]
    exact hA2_ov (σ2 i) (by omega)
  · intro i j hi hij
    have hmono : Monotone (keys ∘ psort) := Tuple.monotone_sort keys
    have hj : 2 ≤ j.val := le_trans hi hij
    let i' : Fin 5 := ⟨i.val - 2, by omega⟩
    let j' : Fin 5 := ⟨j.val - 2, by omega⟩
    have hij' : i' ≤ j' := by show i.val - 2 ≤ j.val - 2; omega
    have hle := hmono hij'
    have hBi : (Row7.ofVec (B i)).code = keys (psort i') := by
      have : σ2 i = ⟨(psort i').val + 2, by omega⟩ := by
        change σ2fun i = _
        simp only [σ2fun, show ¬ i.val < 2 by omega, ↓reduceDIte, i']
      dsimp only [keys]
      congr 2
      ext c
      simp [B, Matrix.submatrix_apply, this]
    have hBj : (Row7.ofVec (B j)).code = keys (psort j') := by
      have : σ2 j = ⟨(psort j').val + 2, by omega⟩ := by
        change σ2fun j = _
        simp only [σ2fun, show ¬ j.val < 2 by omega, ↓reduceDIte, j']
      dsimp only [keys]
      congr 2
      ext c
      simp [B, Matrix.submatrix_apply, this]
    rw [hBi, hBj]
    exact hle

end Canonicalize

section DFSCheck

private def allRows7 : List Row7 :=
  [false, true].flatMap fun b6 =>
  [false, true].flatMap fun b5 =>
  [false, true].flatMap fun b4 =>
  [false, true].flatMap fun b3 =>
  [false, true].flatMap fun b2 =>
  [false, true].flatMap fun b1 =>
  [false, true].map fun b0 => ⟨b0, b1, b2, b3, b4, b5, b6⟩

private def rows3 : List Row7 := allRows7.filter (fun r => r.pop == 3)

private def candsFor (ov : ℕ) : List Row7 := rows3.filter (fun r => r.ov0.ble ov)

private def checkList (step : Row7 → List Row7 → Bool) : List Row7 → Bool
  | [] => true
  | m :: ms => step m ms && checkList step ms

private def checkDFS : ℕ → List Row7 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List Row7 → Bool
  | 0, _, c0, c1, c2, c3, c4, c5, c6, acc =>
    if c0 == 3 && c1 == 3 && c2 == 3 && c3 == 3 && c4 == 3 && c5 == 3 && c6 == 3 then
      match acc with
      | [r6, r5, r4, r3, r2, r1, r0] => check7 r0 r1 r2 r3 r4 r5 r6
      | _ => false
    else true
  | rem + 1, cs, c0, c1, c2, c3, c4, c5, c6, acc =>
    if (4).ble c0 || (4).ble c1 || (4).ble c2 || (4).ble c3 || (4).ble c4 || (4).ble c5 || (4).ble c6 ||
       (c0 + (rem + 1)).ble 2 || (c1 + (rem + 1)).ble 2 || (c2 + (rem + 1)).ble 2 ||
       (c3 + (rem + 1)).ble 2 || (c4 + (rem + 1)).ble 2 || (c5 + (rem + 1)).ble 2 ||
       (c6 + (rem + 1)).ble 2 then true
    else
      checkList (fun m ms =>
        let c0' := badd m.b0 c0
        let c1' := badd m.b1 c1
        let c2' := badd m.b2 c2
        let c3' := badd m.b3 c3
        let c4' := badd m.b4 c4
        let c5' := badd m.b5 c5
        let c6' := badd m.b6 c6
        if (4).ble c0' || (4).ble c1' || (4).ble c2' || (4).ble c3' ||
           (4).ble c4' || (4).ble c5' || (4).ble c6' then true
        else checkDFS rem (m :: ms) c0' c1' c2' c3' c4' c5' c6' (m :: acc)) cs

private def sumCol (rs : List Row7) (j : Fin 7) : ℕ :=
  (rs.map (fun r => r.get j)).sum

private lemma row7_get_le_one (r : Row7) (j : Fin 7) : r.get j ≤ 1 := by
  fin_cases j <;> simp only [Row7.get, b2n] <;> split_ifs <;> omega

private lemma sumCol_le_len (rs : List Row7) (j : Fin 7) : sumCol rs j ≤ rs.length := by
  induction rs with
  | nil => simp [sumCol]
  | cons r rs ih =>
    simp only [sumCol, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := row7_get_le_one r j
    omega

private lemma checkList_true {step : Row7 → List Row7 → Bool} {cs : List Row7}
    (h : checkList step cs = true) :
    ∀ {m : Row7} {pre suf : List Row7}, cs = pre ++ m :: suf → step m suf = true := by
  induction cs with
  | nil =>
    intro m pre suf heq
    cases pre <;> simp at heq
  | cons x xs ih =>
    simp only [checkList, Bool.and_eq_true] at h
    intro m pre suf heq
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact h.1
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact ih h.2 heq.2

private lemma checkDFS_sound (rem : ℕ) :
    ∀ (cs : List Row7) (c0 c1 c2 c3 c4 c5 c6 : ℕ) (acc : List Row7),
      cs.Pairwise (fun a b => a.code < b.code) →
      checkDFS rem cs c0 c1 c2 c3 c4 c5 c6 acc = true →
      ∀ (rs : List Row7) (r0 r1 r2 r3 r4 r5 r6 : Row7),
        rs.length = rem →
        (∀ r ∈ rs, r ∈ cs) →
        rs.Pairwise (fun a b => a.code ≤ b.code) →
        c0 + sumCol rs 0 = 3 → c1 + sumCol rs 1 = 3 → c2 + sumCol rs 2 = 3 →
        c3 + sumCol rs 3 = 3 → c4 + sumCol rs 4 = 3 → c5 + sumCol rs 5 = 3 →
        c6 + sumCol rs 6 = 3 →
        rs.reverse ++ acc = [r6, r5, r4, r3, r2, r1, r0] →
        check7 r0 r1 r2 r3 r4 r5 r6 = true := by
  induction rem with
  | zero =>
    intro cs c0 c1 c2 c3 c4 c5 c6 acc _ hchk rs r0 r1 r2 r3 r4 r5 r6
      hlen _ _ h0 h1 h2 h3 h4 h5 h6 hacc
    cases rs with
    | nil =>
      simp only [List.reverse_nil, List.nil_append] at hacc
      subst hacc
      simp only [sumCol, List.map_nil, List.sum_nil, add_zero] at h0 h1 h2 h3 h4 h5 h6
      simp only [checkDFS, h0, h1, h2, h3, h4, h5, h6, beq_self_eq_true, Bool.and_self,
        ↓reduceIte] at hchk
      exact hchk
    | cons _ _ => simp at hlen
  | succ rem ih =>
    intro cs c0 c1 c2 c3 c4 c5 c6 acc hcs_sorted hchk rs r0 r1 r2 r3 r4 r5 r6
      hlen hmem hpw h0 h1 h2 h3 h4 h5 h6 hacc
    cases rs with
    | nil => simp at hlen
    | cons r rs' =>
      have s0 := sumCol_le_len (r :: rs') 0; have s1 := sumCol_le_len (r :: rs') 1
      have s2 := sumCol_le_len (r :: rs') 2; have s3 := sumCol_le_len (r :: rs') 3
      have s4 := sumCol_le_len (r :: rs') 4; have s5 := sumCol_le_len (r :: rs') 5
      have s6 := sumCol_le_len (r :: rs') 6
      have hnotprune :
          ((4).ble c0 || (4).ble c1 || (4).ble c2 || (4).ble c3 || (4).ble c4 || (4).ble c5 ||
            (4).ble c6 || (c0 + (rem + 1)).ble 2 || (c1 + (rem + 1)).ble 2 ||
            (c2 + (rem + 1)).ble 2 || (c3 + (rem + 1)).ble 2 || (c4 + (rem + 1)).ble 2 ||
            (c5 + (rem + 1)).ble 2 || (c6 + (rem + 1)).ble 2) = false := by
        rw [Bool.eq_false_iff, ne_eq]
        simp only [Bool.or_eq_true, Nat.ble_eq]
        omega
      simp only [checkDFS, hnotprune, Bool.false_eq_true, ↓reduceIte] at hchk
      obtain ⟨pre, suf, hcs_eq⟩ := List.append_of_mem (hmem r (by simp))
      have hstep := checkList_true hchk hcs_eq
      have hb (j : Fin 7) (b : Bool) (cj : ℕ) (hb_eq : r.get j = b2n b)
          (hj : cj + sumCol (r :: rs') j = 3) :
          badd b cj + sumCol rs' j = 3 ∧ badd b cj ≤ 3 := by
        have hsum : sumCol (r :: rs') j = b2n b + sumCol rs' j := by
          simp only [sumCol, List.map_cons, List.sum_cons, hb_eq]
        rw [hsum] at hj
        cases b <;> simp only [badd, b2n, Bool.false_eq_true, ↓reduceIte] at hj ⊢ <;> omega
      have h0' := hb 0 r.b0 c0 rfl h0; have h1' := hb 1 r.b1 c1 rfl h1
      have h2' := hb 2 r.b2 c2 rfl h2; have h3' := hb 3 r.b3 c3 rfl h3
      have h4' := hb 4 r.b4 c4 rfl h4; have h5' := hb 5 r.b5 c5 rfl h5
      have h6' := hb 6 r.b6 c6 rfl h6
      have hnotpick :
          ((4).ble (badd r.b0 c0) || (4).ble (badd r.b1 c1) || (4).ble (badd r.b2 c2) ||
            (4).ble (badd r.b3 c3) || (4).ble (badd r.b4 c4) || (4).ble (badd r.b5 c5) ||
            (4).ble (badd r.b6 c6)) = false := by
        rw [Bool.eq_false_iff, ne_eq]
        simp only [Bool.or_eq_true, Nat.ble_eq]
        omega
      simp only [hnotpick, Bool.false_eq_true, ↓reduceIte] at hstep
      have hcs_app := List.pairwise_append.mp (hcs_eq ▸ hcs_sorted)
      have hmem' : ∀ x ∈ rs', x ∈ r :: suf := by
        intro x hx
        have hxcs : x ∈ pre ++ r :: suf := hcs_eq ▸ hmem x (List.mem_cons_of_mem _ hx)
        rcases List.mem_append.mp hxcs with hxpre | hxsuf
        · exfalso
          have hlt : x.code < r.code := hcs_app.2.2 x hxpre r List.mem_cons_self
          have hle : r.code ≤ x.code := (List.pairwise_cons.mp hpw).1 x hx
          omega
        · exact hxsuf
      exact ih (r :: suf) (badd r.b0 c0) (badd r.b1 c1) (badd r.b2 c2) (badd r.b3 c3)
        (badd r.b4 c4) (badd r.b5 c5) (badd r.b6 c6) (r :: acc) hcs_app.2.1 hstep
        rs' r0 r1 r2 r3 r4 r5 r6 (by simpa using hlen) hmem' (List.pairwise_cons.mp hpw).2
        h0'.1 h1'.1 h2'.1 h3'.1 h4'.1 h5'.1 h6'.1
        (by simpa [List.reverse_cons, List.append_assoc] using hacc)

private lemma mem_allRows7 (r : Row7) : r ∈ allRows7 := by
  rcases r with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  have hbool : ∀ b : Bool, b ∈ [false, true] := fun b => by cases b <;> simp
  simp only [allRows7, List.mem_flatMap, List.mem_map]
  exact ⟨b6, hbool b6, b5, hbool b5, b4, hbool b4, b3, hbool b3, b2, hbool b2,
    b1, hbool b1, b0, hbool b0, rfl⟩

private lemma mem_candsFor {r : Row7} {ov : ℕ} (hp : r.pop = 3) (hov : r.ov0 ≤ ov) :
    r ∈ candsFor ov := by
  unfold candsFor rows3
  simp [List.mem_filter, mem_allRows7 r, hp, Nat.ble_eq, hov]

private lemma candsFor_sorted_3 : (candsFor 3).Pairwise (fun a b => a.code < b.code) := by decide
private lemma candsFor_sorted_2 : (candsFor 2).Pairwise (fun a b => a.code < b.code) := by decide
private lemma candsFor_sorted_1 : (candsFor 1).Pairwise (fun a b => a.code < b.code) := by decide
private lemma candsFor_sorted_0 : (candsFor 0).Pairwise (fun a b => a.code < b.code) := by decide

private theorem check_ov0 :
    checkDFS 5 (candsFor 0) 1 1 1 1 1 1 0 [r56, r7] = true := by
  decide +kernel

private theorem check_ov1 :
    checkDFS 5 (candsFor 1) 2 1 1 1 1 0 0 [r25, r7] = true := by
  decide +kernel

private theorem check_ov3 :
    checkDFS 5 (candsFor 3) 2 2 2 0 0 0 0 [r7, r7] = true := by
  decide +kernel

private theorem check_ov2 :
    checkDFS 5 (candsFor 2) 2 2 1 1 0 0 0 [r11, r7] = true := by
  decide +kernel

private lemma lambda3_bounds {A : Matrix (Fin 7) (Fin 7) ℕ} (hA : Lambda A 3) :
    24 ≤ per A ∧ 144 ≤ per (compMat A) := by
  obtain ⟨B, hB, hperB, hperC, hB0, hB1, hov, hsort⟩ := canonicalize_lambda3 hA
  rw [← hperB, ← hperC]
  let w0 := Row7.ofVec (B 0); let w1 := Row7.ofVec (B 1); let w2 := Row7.ofVec (B 2)
  let w3 := Row7.ofVec (B 3); let w4 := Row7.ofVec (B 4); let w5 := Row7.ofVec (B 5)
  let w6 := Row7.ofVec (B 6)
  let rs : List Row7 := [w2, w3, w4, w5, w6]
  have hacc : rs.reverse ++ [w1, w0] = [w6, w5, w4, w3, w2, w1, w0] := rfl
  have hpw : rs.Pairwise (fun a b => a.code ≤ b.code) := by
    simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨⟨hsort 2 3 (by decide) (by decide), hsort 2 4 (by decide) (by decide),
      hsort 2 5 (by decide) (by decide), hsort 2 6 (by decide) (by decide)⟩,
      ⟨hsort 3 4 (by decide) (by decide), hsort 3 5 (by decide) (by decide),
      hsort 3 6 (by decide) (by decide)⟩,
      ⟨hsort 4 5 (by decide) (by decide), hsort 4 6 (by decide) (by decide)⟩,
      hsort 5 6 (by decide) (by decide), fun _ h => h.elim, List.Pairwise.nil⟩
  have hcol (j : Fin 7) : w0.get j + w1.get j + sumCol rs j = 3 := by
    have hsum := hB.2.2 j
    rw [univ_fin7] at hsum
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true] at hsum
    simp only [sumCol, rs, w0, w1, w2, w3, w4, w5, w6, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, row7_get_ofVec (hB.1 _)]
    omega
  have hmem_rs (ov : ℕ) (hov1 : w1.ov0 = ov) : ∀ r ∈ rs, r ∈ candsFor ov := by
    intro r hr
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact mem_candsFor (by rw [row7_pop_ofVec (hB.1 2), hB.2.1 2]) (hov1 ▸ hov 2 (by decide))
    · exact mem_candsFor (by rw [row7_pop_ofVec (hB.1 3), hB.2.1 3]) (hov1 ▸ hov 3 (by decide))
    · exact mem_candsFor (by rw [row7_pop_ofVec (hB.1 4), hB.2.1 4]) (hov1 ▸ hov 4 (by decide))
    · exact mem_candsFor (by rw [row7_pop_ofVec (hB.1 5), hB.2.1 5]) (hov1 ▸ hov 5 (by decide))
    · exact mem_candsFor (by rw [row7_pop_ofVec (hB.1 6), hB.2.1 6]) (hov1 ▸ hov 6 (by decide))
  have finish {c0 c1 c2 c3 c4 c5 c6 ov : ℕ}
      (hsorted : (candsFor ov).Pairwise (fun a b => a.code < b.code))
      (hchk : checkDFS 5 (candsFor ov) c0 c1 c2 c3 c4 c5 c6 [w1, w0] = true)
      (hov1 : w1.ov0 = ov)
      (hc0 : c0 = w0.get 0 + w1.get 0) (hc1 : c1 = w0.get 1 + w1.get 1)
      (hc2 : c2 = w0.get 2 + w1.get 2) (hc3 : c3 = w0.get 3 + w1.get 3)
      (hc4 : c4 = w0.get 4 + w1.get 4) (hc5 : c5 = w0.get 5 + w1.get 5)
      (hc6 : c6 = w0.get 6 + w1.get 6) :
      24 ≤ per B ∧ 144 ≤ per (compMat B) := by
    have h7 := checkDFS_sound 5 (candsFor ov) c0 c1 c2 c3 c4 c5 c6 [w1, w0] hsorted hchk
      rs w0 w1 w2 w3 w4 w5 w6 rfl (hmem_rs ov hov1) hpw
      (by rw [hc0]; exact hcol 0) (by rw [hc1]; exact hcol 1) (by rw [hc2]; exact hcol 2)
      (by rw [hc3]; exact hcol 3) (by rw [hc4]; exact hcol 4) (by rw [hc5]; exact hcol 5)
      (by rw [hc6]; exact hcol 6) hacc
    exact check7_sound hB.1 h7
  rcases hB1 with hB1 | hB1 | hB1 | hB1
  · exact finish candsFor_sorted_3
      (by change checkDFS 5 (candsFor 3) 2 2 2 0 0 0 0 [Row7.ofVec (B 1), Row7.ofVec (B 0)] = true; rw [hB0, hB1]; exact check_ov3)
      (by change (Row7.ofVec (B 1)).ov0 = 3; rw [hB1]; decide)
      (by change 2 = (Row7.ofVec (B 0)).get 0 + (Row7.ofVec (B 1)).get 0; rw [hB0, hB1]; decide)
      (by change 2 = (Row7.ofVec (B 0)).get 1 + (Row7.ofVec (B 1)).get 1; rw [hB0, hB1]; decide)
      (by change 2 = (Row7.ofVec (B 0)).get 2 + (Row7.ofVec (B 1)).get 2; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 3 + (Row7.ofVec (B 1)).get 3; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 4 + (Row7.ofVec (B 1)).get 4; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 5 + (Row7.ofVec (B 1)).get 5; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 6 + (Row7.ofVec (B 1)).get 6; rw [hB0, hB1]; decide)
  · exact finish candsFor_sorted_2
      (by change checkDFS 5 (candsFor 2) 2 2 1 1 0 0 0 [Row7.ofVec (B 1), Row7.ofVec (B 0)] = true; rw [hB0, hB1]; exact check_ov2)
      (by change (Row7.ofVec (B 1)).ov0 = 2; rw [hB1]; decide)
      (by change 2 = (Row7.ofVec (B 0)).get 0 + (Row7.ofVec (B 1)).get 0; rw [hB0, hB1]; decide)
      (by change 2 = (Row7.ofVec (B 0)).get 1 + (Row7.ofVec (B 1)).get 1; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 2 + (Row7.ofVec (B 1)).get 2; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 3 + (Row7.ofVec (B 1)).get 3; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 4 + (Row7.ofVec (B 1)).get 4; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 5 + (Row7.ofVec (B 1)).get 5; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 6 + (Row7.ofVec (B 1)).get 6; rw [hB0, hB1]; decide)
  · exact finish candsFor_sorted_1
      (by change checkDFS 5 (candsFor 1) 2 1 1 1 1 0 0 [Row7.ofVec (B 1), Row7.ofVec (B 0)] = true; rw [hB0, hB1]; exact check_ov1)
      (by change (Row7.ofVec (B 1)).ov0 = 1; rw [hB1]; decide)
      (by change 2 = (Row7.ofVec (B 0)).get 0 + (Row7.ofVec (B 1)).get 0; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 1 + (Row7.ofVec (B 1)).get 1; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 2 + (Row7.ofVec (B 1)).get 2; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 3 + (Row7.ofVec (B 1)).get 3; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 4 + (Row7.ofVec (B 1)).get 4; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 5 + (Row7.ofVec (B 1)).get 5; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 6 + (Row7.ofVec (B 1)).get 6; rw [hB0, hB1]; decide)
  · exact finish candsFor_sorted_0
      (by change checkDFS 5 (candsFor 0) 1 1 1 1 1 1 0 [Row7.ofVec (B 1), Row7.ofVec (B 0)] = true; rw [hB0, hB1]; exact check_ov0)
      (by change (Row7.ofVec (B 1)).ov0 = 0; rw [hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 0 + (Row7.ofVec (B 1)).get 0; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 1 + (Row7.ofVec (B 1)).get 1; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 2 + (Row7.ofVec (B 1)).get 2; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 3 + (Row7.ofVec (B 1)).get 3; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 4 + (Row7.ofVec (B 1)).get 4; rw [hB0, hB1]; decide)
      (by change 1 = (Row7.ofVec (B 0)).get 5 + (Row7.ofVec (B 1)).get 5; rw [hB0, hB1]; decide)
      (by change 0 = (Row7.ofVec (B 0)).get 6 + (Row7.ofVec (B 1)).get 6; rw [hB0, hB1]; decide)

end DFSCheck

theorem main : OMA.R_minc_ryser_design_minimum_permanent_R1.H1 := by
  refine ⟨⟨D3, isDesign_D3, fun A hA => ?_⟩, ⟨D4, isDesign_D4, fun A hA => ?_⟩⟩
  · rw [per_D3_and_D4.1]
    exact (lambda3_bounds hA).1
  · rw [per_D3_and_D4.2]
    have hC : Lambda (compMat A) 3 := lambda_compMat (by decide) hA
    have hbd := (lambda3_bounds hC).2
    rwa [compMat_compMat hA.1] at hbd

end OMA.P_minc_ryser_design_minimum_permanent_R1_H1

theorem OMA.solution : OMA.R_minc_ryser_design_minimum_permanent_R1.H1 :=
  OMA.P_minc_ryser_design_minimum_permanent_R1_H1.main
