import OMAReductions.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1_H2_R1

namespace OMA.P_oeis_a056921_band_600_1200

open Matrix

private def M (p k : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![1, (k : ZMod p); 1, (k : ZMod p) + 1]

private structure Mat4 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

private def matOne : Mat4 := ⟨1, 0, 0, 1⟩

private def matK (p k : ℕ) : Mat4 := ⟨1, k % p, 1, (k + 1) % p⟩

private def matMul (p : ℕ) (x y : Mat4) : Mat4 :=
  ⟨(x.a * y.a + x.b * y.c) % p, (x.a * y.b + x.b * y.d) % p,
   (x.c * y.a + x.d * y.c) % p, (x.c * y.b + x.d * y.d) % p⟩

private def toMat (p : ℕ) (m : Mat4) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  !![(m.a : ZMod p), (m.b : ZMod p); (m.c : ZMod p), (m.d : ZMod p)]

private theorem toMat_one (p : ℕ) : toMat p matOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, matOne]

private theorem toMat_matK (p k : ℕ) : toMat p (matK p k) = M p k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, matK, M, ZMod.natCast_mod]

private theorem toMat_mul (p : ℕ) (x y : Mat4) :
    toMat p (matMul p x y) = toMat p x * toMat p y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, matMul, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_mod]

private def prodBin (p : ℕ) : ℕ → ℕ → ℕ → Mat4
  | 0, n, k => if n = 0 then matOne else matK p k
  | d + 1, n, k =>
    let half := 2 ^ d
    if n ≤ half then prodBin p d n k
    else matMul p (prodBin p d (n - half) (k + half)) (prodBin p d half k)

private theorem toMat_prodBin (p d n k : ℕ) (hn : n ≤ 2 ^ d) :
    toMat p (prodBin p d n k) = ((List.range' k n).reverse.map (M p)).prod := by
  induction d generalizing n k with
  | zero =>
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl
    · simp [prodBin, toMat_one]
    · simp [prodBin, toMat_matK]
  | succ d ih =>
    simp only [prodBin]
    split_ifs with hle
    · exact ih n k hle
    · have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      rw [toMat_mul, ih (n - 2 ^ d) (k + 2 ^ d) (by omega), ih (2 ^ d) k le_rfl]
      rw [← List.prod_append, ← List.map_append, ← List.reverse_append]
      congr 3
      have h := List.range'_append (s := k) (m := 2 ^ d) (n := n - 2 ^ d) (step := 1)
      simp only [one_mul] at h
      rw [h]
      congr 1
      omega

private def runProd (p : ℕ) : Mat4 :=
  matMul p (prodBin p 11 ((p - 1) / 2) 1) (prodBin p 11 p 1)

private theorem entry_eq (p : ℕ) (hp : p ≤ 2048) :
    (((List.range' 1 ((p - 1) / 2)).reverse.map (M p)).prod *
     ((List.range' 1 p).reverse.map (M p)).prod) 0 1 =
      ((runProd p).b : ZMod p) := by
  have h : toMat p (runProd p) =
      ((List.range' 1 ((p - 1) / 2)).reverse.map (M p)).prod *
      ((List.range' 1 p).reverse.map (M p)).prod := by
    rw [runProd, toMat_mul, toMat_prodBin p 11 ((p - 1) / 2) 1 (by omega),
      toMat_prodBin p 11 p 1 (by omega)]
  rw [← h]
  rfl

private def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def noSmallFactor (p : ℕ) : Bool :=
  smallPrimes.all fun d => p % d != 0

private theorem noSmallFactor_of_prime (p : ℕ) (hlo : 600 < p) (hp : p.Prime) :
    noSmallFactor p = true := by
  rw [noSmallFactor, List.all_eq_true]
  intro d hd
  have hd_bounds : 1 < d ∧ d < p := by
    simp [smallPrimes] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

private def allBin (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else f lo
  | d + 1, lo, len =>
    let half := 2 ^ d
    if len ≤ half then allBin f d lo len
    else allBin f d lo half && allBin f d (lo + half) (len - half)

private theorem allBin_true (f : ℕ → Bool) (d lo len : ℕ) (hlen : len ≤ 2 ^ d)
    (h : allBin f d lo len = true) :
    ∀ x, lo ≤ x → x < lo + len → f x = true := by
  induction d generalizing lo len with
  | zero =>
    intro x hx1 hx2
    have hlen1 : len = 1 := by omega
    subst hlen1
    have hx : x = lo := by omega
    subst hx
    simpa [allBin] using h
  | succ d ih =>
    simp only [allBin] at h
    split_ifs at h with hle
    · exact ih lo len hle h
    · simp only [Bool.and_eq_true] at h
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      intro x hx1 hx2
      by_cases hx : x < lo + 2 ^ d
      · exact ih lo (2 ^ d) le_rfl h.1 x hx1 hx
      · exact ih (lo + 2 ^ d) (len - 2 ^ d) (by omega) h.2 x (by omega) (by omega)

private def checkOne (p : ℕ) : Bool :=
  !(p % 4 == 3 && noSmallFactor p) || (runProd p).b % p != 0

private theorem checkRange_true : allBin checkOne 10 601 600 = true := by decide

end OMA.P_oeis_a056921_band_600_1200

theorem OMA.solution : OMA.R_oeis_a056921_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hmod4
  change (((List.range' 1 ((p - 1) / 2)).reverse.map (OMA.P_oeis_a056921_band_600_1200.M p)).prod *
    ((List.range' 1 p).reverse.map (OMA.P_oeis_a056921_band_600_1200.M p)).prod) 0 1 ≠ 0
  rw [OMA.P_oeis_a056921_band_600_1200.entry_eq p (by omega)]
  have hall := OMA.P_oeis_a056921_band_600_1200.allBin_true
    OMA.P_oeis_a056921_band_600_1200.checkOne 10 601 600 (by omega)
    OMA.P_oeis_a056921_band_600_1200.checkRange_true p (by omega) (by omega)
  have hsf := OMA.P_oeis_a056921_band_600_1200.noSmallFactor_of_prime p hlo hp
  simp only [OMA.P_oeis_a056921_band_600_1200.checkOne, hmod4, hsf, beq_self_eq_true,
    Bool.and_self, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hall
  intro h0
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero] at h0
  exact hall h0
