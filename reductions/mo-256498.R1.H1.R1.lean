import OMAReductions.R_mo_256498_R1

-- Reduction mo-256498.R1.H1.R1 of step mo-256498.R1.H1
-- Credit: @leonardofz

namespace OMA.R_mo_256498_R1_H1_R1

/- Okada's determinant and the holonomic ansatz of Koutschan, Kauers and
Zeilberger, A proof of George Andrews' and David Robbins' q-TSPP conjecture,
arXiv:1002.4384, sections 2-3. The indices below start at zero.
H1 is the combinatorial square identity. H2 asks only for a polynomial
column certificate, with a free nonzero multiplier to clear denominators.
We prove the determinant induction over ℤ[X] and resolve the sign at zero. -/
open OMA.S_mo_256498 Polynomial Matrix

def H1 : Prop :=
  let g : ℕ → ℕ → ℤ[X] :=
    Nat.rec (motive := fun _ => ℕ → ℤ[X]) (fun j => if j = 0 then 1 else 0)
      (fun _ p j => Nat.casesOn j 1 (fun k => X^(k+1)*p (k+1) + p k))
  let a (i j : ℕ) : ℤ[X] :=
    X^(i+j+1) * (g (i+j) i + X * g (i+j+1) (i+1)) +
    (if i = j then 1 + X^(i+1) else 0) - (if i = j+1 then 1 else 0)
  ∀ n : ℕ, (Matrix.of fun i j : Fin n => a i.val j.val).det = orbitEnumerator n ^ 2

def H2 : Prop :=
  let g : ℕ → ℕ → ℤ[X] :=
    Nat.rec (motive := fun _ => ℕ → ℤ[X]) (fun j => if j = 0 then 1 else 0)
      (fun _ p j => Nat.casesOn j 1 (fun k => X^(k+1)*p (k+1) + p k))
  let a (i j : ℕ) : ℤ[X] :=
    X^(i+j+1) * (g (i+j) i + X * g (i+j+1) (i+1)) +
    (if i = j then 1 + X^(i+1) else 0) - (if i = j+1 then 1 else 0)
  let D (m : ℕ) : ℤ[X] := ∏ p : Orbit m, (1 - X ^ orbitIndex p)
  let N (m : ℕ) : ℤ[X] := ∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1))
  ∀ n : ℕ, ∃ (z : ℤ[X]) (c : Fin (n+1) → ℤ[X]), z ≠ 0 ∧
    c (Fin.last n) = z * D (n+1)^2 * N n^2 ∧
    (Matrix.of fun i j : Fin (n+1) => a i.val j.val) *ᵥ c =
      Pi.single (Fin.last n) (z * N (n+1)^2 * D n^2)

open Matrix Polynomial

lemma byCertificate (a : ℕ → ℕ → ℤ[X]) (D N : ℕ → ℤ[X])
    (D0 : D 0 = 1) (N0 : N 0 = 1) (nz : ∀ n, N n ≠ 0)
    (cert : ∀ n : ℕ, ∃ (z : ℤ[X]) (c : Fin (n+1) → ℤ[X]), z ≠ 0 ∧
      c (Fin.last n) = z * D (n+1)^2 * N n^2 ∧
      (Matrix.of fun i j : Fin (n+1) => a i.val j.val) *ᵥ c =
        Pi.single (Fin.last n) (z * N (n+1)^2 * D n^2)) :
    ∀ n : ℕ, (Matrix.of fun i j : Fin n => a i.val j.val).det * D n^2 = N n^2 := by
  intro n
  induction n with
  | zero => simp [D0,N0]
  | succ n ih =>
    obtain ⟨z,c,hz,hl,hc⟩ := cert n
    let A := Matrix.of fun i j : Fin (n+1) => a i.val j.val
    let B := Matrix.of fun i j : Fin n => a i.val j.val
    have co : A.adjugate (Fin.last n) (Fin.last n) = B.det := by
      rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.val_last,
        pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      rfl
    have eq := congrArg (fun v => A.adjugate *ᵥ v) hc
    change A.adjugate *ᵥ A *ᵥ c = _ at eq
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_single] at eq
    have e := congrFun eq (Fin.last n)
    change A.det * c (Fin.last n) =
      A.adjugate (Fin.last n) (Fin.last n) * (z * N (n+1)^2 * D n^2) at e
    rw [co,hl] at e
    change B.det * D n^2 = N n^2 at ih
    apply mul_right_cancel₀ (mul_ne_zero hz (pow_ne_zero 2 (nz n)))
    change A.det * D (n+1)^2 * _ = _
    calc
      _ = A.det * (z * D (n+1)^2 * N n^2) := by ring
      _ = _ := e
      _ = N (n+1)^2 * (z * (B.det * D n^2)) := by ring
      _ = _ := by rw [ih]

theorem main : H1 → H2 → OMA.R_mo_256498_R1.H1 := by
  intro count cert m
  let g : ℕ → ℕ → ℤ[X] :=
    Nat.rec (motive := fun _ => ℕ → ℤ[X]) (fun j => if j = 0 then 1 else 0)
      (fun _ p j => Nat.casesOn j 1 (fun k => X^(k+1)*p (k+1) + p k))
  let a (i j : ℕ) : ℤ[X] :=
    X^(i+j+1) * (g (i+j) i + X * g (i+j+1) (i+1)) +
    (if i = j then 1 + X^(i+1) else 0) - (if i = j+1 then 1 else 0)
  let D (m : ℕ) : ℤ[X] := ∏ p : Orbit m, (1 - X ^ orbitIndex p)
  let N (m : ℕ) : ℤ[X] := ∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1))
  have empty : IsEmpty (Orbit 0) := ⟨fun p => Fin.elim0 p.val.1⟩
  have dn (n : ℕ) : (N n).eval 0 = 1 := by simp [N,eval_prod]
  have dd (n : ℕ) : (D n).eval 0 = 1 := by simp [D,eval_prod,orbitIndex]
  have nz (n : ℕ) : N n ≠ 0 := fun h => by simpa [h] using dn n
  have sq := byCertificate a D N (by simp [D]) (by simp [N]) nz cert m
  have hc : (Matrix.of fun i j : Fin m => a i.val j.val).det = orbitEnumerator m ^ 2 :=
    count m
  rw [hc, ← mul_pow] at sq
  change orbitEnumerator m * D m = N m
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
  · exact h
  · have eq := congrArg (Polynomial.eval (0 : ℤ)) h
    rw [eval_mul,dd,mul_one,eval_neg,dn] at eq
    have pos : 0 ≤ (orbitEnumerator m).eval 0 := by
      unfold orbitEnumerator
      rw [eval_finsetSum]
      apply Finset.sum_nonneg
      intro p _
      rw [eval_pow,eval_X]
      exact pow_nonneg (by decide) _
    omega
end OMA.R_mo_256498_R1_H1_R1
