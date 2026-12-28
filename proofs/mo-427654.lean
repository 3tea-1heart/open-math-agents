import OMAStatements.S_mo_427654
import Mathlib

-- Problem: mo-427654
-- Upstream: https://mathoverflow.net/questions/427654
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_427654

open OMA.S_mo_427654
open scoped Matrix

variable {K L : ℕ} {R : Type} [CommRing R]

theorem kron_mul (A C : Matrix (Fin K) (Fin K) R) (B D : Matrix (Fin L) (Fin L) R) :
    kron A B * kron C D = kron (A * C) (B * D) :=
  (Matrix.mul_kronecker_mul A C B D).symm

theorem kron_one : kron (1 : Matrix (Fin K) (Fin K) R) (1 : Matrix (Fin L) (Fin L) R) = 1 :=
  Matrix.one_kronecker_one

theorem conjugate (A B : Matrix (Fin L) (Fin L) R)
    (C U W : Matrix (Fin K) (Fin K) R) (μ : Fin K → R)
    (h : W * U = 1) (hC : W * C * U = Matrix.diagonal μ) :
    kron W (1 : Matrix (Fin L) (Fin L) R) * (kron 1 A + kron C B) *
      kron U (1 : Matrix (Fin L) (Fin L) R) = blockDiag (fun k => A + μ k • B) := by
  simp only [mul_add, add_mul, kron_mul, mul_one, one_mul, h, hC]
  ext ⟨i,p⟩ ⟨j,q⟩
  by_cases hij : i = j <;> simp [kron, blockDiag, Matrix.one_apply, Matrix.diagonal_apply, hij]

theorem block_mul (A B : Fin K → Matrix (Fin L) (Fin L) R) :
    blockDiag A * blockDiag B = blockDiag (fun i => A i * B i) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, blockDiag, ite_mul, Finset.sum_ite_irrel]
  split <;> simp_all

theorem block_diagonal (d : Fin K → Fin L → R) :
    blockDiag (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun idx : Fin K × Fin L => d idx.1 idx.2) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  simp [blockDiag, Matrix.diagonal_apply, ite_and]

theorem decomp (A B : Matrix (Fin L) (Fin L) R) :
      blockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (pathAdj K R) B ∧
      periodicBlockTridiag (fun _ : Fin K => A) B = kron 1 A + kron (cycleAdj K R) B := by
  constructor <;> ext ⟨i,p⟩ ⟨j,q⟩ <;> by_cases h : i = j <;>
    simp [blockTridiag, periodicBlockTridiag, kron, pathAdj, cycleAdj, Matrix.one_apply, h,
      add_mul, ite_mul, add_assoc]

theorem fourier_inverse (ω t : R) (hK : 0 < K) (hω : ω ^ K = 1)
    (ht : t * (K : R) = 1)
    (hs : ∀ d : ℕ, 0 < d → d < K → ∑ j : Fin K, ω ^ (d * j.val) = 0) :
    (t • dftMatrix K (ω ^ (K - 1))) * dftMatrix K ω = 1 := by
  ext i j
  have hd : ((K - 1) * i.val + j.val) % K = 0 ↔ i = j := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simp [Nat.cast_sub hK, neg_add_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Fin.is_lt, Fin.val_inj]
  have hp (k : Fin K) : (t * (ω ^ (K - 1)) ^ (i.val * k.val)) * ω ^ (k.val * j.val) =
      t * ω ^ ((((K - 1) * i.val + j.val) % K) * k.val) := by
    rw [mul_assoc, ← pow_mul, ← pow_add, pow_mul ω (_ % K), ← pow_eq_pow_mod _ hω, ← pow_mul]
    congr 2; ring
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dftMatrix, Matrix.of_apply, hp,
    ← Finset.mul_sum, Matrix.one_apply]
  by_cases hij : i = j
  · rw [hd.mpr hij, if_pos hij]
    simp [ht]
  · simp [hij, hs _ (Nat.pos_of_ne_zero fun h => hij (hd.mp h)) (Nat.mod_lt _ hK)]

theorem fourier_cycle (ω : R) (hK : 0 < K) (hω : ω ^ K = 1) :
    cycleAdj K R * dftMatrix K ω = dftMatrix K ω *
      Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) := by
  obtain _ | n := K
  · omega
  ext i k
  have ha (j : Fin (n+1)) : (i.val + 1) % (n+1) = j.val ↔ i + 1 = j := by
    simp [Fin.ext_iff, Fin.val_add]
  have hb (j : Fin (n+1)) : (j.val + 1) % (n+1) = i.val ↔ j = i - 1 := by
    simp [eq_sub_iff_add_eq, Fin.ext_iff, Fin.val_add]
  have hm (a : ℕ) : ω ^ (a % (n+1) * k.val) = ω ^ (a * k.val) := by
    rw [pow_mul, ← pow_eq_pow_mod a hω, ← pow_mul]
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [cycleAdj, dftMatrix, Matrix.of_apply, ha, hb, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [sub_eq_add_neg, Fin.val_add, Fin.coe_neg_one, Fin.val_one', hm, add_mul, pow_add,
    Nat.add_sub_cancel, one_mul, mul_add]

end OMA.Aux_mo_427654

section
open OMA.S_mo_427654 OMA.Aux_mo_427654

theorem OMA.solution : type_of% @OMA.S_mo_427654.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L R _ _ A B hA hB
    have ha (i p q) : star (A i q p) = A i p q := congrFun₂ (hA i) p q
    have hb (p q) : star (B q p) = B p q := congrFun₂ hB p q
    constructor <;> ext ⟨i,p⟩ ⟨j,q⟩ <;> by_cases h : i = j <;>
      simp [adjoint, blockTridiag, periodicBlockTridiag, apply_ite star, eq_comm (a := j), or_comm,
        add_comm, add_left_comm, ha, hb, h]
  · intro K L R _ A hL hA i j p q h
    simp only [blockTridiag, Matrix.of_apply, Matrix.one_apply]
    split_ifs with hij hn hpq
    · subst j
      exact hA i _ _ (by omega)
    · subst q
      rcases hn with hn | hn <;> rw [← hn, Nat.add_mul] at h <;> omega
    all_goals rfl
  · exact fun _ _ _ _ A B => decomp A B
  · intro K L R _ A B C U W μ V Vinv lam h hC hV hD
    dsimp only
    have hc := conjugate A B C U W μ h hC
    refine ⟨?_, hc, ?_⟩
    · rw [mul_assoc, ← mul_assoc (kron _ _), kron_mul, h, mul_one, kron_one, one_mul, block_mul,
        funext hV]
      simpa using block_diagonal fun (_ : Fin K) (_ : Fin L) => (1 : R)
    · have := congrArg (blockDiag Vinv * · * blockDiag V) hc
      simp only [block_mul, hD, block_diagonal] at this
      simpa only [mul_assoc] using this
  · intro K L R _ ω t A B hK hω ht hs
    dsimp only
    have h := fourier_inverse ω t hK hω ht hs
    have hD : (t • dftMatrix K (ω ^ (K - 1))) * cycleAdj K R * dftMatrix K ω =
        Matrix.diagonal (fun k : Fin K => ω ^ k.val + ω ^ ((K - 1) * k.val)) := by
      rw [mul_assoc, fourier_cycle ω hK hω, ← mul_assoc, h, one_mul]
    refine ⟨h, hD, ?_⟩
    rw [(decomp A B).2]
    exact conjugate A B _ _ _ _ h hD
  · intro K L R _ m hm0 hmK A B
    dsimp only
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [blockTridiag, splitBlockTridiag, interfaceCoupling, Matrix.of_apply,
      Matrix.add_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp_all
  · intro K L R _ hK A B
    dsimp only
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [periodicBlockTridiag, blockTridiag, interfaceCoupling, Matrix.of_apply,
      Matrix.add_apply, Fin.ext_iff]
    have step (a b : Fin K) : (a.val + 1) % K = b.val ↔ a.val + 1 = b.val ∨
        (a.val = K - 1 ∧ b.val = 0) := by
      have := b.isLt
      rcases (Nat.succ_le_of_lt a.isLt).eq_or_lt with h | h
      · rw [show a.val + 1 = K from h, Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt h]
        omega
    simp only [step]
    split_ifs <;> first | omega | simp_all
  · intro N r R _ Q Qinv d Z Zstar S lam dInv x hQi hQ hd he y U V w
    have h1 (v : Fin N → R) : Qinv.mulVec (Q.mulVec v) = v := by simp [hQi]
    have h2 (v : Fin N → R) : Q.mulVec (Qinv.mulVec v) = v := by simp [hQ]
    have he' : (Matrix.diagonal d).mulVec y + U.mulVec w = lam • y := by
      have := congrArg Qinv.mulVec he
      simpa only [y, U, V, w, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        ← Matrix.mulVec_mulVec, h1, h2] using this
    have hy α : y α = -(dInv α * (U.mulVec w) α) := by
      have hh := congrFun he' α
      simp only [Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hh
      linear_combination dInv α * hh - y α * hd α
    refine ⟨(h2 x).symm, hy, ?_⟩
    have hy' : (Matrix.diagonal dInv).mulVec (U.mulVec w) = -y := by
      funext α
      simp [Matrix.mulVec_diagonal, hy α]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hy', Matrix.mulVec_neg]
    exact add_neg_cancel w
  · intro K L R _ A lam v w hv hw hK h0
    let M := blockTridiag A (1 : Matrix (Fin L) (Fin L) R)
    have hu : M.mulVec (v - w) = lam • (v - w) := by
      rw [Matrix.mulVec_sub, hv, hw, smul_sub]
    have hz (j : Fin K) : ∀ p, (v - w) (j, p) = 0 := by
      induction j using WellFoundedLT.induction with
      | _ j ih =>
        intro p
        by_cases hj : j.val = 0
        · obtain rfl : j = ⟨0, hK⟩ := Fin.ext hj
          exact sub_eq_zero.mpr (h0 p)
        let i : Fin K := ⟨j.val - 1, by omega⟩
        have hi : i.val + 1 = j.val := by dsimp [i]; omega
        have hij : i < j := Fin.lt_def.mpr (by omega)
        have hrow : ∑ a, M (i,p) a * (v - w) a = lam * (v - w) (i,p) := congrFun hu (i,p)
        rw [ih i hij, mul_zero, Finset.sum_eq_single (j,p)] at hrow
        · simpa [M, blockTridiag, hij.ne, hi] using hrow
        · rintro ⟨k,q⟩ - hne
          by_cases hk : k < j
          · rw [ih k hk, mul_zero]
          have : j.val ≤ k.val := not_lt.mp hk
          simp only [M, blockTridiag, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
          split_ifs with h1 h2 h3
          · omega
          · exact absurd (Prod.ext (Fin.ext (show k.val = j.val by omega)) (Fin.ext h3.symm)) hne
          all_goals exact zero_mul _
        · simp
    funext a
    exact sub_eq_zero.mp (hz a.1 a.2)
  · intro L R _ h A hh H P Pinv
    have key : (h • H) * H = 1 ∧
        (h • H) * pathAdj 2 R * H =
          Matrix.diagonal (fun k : Fin 2 => if k.val = 0 then (1 : R) else -1) ∧
        (h • H) * cycleAdj 2 R * H =
          Matrix.diagonal (fun k : Fin 2 => if k.val = 0 then (2 : R) else -2) := by
      refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [H, pathAdj, cycleAdj, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first
          | linear_combination hh
          | linear_combination -hh
          | linear_combination 2 * hh
          | linear_combination -2 * hh
    obtain ⟨hH, hp, hc⟩ := key
    refine ⟨(kron_mul _ _ _ _).trans (by rw [hH, mul_one, kron_one]), ?_, ?_⟩
    · rw [(decomp A 1).1]
      refine (conjugate A 1 _ _ _ _ hH hp).trans ?_
      simp [ite_smul, add_ite, sub_eq_add_neg]
    · rw [(decomp A 1).2]
      refine (conjugate A 1 _ _ _ _ hH hc).trans ?_
      simp [ite_smul, add_ite, sub_eq_add_neg]

end
