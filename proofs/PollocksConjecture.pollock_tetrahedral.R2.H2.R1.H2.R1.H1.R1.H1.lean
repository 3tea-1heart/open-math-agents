import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1_H1_R1_H1

open Finset PollocksConjecture
open OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1 (six_tet)
open OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1_H1_R1
open scoped Classical

-- The odd case uses the factorization from the parent dyadic coverage lemma.
private lemma odd_cong (k a b : ℕ)
    (h : tetrahedral (2*a+1) ≡ tetrahedral (2*b+1) [MOD 2^k]) :
    a ≡ b [MOD 2^k] := by
  let c := 4*(a^2+a*b+b^2+3*a+3*b+2)+3
  have ho : c % 2 = 1 := by unfold c; omega
  have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)).pow_left k
  have hf : 3*tetrahedral (2*b+1) + c*a = 3*tetrahedral (2*a+1) + c*b := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    unfold c
    linear_combination six_tet (2*b+1) - six_tet (2*a+1)
  have hmod : 3*tetrahedral (2*b+1) ≡ 3*tetrahedral (2*a+1) [MOD 2^k] :=
    h.symm.mul_left 3
  exact (hmod.add_left_cancel (by rw [hf])).cancel_left_of_coprime hc

private lemma even_cong (k a b : ℕ) (hp : a % 2 = b % 2)
    (h : tetrahedral (2*a) ≡ tetrahedral (2*b) [MOD 2*2^k]) :
    a ≡ b [MOD 2^k] := by
  let g (n : ℕ) := 2*n^3 + 3*n^2 + n
  have hg (n : ℕ) : 3*tetrahedral (2*n) = 2*g n := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    unfold g
    linear_combination six_tet (2*n)
  have hh := (h.symm.mul_left 3)
  rw [hg, hg] at hh
  have hmod := hh.mul_left_cancel' (by decide : 2 ≠ 0)
  let c := 2*(a^2+a*b+b^2)+3*(a+b)+1
  have ho : c % 2 = 1 := by unfold c; omega
  have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)).pow_left k
  have hf : g b + c*a = g a + c*b := by dsimp [g,c]; ring
  exact (hmod.add_left_cancel (by rw [hf])).cancel_left_of_coprime hc

private lemma eq_of_cong_and_div {a b m : ℕ} (h : a ≡ b [MOD m])
    (hd : a / m = b / m) : a = b := by
  have hr : a % m = b % m := h
  rw [← Nat.mod_add_div a m, ← Nat.mod_add_div b m, hr, hd]

private lemma single_bound (k : ℕ) (x : ZMod (2*2^k)) :
    #{a : Fin (6*(2*2^k)) | (tetrahedral a.val : ZMod (2*2^k)) = x} ≤ 15 := by
  let m := 2^k
  let S : Finset (Fin (6*(2*m))) := univ.filter fun a => (tetrahedral a.val : ZMod (2*m)) = x
  let encode (a : S) : Fin 3 ⊕ (Fin 6 × Fin 2) :=
    if a.val.val % 2 = 1 then
      Sum.inl ⟨(a.val.val / 2) / (2*m), by
        have hb := a.val.isLt
        have hm : 0 < m := by dsimp [m]; positivity
        apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        omega⟩
    else
      Sum.inr (⟨(a.val.val / 2) / m, by
        have hb := a.val.isLt
        have hm : 0 < m := by dsimp [m]; positivity
        apply (Nat.div_lt_iff_lt_mul hm).mpr
        omega⟩, ⟨(a.val.val / 2) % 2, Nat.mod_lt _ (by decide)⟩)
  have hi : Function.Injective encode := by
    intro a b he
    let u := a.val.val / 2
    let v := b.val.val / 2
    have ha := (mem_filter.mp a.property).2
    have hb := (mem_filter.mp b.property).2
    have hs : tetrahedral a.val.val ≡ tetrahedral b.val.val [MOD 2*m] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (ha.trans hb.symm)
    have hv (huv : u = v) (hp : a.val.val % 2 = b.val.val % 2) : a = b := by
      apply Subtype.ext
      apply Fin.ext
      dsimp [u, v] at huv
      omega
    by_cases pa : a.val.val % 2 = 1 <;> by_cases pb : b.val.val % 2 = 1
    · apply hv _ (pa.trans pb.symm)
      have hda : a.val.val = 2*u+1 := by dsimp [u]; omega
      have hdb : b.val.val = 2*v+1 := by dsimp [v]; omega
      rw [hda, hdb] at hs
      have hh : 2*m = 2^(k+1) := by simp [m, pow_succ, mul_comm]
      rw [hh] at hs
      have hc := odd_cong (k+1) u v hs
      rw [← hh] at hc
      have hd : u / (2*m) = v / (2*m) := by simpa [encode, pa, pb, u, v] using he
      exact eq_of_cong_and_div hc hd
    · simp [encode, pa, pb] at he
    · simp [encode, pa, pb] at he
    · apply hv _ (by omega)
      have hda : a.val.val = 2*u := by dsimp [u]; omega
      have hdb : b.val.val = 2*v := by dsimp [v]; omega
      rw [hda, hdb] at hs
      have hd : u / m = v / m ∧ u % 2 = v % 2 := by simpa [encode, pa, pb, u, v] using he
      exact eq_of_cong_and_div (even_cong k u v hd.2 hs) hd.1
  have hcard := Fintype.card_le_of_injective encode hi
  change S.card ≤ 15
  simpa only [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hcard

end OMA.P_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1_H1_R1.H1 := by
  open Finset PollocksConjecture OMA.R_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1_H1_R1
    OMA.P_PollocksConjecture_pollock_tetrahedral_R2_H2_R1_H2_R1_H1_R1_H1 in
  intro j
  change ∀ r : ZMod (256*2^j),
    #{a : Fin (6*(256*2^j)) | (tetrahedral a.val : ZMod (256*2^j)) = r} ≤ 15
  have hk : 256*2^j = 2 * 2^(7+j) := by rw [pow_add]; norm_num; ring
  rw [hk]
  exact single_bound (7+j)
