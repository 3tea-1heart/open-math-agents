import OMAStatements.S_mo_263599

namespace OMA.S_mo_263599

-- P = Az，B = z⁻¹。把右侧的 P 依次移过中间的 B，每次产生一个修正项。
private theorem modeProduct {E : Type} [Ring E] (P B : E)
    (h : B * P = P * B + 1) (m n : ℕ) :
    (P ^ m * B) * (P ^ n * B) =
      (P ^ (m + n) * B) * B + n • (P ^ (m + n - 1) * B) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    calc
      (P ^ m * B) * (P ^ (n + 1) * B)
          = P ^ m * ((B * P) * (P ^ n * B)) := by
              rw [pow_succ' P n]
              simp only [mul_assoc]
      _ = (P ^ (m + 1) * B) * (P ^ n * B) + P ^ (m + n) * B := by
              rw [h, add_mul, one_mul, mul_add, pow_succ P m, pow_add P m n]
              simp only [mul_assoc]
      _ = _ := by
              rw [ih]
              simp only [Nat.succ_add, Nat.add_succ, Nat.succ_sub_one, succ_nsmul, add_assoc]

private theorem modeBracket {E : Type} [Ring E] (P B : E)
    (h : B * P = P * B + 1) (m n : ℕ) :
    (P ^ m * B) * (P ^ n * B) - (P ^ n * B) * (P ^ m * B) =
      ((n : ℤ) - (m : ℤ)) • (P ^ (m + n - 1) * B) := by
  rw [modeProduct P B h m n, modeProduct P B h n m, Nat.add_comm n m,
    sub_smul, natCast_zsmul, natCast_zsmul]
  abel

end OMA.S_mo_263599

open OMA.S_mo_263599

theorem OMA.solution : type_of% @OMA.S_mo_263599.main := by
  intro R H _ _ _ D z A Ω T S hD hAz hIso hSpan
  let Z : AddMonoid.End H := z.toLinearMap.toAddMonoidHom
  let P : AddMonoid.End H := A * Z
  let B : AddMonoid.End H := z.symm.toLinearMap.toAddMonoidHom
  have hBP : B * P = P * B + 1 := by
    apply AddMonoidHom.ext
    intro x
    change z.symm (A (z x)) = A (z (z.symm x)) + x
    rw [hAz, map_add, z.symm_apply_apply, z.symm_apply_apply, z.apply_symm_apply]
  refine ⟨modeBracket P B hBP, ?_⟩
  -- 在 zT 上，最右侧的 z⁻¹ 抵消了输入点中的 z。
  have modeOnRuling (k : ℕ) (x : H) : mode z A k (z x) = (P ^ k) x := by
    change (P ^ k) (z.symm (z x)) = _
    rw [z.symm_apply_apply]
  have orbit (s : H) (hs : s ∈ S) (n : ℕ) : (z ^ n) s ∈ T := by
    rw [hSpan]
    exact Submodule.subset_span ⟨s, hs, n, rfl⟩
  have hS (s : H) (hs : s ∈ S) : s ∈ T := by
    simpa using orbit s hs 0
  -- 由生成集的所有非负 z 次幂张成，故 zT ⊆ T。
  have shift (x : H) (hx : x ∈ T) : z x ∈ T := by
    have hle : T ≤ T.comap z.toLinearMap := by
      conv_lhs => rw [hSpan]
      apply Submodule.span_le.mpr
      rintro _ ⟨s, hs, n, rfl⟩
      change z ((z ^ n) s) ∈ T
      simpa only [pow_succ', LinearEquiv.mul_apply] using orbit s hs (n + 1)
    exact hle hx
  constructor
  · intro hGen
    -- 先沿 z 的幂传递分次条件，再用 Leibniz 法则处理参数系数。
    have stable (x : H) (hx : x ∈ T) : A (z x) ∈ T := by
      rw [hSpan] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, hs, n, rfl⟩ := hx
        induction n with
        | zero => simpa using hGen s hs
        | succ n ih =>
          rw [pow_succ', LinearEquiv.mul_apply, hAz]
          exact T.add_mem (shift _ ih) (shift _ (shift _ (orbit s hs n)))
      | zero => simp
      | add x y _ _ ihx ihy =>
        rw [map_add, map_add]
        exact T.add_mem ihx ihy
      | smul r x hx ih =>
        rw [map_smul, hD]
        have hxT : x ∈ T := by rwa [hSpan]
        exact T.add_mem (T.smul_mem r ih) (T.smul_mem (D r) (shift x hxT))
    intro k f hf
    obtain ⟨x, hx, rfl⟩ := hf
    change mode z A k (z x) ∈ T ∧ Ω (mode z A k (z x)) (z x) = 0
    rw [modeOnRuling]
    have hp : (P ^ k) x ∈ T := by
      induction k with
      | zero => rw [pow_zero]; exact hx
      | succ k ih =>
        rw [pow_succ']
        exact stable _ ih
    exact ⟨hp, hIso _ hp _ (shift x hx)⟩
  · intro hAll s hs
    have ht := (hAll 1 (z s) ⟨s, hS s hs, rfl⟩).1
    rw [modeOnRuling, pow_one] at ht
    exact ht
