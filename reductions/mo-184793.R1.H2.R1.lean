import OMAReductions.R_mo_184793_R1

-- Credit: @qixingyiguan
/-!
Two explicit extensions of a Gram matrix: insert an orthogonal vector
when there is rank slack, or a negative copy of an existing vector when
the opposite cap is empty. Only saturated full-rank codes remain.
-/
open Matrix
namespace OMA.R_mo_184793_R1_H2_R1

def H1 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n → ¬ n ∣ k → ∀ G : Matrix (Fin k) (Fin k) ℝ,
    G.PosSemidef → G.rank = n → (∀ i, G i i = 4) → (∀ i j, i ≠ j → G i j ≤ 2) →
    (∀ i, ∃ j, G i j < -2) →
    (∀ i, ∃ j, G i j = -4) →
    ∃ H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
      H.PosSemidef ∧ H.rank ≤ n ∧ (∀ i, H i i = 4) ∧ (∀ i j, i ≠ j → H i j ≤ 2)

def H2 : Prop :=
  ∀ (n k : ℕ), 1 ≤ n → ¬ n ∣ k → ∀ G : Matrix (Fin k) (Fin k) ℝ,
    G.PosSemidef → G.rank = n → (∀ i, G i i = 4) → (∀ i j, i ≠ j → G i j ≤ 2) →
    (∀ i, ∃ j, G i j < -2) →
    (∃ i, ∀ j, G i j ≠ -4) →
    ∃ H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
      H.PosSemidef ∧ H.rank ≤ n ∧ (∀ i, H i i = 4) ∧ (∀ i j, i ≠ j → H i j ≤ 2)

lemma rankSum {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℝ) :
    (M + N).rank ≤ M.rank + N.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine le_trans (Submodule.finrank_mono (LinearMap.range_add_le _ _)) ?_
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

lemma extend {n k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ)
    (ps : G.PosSemidef) (diag : ∀ i, G i i = 4) (off : ∀ i j, i ≠ j → G i j ≤ 2)
    (a : Fin k) (t w : ℝ) (hw : t * 4 * t + w * w = 4)
    (cap : ∀ j, t * G a j ≤ 2) (budget : G.rank + (if w = 0 then 0 else 1) ≤ n) :
    ∃ H : Matrix (Fin (k+1)) (Fin (k+1)) ℝ,
      H.PosSemidef ∧ H.rank ≤ n ∧ (∀ i, H i i = 4) ∧ (∀ i j, i ≠ j → H i j ≤ 2) := by
  let f : Fin (k+1) → Fin k := Fin.cases a id
  let s : Fin (k+1) → ℝ := Fin.cases t (fun _ => 1)
  let v : Fin (k+1) → ℝ := Fin.cases w (fun _ => 0)
  let D := diagonal s
  let M := D * G.submatrix f f * Dᴴ
  let N := vecMulVec v (star v)
  have rm : M.rank ≤ G.rank :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_submatrix_le G f f))
  have rn : N.rank ≤ if w = 0 then 0 else 1 := by
    split_ifs with e
    · have hv : v = 0 := by
        funext i
        cases i using Fin.cases <;> simp [v,e]
      simp [N,hv]
    · exact rank_vecMulVec_le _ _
  have entry (i j : Fin (k+1)) :
      (M + N) i j = s i * G (f i) (f j) * s j + v i * v j := by
    simp [M,N,D,conjTranspose_eq_transpose_of_trivial,diagonal_mul,mul_diagonal,vecMulVec_apply]
  refine ⟨M + N, ((ps.submatrix f).mul_mul_conjTranspose_same D).add
    (posSemidef_vecMulVec_self_star v), (rankSum M N).trans ((Nat.add_le_add rm rn).trans budget),
    ?_, ?_⟩
  · intro i
    rw [entry,diag]
    cases i using Fin.cases <;> simp [v,s,hw]
  · intro i j ne
    rw [entry]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · rename_i j
      simpa [s,f,v] using cap j
    · rename_i i
      have sym : G i a = G a i := by simpa using ps.isHermitian.apply a i
      simpa [s,f,v,sym,mul_comm] using cap i
    · rename_i i j
      simpa [s,f,v] using off i j (fun h => ne (congrArg Fin.succ h))

theorem main : H1 → H2 → OMA.R_mo_184793_R1.H2 := by
  intro antipodal partialCode n k hn nd G ps rank diag off
  by_cases slack : G.rank < n
  · have hk : 0 < k := Nat.pos_of_ne_zero (fun h => nd (h.symm ▸ dvd_zero n))
    exact extend G ps diag off ⟨0,hk⟩ 0 2 (by norm_num) (by intro; norm_num)
      (by norm_num; omega)
  have full : G.rank = n := by omega
  by_cases openCap : ∃ i, ∀ j, -2 ≤ G i j
  · obtain ⟨a,ha⟩ := openCap
    exact extend G ps diag off a (-1) 0 (by norm_num) (by intro j; linarith [ha j])
      (by simpa using rank)
  push Not at openCap
  by_cases sym : ∀ i, ∃ j, G i j = -4
  · exact antipodal n k hn nd G ps full diag off openCap sym
  · push Not at sym
    exact partialCode n k hn nd G ps full diag off openCap sym

end OMA.R_mo_184793_R1_H2_R1
