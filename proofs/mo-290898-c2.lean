import OMAStatements.S_mo_290898_c2

-- Problem: On a random matrix construction (mo-290898-c2)
-- Credit: @scottypotty62-sketch
-- AI-assisted proof. The corrected statement is by @yhay81.
-- This proof applies already for n ≥ 2^(b^2-1) + 2.
-- No upper bound on the eigenvalues of a layer is needed.

/- A weighted star forces rank three in each of the sign layers.
   Original question https://mathoverflow.net/questions/290898 -/
open OMA.S_mo_290898_c2

namespace StarLayer

/-- If every sign agrees at one coordinate, erasing it is still injective. -/
private theorem varies {b h : ℕ} (hh : h = 2 ^ (b^2 - 1))
    (f : Fin (h + 1) → SignMatrix b) (hf : Function.Injective f) (u v : Fin b) :
    ∃ i j, (f i).val u v ≠ (f j).val u v := by
  classical
  by_contra bad
  have hc (i j) : (f i).val u v = (f j).val u v :=
    by_contra fun e => bad ⟨i,j,e⟩
  let g : Fin (h+1) → {p : Fin b × Fin b // ¬ p = (u,v)} → Bool :=
    fun i p => decide ((f i).val p.val.1 p.val.2 = 1)
  have hg : Function.Injective g := by
    intro i j e
    apply hf
    apply Subtype.ext
    apply Matrix.ext
    intro x y
    by_cases he : (x,y) = (u,v)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hc i j
    · have heq := congrFun e ⟨(x,y),he⟩
      have hi := (f i).property x y
      have hj := (f j).property x y
      change decide ((f i).val x y = 1) = decide ((f j).val x y = 1) at heq
      rcases hi with hi | hi <;> rcases hj with hj | hj <;>
        norm_num [hi, hj] at heq
      all_goals exact hi.trans hj.symm
  have hcard := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fun, Fintype.card_subtype_compl (fun p => p = (u,v)),
      Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, ← pow_two, ← hh] at hcard
  omega

/-- A convenient lower bound using a nonsingular principal minor. -/
private theorem rank_minor {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin d → Fin n) (hp : (A.submatrix t t).det ≠ 0) : d ≤ A.rank := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp)
  have h := Matrix.rank_submatrix_le A t t
  rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at h

/-- The hub row and the hub column give a two-column factorization. -/
private theorem rank_star {n : ℕ} (o : Fin n) (w : Fin n → ℝ) (hw : w o = 0)
    (a : Fin n) (ha : a ≠ o) (ha' : w a ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = if i = o then w j else if j = o then w i else 0) :
    A.rank = 2 := by
  apply le_antisymm
  · let X : Matrix (Fin n) (Fin 2) ℝ :=
      Matrix.of fun i k => if k = 0 then (if i = o then 1 else 0) else w i
    let Y : Matrix (Fin 2) (Fin n) ℝ :=
      Matrix.of fun k j => if k = 0 then w j else (if j = o then 1 else 0)
    have hXY : A = X * Y := by
      ext i j
      by_cases ei : i = o <;> by_cases ej : j = o <;>
        simp [hA, Matrix.mul_apply, Fin.sum_univ_two, X, Y, ei, ej, hw]
    rw [hXY]
    exact (Matrix.rank_mul_le_left X Y).trans (by
      simpa using Matrix.rank_le_card_width X)
  · apply rank_minor A ![o, a]
    rw [Matrix.det_fin_two]
    simp [Matrix.submatrix_apply, hA, hw, ha, ha']

/-- The determinant is minus the common leaf sign times the squared
    difference of the two signs on the spokes. -/
private theorem rank_three {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (o i j : Fin n) (c : ℝ) (hc : c ≠ 0)
    (hii : A i i = c) (hij : A i j = c) (hji : A j i = c) (hjj : A j j = c)
    (hi : A i o = A o i) (hj : A j o = A o j) (hne : A o i ≠ A o j) :
    3 ≤ A.rank := by
  apply rank_minor A ![o,i,j]
  have eq : (A.submatrix ![o,i,j] ![o,i,j]).det = -c * (A o i - A o j)^2 := by
    rw [Matrix.det_fin_three]
    simp [Matrix.submatrix_apply, hii, hij, hji, hjj, hi, hj]
    ring
  rw [eq]
  exact mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero _ (sub_ne_zero.mpr hne))

/-- A stronger dimension bound than in the problem. -/
theorem star {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ^ (b ^ 2 - 1) + 2 ≤ n) :
    ∃ M : Matrix (Fin n) (Fin n) (Entry b),
      M.IsSymm ∧ (toReal M).rank = 2 ∧
        ∀ σ : Entry b → SignMatrix b, Function.Injective σ →
          ∀ u v : Fin b, 3 ≤ (layer σ M u v).rank := by
  let h := 2 ^ (b ^ 2 - 1)
  have hh : h = 2 ^ (b ^ 2 - 1) := rfl
  have hh2 : 4 ≤ h := by
    have hb' : 2 ≤ b ^ 2 - 1 := by
      have : 4 ≤ b ^ 2 := by nlinarith
      omega
    exact Nat.pow_le_pow_right (n := 2) (by decide) hb'
  have hbnd : (2 : ℤ) ^ (b ^ 2 - 1) = (h : ℤ) := by simp [h]
  change h + 2 ≤ n at hn
  let o : Fin n := ⟨0, by omega⟩
  let z : Entry b := ⟨0, by rw [Set.mem_Icc, hbnd]; omega⟩
  let t : Fin (h+1) → Fin n := fun k => ⟨k.val+1, by omega⟩
  have ht (k) : t k ≠ o := by
    intro e
    have e' := congrArg Fin.val e
    simp [t,o] at e'
  let w : Fin n → Entry b := fun i => if i = o then z else
    ⟨(min i.val (h+1) : ℕ) - (2 : ℤ), by
      rw [Set.mem_Icc, hbnd]
      omega⟩
  have wt (k : Fin (h+1)) : (w (t k)).val = (k.val : ℤ) - 1 := by
    rw [show w (t k) = _ from if_neg (ht k)]
    change (min (k.val + 1) (h+1) : ℕ) - (2 : ℤ) = _
    omega
  have winj : Function.Injective (fun k => w (t k)) := by
    intro i j hij
    have eq : (w (t i)).val = (w (t j)).val := congrArg Subtype.val hij
    rw [wt, wt] at eq
    apply Fin.ext
    omega
  let M : Matrix (Fin n) (Fin n) (Entry b) := Matrix.of fun i j =>
    if i = o then w j else if j = o then w i else z
  refine ⟨M, Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · intro i j
    by_cases ei : i = o <;> by_cases ej : j = o <;> simp [M,ei,ej]
  · let a : Fin (h+1) := ⟨0, by omega⟩
    apply rank_star o (fun i => ((w i).val : ℝ)) _ (t a) (ht a)
    · simp [wt, a]
    · intro i j
      by_cases ei : i = o <;> by_cases ej : j = o <;> simp [toReal,M,ei,ej,z]
    · simp [w,z]
  · intro σ hs u v
    obtain ⟨i,j,hd⟩ := varies hh (fun k => σ (w (t k))) (hs.comp winj) u v
    have hc : (σ z).val u v ≠ 0 := by
      rcases (σ z).property u v with e | e <;> norm_num [e]
    apply rank_three (layer σ M u v) o (t i) (t j) _ hc
    all_goals simp [layer, blockMatrix, M, ht, hd]

end StarLayer

theorem OMA.solution : type_of% @OMA.S_mo_290898_c2.main := by
  intro b n hb hn
  have hb' : 2 ≤ b ^ 2 - 1 := by
    have : 4 ≤ b ^ 2 := by nlinarith
    omega
  have hpow : 4 ≤ 2 ^ (b ^ 2 - 1) :=
    Nat.pow_le_pow_right (n := 2) (by decide) hb'
  have he : 2 ^ (b ^ 2 - 1) * 2 = 2 ^ (b ^ 2) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ b ^ 2)]
  obtain ⟨M, hM, hr, hL⟩ := StarLayer.star (n := n) hb (by omega)
  refine ⟨M, 2, hM, hr, rfl, ?_⟩
  rintro _ _ ⟨σ,hi,u,v,hle,_⟩
  exact (by decide : ¬ (3 : ℕ) ≤ 2) ((hL σ hi u v).trans hle)
