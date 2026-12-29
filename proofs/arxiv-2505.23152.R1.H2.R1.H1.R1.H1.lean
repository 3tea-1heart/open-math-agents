import OMAReductions.R_arxiv_2505_23152_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Matrix Finset
open scoped MatrixOrder Kronecker

namespace OMA.P_arxiv_2505_23152_R1_H2_R1_H1

section

open Matrix Finset
open scoped MatrixOrder Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def step (u : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ι → ℝ :=
  x - (u i ⬝ᵥ x) • u i

private def drops (u : ι → ι → ℝ) : List ι → (ι → ℝ) → ι → ℝ
  | [], _ => 0
  | i :: l, x => Pi.single i (u i ⬝ᵥ x) + drops u l (step u x i)

private theorem drops_support (u : ι → ι → ℝ) (l : List ι) (x : ι → ℝ)
    (i : ι) (hi : i ∉ l) : drops u l x i = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    have hji : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have hil : i ∉ l := fun h => hi (List.mem_cons.mpr (Or.inr h))
    simp [drops, Pi.single_eq_of_ne hji, ih _ hil]

private theorem energy_drops (u : ι → ι → ℝ) (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (l : List ι) (hl : l.Nodup) (x : ι → ℝ) :
    let y := l.foldl (step u) x
    (y ⬝ᵥ y) + (drops u l x ⬝ᵥ drops u l x) = x ⬝ᵥ x := by
  induction l generalizing x with
  | nil => simp [drops]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hd := drops_support u l (step u x i) i hi
    have ht := ih hl (step u x i)
    dsimp only [List.foldl_cons, drops] at *
    have hs : (step u x i ⬝ᵥ step u x i) =
        (x ⬝ᵥ x) - (u i ⬝ᵥ x)^2 := by
      unfold step
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hu, mul_one]
      rw [dotProduct_comm x (u i)]
      ring
    have hdd : (Pi.single i (u i ⬝ᵥ x) + drops u l (step u x i)) ⬝ᵥ
          (Pi.single i (u i ⬝ᵥ x) + drops u l (step u x i)) =
        (u i ⬝ᵥ x)^2 + (drops u l (step u x i) ⬝ᵥ drops u l (step u x i)) := by
      simp [add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single, hd, pow_two]
    rw [hdd]
    linarith only [ht,hs]

private theorem triangular (u : ι → ι → ℝ) (l : List ι) (hl : l.Nodup)
    (x : ι → ℝ) (i : ι) (hi : i ∈ l) :
    drops u l x i + (∑ j, if l.idxOf j < l.idxOf i then
      (u i ⬝ᵥ u j) * drops u l x j else 0) = u i ⬝ᵥ x := by
  induction l generalizing x with
  | nil => simp at hi
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.nodup_cons.mp hl
    by_cases hik : i = k
    · subst k
      simp [drops, drops_support u _ _ _ hk]
    have hil : i ∈ l := (List.mem_cons.mp hi).resolve_left hik
    have hki : k ≠ i := Ne.symm hik
    have he : (∑ j, if (k :: l).idxOf j < (k :: l).idxOf i then
          (u i ⬝ᵥ u j) * drops u (k :: l) x j else 0) =
        (u i ⬝ᵥ u k) * (u k ⬝ᵥ x) +
          ∑ j, if l.idxOf j < l.idxOf i then (u i ⬝ᵥ u j) *
            drops u l (step u x k) j else 0 := by
      rw [← add_sum_erase _ _ (mem_univ k)]
      rw [← add_sum_erase _ _ (mem_univ k)]
      have ho : ¬ l.idxOf k < l.idxOf i := by
        rw [List.idxOf_eq_length_iff.mpr hk]
        exact not_lt_of_ge (List.idxOf_lt_length_of_mem hil).le
      simp only [List.idxOf_cons_self, List.idxOf_cons_ne l hki, Nat.zero_lt_succ,
        if_true, drops, Pi.add_apply, Pi.single_eq_same, drops_support u _ _ _ hk,
        add_zero, ho, if_false, zero_add]
      congr 1
      apply sum_congr rfl
      intro j hj
      have hjk : j ≠ k := (mem_erase.mp hj).1
      simp only [List.idxOf_cons_ne l hjk.symm, Nat.succ_lt_succ_iff,
        Pi.single_eq_of_ne hjk, zero_add]
    rw [he]
    have h := ih hl (step u x k) hil
    rw [show u i ⬝ᵥ step u x k = (u i ⬝ᵥ x) -
        (u k ⬝ᵥ x) * (u i ⬝ᵥ u k) by simp [step, dotProduct_sub, dotProduct_smul]] at h
    simp only [drops, Pi.add_apply, Pi.single_eq_of_ne hik, zero_add]
    linarith only [h]

section Order

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

private def first (p : Equiv.Perm κ) (a b c : κ) : ℝ :=
  if p a < p b ∧ p a < p c then 1 else 0

private theorem sum_first_swap (a b c : κ) (hcb : c ≠ b) (hca : c ≠ a) :
    ∑ p : Equiv.Perm κ, first p a b c = ∑ p : Equiv.Perm κ, first p b a c := by
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b))
  intro p
  change first p a b c = first (p * Equiv.swap a b) b a c
  simp [first, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hca hcb]

private theorem first_two (a b : κ) (hab : a ≠ b) :
    ∑ p : Equiv.Perm κ, first p a b b =
      (Fintype.card (Equiv.Perm κ) : ℝ) / 2 := by
  have hs : ∑ p : Equiv.Perm κ, first p a b b = ∑ p : Equiv.Perm κ, first p b a a := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b))
    intro p
    change first p a b b = first (p * Equiv.swap a b) b a a
    simp [first, Equiv.Perm.mul_apply]
  have ht : ∀ p : Equiv.Perm κ, first p a b b + first p b a a = 1 := by
    intro p
    rcases lt_or_gt_of_ne (p.injective.ne hab) with h | h
    · simp [first, h, h.asymm]
    · simp [first, h, h.asymm]
  have hc := sum_congr (rfl : (univ : Finset (Equiv.Perm κ)) = univ) (fun p _ => ht p)
  rw [sum_add_distrib, ← hs, sum_const, nsmul_eq_mul, card_univ, mul_one] at hc
  linarith

private theorem first_three (a b c : κ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ p : Equiv.Perm κ, first p a b c =
      (Fintype.card (Equiv.Perm κ) : ℝ) / 3 := by
  have hb := sum_first_swap a b c hbc.symm hac.symm
  have hc : ∑ p : Equiv.Perm κ, first p a b c = ∑ p : Equiv.Perm κ, first p c a b := by
    have h := sum_first_swap a c b hbc hab.symm
    rw [show (∑ p : Equiv.Perm κ, first p a b c) = ∑ p : Equiv.Perm κ, first p a c b
      from sum_congr rfl (fun p _ => by simp [first, and_comm])]
    simpa only [first, and_comm] using h
  have ht : ∀ p : Equiv.Perm κ, first p a b c + first p b a c + first p c a b = 1 := by
    intro p
    have h₁ := lt_or_gt_of_ne (p.injective.ne hab)
    have h₂ := lt_or_gt_of_ne (p.injective.ne hac)
    have h₃ := lt_or_gt_of_ne (p.injective.ne hbc)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
      simp [first, h₁, h₂, h₃, h₁.asymm, h₂.asymm, h₃.asymm] <;>
      first | exact (lt_asymm h₁ (lt_trans h₃ h₂)).elim
            | exact (lt_asymm h₁ (lt_trans h₂ h₃)).elim
  have he := sum_congr (rfl : (univ : Finset (Equiv.Perm κ)) = univ) (fun p _ => ht p)
  rw [sum_add_distrib, sum_add_distrib, ← hb, ← hc, sum_const, nsmul_eq_mul,
    card_univ, mul_one] at he
  linarith

private def lower (F : Matrix κ κ ℝ) (p : Equiv.Perm κ) : Matrix κ κ ℝ :=
  fun i j => if p j < p i then F i j else 0

omit [Fintype κ] in
private theorem lower_pair (F : Matrix κ κ ℝ) (p : Equiv.Perm κ)
    (hd : ∀ i, F i i = 0) (hs : Fᵀ = F) :
    lower F p + (lower F p)ᵀ = F := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [lower, hd]
  have hij : F j i = F i j := congrFun (congrFun hs i) j
  rcases lt_or_gt_of_ne (p.injective.ne h) with h | h <;>
    simp [lower, h, h.asymm, hij]

-- A label precedes two distinct labels with probability one third.
-- For a repeated label the probability is one half.
private theorem lower_second (F : Matrix κ κ ℝ) (hd : ∀ i, F i i = 0) :
    ∑ p : Equiv.Perm κ, lower F p * (lower F p)ᵀ =
      (Fintype.card (Equiv.Perm κ) : ℝ) •
        ((1/3 : ℝ) • (F * Fᵀ) +
          (1/6 : ℝ) • diagonal (fun i => (F * Fᵀ) i i)) := by
  ext i j
  simp only [Matrix.sum_apply, mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_comm]
  have hprod (k : κ) (p : Equiv.Perm κ) :
      lower F p i k * lower F p j k = first p k i j * (F i k * F j k) := by
    by_cases hki : p k < p i <;> by_cases hkj : p k < p j <;>
      simp [lower, first, hki, hkj]
  simp_rw [hprod, ← sum_mul]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq]
    rw [← sum_congr rfl (fun k (_ : k ∈ (univ : Finset κ)) => show
      ((Fintype.card (Equiv.Perm κ) : ℝ) / 2) * (F i k * F i k) =
        (∑ p, first p k i i) * (F i k * F i k) from by
          by_cases hki : k = i
          · subst k; simp [hd]
          rw [first_two k i hki])]
    simp only [mul_apply, transpose_apply, ← mul_sum]
    ring
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_ne _ hij, mul_zero, add_zero]
  rw [← sum_congr rfl (fun k (_ : k ∈ (univ : Finset κ)) => show
    ((Fintype.card (Equiv.Perm κ) : ℝ) / 3) * (F i k * F j k) =
      (∑ p, first p k i j) * (F i k * F j k) from by
        by_cases hki : k = i
        · subst k; simp [hd]
        by_cases hkj : k = j
        · subst k; simp [hd]
        rw [first_three k i j hki hkj hij])]
  simp only [mul_apply, transpose_apply, ← mul_sum]
  ring

end Order


private noncomputable def moment (F : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1/3 : ℝ) • (F * Fᵀ) + (1/6 : ℝ) • diagonal (fun i => (F * Fᵀ) i i)

private theorem lower_mean_square {κ : Type*} [Fintype κ] [LinearOrder κ]
    (A : Matrix κ κ ℝ) (hd : ∀ i, A i i = 1) (hs : Aᵀ = A) :
    let M (p : Equiv.Perm κ) := 1 + lower (A - 1) p.symm
    (∑ p, M p * (M p)ᵀ) =
      (Fintype.card (Equiv.Perm κ) : ℝ) • (A + moment (A - 1)) := by
  intro M
  have hd' : ∀ i, (A - 1) i i = 0 := by intro i; simp [hd]
  have hs' : (A - 1)ᵀ = A - 1 := by rw [transpose_sub, transpose_one, hs]
  have hM (p : Equiv.Perm κ) :
      M p * (M p)ᵀ = A + lower (A - 1) p.symm * (lower (A - 1) p.symm)ᵀ := by
    have h := lower_pair (A - 1) p.symm hd' hs'
    have hconst : 1 + lower (A - 1) p.symm + (lower (A - 1) p.symm)ᵀ = A := by
      rw [add_assoc,h]
      abel
    calc
      _ = (1 + lower (A - 1) p.symm + (lower (A - 1) p.symm)ᵀ) +
          lower (A - 1) p.symm * (lower (A - 1) p.symm)ᵀ := by
        simp only [M, transpose_add, transpose_one, add_mul, mul_add, Matrix.one_mul,
          Matrix.mul_one]
        abel
      _ = _ := by rw [hconst]
  simp_rw [hM]
  rw [sum_add_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_add]
  congr 1
  have he := Equiv.sum_comp (Equiv.inv (Equiv.Perm κ))
    (fun p => lower (A - 1) p * (lower (A - 1) p)ᵀ)
  rw [show (∑ p : Equiv.Perm κ, lower (A - 1) p.symm * (lower (A - 1) p.symm)ᵀ) =
    ∑ p : Equiv.Perm κ, lower (A - 1) p * (lower (A - 1) p)ᵀ from he]
  exact lower_second (A - 1) hd'

private theorem idxOf_perm {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (List.ofFn p).idxOf i = (p.symm i).val := by
  have hm : i ∈ List.ofFn p := List.mem_ofFn.mpr ⟨p.symm i, p.apply_symm_apply i⟩
  have ht := List.idxOf_lt_length_of_mem hm
  have hi := List.getElem_idxOf ht
  simp only [List.getElem_ofFn] at hi
  have he := p.injective (hi.trans (p.apply_symm_apply i).symm)
  exact congrArg Fin.val he

private theorem fold_sweep (u : ι → ι → ℝ) (l : List ι) (x : ι → ℝ) :
    l.foldl (step u) x =
      ((l.map fun i => (1 - vecMulVec (u i) (u i) : Matrix ι ι ℝ)).reverse.prod) *ᵥ x := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, Matrix.mul_one, ← mulVec_mulVec]
    rw [ih]
    congr 1
    simp [step, sub_mulVec, vecMulVec_mulVec]

-- The triangular system maps the recorded coordinate drops to the initial gradients.
-- Summing squared errors against the transpose system bounds the total drop.
private theorem mean_energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (q : ℝ) (hq : q ≤ 1)
    (hc : ∀ v, (1-q) * (v ⬝ᵥ (moment (A - 1) *ᵥ v)) ≤ q * (v ⬝ᵥ (A *ᵥ v))) :
    let B := CFC.sqrt A
    let P (i : Fin n) := 1 - vecMulVec (B *ᵥ Pi.single i 1) (B *ᵥ Pi.single i 1)
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    ∀ x, (∑ p, (T p *ᵥ x) ⬝ᵥ (T p *ᵥ x)) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * q * (x ⬝ᵥ x) := by
  intro B P T x
  let u (i : Fin n) := B *ᵥ Pi.single i 1
  let M (p : Equiv.Perm (Fin n)) := 1 + lower (A - 1) p.symm
  let d (p : Equiv.Perm (Fin n)) := drops u (List.ofFn p) x
  let s : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hBt : Bᵀ = B := by
    simpa [B, Matrix.IsHermitian] using (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hBB : B * B = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hgram (i j : Fin n) : u i ⬝ᵥ u j = A i j := by
    simp only [u, mulVec_single_one]
    change (Bᵀ * B) i j = A i j
    rw [hBt,hBB]
  have hu (i : Fin n) : u i ⬝ᵥ u i = 1 := (hgram i i).trans (hd i)
  have henergy (p : Equiv.Perm (Fin n)) :
      (T p *ᵥ x) ⬝ᵥ (T p *ᵥ x) + d p ⬝ᵥ d p = x ⬝ᵥ x := by
    have he := energy_drops u hu (List.ofFn p) (List.nodup_ofFn.mpr p.injective) x
    rw [fold_sweep, List.map_ofFn] at he
    exact he
  have hlink (p : Equiv.Perm (Fin n)) : M p *ᵥ d p = B *ᵥ x := by
    ext i
    have hm : i ∈ List.ofFn p := List.mem_ofFn.mpr ⟨p.symm i,p.apply_symm_apply i⟩
    have hrow := triangular u (List.ofFn p) (List.nodup_ofFn.mpr p.injective) x i hm
    simp_rw [idxOf_perm, hgram] at hrow
    rw [show (M p *ᵥ d p) i = d p i + (∑ j, if (p.symm j).val < (p.symm i).val
        then A i j * d p j else 0) from by
      simp only [M, add_mulVec, one_mulVec, Pi.add_apply]
      unfold mulVec dotProduct
      congr 1
      apply sum_congr rfl
      intro j hj
      change (if p.symm j < p.symm i then (A - 1) i j else 0) * d p j =
        if p.symm j < p.symm i then A i j * d p j else 0
      by_cases h : p.symm j < p.symm i
      · have hji : i ≠ j := fun e => by subst j; exact (lt_irrefl _ h)
        simp [h,Matrix.one_apply_ne hji]
      · simp [h]]
    rw [hrow]
    rw [show u i ⬝ᵥ x = (Bᵀ *ᵥ x) i from by
      simp [u,mulVec,dotProduct]]
    rw [hBt]
  have hsurj : Function.Surjective (fun v => B *ᵥ v) := by
    intro z
    obtain ⟨v,hv⟩ := (mulVec_surjective_iff_isUnit.mpr hA.isUnit) z
    refine ⟨B *ᵥ v, ?_⟩
    change B *ᵥ (B *ᵥ v) = z
    rw [mulVec_mulVec,hBB]
    exact hv
  obtain ⟨v,hv⟩ := hsurj x
  change B *ᵥ v = x at hv
  let w (p : Equiv.Perm (Fin n)) := (M p)ᵀ *ᵥ v
  have hva : v ⬝ᵥ (A *ᵥ v) = x ⬝ᵥ x := by
    have hh := dotProduct_transpose_mulVec B v (B *ᵥ v)
    rwa [hBt,mulVec_mulVec,hBB,hv] at hh
  have hcross (p : Equiv.Perm (Fin n)) : d p ⬝ᵥ w p = x ⬝ᵥ x := by
    change d p ⬝ᵥ ((M p)ᵀ *ᵥ v) = _
    rw [dotProduct_transpose_mulVec,hlink,← hva,← hv,mulVec_mulVec,hBB]
  have hw : ∑ p, w p ⬝ᵥ w p =
      s * ((v ⬝ᵥ (A *ᵥ v)) + (v ⬝ᵥ (moment (A - 1) *ᵥ v))) := by
    have hp (p : Equiv.Perm (Fin n)) :
        w p ⬝ᵥ w p = v ⬝ᵥ ((M p * (M p)ᵀ) *ᵥ v) := by
      rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec]; rfl
    simp_rw [hp]
    have h := lower_mean_square A hd (by simpa [Matrix.IsHermitian] using hA.isHermitian)
    change (∑ p, M p * (M p)ᵀ) = s • (A + moment (A - 1)) at h
    rw [← dotProduct_add, ← add_mulVec, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← h]
    rw [show ((∑ p, M p * (M p)ᵀ) *ᵥ v) = ∑ p, ((M p * (M p)ᵀ) *ᵥ v) from
      map_sum (mulVec.addMonoidHomLeft v) _ _]
    exact (dotProduct_sum _ _ _).symm
  let t := 1 - q
  have ht : 0 ≤ t := sub_nonneg.mpr hq
  have hwle : t * (∑ p, w p ⬝ᵥ w p) ≤ s * (x ⬝ᵥ x) := by
    rw [hw]
    have hh := hc v
    change t * (v ⬝ᵥ (moment (A - 1) *ᵥ v)) ≤ _ at hh
    have hh' : t * ((v ⬝ᵥ (A *ᵥ v)) + (v ⬝ᵥ (moment (A - 1) *ᵥ v))) ≤
        x ⬝ᵥ x := by
      rw [mul_add,hva] at *
      dsimp [t] at *
      linarith only [hh]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh' (by positivity)
  have hsq (p : Equiv.Perm (Fin n)) :
      2*t*(x ⬝ᵥ x) ≤ d p ⬝ᵥ d p + t^2*(w p ⬝ᵥ w p) := by
    have hn : 0 ≤ (d p - t • w p) ⬝ᵥ (d p - t • w p) :=
      sum_nonneg fun _ _ => mul_self_nonneg _
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,dotProduct_comm (w p) (d p),hcross] at hn
    nlinarith only [hn]
  have hdrops := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) fun p _ => hsq p
  rw [sum_const,nsmul_eq_mul,card_univ,sum_add_distrib,← mul_sum] at hdrops
  change s * (2*t*(x ⬝ᵥ x)) ≤ _ at hdrops
  have hb := mul_le_mul_of_nonneg_left hwle ht
  have he := sum_congr (rfl : (univ : Finset (Equiv.Perm (Fin n))) = univ) (fun p _ => henergy p)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at he
  change _ = s * (x ⬝ᵥ x) at he
  change _ ≤ s*q*(x ⬝ᵥ x)
  dsimp [t] at *
  nlinarith only [hb,hdrops,he]

private theorem sweep_transpose {n : ℕ} (u : Fin n → Fin n → ℝ)
    (p : Equiv.Perm (Fin n)) :
    let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec (u i) (u i)
    let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
    (T p)ᵀ = T (p * Fin.revPerm) := by
  intro P T
  have hP (i : Fin n) : (P i)ᵀ = P i := by
    simp [P,transpose_sub,transpose_vecMulVec]
  let r : Equiv.Perm (Fin n) := p * Fin.revPerm
  have hrev : (List.ofFn fun i => P (p i)).reverse = (List.ofFn fun i => P (r i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, r,
        Equiv.Perm.mul_apply, Fin.revPerm_apply]
      apply congrArg (fun z : Fin n => P (p z))
      apply Fin.ext
      simp [Fin.rev, Nat.sub_sub, Nat.add_comm]
  have hmap : (List.ofFn (fun i => P (p i))).map Matrix.transpose =
      List.ofFn (fun i => P (p i)) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => hP (p i))
  change ((List.ofFn (fun i => P (p i))).reverse.prod)ᵀ =
    (List.ofFn (fun i => P (r i))).reverse.prod
  rw [transpose_list_prod,List.map_reverse,List.reverse_reverse,hmap,← hrev,List.reverse_reverse]

end

section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]

private theorem dot_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq ι] [Nonempty α] in
private theorem sum_energy_matrix (T : α → Matrix ι ι ℝ) (q : ℝ)
    (h : ∀ x : ι → ℝ, (∑ p, (T p *ᵥ x) ⬝ᵥ (T p *ᵥ x)) ≤ q * (x ⬝ᵥ x))
    (X : Matrix ι ι ℝ) :
    (∑ p, (T p * X).vec ⬝ᵥ (T p * X).vec) ≤ q * (X.vec ⬝ᵥ X.vec) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun j _ => h (fun i => X i j)

omit [DecidableEq ι] in
private theorem sq_vec_transpose (X : Matrix ι ι ℝ) :
    Xᵀ.vec ⬝ᵥ Xᵀ.vec = X.vec ⬝ᵥ X.vec := by
  unfold dotProduct
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

-- Apply Cauchy–Schwarz jointly over the orders and matrix entries.
private theorem tensor_bilinear (T : α → Matrix ι ι ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ x : ι → ℝ, (∑ p, (T p *ᵥ x) ⬝ᵥ (T p *ᵥ x)) ≤ q * (x ⬝ᵥ x))
    (ht : ∀ x : ι → ℝ, (∑ p, ((T p)ᵀ *ᵥ x) ⬝ᵥ ((T p)ᵀ *ᵥ x)) ≤ q * (x ⬝ᵥ x))
    (X Y : Matrix ι ι ℝ) :
    (Y.vec ⬝ᵥ ((∑ p, T p ⊗ₖ T p) *ᵥ X.vec)) ^ 2 ≤
      (q * (X.vec ⬝ᵥ X.vec)) * (q * (Y.vec ⬝ᵥ Y.vec)) := by
  let U (p : α) := (T p * X).vec
  let V (p : α) := (Y * T p).vec
  have hU : (∑ p, U p ⬝ᵥ U p) ≤ q * (X.vec ⬝ᵥ X.vec) := sum_energy_matrix T q h X
  have hV : (∑ p, V p ⬝ᵥ V p) ≤ q * (Y.vec ⬝ᵥ Y.vec) := by
    have hv := sum_energy_matrix (fun p => (T p)ᵀ) q ht Yᵀ
    simpa only [← transpose_mul, sq_vec_transpose] using hv
  have hword : ∀ p, V p ⬝ᵥ U p =
      Y.vec ⬝ᵥ ((T p ⊗ₖ T p) *ᵥ X.vec) := by
    intro p
    dsimp only [U,V]
    rw [vec_mul_eq_vecMul, vec_mul_eq_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hCS : (∑ p, V p ⬝ᵥ U p) ^ 2 ≤ (∑ p, U p ⬝ᵥ U p) * (∑ p, V p ⬝ᵥ V p) := by
    simp only [dotProduct, ← pow_two]
    simpa only [Fintype.sum_prod_type,mul_comm] using sum_mul_sq_le_sq_mul_sq
      (univ : Finset (α × (ι × ι))) (fun z => U z.1 z.2) (fun z => V z.1 z.2)
  have hsum : (∑ p, V p ⬝ᵥ U p) = Y.vec ⬝ᵥ ((∑ p, T p ⊗ₖ T p) *ᵥ X.vec) := by
    simp_rw [hword]
    rw [show ((∑ p, T p ⊗ₖ T p) *ᵥ X.vec) = ∑ p, (T p ⊗ₖ T p) *ᵥ X.vec from
      map_sum (mulVec.addMonoidHomLeft X.vec) _ _]
    exact (dotProduct_sum _ _ _).symm
  rw [← hsum]
  exact hCS.trans (mul_le_mul hU hV (sum_nonneg fun _ _ => dot_nonneg _) (mul_nonneg hq (dot_nonneg _)))

private theorem tensor_mean (T : α → Matrix ι ι ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ x : ι → ℝ, (∑ p, (T p *ᵥ x) ⬝ᵥ (T p *ᵥ x)) ≤
      (Fintype.card α : ℝ) * q * (x ⬝ᵥ x))
    (ht : ∀ x : ι → ℝ, (∑ p, ((T p)ᵀ *ᵥ x) ⬝ᵥ ((T p)ᵀ *ᵥ x)) ≤
      (Fintype.card α : ℝ) * q * (x ⬝ᵥ x)) :
    let C := ((Fintype.card α : ℝ)⁻¹) • ∑ p, T p ⊗ₖ T p
    ‖C.toEuclideanLin.toContinuousLinearMap‖ ≤ q := by
  intro C
  let s : ℝ := Fintype.card α
  have hs : 0 < s := Nat.cast_pos.mpr Fintype.card_pos
  apply ContinuousLinearMap.opNorm_le_bound _ hq
  intro x
  let v := WithLp.ofLp x
  let y := C *ᵥ v
  have hy := (vec_bijective (m := ι) (n := ι) (R := ℝ)).surjective y
  have hv := (vec_bijective (m := ι) (n := ι) (R := ℝ)).surjective v
  obtain ⟨Y, hY⟩ := hy
  obtain ⟨X, hX⟩ := hv
  have hB := tensor_bilinear T (s*q) (by positivity) h ht X Y
  rw [hY,hX] at hB
  have hy' : s • y = (∑ p, T p ⊗ₖ T p) *ᵥ v := by
    change s • ((s⁻¹ • ∑ p, T p ⊗ₖ T p) *ᵥ v) = _
    rw [smul_mulVec, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [← hy',dotProduct_smul,smul_eq_mul,mul_pow] at hB
  have hB' : (y ⬝ᵥ y)^2 ≤ q^2 * (v ⬝ᵥ v) * (y ⬝ᵥ y) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp
    have hright : s^2 * (q^2 * (v ⬝ᵥ v) * (y ⬝ᵥ y)) =
        (s * q * (v ⬝ᵥ v)) * (s * q * (y ⬝ᵥ y)) := by ring
    rwa [hright]
  have hle : y ⬝ᵥ y ≤ q^2 * (v ⬝ᵥ v) := by
    by_cases he : y ⬝ᵥ y = 0
    · rw [he]
      exact mul_nonneg (sq_nonneg _) (dot_nonneg _)
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hB')
      (lt_of_le_of_ne (dot_nonneg _) (Ne.symm he))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa only [pow_two,dotProduct] using! hle

end

section

private theorem poly_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (a b c : ℝ)
    (h : ∀ i, 0 ≤ a * (hA.eigenvalues i)^2 + b * hA.eigenvalues i + c) :
    (a • (A * A) + b • A + c • 1).PosSemidef := by
  let D : Matrix ι ι ℝ := diagonal hA.eigenvalues
  let φ := Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  have hD : φ D = A := hA.spectral_theorem.symm
  have he : φ (a • (D * D) + b • D + c • 1) = a • (A * A) + b • A + c • 1 := by
    simp only [map_add,map_smul,map_mul,map_one,hD]
  rw [← he]
  have hh : a • (D * D) + b • D + c • 1 =
      diagonal (fun i => a * (hA.eigenvalues i)^2 + b * hA.eigenvalues i + c) := by
    ext i j
    by_cases e : i = j
    · subst j; simp [D,diagonal_mul_diagonal,pow_two]
    · simp [D,diagonal_mul_diagonal,e,Matrix.one_apply_ne e]
  rw [hh]
  simpa [φ,Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff, Pi.le_def] using h

-- Bound the diagonal part by a quadratic that vanishes at the spectral endpoints.
private theorem poly_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (hd : ∀ i, A i i = 1) (s L r : ℝ)
    (hs : ∀ i, s ≤ hA.isHermitian.eigenvalues i)
    (hL : ∀ i, hA.isHermitian.eigenvalues i ≤ L)
    (h : ∀ i, ((hA.isHermitian.eigenvalues i - 1)^2)/3 + (1-s)*(L-1)/6 ≤
      r * hA.isHermitian.eigenvalues i) :
    ∀ v, v ⬝ᵥ (moment (A - 1) *ᵥ v) ≤ r * (v ⬝ᵥ (A *ᵥ v)) := by
  let f : Matrix ι ι ℝ := A - 1
  let d := (1-s)*(L-1)
  have ht : fᵀ = f := by
    simp only [f,transpose_sub,transpose_one]
    exact congrArg (fun X : Matrix ι ι ℝ => X - 1)
      (by simpa [Matrix.IsHermitian] using hA.isHermitian)
  have he : f * f = A * A - 2 • A + 1 := by
    dsimp only [f]
    rw [sub_mul,mul_sub,mul_sub]
    simp only [Matrix.mul_one, Matrix.one_mul]
    abel
  have htracepos := poly_psd A hA.isHermitian (-1) (s+L) (-s*L) (fun i => by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hs i)) (sub_nonneg.mpr (hL i))])
  have hdiag (i : ι) : (f * fᵀ) i i ≤ d := by
    rw [ht,he]
    have hh := htracepos.diag_nonneg (i := i)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hd,
      Matrix.one_apply_eq, mul_one, two_nsmul] at hh ⊢
    dsimp only [d]
    nlinarith only [hh]
  have hpol := poly_psd A hA.isHermitian (-1/3) (r+2/3) (-1/3-d/6) (fun i => by
    dsimp only [d]
    nlinarith only [h i])
  have hpol' : (r • A - ((1/3 : ℝ) • (f * f) + (d/6) • 1)).PosSemidef := by
    rw [he]
    convert hpol using 1
    module
  intro v
  have hbase := hpol'.dotProduct_mulVec_nonneg v
  have hrow : v ⬝ᵥ (diagonal (fun i => (f * fᵀ) i i) *ᵥ v) ≤
      d * (v ⬝ᵥ v) := by
    simp only [dotProduct, mulVec_diagonal, mul_sum]
    exact sum_le_sum fun i _ => by
      nlinarith only [mul_le_mul_of_nonneg_right (hdiag i) (mul_self_nonneg (v i))]
  change _ ≤ _
  simp only [moment, ← show f = A - 1 from rfl, ht, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [ht] at hrow
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul,star_trivial] at hbase
  linarith only [hbase,hrow]

private theorem eigen_cap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (s : ℝ) (hs : ∀ i, s ≤ hA.isHermitian.eigenvalues i)
    (i : Fin n) : hA.isHermitian.eigenvalues i ≤ (n : ℝ) - ((n : ℝ)-1)*s := by
  have htrace : (n : ℝ) = ∑ j, hA.isHermitian.eigenvalues j := by
    simpa [Matrix.trace,hd,nsmul_eq_mul] using hA.isHermitian.trace_eq_sum_eigenvalues
  have h := single_le_sum (f := fun j => hA.isHermitian.eigenvalues j - s)
    (s := univ) (fun j _ => sub_nonneg.mpr (hs j)) (mem_univ i)
  rw [sum_sub_distrib, ← htrace, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  nlinarith only [h]

private theorem floor_step (n : ℕ) (hn : 2 ≤ n) :
    (1 - 1 / (n : ℝ))^n ≤ (1 - 1 / ((n : ℝ)+1))^(n+1) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have hsq : 0 < (n:ℝ)^2-1 := by nlinarith
  let a := 1 / ((n:ℝ)^2-1)
  have ha : 0 ≤ a := by unfold a; positivity
  have hy : 0 ≤ 1 - 1/((n:ℝ)+1) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith
  have hx : 0 ≤ 1 - 1/(n:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ hpos]; linarith
  have e : 1 - 1 / ((n:ℝ)+1) = (1-1/(n:ℝ))*(1+a) := by
    unfold a
    field_simp
    ring
  have hb : 1 ≤ (1+a)^n * (1 - 1/((n:ℝ)+1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (show -2 ≤ a by linarith) n) hy)
    unfold a
    field_simp
    nlinarith
  rw [pow_succ]
  conv_rhs => lhs; rw [e,mul_pow]
  rw [mul_assoc]
  exact le_mul_of_one_le_right (pow_nonneg hx _) hb

private theorem floor_six (n : ℕ) (hn : 6 ≤ n) : (1:ℝ)/3 ≤ (1 - 1 / (n : ℝ))^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => simpa using ih.trans (floor_step n (by omega))

private theorem high_sigma {n : ℕ} (hn : 3 ≤ n) (σ : ℝ)
    (hdom : (1 - σ / (n : ℝ))^2 ≤ 1 - 1/(n : ℝ)) : 1/2 ≤ σ := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  by_contra! hh
  have he : 0 < 1 - 1/(2*(n:ℝ)) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]; linarith
  have hg : 1 - 1/(2*(n:ℝ)) ≤ 1 - σ/(n:ℝ) := by
    rw [show 1/(2*(n:ℝ)) = (1/2)/(n:ℝ) by ring]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hh.le hp.le) _
  have hsq := pow_le_pow_left₀ he.le hg 2
  have hsq' : 0 < (1/(n:ℝ))^2 := by positivity
  rw [show 1/(2*(n:ℝ)) = (1/2)*(1/(n:ℝ)) by ring] at hsq
  nlinarith only [hsq,hdom,hsq']

private theorem small_or_capped {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (hd : ∀ i, A i i = 1)
    (hn : 3 ≤ n) (σ : ℝ)
    (hmin : ∀ i, σ ≤ hA.isHermitian.eigenvalues i)
    (hdom : (1 - σ / (n : ℝ))^2 ≤ 1 - 1/(n : ℝ))
    (hcap : n ≤ 5 ∨ ∀ i, hA.isHermitian.eigenvalues i ≤ 3) :
    let q := (1 - 1/(n : ℝ))^n
    ∀ v, (1-q) * (v ⬝ᵥ (moment (A - 1) *ᵥ v)) ≤ q * (v ⬝ᵥ (A *ᵥ v)) := by
  intro q v
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hs' := high_sigma hn σ hdom
  have hal : ∀ i, 1/2 ≤ hA.isHermitian.eigenvalues i := fun i => hs'.trans (hmin i)
  have hEnergy := hA.posSemidef.dotProduct_mulVec_nonneg v
  have hq1 : q ≤ 1 := by
    apply pow_le_one₀ _ (by linarith [show 0 ≤ 1/(n:ℝ) by positivity])
    rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith
  have use_bound (r : ℝ) (hr : (1-q)*r ≤ q)
      (hv : v ⬝ᵥ (moment (A - 1) *ᵥ v) ≤ r * (v ⬝ᵥ (A *ᵥ v))) :
      (1-q) * (v ⬝ᵥ (moment (A - 1) *ᵥ v)) ≤ q * (v ⬝ᵥ (A *ᵥ v)) := by
    exact (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hq1)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr hEnergy)
  by_cases hn6 : 6 ≤ n
  · obtain h | h := hcap
    · omega
    have hq := floor_six n hn6
    apply use_bound (1/2) (by dsimp [q]; linarith)
    exact poly_certificate A hA hd (1/2) 3 (1/2) hal h (fun i => by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hal i)) (sub_nonneg.mpr (h i))]) v
  have he (i : Fin n) := eigen_cap A hA hd (1/2) hal i
  dsimp only [q] at use_bound ⊢
  interval_cases n
  · apply use_bound (1/3) (by norm_num)
    have hh (i : Fin 3) : hA.isHermitian.eigenvalues i ≤ 2 := by have h := he i; norm_num at h; exact h
    exact poly_certificate A hA hd (1/2) 2 (1/3) hal hh (fun i => by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hal i)) (sub_nonneg.mpr (hh i)),hal i]) v
  · apply use_bound (5/12) (by norm_num)
    have hh (i : Fin 4) : hA.isHermitian.eigenvalues i ≤ 5/2 := by have h := he i; norm_num at h; exact h
    exact poly_certificate A hA hd (1/2) (5/2) (5/12) hal hh (fun i => by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hal i)) (sub_nonneg.mpr (hh i)),hal i]) v
  · apply use_bound (19/40) (by norm_num)
    have hσ' : (13:ℝ)/25 ≤ σ := by
      norm_num at hdom
      by_contra! h'
      have hpos : 0 ≤ 1 - ((13:ℝ)/25)/5 := by norm_num
      have hh := pow_le_pow_left₀ hpos (show 1 - ((13:ℝ)/25)/5 ≤ 1 - σ/5 by linarith) 2
      nlinarith only [hdom,hh]
    have hal' (i : Fin 5) := hσ'.trans (hmin i)
    have hh (i : Fin 5) : hA.isHermitian.eigenvalues i ≤ 73/25 := by
      have h := eigen_cap A hA hd _ hal' i
      norm_num at h ⊢
      linarith
    exact poly_certificate A hA hd (13/25) (73/25) (19/40) hal' hh (fun i => by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hal' i)) (sub_nonneg.mpr (hh i)),hh i]) v

end

end OMA.P_arxiv_2505_23152_R1_H2_R1_H1

open Matrix
open scoped Kronecker

open OMA.P_arxiv_2505_23152_R1_H2_R1_H1 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_arxiv_2505_23152_R1_H2_R1_H1_R1.H1 := by
  intro n A hA σ hn hd _ _ hmin hdom hcases
  let q := (1 - 1 / (n : ℝ)) ^ n
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ 1 - 1/(n:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  have hq0 : 0 ≤ q := pow_nonneg hb _
  have hq1 : q ≤ 1 :=
    pow_le_one₀ hb (sub_le_self _ (by positivity))
  have hc : ∀ v, (1-q) * (v ⬝ᵥ (moment (A - 1) *ᵥ v)) ≤ q * (v ⬝ᵥ (A *ᵥ v)) := by
    rcases hcases with hs | hs | hs
    · exact small_or_capped A hA hd hn σ
        (fun i => hmin.2 ⟨i,rfl⟩) hdom (Or.inl hs)
    · exact small_or_capped A hA hd hn σ
        (fun i => hmin.2 ⟨i,rfl⟩) hdom (Or.inr hs)
    · exact hs
  let u (i : Fin n) := CFC.sqrt A *ᵥ Pi.single i 1
  let P (i : Fin n) : Matrix (Fin n) (Fin n) ℝ := 1 - vecMulVec (u i) (u i)
  let T (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => P (p i)).reverse.prod
  have h : ∀ x, (∑ p, (T p *ᵥ x) ⬝ᵥ (T p *ᵥ x)) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * q * (x ⬝ᵥ x) :=
    mean_energy A hA hd q hq1 hc
  have ht : ∀ x, (∑ p, ((T p)ᵀ *ᵥ x) ⬝ᵥ ((T p)ᵀ *ᵥ x)) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * q * (x ⬝ᵥ x) := by
    intro x
    have he (p : Equiv.Perm (Fin n)) : (T p)ᵀ = T (p * Fin.revPerm) := sweep_transpose u p
    simp_rw [he]
    have hperm : (∑ p : Equiv.Perm (Fin n), (T (p * Fin.revPerm) *ᵥ x) ⬝ᵥ
        (T (p * Fin.revPerm) *ᵥ x)) = ∑ p, (T p *ᵥ x) ⬝ᵥ (T p *ᵥ x) := by
      simpa only [Equiv.coe_mulRight] using
        Equiv.sum_comp (Equiv.mulRight Fin.revPerm)
          (fun p : Equiv.Perm (Fin n) => (T p *ᵥ x) ⬝ᵥ (T p *ᵥ x))
    rw [hperm]
    exact h x
  exact tensor_mean T q hq0 h ht
