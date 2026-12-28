import OMAReductions.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1

-- Step peierls-hubbard-antiaromatic-rings-bond-alternation.R1.H1: hypothesis H1 of reduction peierls-hubbard-antiaromatic-rings-bond-alternation.R1
-- Credit: @csjune
namespace HubbardH1Proof

open BigOperators Matrix Finset
open OMA.S_peierls_hubbard_antiaromatic_rings_bond_alternation

private abbrev SpinState (L : ℕ) := Fin L → Bool

private def pop {L : ℕ} (α : SpinState L) : ℕ :=
  (Finset.univ.filter fun j : Fin L => α j = true).card

private def jwSingle {L : ℕ} (α : SpinState L) (j : Fin L) : ℝ :=
  (-1) ^ (Finset.univ.filter fun k : Fin L => α k = true ∧ k < j).card

private def cOp {L : ℕ} (j : Fin L) : Matrix (SpinState L) (SpinState L) ℝ :=
  fun α' α => if α j = true ∧ α' = Function.update α j false then jwSingle α j else 0

private def cdagOp {L : ℕ} (j : Fin L) : Matrix (SpinState L) (SpinState L) ℝ :=
  (cOp j)ᵀ

private noncomputable def dVal {L : ℕ} (α : SpinState L) (j : Fin L) : ℝ :=
  if α j = true then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private noncomputable def dOp {L : ℕ} (j : Fin L) : Matrix (SpinState L) (SpinState L) ℝ :=
  Matrix.diagonal fun α => dVal α j

private def nOp {L : ℕ} (j : Fin L) : Matrix (SpinState L) (SpinState L) ℝ :=
  Matrix.diagonal fun α => if α j = true then (1 : ℝ) else 0

private noncomputable def hopMat {L : ℕ} (t : Fin L → ℝ) : Matrix (SpinState L) (SpinState L) ℝ :=
  -(∑ j : Fin L, t j • (cdagOp (next j) * cOp j + cdagOp j * cOp (next j)))

private noncomputable def opH {L : ℕ} (t : Fin L → ℝ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) : Matrix (SpinState L) (SpinState L) ℝ :=
  hopMat t * M + M * hopMat t + ∑ j : Fin L, dOp j * M * dOp j

private def frob {L : ℕ} (A B : Matrix (SpinState L) (SpinState L) ℝ) : ℝ :=
  ∑ α, ∑ β, A α β * B α β

private noncomputable def energyPos {L : ℕ} (t : Fin L → ℝ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) : ℝ :=
  frob M (opH t M)

private noncomputable def energyNeg {L : ℕ} (t : Fin L → ℝ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) : ℝ :=
  frob M (hopMat t * M + M * hopMat t) - ∑ j : Fin L, frob M (dOp j * M * dOp j)

private def flip {L : ℕ} (α : SpinState L) : SpinState L :=
  fun j => !(α j)

private def flipMat (L : ℕ) : Matrix (SpinState L) (SpinState L) ℝ :=
  fun α β => if α = flip β then 1 else 0

private def inSector {L : ℕ} (a b : ℕ) (M : Matrix (SpinState L) (SpinState L) ℝ) : Prop :=
  ∀ α β, M α β ≠ 0 → pop α = a ∧ pop β = b

private def projSector {L : ℕ} (a b : ℕ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) : Matrix (SpinState L) (SpinState L) ℝ :=
  fun α β => if pop α = a ∧ pop β = b then M α β else 0

private def spinLower {L : ℕ}
    (M : Matrix (SpinState L) (SpinState L) ℝ) : Matrix (SpinState L) (SpinState L) ℝ :=
  ∑ j : Fin L, cOp j * M * cOp j

private def spinRaise {L : ℕ}
    (M : Matrix (SpinState L) (SpinState L) ℝ) : Matrix (SpinState L) (SpinState L) ℝ :=
  ∑ j : Fin L, cdagOp j * M * cdagOp j

/-! ### Part 1: Basic properties of `jwSingle`, `pop`, `cOp`, `cdagOp`, and CAR -/

private lemma jwSingle_sq {L : ℕ} (α : SpinState L) (j : Fin L) :
    jwSingle α j * jwSingle α j = 1 := by
  unfold jwSingle
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma jwSingle_update_of_le {L : ℕ} (α : SpinState L) {j k : Fin L} (h : j ≤ k)
    (b : Bool) : jwSingle (Function.update α k b) j = jwSingle α j := by
  unfold jwSingle
  congr 2
  ext p
  simp only [mem_filter, mem_univ, true_and]
  have hne : p < j → p ≠ k := fun hp heq => absurd (heq ▸ hp) (not_lt.mpr h)
  constructor
  · rintro ⟨hp1, hp2⟩
    rw [Function.update_of_ne (hne hp2)] at hp1
    exact ⟨hp1, hp2⟩
  · rintro ⟨hp1, hp2⟩
    rw [Function.update_of_ne (hne hp2)]
    exact ⟨hp1, hp2⟩

private lemma jwSingle_update_lt_false {L : ℕ} (α : SpinState L) {k j : Fin L} (h : k < j)
    (hk : α k = true) : jwSingle (Function.update α k false) j = -jwSingle α j := by
  unfold jwSingle
  set S := Finset.univ.filter fun p : Fin L => α p = true ∧ p < j
  set S' := Finset.univ.filter fun p : Fin L => Function.update α k false p = true ∧ p < j
  have hmem : k ∈ S := by simp [S, hk, h]
  have hS' : S' = S.erase k := by
    ext p
    simp only [S', S, mem_filter, mem_univ, true_and, mem_erase]
    by_cases hp : p = k
    · subst hp; simp
    · simp [hp]
  have hcard : S.card = S'.card + 1 := by
    rw [hS', Finset.card_erase_add_one hmem]
  rw [hcard, pow_succ]
  ring

private lemma jwSingle_update_lt_true {L : ℕ} (α : SpinState L) {k j : Fin L} (h : k < j)
    (hk : α k = false) : jwSingle (Function.update α k true) j = -jwSingle α j := by
  have h1 := jwSingle_update_lt_false (Function.update α k true) h (by simp)
  have h2 : Function.update (Function.update α k true) k false = α := by
    ext p
    by_cases hp : p = k
    · subst hp; simp [hk]
    · simp [Function.update_of_ne hp]
  rw [h2] at h1
  linarith

private lemma pop_update_false {L : ℕ} (α : SpinState L) (j : Fin L) (hj : α j = true) :
    pop (Function.update α j false) + 1 = pop α := by
  unfold pop
  set S := Finset.univ.filter fun p : Fin L => α p = true
  set S' := Finset.univ.filter fun p : Fin L => Function.update α j false p = true
  have hmem : j ∈ S := by simp [S, hj]
  have hS' : S' = S.erase j := by
    ext p
    simp only [S', S, mem_filter, mem_univ, true_and, mem_erase]
    by_cases hp : p = j
    · subst hp; simp
    · simp [hp]
  rw [hS', Finset.card_erase_add_one hmem]

private lemma pop_update_true {L : ℕ} (α : SpinState L) (j : Fin L) (hj : α j = false) :
    pop (Function.update α j true) = pop α + 1 := by
  have h1 := pop_update_false (Function.update α j true) j (by simp)
  have h2 : Function.update (Function.update α j true) j false = α := by
    ext p
    by_cases hp : p = j
    · subst hp; simp [hj]
    · simp [Function.update_of_ne hp]
  rw [h2] at h1
  exact h1.symm

private lemma update_eq_of_true {L : ℕ} {α α' : SpinState L} {j : Fin L}
    (h1 : α j = true) (h2 : α' j = true)
    (heq : Function.update α' j false = Function.update α j false) : α' = α := by
  ext p
  by_cases hp : p = j
  · subst hp; rw [h1, h2]
  · have := congr_fun heq p
    simpa [Function.update_of_ne hp] using this

private lemma cdagOp_apply {L : ℕ} (j : Fin L) (α' α : SpinState L) :
    cdagOp j α' α = if α' j = true ∧ α = Function.update α' j false then jwSingle α' j else 0 := rfl

private lemma cdagOp_mul_cOp {L : ℕ} (j : Fin L) : cdagOp j * cOp j = nOp j := by
  ext α' α
  simp only [Matrix.mul_apply, cdagOp_apply, cOp, nOp, Matrix.diagonal_apply]
  by_cases hα : α j = true
  · rw [Finset.sum_eq_single (Function.update α j false)]
    · by_cases hα' : α' j = true
      · by_cases heq : α' = α
        · subst heq; simp [hα, jwSingle_sq]
        · have hne : Function.update α j false ≠ Function.update α' j false :=
            fun h => heq (update_eq_of_true hα hα' h.symm)
          simp [hα, hα', heq, hne]
      · have hne : α' ≠ α := fun h => hα' (h ▸ hα)
        simp [hα', hne]
    · intro γ _ hγ
      simp [hα, hγ]
    · intro h; exact absurd (mem_univ _) h
  · have hαf : α j = false := Bool.eq_false_iff.mpr hα
    have hsum : ∀ γ, (if α' j = true ∧ γ = Function.update α' j false then jwSingle α' j else 0) *
        (if α j = true ∧ γ = Function.update α j false then jwSingle α j else 0) = 0 := by
      intro γ; simp [hα]
    rw [Finset.sum_eq_zero (fun γ _ => hsum γ)]
    by_cases heq : α' = α
    · subst heq; simp [hα]
    · simp [heq]

private lemma cOp_mul_cdagOp {L : ℕ} (j : Fin L) : cOp j * cdagOp j = 1 - nOp j := by
  ext α' α
  simp only [Matrix.mul_apply, cOp, cdagOp_apply, Matrix.sub_apply, Matrix.one_apply, nOp,
    Matrix.diagonal_apply]
  by_cases hα : α j = false
  · rw [Finset.sum_eq_single (Function.update α j true)]
    · have hupd : Function.update (Function.update α j true) j false = α := by
        ext p; by_cases hp : p = j
        · subst hp; simp [hα]
        · simp [Function.update_of_ne hp]
      by_cases heq : α' = α
      · subst heq
        simp [hupd, hα, jwSingle_sq]
      · simp [hupd, heq]
    · intro γ _ hγ
      by_cases hγj : γ j = true
      · by_cases hαγ : α = Function.update γ j false
        · exfalso; apply hγ
          ext p; by_cases hp : p = j
          · subst hp; simp [hγj]
          · have := congr_fun hαγ p; simpa [Function.update_of_ne hp] using this.symm
        · simp [hαγ]
      · simp [hγj]
    · intro h; exact absurd (mem_univ _) h
  · have hαt : α j = true := Bool.eq_true_of_not_eq_false hα
    have hsum : ∀ γ, (if γ j = true ∧ α' = Function.update γ j false then jwSingle γ j else 0) *
        (if γ j = true ∧ α = Function.update γ j false then jwSingle γ j else 0) = 0 := by
      intro γ
      by_cases hαγ : α = Function.update γ j false
      · have : α j = false := by rw [hαγ]; simp
        rw [hαt] at this; exact absurd this (by decide)
      · simp [hαγ]
    rw [Finset.sum_eq_zero (fun γ _ => hsum γ)]
    by_cases heq : α' = α
    · subst heq; simp [hαt]
    · simp [heq]

private lemma cOp_mul_self {L : ℕ} (j : Fin L) : cOp j * cOp j = 0 := by
  ext α' α
  simp only [Matrix.mul_apply, cOp, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro γ _
  by_cases h : γ = Function.update α j false
  · subst h; simp
  · simp [h]

private lemma cOp_mul_cOp_anticomm {L : ℕ} {j k : Fin L} (hjk : j ≠ k) :
    cOp j * cOp k = -(cOp k * cOp j) := by
  ext α' α
  simp only [Matrix.mul_apply, Matrix.neg_apply, cOp]
  by_cases hα : α j = true ∧ α k = true
  · rcases hα with ⟨hj, hk⟩
    have h1 : (∑ γ, (if γ j = true ∧ α' = Function.update γ j false then jwSingle γ j else 0) *
        (if α k = true ∧ γ = Function.update α k false then jwSingle α k else 0)) =
        if α' = Function.update (Function.update α k false) j false then
          jwSingle (Function.update α k false) j * jwSingle α k else 0 := by
      rw [Finset.sum_eq_single (Function.update α k false)]
      · simp [hk, Function.update_of_ne hjk, hj]
      · intro γ _ hγ; simp [hγ]
      · intro h; exact absurd (mem_univ _) h
    have h2 : (∑ γ, (if γ k = true ∧ α' = Function.update γ k false then jwSingle γ k else 0) *
        (if α j = true ∧ γ = Function.update α j false then jwSingle α j else 0)) =
        if α' = Function.update (Function.update α j false) k false then
          jwSingle (Function.update α j false) k * jwSingle α j else 0 := by
      rw [Finset.sum_eq_single (Function.update α j false)]
      · simp [hj, Function.update_of_ne hjk.symm, hk]
      · intro γ _ hγ; simp [hγ]
      · intro h; exact absurd (mem_univ _) h
    rw [h1, h2, Function.update_comm hjk.symm]
    split_ifs with heq
    · rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [jwSingle_update_of_le α hlt.le false, jwSingle_update_lt_false α hlt hj]; ring
      · rw [jwSingle_update_lt_false α hgt hk, jwSingle_update_of_le α hgt.le false]; ring
    · ring
  · rw [not_and_or] at hα
    have s1 : (∑ γ, (if γ j = true ∧ α' = Function.update γ j false then jwSingle γ j else 0) *
        (if α k = true ∧ γ = Function.update α k false then jwSingle α k else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro γ _
      rcases hα with hnj | hnk
      · by_cases hγ : γ = Function.update α k false
        · subst hγ; simp [Function.update_of_ne hjk, hnj]
        · simp [hγ]
      · simp [hnk]
    have s2 : (∑ γ, (if γ k = true ∧ α' = Function.update γ k false then jwSingle γ k else 0) *
        (if α j = true ∧ γ = Function.update α j false then jwSingle α j else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro γ _
      rcases hα with hnj | hnk
      · simp [hnj]
      · by_cases hγ : γ = Function.update α j false
        · subst hγ; simp [Function.update_of_ne hjk.symm, hnk]
        · simp [hγ]
    rw [s1, s2, neg_zero]

private lemma cOp_mul_cdagOp_anticomm {L : ℕ} {j k : Fin L} (hjk : j ≠ k) :
    cOp j * cdagOp k = -(cdagOp k * cOp j) := by
  ext α' α
  simp only [Matrix.mul_apply, Matrix.neg_apply, cOp, cdagOp_apply]
  by_cases hα : α j = true ∧ α k = false
  · rcases hα with ⟨hj, hk⟩
    have hupd_k : Function.update (Function.update α k true) k false = α := by
      ext p; by_cases hp : p = k
      · subst hp; simp [hk]
      · simp [Function.update_of_ne hp]
    have h1 : (∑ γ, (if γ j = true ∧ α' = Function.update γ j false then jwSingle γ j else 0) *
        (if γ k = true ∧ α = Function.update γ k false then jwSingle γ k else 0)) =
        if α' = Function.update (Function.update α k true) j false then
          jwSingle (Function.update α k true) j * jwSingle (Function.update α k true) k else 0 := by
      rw [Finset.sum_eq_single (Function.update α k true)]
      · simp [hupd_k, Function.update_of_ne hjk, hj]
      · intro γ _ hγ
        by_cases hcond : γ k = true ∧ α = Function.update γ k false
        · exfalso; apply hγ
          ext p; by_cases hp : p = k
          · subst hp; simp [hcond.1]
          · have := congr_fun hcond.2 p; simpa [Function.update_of_ne hp] using this.symm
        · simp [hcond]
      · intro h; exact absurd (mem_univ _) h
    have h2 : (∑ γ, (if α' k = true ∧ γ = Function.update α' k false then jwSingle α' k else 0) *
        (if α j = true ∧ γ = Function.update α j false then jwSingle α j else 0)) =
        if α' = Function.update (Function.update α j false) k true then
          jwSingle (Function.update (Function.update α j false) k true) k * jwSingle α j else 0 := by
      rw [Finset.sum_eq_single (Function.update α j false)]
      · simp only [hj, true_and, ↓reduceIte]
        by_cases heq : α' = Function.update (Function.update α j false) k true
        · rw [if_pos heq]
          have hcond : α' k = true ∧ Function.update α j false = Function.update α' k false := by
            refine ⟨by rw [heq]; simp, ?_⟩
            ext p; by_cases hp : p = k
            · subst hp; rw [Function.update_self, Function.update_of_ne hjk.symm, hk]
            · rw [heq, Function.update_of_ne hp, Function.update_of_ne hp]
          rw [if_pos hcond, heq]
        · rw [if_neg heq]
          have hnc : ¬ (α' k = true ∧ Function.update α j false = Function.update α' k false) := by
            rintro ⟨h1, h2⟩
            apply heq
            ext p; by_cases hp : p = k
            · subst hp; simp [h1]
            · have := congr_fun h2 p; simpa [Function.update_of_ne hp] using this.symm
          rw [if_neg hnc, zero_mul]
      · intro γ _ hγ; simp [hγ]
      · intro h; exact absurd (mem_univ _) h
    rw [h1, h2, Function.update_comm hjk.symm]
    split_ifs with heq
    · rw [jwSingle_update_of_le (Function.update α j false) (le_refl k) true,
        jwSingle_update_of_le α (le_refl k) true]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [jwSingle_update_of_le α hlt.le true, jwSingle_update_lt_false α hlt hj]; ring
      · rw [jwSingle_update_lt_true α hgt hk, jwSingle_update_of_le α hgt.le false]; ring
    · ring
  · rw [not_and_or] at hα
    have s1 : (∑ γ, (if γ j = true ∧ α' = Function.update γ j false then jwSingle γ j else 0) *
        (if γ k = true ∧ α = Function.update γ k false then jwSingle γ k else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro γ _
      by_cases hcond : γ k = true ∧ α = Function.update γ k false
      · rcases hα with hnj | hnk
        · have hγj : γ j ≠ true := by
            intro h; apply hnj; rw [hcond.2, Function.update_of_ne hjk]; exact h
          simp [hγj]
        · exfalso; apply hnk; rw [hcond.2]; simp
      · simp [hcond]
    have s2 : (∑ γ, (if α' k = true ∧ γ = Function.update α' k false then jwSingle α' k else 0) *
        (if α j = true ∧ γ = Function.update α j false then jwSingle α j else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro γ _
      rcases hα with hnj | hnk
      · simp [hnj]
      · by_cases hγ : γ = Function.update α j false
        · subst hγ
          by_cases hcond : α' k = true ∧ Function.update α j false = Function.update α' k false
          · exfalso; apply hnk
            have := congr_fun hcond.2 k
            simpa [Function.update_of_ne hjk.symm] using this
          · simp [hcond]
        · simp [hγ]
    rw [s1, s2, neg_zero]

private lemma cdagOp_mul_cdagOp_anticomm {L : ℕ} {j k : Fin L} (hjk : j ≠ k) :
    cdagOp j * cdagOp k = -(cdagOp k * cdagOp j) := by
  have h := congr_arg Matrix.transpose (cOp_mul_cOp_anticomm hjk.symm)
  simpa [cdagOp, Matrix.transpose_mul, Matrix.transpose_neg] using h

private lemma cOp_mul_dOp {L : ℕ} (j i : Fin L) :
    cOp j * dOp i = if i = j then (1 / 2 : ℝ) • cOp j else dOp i * cOp j := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]; ext α' α
    simp only [Matrix.mul_diagonal, dOp, dVal, cOp, Matrix.smul_apply, smul_eq_mul]
    by_cases hc : α i = true ∧ α' = Function.update α i false
    · rw [if_pos hc, if_pos hc.1]; ring
    · rw [if_neg hc]; ring
  · rw [if_neg hij]; ext α' α
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, dOp, dVal, cOp]
    by_cases hc : α j = true ∧ α' = Function.update α j false
    · rw [if_pos hc, hc.2, Function.update_of_ne hij]; ring
    · rw [if_neg hc]; ring

private lemma dOp_mul_cOp {L : ℕ} (j i : Fin L) :
    dOp i * cOp j = if i = j then (-(1 / 2 : ℝ)) • cOp j else cOp j * dOp i := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]; ext α' α
    simp only [Matrix.diagonal_mul, dOp, dVal, cOp, Matrix.smul_apply, smul_eq_mul]
    by_cases hc : α i = true ∧ α' = Function.update α i false
    · rw [if_pos hc, hc.2]; simp
    · rw [if_neg hc]; ring
  · rw [if_neg hij]; exact (by simpa [hij] using (cOp_mul_dOp j i).symm)

private lemma cOp_dOp_comm_pair {L : ℕ} (j i : Fin L)
    (M : Matrix (SpinState L) (SpinState L) ℝ) :
    cOp j * (dOp i * M * dOp i) * cOp j = dOp i * (cOp j * M * cOp j) * dOp i := by
  by_cases hij : i = j
  · subst hij
    have hL : cOp i * dOp i = (1 / 2 : ℝ) • cOp i := by simp [cOp_mul_dOp]
    have hR : dOp i * cOp i = (-(1 / 2 : ℝ)) • cOp i := by simp [dOp_mul_cOp]
    calc cOp i * (dOp i * M * dOp i) * cOp i
        = (cOp i * dOp i) * M * (dOp i * cOp i) := by simp [Matrix.mul_assoc]
      _ = ((1 / 2 : ℝ) • cOp i) * M * ((-(1 / 2 : ℝ)) • cOp i) := by rw [hL, hR]
      _ = (-(1 / 2 : ℝ) • cOp i) * M * ((1 / 2 : ℝ) • cOp i) := by simp [smul_smul]
      _ = (dOp i * cOp i) * M * (cOp i * dOp i) := by rw [hL, hR]
      _ = dOp i * (cOp i * M * cOp i) * dOp i := by simp [Matrix.mul_assoc]
  · have hL : cOp j * dOp i = dOp i * cOp j := by simp [cOp_mul_dOp, hij]
    have hR : dOp i * cOp j = cOp j * dOp i := by simp [dOp_mul_cOp, hij]
    calc cOp j * (dOp i * M * dOp i) * cOp j
        = (cOp j * dOp i) * M * (dOp i * cOp j) := by simp [Matrix.mul_assoc]
      _ = (dOp i * cOp j) * M * (cOp j * dOp i) := by rw [hL, hR]
      _ = dOp i * (cOp j * M * cOp j) * dOp i := by simp [Matrix.mul_assoc]

/-! ### Part 2: `next` properties and bit-flip `W` (particle-hole transformation) -/

private lemma next_ne_self {L : ℕ} (hL : 4 ≤ L) (j : Fin L) : next j ≠ j := by
  intro h
  have hv : (j.val + 1) % L = j.val := congr_arg Fin.val h
  by_cases hj : j.val + 1 < L
  · rw [Nat.mod_eq_of_lt hj] at hv; omega
  · have hEq : j.val + 1 = L := by omega
    rw [hEq, Nat.mod_self] at hv; omega

private lemma next_parity {L : ℕ} (hL4 : L % 4 = 0) (j : Fin L) :
    ((-1 : ℝ) ^ (next j).val) * ((-1 : ℝ) ^ j.val) = -1 := by
  have h2 : 2 ∣ L := by omega
  by_cases hj : j.val + 1 < L
  · have hv : (next j).val = j.val + 1 := Nat.mod_eq_of_lt hj
    rw [hv, ← pow_add]
    have : j.val + 1 + j.val = 2 * j.val + 1 := by omega
    rw [this, pow_add, pow_mul]; norm_num
  · have hEq : j.val + 1 = L := by omega
    have hv : (next j).val = 0 := by simp [next, hEq]
    rw [hv, pow_zero, one_mul]
    obtain ⟨m, hm⟩ := h2
    have hodd : j.val = 2 * (m - 1) + 1 := by omega
    rw [hodd, pow_add, pow_mul]; norm_num

private lemma flip_invol {L : ℕ} (α : SpinState L) : flip (flip α) = α := by
  ext j; simp [flip]

private lemma pop_flip {L : ℕ} (α : SpinState L) : pop (flip α) = L - pop α := by
  unfold pop
  set A := Finset.univ.filter fun j : Fin L => flip α j = true
  set B := Finset.univ.filter fun j : Fin L => α j = true
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2; simp [flip, h2] at h1
  have hunion : A ∪ B = Finset.univ := by
    ext k; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true, flip]
    cases h : α k <;> simp [h]
  have hpart : A.card + B.card = L := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

private lemma jwSingle_flip {L : ℕ} (α : SpinState L) (j : Fin L) :
    jwSingle (flip α) j = (-1 : ℝ) ^ j.val * jwSingle α j := by
  unfold jwSingle
  set A := Finset.univ.filter fun k : Fin L => α k = true ∧ k < j
  set B := Finset.univ.filter fun k : Fin L => flip α k = true ∧ k < j
  let C := Finset.univ.filter fun k : Fin L => k < j
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2; simp [flip, h1.1] at h2
  have hunion : A ∪ B = C := by
    ext k; simp only [A, B, C, mem_union, mem_filter, mem_univ, true_and, flip]
    cases h : α k <;> simp [h]
  have hC : C.card = j.val := by
    have hbij : C.card = (Finset.range j.val).card := by
      apply Finset.card_bij (fun k _ => k.val)
      · intro k hk
        simp only [C, mem_filter, mem_univ, true_and] at hk
        exact mem_range.mpr (Fin.lt_def.mp hk)
      · intro k1 _ k2 _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < j.val := mem_range.mp hm
        refine ⟨⟨m, lt_trans hm' j.isLt⟩, ?_, rfl⟩
        simp only [C, mem_filter, mem_univ, true_and]
        exact Fin.lt_def.mpr hm'
    rw [hbij, Finset.card_range]
  have hsum : A.card + B.card = j.val := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hC]
  have hpow : (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card = (-1 : ℝ) ^ j.val := by
    rw [← pow_add, hsum]
  have hsq : (-1 : ℝ) ^ A.card * (-1 : ℝ) ^ A.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℝ) ^ B.card
      = ((-1 : ℝ) ^ A.card * (-1 : ℝ) ^ A.card) * (-1 : ℝ) ^ B.card := by rw [hsq, one_mul]
    _ = ((-1 : ℝ) ^ A.card * (-1 : ℝ) ^ B.card) * (-1 : ℝ) ^ A.card := by ring
    _ = (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ A.card := by rw [hpow]

private lemma flipMat_transpose (L : ℕ) : (flipMat L)ᵀ = flipMat L := by
  ext α β
  simp only [Matrix.transpose_apply, flipMat]
  by_cases h : β = flip α
  · have h' : α = flip β := by rw [h, flip_invol]
    rw [if_pos h, if_pos h']
  · have h' : α ≠ flip β := fun h1 => h (by rw [h1, flip_invol])
    rw [if_neg h, if_neg h']

private lemma flipMat_mul_flipMat (L : ℕ) : flipMat L * flipMat L = 1 := by
  ext α β
  simp only [Matrix.mul_apply, flipMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (flip α)]
  · by_cases h : α = β
    · subst h; simp [flip_invol]
    · have hne : flip α ≠ flip β := fun hf => h (by rw [← flip_invol α, hf, flip_invol])
      simp [h, hne]
  · intro γ _ hγ
    have : α ≠ flip γ := fun h => hγ (by rw [h, flip_invol])
    simp [this]
  · intro h; exact absurd (mem_univ _) h

private lemma flipMat_conj_cOp {L : ℕ} (j : Fin L) :
    flipMat L * cOp j * flipMat L = ((-1 : ℝ) ^ j.val) • cdagOp j := by
  ext α' α
  simp only [Matrix.mul_apply, flipMat, cOp, cdagOp_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (flip α)]
  · rw [Finset.sum_eq_single (flip α')]
    · simp only [flip_invol, ↓reduceIte, mul_one, one_mul]
      have hcond : (flip α j = true ∧ flip α' = Function.update (flip α) j false) ↔
          (α' j = true ∧ α = Function.update α' j false) := by
        constructor
        · rintro ⟨h1, h2⟩
          have hαj : α j = false := by
            have : (!α j) = true := h1
            cases h : α j <;> simp_all
          have hα'j : α' j = true := by
            have := congr_fun h2 j
            simp only [flip, Function.update_self] at this
            cases h : α' j <;> simp_all
          refine ⟨hα'j, ?_⟩
          ext p
          by_cases hjp : p = j
          · subst hjp; simp [hαj]
          · have hp := congr_fun h2 p
            simp only [flip, Function.update_of_ne hjp] at hp ⊢
            cases h1' : α p <;> cases h2' : α' p <;> simp_all
        · rintro ⟨h1, h2⟩
          have hαj : α j = false := by rw [h2]; simp
          refine ⟨by simp [flip, hαj], ?_⟩
          ext p
          by_cases hjp : p = j
          · subst hjp; simp [flip, h1]
          · have hp := congr_fun h2 p
            simp only [flip, Function.update_of_ne hjp] at hp ⊢
            rw [hp]
      by_cases hc : α' j = true ∧ α = Function.update α' j false
      · have hc' := hcond.mpr hc
        rw [if_pos hc', if_pos hc, jwSingle_flip]
        congr 1
        rw [hc.2, jwSingle_update_of_le α' (le_refl j) false]
      · have hc' : ¬ (flip α j = true ∧ flip α' = Function.update (flip α) j false) :=
          fun h => hc (hcond.mp h)
        rw [if_neg hc', if_neg hc, mul_zero]
    · intro γ _ hγ
      have : α' ≠ flip γ := fun h => hγ (by rw [h, flip_invol])
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  · intro γ _ hγ
    have : γ ≠ flip α := hγ
    simp [this]
  · intro h; exact absurd (mem_univ _) h

private lemma flipMat_conj_cdagOp {L : ℕ} (j : Fin L) :
    flipMat L * cdagOp j * flipMat L = ((-1 : ℝ) ^ j.val) • cOp j := by
  have h := congr_arg Matrix.transpose (flipMat_conj_cOp j)
  simpa [cdagOp, Matrix.transpose_mul, flipMat_transpose, Matrix.mul_assoc] using h

private lemma flipMat_conj_hopMat {L : ℕ} (hL : 4 ≤ L) (hL4 : L % 4 = 0) (t : Fin L → ℝ) :
    flipMat L * hopMat t * flipMat L = hopMat t := by
  have hpair (j : Fin L) :
      flipMat L * (cdagOp (next j) * cOp j + cdagOp j * cOp (next j)) * flipMat L =
        cdagOp (next j) * cOp j + cdagOp j * cOp (next j) := by
    have hne := next_ne_self hL j
    have hp := next_parity hL4 j
    have hterm (a b : Fin L) (hab : a ≠ b) (hpar : (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val = -1) :
        flipMat L * (cdagOp a * cOp b) * flipMat L = cdagOp b * cOp a := by
      have h1 : flipMat L * (cdagOp a * cOp b) * flipMat L =
          (flipMat L * cdagOp a * flipMat L) * (flipMat L * cOp b * flipMat L) := by
        calc flipMat L * (cdagOp a * cOp b) * flipMat L
            = flipMat L * cdagOp a * (1 * cOp b) * flipMat L := by simp [Matrix.mul_assoc]
          _ = flipMat L * cdagOp a * (flipMat L * flipMat L * cOp b) * flipMat L := by
                rw [flipMat_mul_flipMat]
          _ = (flipMat L * cdagOp a * flipMat L) * (flipMat L * cOp b * flipMat L) := by
                simp only [Matrix.mul_assoc]
      calc flipMat L * (cdagOp a * cOp b) * flipMat L
          = (flipMat L * cdagOp a * flipMat L) * (flipMat L * cOp b * flipMat L) := h1
        _ = (((-1 : ℝ) ^ a.val) • cOp a) * (((-1 : ℝ) ^ b.val) • cdagOp b) := by
              rw [flipMat_conj_cdagOp, flipMat_conj_cOp]
        _ = ((-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val) • (cOp a * cdagOp b) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
        _ = (-1 : ℝ) • (-(cdagOp b * cOp a)) := by
              rw [hpar, cOp_mul_cdagOp_anticomm hab]
        _ = cdagOp b * cOp a := by simp
    rw [Matrix.mul_add, Matrix.add_mul,
      hterm (next j) j hne hp,
      hterm j (next j) hne.symm (by rw [mul_comm]; exact hp),
      add_comm]
  unfold hopMat
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul, Matrix.smul_mul, hpair j]

private lemma flipMat_conj_dOp {L : ℕ} (j : Fin L) :
    flipMat L * dOp j * flipMat L = -dOp j := by
  ext α' α
  simp only [Matrix.mul_apply, flipMat, dOp, dVal, Matrix.diagonal_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single (flip α)]
  · rw [Finset.sum_eq_single (flip α')]
    · simp only [flip_invol, ↓reduceIte, mul_one, one_mul]
      by_cases heq : α' = α
      · subst heq; simp only [↓reduceIte, flip]
        have hbool : ∀ b : Bool, (if (!b) = true then (1 / 2 : ℝ) else -(1 / 2)) =
            -(if b = true then (1 / 2 : ℝ) else -(1 / 2)) := by
          intro b; cases b <;> norm_num
        exact hbool (α' j)
      · have hne : flip α' ≠ flip α := fun h => heq (by rw [← flip_invol α', h, flip_invol])
        simp [heq, hne]
    · intro γ _ hγ
      have : α' ≠ flip γ := fun h => hγ (by rw [h, flip_invol])
      simp [this]
    · intro h; exact absurd (mem_univ _) h
  · intro γ _ hγ; simp [hγ]
  · intro h; exact absurd (mem_univ _) h

private lemma hopMat_transpose {L : ℕ} (t : Fin L → ℝ) : (hopMat t)ᵀ = hopMat t := by
  unfold hopMat
  rw [Matrix.transpose_neg, Matrix.transpose_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [cdagOp, Matrix.transpose_transpose, add_comm]

private lemma dOp_transpose {L : ℕ} (j : Fin L) : (dOp j)ᵀ = dOp j := by
  unfold dOp; exact Matrix.diagonal_transpose _

/-! ### Part 3: Frobenius inner product and `hubbard t 1` factorization -/

private lemma frob_eq_trace {L : ℕ} (A B : Matrix (SpinState L) (SpinState L) ℝ) :
    frob A B = (Aᵀ * B).trace := by
  unfold frob
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma frob_comm {L : ℕ} (A B : Matrix (SpinState L) (SpinState L) ℝ) :
    frob A B = frob B A := by
  unfold frob
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _

private lemma frob_nonneg {L : ℕ} (A : Matrix (SpinState L) (SpinState L) ℝ) :
    0 ≤ frob A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma frob_add_right {L : ℕ} (A B C : Matrix (SpinState L) (SpinState L) ℝ) :
    frob A (B + C) = frob A B + frob A C := by
  simp only [frob, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma frob_smul_left {L : ℕ} (c : ℝ) (A B : Matrix (SpinState L) (SpinState L) ℝ) :
    frob (c • A) B = c * frob A B := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma frob_smul_right {L : ℕ} (c : ℝ) (A B : Matrix (SpinState L) (SpinState L) ℝ) :
    frob A (c • B) = c * frob A B := by
  rw [frob_comm, frob_smul_left, frob_comm]

private lemma frob_transpose {L : ℕ} (A B : Matrix (SpinState L) (SpinState L) ℝ) :
    frob Aᵀ Bᵀ = frob A B := by
  unfold frob
  rw [Finset.sum_comm]
  rfl

private lemma frob_mul_flipMat_right {L : ℕ} (A B : Matrix (SpinState L) (SpinState L) ℝ) :
    frob (A * flipMat L) (B * flipMat L) = frob A B := by
  rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, flipMat_transpose]
  calc (flipMat L * Aᵀ * (B * flipMat L)).trace
      = (flipMat L * (Aᵀ * B * flipMat L)).trace := by simp [Matrix.mul_assoc]
    _ = ((Aᵀ * B * flipMat L) * flipMat L).trace := Matrix.trace_mul_comm _ _
    _ = (Aᵀ * B).trace := by simp [Matrix.mul_assoc, flipMat_mul_flipMat]

private lemma energyPos_mul_flipMat {L : ℕ} (hL : 4 ≤ L) (hL4 : L % 4 = 0) (t : Fin L → ℝ)
    (N : Matrix (SpinState L) (SpinState L) ℝ) :
    energyPos t (N * flipMat L) = energyNeg t N := by
  unfold energyPos energyNeg opH
  rw [frob_add_right]
  have hkin : frob (N * flipMat L) (hopMat t * (N * flipMat L) + N * flipMat L * hopMat t) =
      frob N (hopMat t * N + N * hopMat t) := by
    have h1 : hopMat t * (N * flipMat L) + N * flipMat L * hopMat t =
        (hopMat t * N + N * hopMat t) * flipMat L := by
      rw [Matrix.add_mul]
      congr 1
      · exact (Matrix.mul_assoc _ _ _).symm
      · calc N * flipMat L * hopMat t
            = N * flipMat L * (hopMat t * 1) := by simp
          _ = N * flipMat L * (hopMat t * (flipMat L * flipMat L)) := by rw [flipMat_mul_flipMat]
          _ = N * (flipMat L * hopMat t * flipMat L) * flipMat L := by simp only [Matrix.mul_assoc]
          _ = N * hopMat t * flipMat L := by rw [flipMat_conj_hopMat hL hL4]
    rw [h1, frob_mul_flipMat_right]
  have hint : frob (N * flipMat L) (∑ j : Fin L, dOp j * (N * flipMat L) * dOp j) =
      -(∑ j : Fin L, frob N (dOp j * N * dOp j)) := by
    have hsum : (∑ j : Fin L, dOp j * (N * flipMat L) * dOp j) =
        (-(∑ j : Fin L, dOp j * N * dOp j)) * flipMat L := by
      rw [Matrix.neg_mul, Matrix.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      calc dOp j * (N * flipMat L) * dOp j
          = dOp j * (N * flipMat L) * (dOp j * 1) := by simp
        _ = dOp j * (N * flipMat L) * (dOp j * (flipMat L * flipMat L)) := by rw [flipMat_mul_flipMat]
        _ = dOp j * N * (flipMat L * dOp j * flipMat L) * flipMat L := by simp only [Matrix.mul_assoc]
        _ = dOp j * N * (-dOp j) * flipMat L := by rw [flipMat_conj_dOp]
        _ = -(dOp j * N * dOp j * flipMat L) := by simp
    rw [hsum, frob_mul_flipMat_right]
    simp only [frob, Matrix.neg_apply, Matrix.sum_apply, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]
    congr 1
    trans ∑ α, ∑ j : Fin L, ∑ β, N α β * (dOp j * N * dOp j) α β
    · apply Finset.sum_congr rfl; intro α _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  rw [hkin, hint, sub_eq_add_neg]

private lemma energyPos_transpose {L : ℕ} (t : Fin L → ℝ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) :
    energyPos t Mᵀ = energyPos t M := by
  unfold energyPos opH
  rw [← frob_transpose Mᵀ, Matrix.transpose_transpose]
  congr 1
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hopMat_transpose, Matrix.transpose_sum]
  congr 1
  · rw [add_comm]
  · apply Finset.sum_congr rfl; intro j _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, dOp_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]

/-! ### Part 4: Equivalence with `hubbard t 1` from `OMAStatements` -/

private def stateEquiv (L : ℕ) : State L ≃ SpinState L × SpinState L where
  toFun s := (s 0, s 1)
  invFun p σ := if σ = 0 then p.1 else p.2
  left_inv s := by
    ext σ j
    fin_cases σ <;> simp
  right_inv p := by
    ext j <;> simp

private def toMat {L : ℕ} (x : State L → ℝ) : Matrix (SpinState L) (SpinState L) ℝ :=
  fun α β => x ((stateEquiv L).symm (α, β))

private def ofMat {L : ℕ} (M : Matrix (SpinState L) (SpinState L) ℝ) : State L → ℝ :=
  fun s => M (s 0) (s 1)

private lemma ofMat_toMat {L : ℕ} (x : State L → ℝ) : ofMat (toMat x) = x := by
  ext s
  unfold ofMat toMat
  exact congr_arg x ((stateEquiv L).left_inv s)

private lemma sum_stateEquiv {L : ℕ} (f : SpinState L → SpinState L → ℝ) :
    (∑ s : State L, f (s 0) (s 1)) = ∑ α : SpinState L, ∑ β : SpinState L, f α β := by
  rw [Fintype.sum_equiv (stateEquiv L) (fun s => f (s 0) (s 1)) (fun p => f p.1 p.2) (fun _ => rfl)]
  exact Fintype.sum_prod_type (fun p : SpinState L × SpinState L => f p.1 p.2)

private lemma dotProduct_ofMat {L : ℕ} (A B : Matrix (SpinState L) (SpinState L) ℝ) :
    ofMat A ⬝ᵥ ofMat B = frob A B :=
  sum_stateEquiv (fun α β => A α β * B α β)

private lemma jwSign_zero {L : ℕ} (s : State L) (j : Fin L) :
    jwSign s 0 j = jwSingle (s 0) j := by
  unfold jwSign jwSingle
  congr 1
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hs, hlt | ⟨heq, hlt⟩⟩
    · exact absurd hlt (Fin.not_lt_zero _)
    · rw [heq] at hs; exact ⟨hs, hlt⟩
  · intro p1 hp1 p2 hp2 h
    simp only [mem_filter, mem_univ, true_and] at hp1 hp2
    have h1 : p1.1 = 0 := by rcases hp1.2 with hlt | ⟨heq, _⟩; exact absurd hlt (Fin.not_lt_zero _); exact heq
    have h2 : p2.1 = 0 := by rcases hp2.2 with hlt | ⟨heq, _⟩; exact absurd hlt (Fin.not_lt_zero _); exact heq
    exact Prod.ext (h1.trans h2.symm) h
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    exact ⟨(0, k), by simp [hk.1, hk.2], rfl⟩

private lemma jwSign_one {L : ℕ} (s : State L) (j : Fin L) :
    jwSign s 1 j = (-1 : ℝ) ^ pop (s 0) * jwSingle (s 1) j := by
  unfold jwSign pop jwSingle
  rw [← pow_add]
  congr 1
  set S := Finset.univ.filter fun p : Fin 2 × Fin L =>
    s p.1 p.2 = true ∧ (p.1 < 1 ∨ p.1 = 1 ∧ p.2 < j)
  set S0 := S.filter fun p => p.1 = 0
  set S1 := S.filter fun p => p.1 = 1
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro p _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
  have hunion : S0 ∪ S1 = S := by
    ext p; simp only [S0, S1, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases p with ⟨σ, k⟩
      fin_cases σ
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr ⟨h, rfl⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · apply Finset.card_bij (fun p _ => p.2)
    · intro p hp; simp only [S0, S, mem_filter, mem_univ, true_and] at hp ⊢
      rw [hp.2] at hp; exact hp.1.1
    · intro p1 hp1 p2 hp2 h; simp only [S0, mem_filter] at hp1 hp2
      exact Prod.ext (hp1.2.trans hp2.2.symm) h
    · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk
      exact ⟨(0, k), by simp [S0, S, hk], rfl⟩
  · apply Finset.card_bij (fun p _ => p.2)
    · intro p hp; simp only [S1, S, mem_filter, mem_univ, true_and] at hp ⊢
      rw [hp.2] at hp
      rcases hp.1.2 with hlt | ⟨_, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨hp.1.1, hlt⟩
    · intro p1 hp1 p2 hp2 h; simp only [S1, mem_filter] at hp1 hp2
      exact Prod.ext (hp1.2.trans hp2.2.symm) h
    · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk
      exact ⟨(1, k), by simp [S1, S, hk.1, hk.2], rfl⟩

private lemma annih_zero_apply {L : ℕ} (j : Fin L) (s' s : State L) :
    annih 0 j s' s = if s' 1 = s 1 then cOp j (s' 0) (s 0) else 0 := by
  unfold annih cOp
  have heq : s' = Function.update s 0 (Function.update (s 0) j false) ↔
      s' 1 = s 1 ∧ s' 0 = Function.update (s 0) j false := by
    constructor
    · intro h; rw [h]; simp
    · rintro ⟨h1, h0⟩; ext σ k; fin_cases σ
      · exact congr_fun h0 k
      · exact congr_fun h1 k
  rw [jwSign_zero]
  by_cases h1 : s' 1 = s 1
  · rw [if_pos h1]
    by_cases h0 : s 0 j = true ∧ s' 0 = Function.update (s 0) j false
    · rw [if_pos h0, if_pos ⟨h0.1, heq.mpr ⟨h1, h0.2⟩⟩]
    · rw [if_neg h0, if_neg (fun hc => h0 ⟨hc.1, (heq.mp hc.2).2⟩)]
  · rw [if_neg h1, if_neg (fun hc => h1 (heq.mp hc.2).1)]

private lemma annih_one_apply {L : ℕ} (j : Fin L) (s' s : State L) :
    annih 1 j s' s = if s' 0 = s 0 then (-1 : ℝ) ^ pop (s 0) * cOp j (s' 1) (s 1) else 0 := by
  unfold annih cOp
  have heq : s' = Function.update s 1 (Function.update (s 1) j false) ↔
      s' 0 = s 0 ∧ s' 1 = Function.update (s 1) j false := by
    constructor
    · intro h; rw [h]; simp
    · rintro ⟨h0, h1⟩; ext σ k; fin_cases σ
      · exact congr_fun h0 k
      · exact congr_fun h1 k
  rw [jwSign_one]
  by_cases h0 : s' 0 = s 0
  · rw [if_pos h0]
    by_cases h1 : s 1 j = true ∧ s' 1 = Function.update (s 1) j false
    · rw [if_pos h1, if_pos ⟨h1.1, heq.mpr ⟨h0, h1.2⟩⟩]
    · rw [if_neg h1, if_neg (fun hc => h1 ⟨hc.1, (heq.mp hc.2).2⟩), mul_zero]
  · rw [if_neg h0, if_neg (fun hc => h0 (heq.mp hc.2).1)]

private lemma create_mul_annih_zero {L : ℕ} (a b : Fin L) (s' s : State L) :
    (create 0 a * annih 0 b) s' s =
      if s' 1 = s 1 then (cdagOp a * cOp b) (s' 0) (s 0) else 0 := by
  simp only [Matrix.mul_apply, create, Matrix.transpose_apply, annih_zero_apply, cdagOp]
  rw [sum_stateEquiv (fun α β =>
    (if β = s' 1 then cOp a α (s' 0) else 0) * (if β = s 1 then cOp b α (s 0) else 0))]
  by_cases h1 : s' 1 = s 1
  · rw [if_pos h1]
    apply Finset.sum_congr rfl; intro α _
    rw [Finset.sum_eq_single (s 1)]
    · simp [h1]
    · intro β _ hβ; simp [hβ]
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg h1]
    apply Finset.sum_eq_zero; intro α _
    apply Finset.sum_eq_zero; intro β _
    by_cases hβ : β = s 1
    · subst hβ; simp [Ne.symm h1]
    · simp [hβ]

private lemma create_mul_annih_one {L : ℕ} (a b : Fin L) (s' s : State L) :
    (create 1 a * annih 1 b) s' s =
      if s' 0 = s 0 then (cdagOp a * cOp b) (s' 1) (s 1) else 0 := by
  simp only [Matrix.mul_apply, create, Matrix.transpose_apply, annih_one_apply, cdagOp]
  rw [sum_stateEquiv (fun α β =>
    (if α = s' 0 then (-1 : ℝ) ^ pop (s' 0) * cOp a β (s' 1) else 0) *
    (if α = s 0 then (-1 : ℝ) ^ pop (s 0) * cOp b β (s 1) else 0))]
  by_cases h0 : s' 0 = s 0
  · rw [if_pos h0]
    rw [Finset.sum_eq_single (s 0)]
    · apply Finset.sum_congr rfl; intro β _
      simp only [h0, ↓reduceIte]
      have hsq : (-1 : ℝ) ^ pop (s 0) * (-1 : ℝ) ^ pop (s 0) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ pop (s 0) * cOp a β (s' 1) * ((-1 : ℝ) ^ pop (s 0) * cOp b β (s 1))
          = ((-1 : ℝ) ^ pop (s 0) * (-1 : ℝ) ^ pop (s 0)) * (cOp a β (s' 1) * cOp b β (s 1)) := by ring
        _ = cOp a β (s' 1) * cOp b β (s 1) := by rw [hsq, one_mul]
    · intro α _ hα; apply Finset.sum_eq_zero; intro β _; simp [hα]
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg h0]
    apply Finset.sum_eq_zero; intro α _
    apply Finset.sum_eq_zero; intro β _
    by_cases hα : α = s 0
    · subst hα; simp [Ne.symm h0]
    · simp [hα]

private lemma number_sub_half_zero {L : ℕ} (j : Fin L) (s' s : State L) :
    (number 0 j - (1 / 2 : ℝ) • (1 : Matrix (State L) (State L) ℝ)) s' s =
      if s' = s then dVal (s 0) j else 0 := by
  simp only [number, Matrix.sub_apply, create_mul_annih_zero, cdagOp_mul_cOp, nOp,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, dVal]
  by_cases hs : s' = s
  · subst hs; simp only [↓reduceIte, mul_one]
    have hbool : ∀ b : Bool, (if b = true then (1 : ℝ) else 0) - 1 / 2 =
        if b = true then 1 / 2 else -(1 / 2) := by
      intro b; cases b <;> norm_num
    exact hbool (s' 0 j)
  · rw [if_neg hs, if_neg hs, mul_zero, sub_zero]
    by_cases h1 : s' 1 = s 1
    · have h0 : s' 0 ≠ s 0 := by
        intro h0; apply hs; ext σ k; fin_cases σ
        · exact congr_fun h0 k
        · exact congr_fun h1 k
      rw [if_pos h1, if_neg h0]
    · rw [if_neg h1]

private lemma number_sub_half_one {L : ℕ} (j : Fin L) (s' s : State L) :
    (number 1 j - (1 / 2 : ℝ) • (1 : Matrix (State L) (State L) ℝ)) s' s =
      if s' = s then dVal (s 1) j else 0 := by
  simp only [number, Matrix.sub_apply, create_mul_annih_one, cdagOp_mul_cOp, nOp,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, dVal]
  by_cases hs : s' = s
  · subst hs; simp only [↓reduceIte, mul_one]
    have hbool : ∀ b : Bool, (if b = true then (1 : ℝ) else 0) - 1 / 2 =
        if b = true then 1 / 2 else -(1 / 2) := by
      intro b; cases b <;> norm_num
    exact hbool (s' 1 j)
  · rw [if_neg hs, if_neg hs, mul_zero, sub_zero]
    by_cases h0 : s' 0 = s 0
    · have h1 : s' 1 ≠ s 1 := by
        intro h1; apply hs; ext σ k; fin_cases σ
        · exact congr_fun h0 k
        · exact congr_fun h1 k
      rw [if_pos h0, if_neg h1]
    · rw [if_neg h0]

private lemma hubbard_mulVec_ofMat {L : ℕ} (t : Fin L → ℝ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) :
    hubbard t 1 *ᵥ ofMat M = ofMat (opH t M) := by
  ext s
  unfold hubbard ofMat opH
  rw [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, one_smul]
  simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hhop :
      -(∑ r : State L, (∑ j : Fin L, ∑ σ : Fin 2, t j *
          ((create σ (next j) * annih σ j) s r + (create σ j * annih σ (next j)) s r)) *
          M (r 0) (r 1)) =
      (hopMat t * M) (s 0) (s 1) + (M * hopMat t) (s 0) (s 1) := by
    have hsplit : ∀ r : State L,
        (∑ j : Fin L, ∑ σ : Fin 2, t j *
          ((create σ (next j) * annih σ j) s r + (create σ j * annih σ (next j)) s r)) =
        (if s 1 = r 1 then -(hopMat t (s 0) (r 0)) else 0) +
        (if s 0 = r 0 then -(hopMat t (s 1) (r 1)) else 0) := by
      intro r
      simp only [Fin.sum_univ_two, Finset.sum_add_distrib, create_mul_annih_zero,
        create_mul_annih_one, hopMat, Matrix.neg_apply, neg_neg, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      congr 1
      · by_cases h1 : s 1 = r 1 <;> simp [h1]
      · by_cases h0 : s 0 = r 0 <;> simp [h0]
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib, neg_add]
    congr 1
    · rw [sum_stateEquiv (fun α β => (if s 1 = β then -hopMat t (s 0) α else 0) * M α β)]
      simp only [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro α _
      rw [Finset.sum_eq_single (s 1)]
      · simp
      · intro β _ hβ; simp [Ne.symm hβ]
      · intro h; exact absurd (mem_univ _) h
    · rw [sum_stateEquiv (fun α β => (if s 0 = α then -hopMat t (s 1) β else 0) * M α β)]
      rw [Finset.sum_eq_single (s 0)]
      · simp only [↓reduceIte, neg_mul, Finset.sum_neg_distrib, neg_neg, Matrix.mul_apply]
        apply Finset.sum_congr rfl; intro β _
        have hsym : hopMat t (s 1) β = hopMat t β (s 1) :=
          congr_fun (congr_fun (hopMat_transpose t) β) (s 1)
        rw [hsym, mul_comm]
      · intro α _ hα; apply Finset.sum_eq_zero; intro β _; simp [Ne.symm hα]
      · intro h; exact absurd (mem_univ _) h
  have hint :
      (∑ r : State L, (∑ j : Fin L,
        ((number 0 j - (1 / 2 : ℝ) • 1) * (number 1 j - (1 / 2 : ℝ) • 1)) s r) * M (r 0) (r 1)) =
      (∑ j : Fin L, dOp j * M * dOp j) (s 0) (s 1) := by
    have hdiag : ∀ j : Fin L, ∀ r : State L,
        ((number 0 j - (1 / 2 : ℝ) • 1) * (number 1 j - (1 / 2 : ℝ) • 1)) s r =
          if s = r then dVal (s 0) j * dVal (s 1) j else 0 := by
      intro j r
      simp only [Matrix.mul_apply, number_sub_half_zero, number_sub_half_one]
      rw [Finset.sum_eq_single s]
      · by_cases h : s = r <;> simp [h]
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hdiag]
    rw [Finset.sum_eq_single s]
    · simp only [↓reduceIte, Matrix.sum_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, dOp,
        Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (mem_univ _) h
  rw [hhop, hint, Matrix.sum_apply]

private lemma quad_hubbard_ofMat {L : ℕ} (t : Fin L → ℝ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) :
    ofMat M ⬝ᵥ hubbard t 1 *ᵥ ofMat M = energyPos t M := by
  rw [hubbard_mulVec_ofMat, dotProduct_ofMat]; rfl

/-! ### Part 5: Sector decomposition and projection -/

private lemma pop_eq_of_cdag_c {L : ℕ} (a b : Fin L) {α' α : SpinState L}
    (h : (cdagOp a * cOp b) α' α ≠ 0) : pop α' = pop α := by
  simp only [Matrix.mul_apply, cdagOp_apply, cOp] at h
  obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : α' a = true ∧ γ = Function.update α' a false := by
    by_contra hc; simp [hc] at hγ
  have h2 : α b = true ∧ γ = Function.update α b false := by
    by_contra hc; simp [hc] at hγ
  have p1 := pop_update_false α' a h1.1
  have p2 := pop_update_false α b h2.1
  rw [← h1.2] at p1; rw [← h2.2] at p2
  omega

private lemma hopMat_preserves_pop {L : ℕ} (t : Fin L → ℝ) {α' α : SpinState L}
    (h : hopMat t α' α ≠ 0) : pop α' = pop α := by
  unfold hopMat at h
  simp only [Matrix.neg_apply, neg_ne_zero, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul] at h
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hadd : (cdagOp (next j) * cOp j) α' α + (cdagOp j * cOp (next j)) α' α ≠ 0 :=
    right_ne_zero_of_mul hj
  by_cases h1 : (cdagOp (next j) * cOp j) α' α ≠ 0
  · exact pop_eq_of_cdag_c (next j) j h1
  · push Not at h1
    rw [h1, zero_add] at hadd
    exact pop_eq_of_cdag_c j (next j) hadd

private lemma opH_projSector {L : ℕ} (t : Fin L → ℝ) (a b : ℕ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) :
    opH t (projSector a b M) = projSector a b (opH t M) := by
  have hd (j : Fin L) (A : Matrix (SpinState L) (SpinState L) ℝ) (α β : SpinState L) :
      (dOp j * A * dOp j) α β = dVal α j * A α β * dVal β j := by
    simp only [dOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ext α β
  unfold opH
  simp only [Matrix.add_apply, Matrix.sum_apply]
  conv_rhs => unfold projSector; simp only [Matrix.add_apply, Matrix.sum_apply]
  simp_rw [hd, Matrix.mul_apply]
  by_cases hab : pop α = a ∧ pop β = b
  · rw [if_pos hab]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl; intro γ _
        by_cases hK : hopMat t α γ = 0
        · simp [hK]
        · have hpop := hopMat_preserves_pop t hK
          simp only [projSector, if_pos (And.intro (hpop.symm.trans hab.1) hab.2)]
      · apply Finset.sum_congr rfl; intro γ _
        by_cases hK : hopMat t γ β = 0
        · simp [hK]
        · have hpop := hopMat_preserves_pop t hK
          simp only [projSector, if_pos (And.intro hab.1 (hpop.trans hab.2))]
    · apply Finset.sum_congr rfl; intro j _
      simp only [projSector, if_pos hab]
  · rw [if_neg hab]
    have h1 : (∑ γ, hopMat t α γ * projSector a b M γ β) = 0 := by
      apply Finset.sum_eq_zero; intro γ _
      by_cases hK : hopMat t α γ = 0
      · simp [hK]
      · have hpop := hopMat_preserves_pop t hK
        simp only [projSector, ← hpop, if_neg hab, mul_zero]
    have h2 : (∑ γ, projSector a b M α γ * hopMat t γ β) = 0 := by
      apply Finset.sum_eq_zero; intro γ _
      by_cases hK : hopMat t γ β = 0
      · simp [hK]
      · have hpop := hopMat_preserves_pop t hK
        simp only [projSector, hpop, if_neg hab, zero_mul]
    have h3 : (∑ j : Fin L, dVal α j * projSector a b M α β * dVal β j) = 0 := by
      simp [projSector, hab]
    rw [h1, h2, h3, add_zero, add_zero]

private lemma pop_le {L : ℕ} (α : SpinState L) : pop α ≤ L := by
  unfold pop
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin L)

private lemma exists_sector_le {L : ℕ} (t : Fin L → ℝ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) (hM : frob M M = 1) :
    ∃ a b : ℕ, ∃ M₁ : Matrix (SpinState L) (SpinState L) ℝ,
      frob M₁ M₁ = 1 ∧ inSector a b M₁ ∧ energyPos t M₁ ≤ energyPos t M := by
  have hsum_norm : ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1),
      frob (projSector a b M) (projSector a b M) = frob M M := by
    simp only [frob, projSector]
    calc ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1), ∑ α, ∑ β,
            (if pop α = a ∧ pop β = b then M α β else 0) *
            (if pop α = a ∧ pop β = b then M α β else 0)
        = ∑ α, ∑ β, ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1),
            (if pop α = a ∧ pop β = b then M α β * M α β else 0) := by
          trans ∑ a ∈ range (L + 1), ∑ α, ∑ β, ∑ b ∈ range (L + 1),
              (if pop α = a ∧ pop β = b then M α β * M α β else 0)
          · apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro β _
            apply Finset.sum_congr rfl; intro b _
            split_ifs <;> ring
          · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_comm]
      _ = ∑ α, ∑ β, M α β * M α β := by
          apply Finset.sum_congr rfl; intro α _
          apply Finset.sum_congr rfl; intro β _
          rw [Finset.sum_eq_single (pop α)]
          · rw [Finset.sum_eq_single (pop β)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (pop_le β))) h
          · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
          · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (pop_le α))) h
  have hsum_en : ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1),
      energyPos t (projSector a b M) = energyPos t M := by
    simp only [energyPos, opH_projSector, frob, projSector]
    calc ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1), ∑ α, ∑ β,
            (if pop α = a ∧ pop β = b then M α β else 0) *
            (if pop α = a ∧ pop β = b then opH t M α β else 0)
        = ∑ α, ∑ β, ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1),
            (if pop α = a ∧ pop β = b then M α β * opH t M α β else 0) := by
          trans ∑ a ∈ range (L + 1), ∑ α, ∑ β, ∑ b ∈ range (L + 1),
              (if pop α = a ∧ pop β = b then M α β * opH t M α β else 0)
          · apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro β _
            apply Finset.sum_congr rfl; intro b _
            split_ifs <;> ring
          · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_comm]
      _ = ∑ α, ∑ β, M α β * opH t M α β := by
          apply Finset.sum_congr rfl; intro α _
          apply Finset.sum_congr rfl; intro β _
          rw [Finset.sum_eq_single (pop α)]
          · rw [Finset.sum_eq_single (pop β)]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (pop_le β))) h
          · intro a _ ha; apply Finset.sum_eq_zero; intro b _; simp [Ne.symm ha]
          · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (pop_le α))) h
  have hex : ∃ a ∈ range (L + 1), ∃ b ∈ range (L + 1),
      0 < frob (projSector a b M) (projSector a b M) ∧
      energyPos t (projSector a b M) ≤
        energyPos t M * frob (projSector a b M) (projSector a b M) := by
    by_contra h
    push Not at h
    have hgt : energyPos t M * (∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1),
        frob (projSector a b M) (projSector a b M)) <
        ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1), energyPos t (projSector a b M) := by
      have hpos : ∃ a ∈ range (L + 1), ∃ b ∈ range (L + 1),
          0 < frob (projSector a b M) (projSector a b M) := by
        by_contra h0
        push Not at h0
        have : ∑ a ∈ range (L + 1), ∑ b ∈ range (L + 1),
            frob (projSector a b M) (projSector a b M) = 0 :=
          Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
            le_antisymm (h0 a ha b hb) (frob_nonneg _)
        rw [hsum_norm, hM] at this; norm_num at this
      obtain ⟨a0, ha0, b0, hb0, hp0⟩ := hpos
      simp_rw [Finset.mul_sum]
      apply Finset.sum_lt_sum
      · intro a ha
        apply Finset.sum_le_sum; intro b hb
        by_cases hp : 0 < frob (projSector a b M) (projSector a b M)
        · exact (h a ha b hb hp).le
        · have hz : frob (projSector a b M) (projSector a b M) = 0 :=
            le_antisymm (not_lt.mp hp) (frob_nonneg _)
          have hP0 : projSector a b M = 0 := by
            ext α β
            have hle : (projSector a b M α β) ^ 2 ≤ frob (projSector a b M) (projSector a b M) := by
              unfold frob
              calc (projSector a b M α β) ^ 2
                  = projSector a b M α β * projSector a b M α β := sq _
                _ ≤ ∑ β', projSector a b M α β' * projSector a b M α β' :=
                    Finset.single_le_sum (fun β' _ => mul_self_nonneg _) (mem_univ β)
                _ ≤ ∑ α', ∑ β', projSector a b M α' β' * projSector a b M α' β' :=
                    Finset.single_le_sum (fun α' _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
                      (mem_univ α)
            rw [hz] at hle
            exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
          rw [hz, mul_zero, hP0]
          simp [energyPos, opH, frob]
      · refine ⟨a0, ha0, ?_⟩
        apply Finset.sum_lt_sum
        · intro b hb
          by_cases hp : 0 < frob (projSector a0 b M) (projSector a0 b M)
          · exact (h a0 ha0 b hb hp).le
          · have hz : frob (projSector a0 b M) (projSector a0 b M) = 0 :=
              le_antisymm (not_lt.mp hp) (frob_nonneg _)
            have hP0 : projSector a0 b M = 0 := by
              ext α β
              have hle : (projSector a0 b M α β) ^ 2 ≤ frob (projSector a0 b M) (projSector a0 b M) := by
                unfold frob
                calc (projSector a0 b M α β) ^ 2
                    = projSector a0 b M α β * projSector a0 b M α β := sq _
                  _ ≤ ∑ β', projSector a0 b M α β' * projSector a0 b M α β' :=
                      Finset.single_le_sum (fun β' _ => mul_self_nonneg _) (mem_univ β)
                  _ ≤ ∑ α', ∑ β', projSector a0 b M α' β' * projSector a0 b M α' β' :=
                      Finset.single_le_sum (fun α' _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
                        (mem_univ α)
              rw [hz] at hle
              exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
            rw [hz, mul_zero, hP0]
            simp [energyPos, opH, frob]
        · exact ⟨b0, hb0, h a0 ha0 b0 hb0 hp0⟩
    rw [hsum_norm, hM, mul_one, hsum_en] at hgt
    exact lt_irrefl _ hgt
  obtain ⟨a, _, b, _, hp, hle⟩ := hex
  set P := projSector a b M
  set c := (Real.sqrt (frob P P))⁻¹
  refine ⟨a, b, c • P, ?_, ?_, ?_⟩
  · rw [frob_smul_left, frob_smul_right]
    have hsq : c * c = (frob P P)⁻¹ := by
      simp only [c, ← mul_inv, Real.mul_self_sqrt hp.le]
    rw [← mul_assoc, hsq, inv_mul_cancel₀ hp.ne']
  · intro α β hne
    have hPne : P α β ≠ 0 := by
      intro h0; apply hne; simp [h0]
    unfold P projSector at hPne
    by_contra hc; simp [hc] at hPne
  · have hop_smul : opH t (c • P) = c • opH t P := by
      unfold opH
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, Finset.smul_sum]
    rw [energyPos, hop_smul, frob_smul_left, frob_smul_right]
    have hsq : c * c = (frob P P)⁻¹ := by
      simp only [c, ← mul_inv, Real.mul_self_sqrt hp.le]
    rw [← mul_assoc, hsq]
    exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_comm]; exact hle)

/-! ### Part 6: Step 1 — Lieb Reflection Positivity (to half-filling `a + b = L`) -/

private lemma reflection_positivity_step {L : ℕ} (hL : 4 ≤ L) (hL4 : L % 4 = 0)
    (t : Fin L → ℝ) (a b : ℕ) (M : Matrix (SpinState L) (SpinState L) ℝ)
    (hM : frob M M = 1) (hsec : inSector a b M) :
    ∃ k : ℕ, ∃ M₁ : Matrix (SpinState L) (SpinState L) ℝ,
      k ≤ L ∧ frob M₁ M₁ = 1 ∧ inSector k (L - k) M₁ ∧ energyPos t M₁ ≤ energyPos t M := by
  set N := M * flipMat L
  have hN_norm : frob N N = 1 := by
    rw [← hM]; exact frob_mul_flipMat_right M M
  have hN_sec : inSector a (L - b) N := by
    intro α β hne
    have hval : N α β = M α (flip β) := by
      simp only [N, Matrix.mul_apply, flipMat]
      rw [Finset.sum_eq_single (flip β)]
      · simp
      · intro γ _ hγ
        have : γ ≠ flip β := hγ
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    rw [hval] at hne
    have hs := hsec α (flip β) hne
    refine ⟨hs.1, ?_⟩
    have hpf := pop_flip β
    have hβL := pop_le β
    rw [hs.2] at hpf
    omega
  have hA : (Nᵀ * N).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  let e := hA.eigenvectorBasis
  let v : SpinState L → (SpinState L → ℝ) := fun r => (e r).ofLp
  let lam : SpinState L → ℝ := hA.eigenvalues
  have hv_eig : ∀ r, (Nᵀ * N) *ᵥ v r = lam r • v r := fun r => hA.mulVec_eigenvectorBasis r
  have hv_ortho : ∀ r s, v r ⬝ᵥ v s = if r = s then 1 else 0 := by
    intro r s
    by_cases hrs : r = s
    · subst hrs
      have hn := e.orthonormal.1 r
      have hsq : inner ℝ (e r) (e r) = 1 := by
        rw [real_inner_self_eq_norm_sq, hn, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hsq
      simpa [v] using hsq
    · have h0 : inner ℝ (e r) (e s) = 0 := e.orthonormal.2 hrs
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
      rw [if_neg hrs, dotProduct_comm]
      simpa [v] using h0
  have hN_dot (x y : SpinState L → ℝ) : (N *ᵥ x) ⬝ᵥ (N *ᵥ y) = x ⬝ᵥ (Nᵀ * N) *ᵥ y := by
    calc (N *ᵥ x) ⬝ᵥ (N *ᵥ y)
        = x ᵥ* Nᵀ ⬝ᵥ (N *ᵥ y) := by rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ (Nᵀ *ᵥ (N *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = x ⬝ᵥ (Nᵀ * N) *ᵥ y := by rw [Matrix.mulVec_mulVec]
  have hlam_nonneg : ∀ r, 0 ≤ lam r := by
    intro r
    have h1 : lam r = v r ⬝ᵥ (Nᵀ * N) *ᵥ v r := by
      rw [hv_eig r, dotProduct_smul, hv_ortho r r, if_pos rfl, smul_eq_mul, mul_one]
    rw [h1, ← hN_dot]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let σ : SpinState L → ℝ := fun r => Real.sqrt (lam r)
  have hσ_nonneg : ∀ r, 0 ≤ σ r := fun r => Real.sqrt_nonneg _
  have hσ_sq : ∀ r, σ r * σ r = lam r := fun r => Real.mul_self_sqrt (hlam_nonneg r)
  let u : SpinState L → (SpinState L → ℝ) := fun r =>
    if σ r = 0 then 0 else (σ r)⁻¹ • (N *ᵥ v r)
  have hNv : ∀ r, N *ᵥ v r = σ r • u r := by
    intro r
    by_cases h0 : σ r = 0
    · simp only [u, if_pos h0, h0, zero_smul]
      have hlam0 : lam r = 0 := by rw [← hσ_sq r, h0, mul_zero]
      have hdot0 : (N *ᵥ v r) ⬝ᵥ (N *ᵥ v r) = 0 := by
        rw [hN_dot, hv_eig r, dotProduct_smul, smul_eq_mul, hlam0, zero_mul]
      ext α
      have hle : (N *ᵥ v r) α * (N *ᵥ v r) α ≤ (N *ᵥ v r) ⬝ᵥ (N *ᵥ v r) :=
        Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (mem_univ α)
      rw [hdot0] at hle
      exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))
    · simp only [u, if_neg h0, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have hu_ortho : ∀ r s, u r ⬝ᵥ u s = if σ r = 0 then 0 else if r = s then 1 else 0 := by
    intro r s
    by_cases hr : σ r = 0
    · simp [u, hr]
    · rw [if_neg hr]
      by_cases hs : σ s = 0
      · have hne : r ≠ s := fun h => hr (h ▸ hs)
        simp [u, hs, hne]
      · simp only [u, if_neg hr, if_neg hs, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hdot : (N *ᵥ v r) ⬝ᵥ (N *ᵥ v s) = lam s * (v r ⬝ᵥ v s) := by
          rw [hN_dot, hv_eig s, dotProduct_smul, smul_eq_mul]
        rw [hdot, hv_ortho r s]
        by_cases hrs : r = s
        · subst hrs
          rw [if_pos rfl, mul_one, ← hσ_sq r]
          field_simp [hr]
        · rw [if_neg hrs, mul_zero, mul_zero, mul_zero]
  have hN_svd : ∀ α β, N α β = ∑ r, σ r * u r α * v r β := by
    intro α β
    have hrep := e.sum_repr (WithLp.toLp 2 (Pi.single β (1 : ℝ)))
    have hvec : (∑ r, v r β • v r) = Pi.single β (1 : ℝ) := by
      have h1 : ∀ r, (e.repr (WithLp.toLp 2 (Pi.single β (1 : ℝ)))).ofLp r = v r β := by
        intro r
        rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp [v, dotProduct, Pi.single_apply]
      have h2 := congr_arg WithLp.ofLp hrep
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, h1] at h2
      exact h2
    have hmul := congr_fun (congr_arg (N *ᵥ ·) hvec) α
    have hLhs : (N *ᵥ (∑ r, v r β • v r)) α = ∑ r, σ r * u r α * v r β := by
      rw [Matrix.mulVec_sum]
      simp only [Finset.sum_apply, Matrix.mulVec_smul, hNv, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro r _; ring
    have hRhs : (N *ᵥ Pi.single β (1 : ℝ)) α = N α β := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hRhs, ← hmul, hLhs]
  let NL : Matrix (SpinState L) (SpinState L) ℝ := fun α β => ∑ r, σ r * u r α * u r β
  let NR : Matrix (SpinState L) (SpinState L) ℝ := fun α β => ∑ r, σ r * v r α * v r β
  have hNL_symm : NLᵀ = NL := by
    ext α β; simp only [NL]
    apply Finset.sum_congr rfl; intro r _; ring
  have hNR_symm : NRᵀ = NR := by
    ext α β; simp only [NR]
    apply Finset.sum_congr rfl; intro r _; ring
  have hsum_lam : ∑ r, lam r = 1 := by
    have hfn : frob N N = ∑ r, lam r := by
      unfold frob
      simp_rw [hN_svd]
      calc ∑ α, ∑ β, (∑ r, σ r * u r α * v r β) * (∑ s, σ s * u s α * v s β)
          = ∑ r, ∑ s, σ r * σ s * (u r ⬝ᵥ u s) * (v r ⬝ᵥ v s) := by
            trans ∑ α, ∑ r, ∑ s, ∑ β, (σ r * u r α * v r β) * (σ s * u s α * v s β)
            · apply Finset.sum_congr rfl; intro α _
              trans ∑ β, ∑ r, ∑ s, (σ r * u r α * v r β) * (σ s * u s α * v s β)
              · apply Finset.sum_congr rfl; intro β _
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
                rw [Finset.mul_sum]
              · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
                rw [Finset.sum_comm]
            · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
              simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro α _
              apply Finset.sum_congr rfl; intro β _
              ring
        _ = ∑ r, lam r := by
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_eq_single r]
            · rw [hv_ortho r r, if_pos rfl, mul_one, hu_ortho r r]
              by_cases h0 : σ r = 0
              · simp [h0, ← hσ_sq r]
              · simp [h0, hσ_sq r]
            · intro s _ hs; rw [hv_ortho r s, if_neg (Ne.symm hs), mul_zero]
            · intro h; exact absurd (mem_univ _) h
    rw [← hfn, hN_norm]
  -- Norms of NL and NR
  have hNL_norm : frob NL NL = 1 := by
    unfold frob; simp_rw [NL]
    calc ∑ α, ∑ β, (∑ r, σ r * u r α * u r β) * (∑ s, σ s * u s α * u s β)
        = ∑ r, ∑ s, σ r * σ s * (u r ⬝ᵥ u s) * (u r ⬝ᵥ u s) := by
          trans ∑ α, ∑ r, ∑ s, ∑ β, (σ r * u r α * u r β) * (σ s * u s α * u s β)
          · apply Finset.sum_congr rfl; intro α _
            trans ∑ β, ∑ r, ∑ s, (σ r * u r α * u r β) * (σ s * u s α * u s β)
            · apply Finset.sum_congr rfl; intro β _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
              rw [Finset.mul_sum]
            · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
              rw [Finset.sum_comm]
          · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
            simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro α _
            apply Finset.sum_congr rfl; intro β _; ring
      _ = ∑ r, lam r := by
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_eq_single r]
          · rw [hu_ortho r r]
            by_cases h0 : σ r = 0
            · simp [h0, ← hσ_sq r]
            · simp [h0, hσ_sq r]
          · intro s _ hs; rw [hu_ortho r s]; split_ifs with h0 hEq
            · simp
            · exact absurd hEq.symm hs
            · simp
          · intro h; exact absurd (mem_univ _) h
      _ = 1 := hsum_lam
  have hNR_norm : frob NR NR = 1 := by
    unfold frob; simp_rw [NR]
    calc ∑ α, ∑ β, (∑ r, σ r * v r α * v r β) * (∑ s, σ s * v s α * v s β)
        = ∑ r, ∑ s, σ r * σ s * (v r ⬝ᵥ v s) * (v r ⬝ᵥ v s) := by
          trans ∑ α, ∑ r, ∑ s, ∑ β, (σ r * v r α * v r β) * (σ s * v s α * v s β)
          · apply Finset.sum_congr rfl; intro α _
            trans ∑ β, ∑ r, ∑ s, (σ r * v r α * v r β) * (σ s * v s α * v s β)
            · apply Finset.sum_congr rfl; intro β _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
              rw [Finset.mul_sum]
            · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
              rw [Finset.sum_comm]
          · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
            simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro α _
            apply Finset.sum_congr rfl; intro β _; ring
      _ = ∑ r, lam r := by
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_eq_single r]
          · rw [hv_ortho r r, if_pos rfl, mul_one, mul_one, hσ_sq r]
          · intro s _ hs; rw [hv_ortho r s, if_neg (Ne.symm hs), mul_zero]
          · intro h; exact absurd (mem_univ _) h
      _ = 1 := hsum_lam
  -- Sector supports of u r and v r (for σ r ≠ 0)
  have hu_supp : ∀ r α, u r α ≠ 0 → pop α = a := by
    intro r α hne
    by_cases h0 : σ r = 0
    · simp [u, h0] at hne
    · simp only [u, if_neg h0, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hne
      have hsum : (∑ β, N α β * v r β) ≠ 0 := right_ne_zero_of_mul hne
      obtain ⟨β, _, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      exact (hN_sec α β (left_ne_zero_of_mul hβ)).1
  have hv_supp : ∀ r β, σ r ≠ 0 → v r β ≠ 0 → pop β = L - b := by
    intro r β h0 hne
    have hlam0 : lam r ≠ 0 := by rw [← hσ_sq r]; exact mul_ne_zero h0 h0
    have heig := congr_fun (hv_eig r) β
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply] at heig
    have hne' : lam r * v r β ≠ 0 := mul_ne_zero hlam0 hne
    rw [← heig] at hne'
    obtain ⟨γ, _, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    have hsum : (∑ α, N α β * N α γ) ≠ 0 := left_ne_zero_of_mul hγ
    obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact (hN_sec α β (left_ne_zero_of_mul hα)).2
  have hNL_sec : inSector a a NL := by
    intro α β hne
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨hu_supp r α (right_ne_zero_of_mul (left_ne_zero_of_mul hr)),
      hu_supp r β (right_ne_zero_of_mul hr)⟩
  have hNR_sec : inSector (L - b) (L - b) NR := by
    intro α β hne
    obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hσ0 : σ r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hr)
    exact ⟨hv_supp r α hσ0 (right_ne_zero_of_mul (left_ne_zero_of_mul hr)),
      hv_supp r β hσ0 (right_ne_zero_of_mul hr)⟩
  -- Kinetic energy equality: N * Nᵀ = NL * NLᵀ and Nᵀ * N = NRᵀ * NR
  have hNNT : N * Nᵀ = NL * NLᵀ := by
    ext α α'
    have h1 : (N * Nᵀ) α α' = ∑ r, lam r * u r α * u r α' := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, hN_svd]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ r, ∑ s, σ r * σ s * u r α * u s α' * (v r ⬝ᵥ v s)
      · apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
        simp_rw [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro β _; ring
      · apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_eq_single r]
        · rw [hv_ortho r r, if_pos rfl, mul_one, ← hσ_sq r]
        · intro s _ hs; rw [hv_ortho r s, if_neg (Ne.symm hs), mul_zero]
        · intro h; exact absurd (mem_univ _) h
    have h2 : (NL * NLᵀ) α α' = ∑ r, lam r * u r α * u r α' := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      dsimp only [NL]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ r, ∑ s, σ r * σ s * u r α * u s α' * (u r ⬝ᵥ u s)
      · apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
        simp_rw [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro β _; ring
      · apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_eq_single r]
        · rw [hu_ortho r r]
          by_cases h0 : σ r = 0
          · simp [h0, ← hσ_sq r]
          · rw [if_neg h0, if_pos rfl, mul_one, ← hσ_sq r]
        · intro s _ hs; rw [hu_ortho r s]; split_ifs with h0 hEq
          · simp
          · exact absurd hEq.symm hs
          · simp
        · intro h; exact absurd (mem_univ _) h
    rw [h1, h2]
  have hNTN : Nᵀ * N = NRᵀ * NR := by
    ext β β'
    have h1 : (Nᵀ * N) β β' = ∑ r, lam r * v r β * v r β' := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, hN_svd]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ r, ∑ s, σ r * σ s * v r β * v s β' * (u r ⬝ᵥ u s)
      · apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
        simp_rw [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro α _; ring
      · apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_eq_single r]
        · rw [hu_ortho r r]
          by_cases h0 : σ r = 0
          · simp [h0, ← hσ_sq r]
          · rw [if_neg h0, if_pos rfl, mul_one, ← hσ_sq r]
        · intro s _ hs; rw [hu_ortho r s]; split_ifs with h0 hEq
          · simp
          · exact absurd hEq.symm hs
          · simp
        · intro h; exact absurd (mem_univ _) h
    have h2 : (NRᵀ * NR) β β' = ∑ r, lam r * v r β * v r β' := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      dsimp only [NR]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ r, ∑ s, σ r * σ s * v r β * v s β' * (v r ⬝ᵥ v s)
      · apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
        simp_rw [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro α _; ring
      · apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_eq_single r]
        · rw [hv_ortho r r, if_pos rfl, mul_one, ← hσ_sq r]
        · intro s _ hs; rw [hv_ortho r s, if_neg (Ne.symm hs), mul_zero]
        · intro h; exact absurd (mem_univ _) h
    rw [h1, h2]
  have hkin_L : frob N (hopMat t * N) = frob NL (hopMat t * NL) := by
    rw [frob_eq_trace, frob_eq_trace]
    calc (Nᵀ * (hopMat t * N)).trace
        = ((hopMat t * N) * Nᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (hopMat t * (N * Nᵀ)).trace := by rw [Matrix.mul_assoc]
      _ = (hopMat t * (NL * NLᵀ)).trace := by rw [hNNT]
      _ = ((hopMat t * NL) * NLᵀ).trace := by rw [← Matrix.mul_assoc]
      _ = (NLᵀ * (hopMat t * NL)).trace := Matrix.trace_mul_comm _ _
  have hkin_R : frob N (N * hopMat t) = frob NR (NR * hopMat t) := by
    rw [frob_eq_trace, frob_eq_trace]
    calc (Nᵀ * (N * hopMat t)).trace
        = ((Nᵀ * N) * hopMat t).trace := by rw [← Matrix.mul_assoc]
      _ = ((NRᵀ * NR) * hopMat t).trace := by rw [hNTN]
      _ = (NRᵀ * (NR * hopMat t)).trace := by rw [Matrix.mul_assoc]
  have hkin_symm (S : Matrix (SpinState L) (SpinState L) ℝ) (hS : Sᵀ = S) :
      frob S (hopMat t * S) = frob S (S * hopMat t) := by
    rw [frob_eq_trace, frob_eq_trace, hS]
    calc (S * (hopMat t * S)).trace
        = ((S * hopMat t) * S).trace := by rw [← Matrix.mul_assoc]
      _ = (S * (S * hopMat t)).trace := Matrix.trace_mul_comm _ _
  have hkin_tot : 2 * frob N (hopMat t * N + N * hopMat t) =
      frob NL (hopMat t * NL + NL * hopMat t) + frob NR (hopMat t * NR + NR * hopMat t) := by
    rw [frob_add_right, frob_add_right, frob_add_right, hkin_L, hkin_R,
      ← hkin_symm NL hNL_symm, ← hkin_symm NR hNR_symm]
    ring
  -- Interaction inequality via 2ab ≤ a² + b²
  have hint_j (j : Fin L) :
      2 * frob N (dOp j * N * dOp j) ≤
        frob NL (dOp j * NL * dOp j) + frob NR (dOp j * NR * dOp j) := by
    have hexpand (A : Matrix (SpinState L) (SpinState L) ℝ)
        (f g : SpinState L → SpinState L → ℝ)
        (hA : ∀ α β, A α β = ∑ r, σ r * f r α * g r β) :
        frob A (dOp j * A * dOp j) =
          ∑ r, ∑ s, σ r * σ s *
            (∑ α, dVal α j * f r α * f s α) * (∑ β, dVal β j * g r β * g s β) := by
      unfold frob
      simp only [dOp, Matrix.mul_diagonal, Matrix.diagonal_mul, hA]
      trans ∑ α, ∑ β, ∑ r, ∑ s,
          (σ r * f r α * g r β) * (dVal α j * (σ s * f s α * g s β) * dVal β j)
      · apply Finset.sum_congr rfl; intro α _
        apply Finset.sum_congr rfl; intro β _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      · trans ∑ r, ∑ s, ∑ α, ∑ β,
            (σ r * f r α * g r β) * (dVal α j * (σ s * f s α * g s β) * dVal β j)
        · trans ∑ α, ∑ r, ∑ s, ∑ β,
              (σ r * f r α * g r β) * (dVal α j * (σ s * f s α * g s β) * dVal β j)
          · apply Finset.sum_congr rfl; intro α _
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]
          · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
            rw [Finset.sum_comm]
        · apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro s _
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro α _
          apply Finset.sum_congr rfl; intro β _; ring
    rw [hexpand N u v hN_svd, hexpand NL u u (fun _ _ => rfl), hexpand NR v v (fun _ _ => rfl),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro r _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro s _
    have hnonneg : 0 ≤ σ r * σ s := mul_nonneg (hσ_nonneg r) (hσ_nonneg s)
    set x := ∑ α, dVal α j * u r α * u s α
    set y := ∑ β, dVal β j * v r β * v s β
    nlinarith [sq_nonneg (x - y)]
  have hmain_ineq : energyNeg t NL + energyNeg t NR ≤ 2 * energyNeg t N := by
    unfold energyNeg
    have hsum_int : 2 * (∑ j : Fin L, frob N (dOp j * N * dOp j)) ≤
        (∑ j : Fin L, frob NL (dOp j * NL * dOp j)) +
        (∑ j : Fin L, frob NR (dOp j * NR * dOp j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hint_j j
    linarith [hkin_tot, hsum_int]
  have hpos_M : energyPos t M = energyNeg t N := by
    have hMW : N * flipMat L = M := by simp [N, Matrix.mul_assoc, flipMat_mul_flipMat]
    rw [← hMW, energyPos_mul_flipMat hL hL4]
  have hsec_flip (k : ℕ) (S : Matrix (SpinState L) (SpinState L) ℝ) (hk : k ≤ L)
      (hS : inSector k k S) : inSector k (L - k) (S * flipMat L) := by
    intro α β hne
    have hval : (S * flipMat L) α β = S α (flip β) := by
      simp only [Matrix.mul_apply, flipMat]
      rw [Finset.sum_eq_single (flip β)]
      · simp
      · intro γ _ hγ; simp [hγ]
      · intro h; exact absurd (mem_univ _) h
    rw [hval] at hne
    have hs := hS α (flip β) hne
    refine ⟨hs.1, ?_⟩
    have hpf := pop_flip β
    have hβL := pop_le β
    rw [hs.2] at hpf; omega
  have haL : a ≤ L := by
    obtain ⟨α, β, hne⟩ : ∃ α β, M α β ≠ 0 := by
      by_contra h; push Not at h
      have : frob M M = 0 := Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by simp [h α β]
      rw [hM] at this; norm_num at this
    exact (hsec α β hne).1 ▸ pop_le α
  have hbL : b ≤ L := by
    obtain ⟨α, β, hne⟩ : ∃ α β, M α β ≠ 0 := by
      by_contra h; push Not at h
      have : frob M M = 0 := Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by simp [h α β]
      rw [hM] at this; norm_num at this
    exact (hsec α β hne).2 ▸ pop_le β
  by_cases hcmp : energyNeg t NL ≤ energyNeg t N
  · refine ⟨a, NL * flipMat L, haL, ?_, hsec_flip a NL haL hNL_sec, ?_⟩
    · rw [frob_mul_flipMat_right, hNL_norm]
    · rw [energyPos_mul_flipMat hL hL4, hpos_M]; exact hcmp
  · refine ⟨L - b, NR * flipMat L, Nat.sub_le L b, ?_,
      hsec_flip (L - b) NR (Nat.sub_le L b) hNR_sec, ?_⟩
    · rw [frob_mul_flipMat_right, hNR_norm]
    · rw [energyPos_mul_flipMat hL hL4, hpos_M]; linarith

/-! ### Part 7: Step 2 — SU(2) Spin-Lowering to `(L/2, L/2)` -/

private lemma cOp_comm_hopTerm {L : ℕ} (j a b : Fin L) (hab : a ≠ b) :
    cOp j * (cdagOp a * cOp b) - (cdagOp a * cOp b) * cOp j =
      if j = a then cOp b else 0 := by
  by_cases hja : j = a
  · subst hja
    rw [if_pos rfl]
    calc cOp j * (cdagOp j * cOp b) - (cdagOp j * cOp b) * cOp j
        = (cOp j * cdagOp j) * cOp b - cdagOp j * (cOp b * cOp j) := by simp [Matrix.mul_assoc]
      _ = (1 - nOp j) * cOp b - cdagOp j * (-(cOp j * cOp b)) := by
            rw [cOp_mul_cdagOp, cOp_mul_cOp_anticomm hab.symm]
      _ = cOp b - nOp j * cOp b + (cdagOp j * cOp j) * cOp b := by
            simp [Matrix.sub_mul, Matrix.mul_assoc]
      _ = cOp b := by rw [cdagOp_mul_cOp]; abel
  · rw [if_neg hja]
    by_cases hjb : j = b
    · subst hjb
      calc cOp j * (cdagOp a * cOp j) - (cdagOp a * cOp j) * cOp j
          = (cOp j * cdagOp a) * cOp j - cdagOp a * (cOp j * cOp j) := by simp [Matrix.mul_assoc]
        _ = (-(cdagOp a * cOp j)) * cOp j - cdagOp a * 0 := by
              rw [cOp_mul_cdagOp_anticomm hja, cOp_mul_self]
        _ = -(cdagOp a * (cOp j * cOp j)) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [cOp_mul_self]; simp
    · calc cOp j * (cdagOp a * cOp b) - (cdagOp a * cOp b) * cOp j
          = (cOp j * cdagOp a) * cOp b - cdagOp a * (cOp b * cOp j) := by simp [Matrix.mul_assoc]
        _ = (-(cdagOp a * cOp j)) * cOp b - cdagOp a * (-(cOp j * cOp b)) := by
              rw [cOp_mul_cdagOp_anticomm hja, cOp_mul_cOp_anticomm (Ne.symm hjb)]
        _ = 0 := by simp [Matrix.mul_assoc]

private lemma spinLower_comm_hop {L : ℕ} (hL : 4 ≤ L) (t : Fin L → ℝ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) :
    spinLower (hopMat t * M + M * hopMat t) =
      hopMat t * spinLower M + spinLower M * hopMat t := by
  unfold spinLower
  have hL_comm (j : Fin L) :
      cOp j * hopMat t - hopMat t * cOp j =
        -(∑ i : Fin L, t i • ((if j = next i then cOp i else 0) +
          (if j = i then cOp (next i) else 0))) := by
    unfold hopMat
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sum, Matrix.sum_mul,
      ← neg_sub', ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    congr 1
    have hne := next_ne_self hL i
    have h1 := cOp_comm_hopTerm j (next i) i hne
    have h2 := cOp_comm_hopTerm j i (next i) hne.symm
    rw [Matrix.mul_add, Matrix.add_mul]
    calc cOp j * (cdagOp (next i) * cOp i) + cOp j * (cdagOp i * cOp (next i)) -
          (cdagOp (next i) * cOp i * cOp j + cdagOp i * cOp (next i) * cOp j)
        = (cOp j * (cdagOp (next i) * cOp i) - cdagOp (next i) * cOp i * cOp j) +
          (cOp j * (cdagOp i * cOp (next i)) - cdagOp i * cOp (next i) * cOp j) := by abel
      _ = _ := by rw [h1, h2]
  have hdiff :
      (∑ j : Fin L, cOp j * (hopMat t * M + M * hopMat t) * cOp j) -
      (hopMat t * (∑ j : Fin L, cOp j * M * cOp j) + (∑ j : Fin L, cOp j * M * cOp j) * hopMat t) = 0 := by
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hrewrite :
        ∑ j : Fin L, (cOp j * (hopMat t * M + M * hopMat t) * cOp j -
          (hopMat t * (cOp j * M * cOp j) + cOp j * M * cOp j * hopMat t)) =
        ∑ j : Fin L, ((cOp j * hopMat t - hopMat t * cOp j) * M * cOp j -
          cOp j * M * (cOp j * hopMat t - hopMat t * cOp j)) := by
      apply Finset.sum_congr rfl; intro j _
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [hrewrite]
    simp_rw [hL_comm, Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hA : (∑ j : Fin L, ∑ i : Fin L, t i •
        ((if j = next i then cOp i else 0) * M * cOp j +
          (if j = i then cOp (next i) else 0) * M * cOp j)) =
        ∑ i : Fin L, t i • (cOp i * M * cOp (next i) + cOp (next i) * M * cOp i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.smul_sum]; congr 1
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (next i)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (mem_univ _) h
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (mem_univ _) h
    have hB : (∑ j : Fin L, ∑ i : Fin L, t i •
        (cOp j * M * (if j = next i then cOp i else 0) +
          cOp j * M * (if j = i then cOp (next i) else 0))) =
        ∑ i : Fin L, t i • (cOp (next i) * M * cOp i + cOp i * M * cOp (next i)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.smul_sum]; congr 1
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (next i)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (mem_univ _) h
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (mem_univ _) h
    have hAB : (∑ i : Fin L, t i • (cOp i * M * cOp (next i) + cOp (next i) * M * cOp i)) =
        ∑ i : Fin L, t i • (cOp (next i) * M * cOp i + cOp i * M * cOp (next i)) := by
      apply Finset.sum_congr rfl; intro i _; rw [add_comm]
    rw [hA, hB, hAB, neg_add_cancel]
  exact sub_eq_zero.mp hdiff

private lemma spinLower_comm_opH {L : ℕ} (hL : 4 ≤ L) (t : Fin L → ℝ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) :
    spinLower (opH t M) = opH t (spinLower M) := by
  unfold opH
  have h1 : spinLower (hopMat t * M + M * hopMat t + ∑ i : Fin L, dOp i * M * dOp i) =
      spinLower (hopMat t * M + M * hopMat t) +
      ∑ i : Fin L, spinLower (dOp i * M * dOp i) := by
    unfold spinLower
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  rw [h1, spinLower_comm_hop hL t M]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  unfold spinLower
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  exact cOp_dOp_comm_pair j i M

private lemma frob_spinLower_adj {L : ℕ} (A B : Matrix (SpinState L) (SpinState L) ℝ) :
    frob A (spinLower B) = frob (spinRaise A) B := by
  rw [frob_eq_trace, frob_eq_trace]
  unfold spinLower spinRaise
  rw [Matrix.mul_sum, Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [cdagOp, Matrix.transpose_transpose]
  calc (Aᵀ * (cOp j * B * cOp j)).trace
      = ((Aᵀ * cOp j * B) * cOp j).trace := by simp only [Matrix.mul_assoc]
    _ = (cOp j * (Aᵀ * cOp j * B)).trace := Matrix.trace_mul_comm _ _
    _ = (cOp j * (Aᵀ * cOp j) * B).trace := by simp only [Matrix.mul_assoc]

private lemma spinRaise_spinLower_comm {L : ℕ}
    (M : Matrix (SpinState L) (SpinState L) ℝ) :
    spinRaise (spinLower M) - spinLower (spinRaise M) =
      (∑ j : Fin L, nOp j) * M - M * (∑ j : Fin L, nOp j) := by
  unfold spinRaise spinLower
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm (s := univ) (t := univ)
    (f := fun k j => cOp k * (cdagOp j * M * cdagOp j) * cOp k)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · calc cdagOp k * (cOp k * M * cOp k) * cdagOp k - cOp k * (cdagOp k * M * cdagOp k) * cOp k
        = (cdagOp k * cOp k) * M * (cOp k * cdagOp k) -
          (cOp k * cdagOp k) * M * (cdagOp k * cOp k) := by simp [Matrix.mul_assoc]
      _ = nOp k * M * (1 - nOp k) - (1 - nOp k) * M * nOp k := by
            rw [cdagOp_mul_cOp, cOp_mul_cdagOp]
      _ = nOp k * M - M * nOp k := by
            simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  · intro j _ hjk
    have h1 : cOp j * cdagOp k = -(cdagOp k * cOp j) := cOp_mul_cdagOp_anticomm hjk
    calc cdagOp k * (cOp j * M * cOp j) * cdagOp k - cOp j * (cdagOp k * M * cdagOp k) * cOp j
        = (cdagOp k * cOp j) * M * (cOp j * cdagOp k) -
          (cOp j * cdagOp k) * M * (cdagOp k * cOp j) := by simp only [Matrix.mul_assoc]
      _ = (cdagOp k * cOp j) * M * (-(cdagOp k * cOp j)) -
          (-(cdagOp k * cOp j)) * M * (cdagOp k * cOp j) := by rw [h1]
      _ = 0 := by simp
  · intro h; exact absurd (mem_univ _) h

private lemma frob_spinLower_norm {L : ℕ} (a b : ℕ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) (hsec : inSector a b M) :
    frob (spinLower M) (spinLower M) =
      frob (spinRaise M) (spinRaise M) + ((a : ℝ) - (b : ℝ)) * frob M M := by
  have h1 : frob (spinLower M) (spinLower M) - frob (spinRaise M) (spinRaise M) =
      frob M (spinRaise (spinLower M) - spinLower (spinRaise M)) := by
    have ha1 : frob M (spinRaise (spinLower M)) = frob (spinLower M) (spinLower M) := by
      rw [frob_comm, ← frob_spinLower_adj, frob_comm]
    have ha2 : frob M (spinLower (spinRaise M)) = frob (spinRaise M) (spinRaise M) := by
      rw [frob_spinLower_adj]
    have hsub : frob M (spinRaise (spinLower M) - spinLower (spinRaise M)) =
        frob M (spinRaise (spinLower M)) - frob M (spinLower (spinRaise M)) := by
      simp only [frob, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linarith [ha1, ha2, hsub]
  have h2 : (∑ j : Fin L, nOp j) * M - M * (∑ j : Fin L, nOp j) = ((a : ℝ) - (b : ℝ)) • M := by
    ext α β
    simp only [Matrix.sub_apply, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, nOp, Matrix.smul_apply, smul_eq_mul]
    have hpop (γ : SpinState L) : (∑ j : Fin L, (if γ j = true then (1 : ℝ) else 0)) = (pop γ : ℝ) := by
      unfold pop
      rw [Finset.sum_boole]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hpop α, hpop β]
    by_cases hM : M α β = 0
    · simp [hM]
    · obtain ⟨ha, hb⟩ := hsec α β hM
      rw [ha, hb]; ring
  rw [spinRaise_spinLower_comm, h2, frob_smul_right] at h1
  linarith

private lemma spinLower_inSector {L : ℕ} (a b : ℕ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) (hsec : inSector a b M) :
    inSector (a - 1) (b + 1) (spinLower M) := by
  intro α' β' hne
  unfold spinLower at hne
  simp only [Matrix.sum_apply, Matrix.mul_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨β, _, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have h1 : (∑ α, cOp j α' α * M α β) ≠ 0 := left_ne_zero_of_mul hβ
  have h2 : cOp j β β' ≠ 0 := right_ne_zero_of_mul hβ
  obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have h3 : cOp j α' α ≠ 0 := left_ne_zero_of_mul hα
  have hM : M α β ≠ 0 := right_ne_zero_of_mul hα
  obtain ⟨ha, hb⟩ := hsec α β hM
  unfold cOp at h2 h3
  have hc2 : β' j = true ∧ β = Function.update β' j false := by
    by_contra hc; simp [hc] at h2
  have hc3 : α j = true ∧ α' = Function.update α j false := by
    by_contra hc; simp [hc] at h3
  have p1 := pop_update_false α j hc3.1
  have p2 := pop_update_false β' j hc2.1
  rw [← hc3.2, ha] at p1
  rw [← hc2.2, hb] at p2
  omega

private lemma exists_sector_ground_eigenvector {L : ℕ} (t : Fin L → ℝ) (a b : ℕ)
    (M : Matrix (SpinState L) (SpinState L) ℝ) (hM : frob M M = 1) (hsec : inSector a b M) :
    ∃ (lam : ℝ) (M₀ : Matrix (SpinState L) (SpinState L) ℝ),
      frob M₀ M₀ = 1 ∧ inSector a b M₀ ∧ opH t M₀ = lam • M₀ ∧ lam ≤ energyPos t M := by
  let Idx := {p : SpinState L × SpinState L // pop p.1 = a ∧ pop p.2 = b}
  have : Nonempty Idx := by
    obtain ⟨α, β, hne⟩ : ∃ α β, M α β ≠ 0 := by
      by_contra h; push Not at h
      have : frob M M = 0 := Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by simp [h α β]
      rw [hM] at this; norm_num at this
    exact ⟨⟨(α, β), hsec α β hne⟩⟩
  let Hsec : Matrix Idx Idx ℝ := fun p q =>
    (if p.1.2 = q.1.2 then hopMat t p.1.1 q.1.1 else 0) +
    (if p.1.1 = q.1.1 then hopMat t p.1.2 q.1.2 else 0) +
    (if p.1 = q.1 then ∑ j : Fin L, dVal p.1.1 j * dVal p.1.2 j else 0)
  have hHsec : Hsec.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext p q
    change Hsec q p = Hsec p q
    dsimp only [Hsec]
    have hK1 : hopMat t q.1.1 p.1.1 = hopMat t p.1.1 q.1.1 := by
      have h := congr_fun (congr_fun (hopMat_transpose t) p.1.1) q.1.1
      simpa [Matrix.transpose_apply] using h
    have hK2 : hopMat t q.1.2 p.1.2 = hopMat t p.1.2 q.1.2 := by
      have h := congr_fun (congr_fun (hopMat_transpose t) p.1.2) q.1.2
      simpa [Matrix.transpose_apply] using h
    rw [hK1, hK2]
    congr 1
    · congr 1
      · by_cases h : q.1.2 = p.1.2
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
      · by_cases h : q.1.1 = p.1.1
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (Ne.symm h)]
    · by_cases h : q.1 = p.1
      · rw [if_pos h, if_pos h.symm, h]
      · rw [if_neg h, if_neg (Ne.symm h)]
  let emb (v : Idx → ℝ) : Matrix (SpinState L) (SpinState L) ℝ := fun α β =>
    if h : pop α = a ∧ pop β = b then v ⟨(α, β), h⟩ else 0
  have hemb_sec (v : Idx → ℝ) : inSector a b (emb v) := by
    intro α β hne; unfold emb at hne
    by_contra hc; simp [hc] at hne
  have hsum_idx (f : SpinState L × SpinState L → ℝ)
      (hf : ∀ x, ¬ (pop x.1 = a ∧ pop x.2 = b) → f x = 0) :
      (∑ x : SpinState L × SpinState L, f x) = ∑ p : Idx, f p.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : SpinState L × SpinState L =>
      pop x.1 = a ∧ pop x.2 = b))]
    · symm
      refine Finset.sum_bij (fun p _ => p.1) (fun p _ => by simp [p.2])
        (fun p1 _ p2 _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    · intro x _ hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact hf x hx
  have hemb_frob (v w : Idx → ℝ) : frob (emb v) (emb w) = v ⬝ᵥ w := by
    unfold frob dotProduct
    have hprod : (∑ α, ∑ β, emb v α β * emb w α β) =
        ∑ x : SpinState L × SpinState L, emb v x.1 x.2 * emb w x.1 x.2 :=
      (Fintype.sum_prod_type (fun x : SpinState L × SpinState L => emb v x.1 x.2 * emb w x.1 x.2)).symm
    rw [hprod, hsum_idx (fun x => emb v x.1 x.2 * emb w x.1 x.2)]
    · apply Finset.sum_congr rfl; intro p _; simp [emb, p.2]
    · intro x hx; simp [emb, hx]
  have hemb_opH (v : Idx → ℝ) : opH t (emb v) = emb (Hsec *ᵥ v) := by
    have hd (j : Fin L) (A : Matrix (SpinState L) (SpinState L) ℝ) (α β : SpinState L) :
        (dOp j * A * dOp j) α β = dVal α j * A α β * dVal β j := by
      simp only [dOp, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hsec_op : opH t (emb v) = projSector a b (opH t (emb v)) := by
      rw [← opH_projSector]
      congr 1
      ext α β; simp only [projSector, emb]
      split_ifs <;> rfl
    ext α β
    by_cases hab : pop α = a ∧ pop β = b
    · conv_rhs => dsimp only [emb]; rw [dif_pos hab]
      simp only [Matrix.mulVec, dotProduct, Hsec]
      set p : Idx := ⟨(α, β), hab⟩
      have hrhs : (∑ q : Idx, ((if p.1.2 = q.1.2 then hopMat t p.1.1 q.1.1 else 0) +
            (if p.1.1 = q.1.1 then hopMat t p.1.2 q.1.2 else 0) +
            (if p.1 = q.1 then ∑ j : Fin L, dVal p.1.1 j * dVal p.1.2 j else 0)) * v q) =
          (∑ q : Idx, (if β = q.1.2 then hopMat t α q.1.1 else 0) * v q) +
          (∑ q : Idx, (if α = q.1.1 then hopMat t β q.1.2 else 0) * v q) +
          (∑ j : Fin L, dVal α j * v p * dVal β j) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single p]
        · simp [p, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
        · intro q _ hq
          have hne : p.1 ≠ q.1 := fun h => hq (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      rw [hrhs]
      unfold opH
      simp only [Matrix.add_apply, Matrix.sum_apply]
      simp_rw [hd, Matrix.mul_apply]
      congr 1
      · congr 1
        · symm
          have hq1 : (∑ q : Idx, (if β = q.1.2 then hopMat t α q.1.1 else 0) * v q) =
              ∑ x : SpinState L × SpinState L,
                (if β = x.2 then hopMat t α x.1 else 0) * emb v x.1 x.2 := by
            rw [hsum_idx]
            · apply Finset.sum_congr rfl; intro q _; simp [emb, q.2]
            · intro x hx; simp [emb, hx]
          rw [hq1, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro γ _
          rw [Finset.sum_eq_single β]
          · rw [if_pos rfl]
          · intro δ _ hδ; simp [Ne.symm hδ]
          · intro h; exact absurd (mem_univ _) h
        · symm
          have hq2 : (∑ q : Idx, (if α = q.1.1 then hopMat t β q.1.2 else 0) * v q) =
              ∑ x : SpinState L × SpinState L,
                (if α = x.1 then hopMat t β x.2 else 0) * emb v x.1 x.2 := by
            rw [hsum_idx]
            · apply Finset.sum_congr rfl; intro q _; simp [emb, q.2]
            · intro x hx; simp [emb, hx]
          rw [hq2, Fintype.sum_prod_type, Finset.sum_eq_single α]
          · apply Finset.sum_congr rfl; intro γ _
            rw [if_pos rfl, mul_comm]
            congr 1
            have h := congr_fun (congr_fun (hopMat_transpose t) γ) β
            simpa [Matrix.transpose_apply] using h
          · intro δ _ hδ; apply Finset.sum_eq_zero; intro γ _; simp [Ne.symm hδ]
          · intro h; exact absurd (mem_univ _) h
      · apply Finset.sum_congr rfl; intro j _
        dsimp only [emb]
        rw [dif_pos hab]
    · rw [hsec_op]
      simp [projSector, emb, hab]
  let e := hHsec.eigenvectorBasis
  obtain ⟨r0, _, hr0_min⟩ := Finset.exists_min_image Finset.univ hHsec.eigenvalues Finset.univ_nonempty
  let lam : ℝ := hHsec.eigenvalues r0
  let v0 : Idx → ℝ := (e r0).ofLp
  have hv0_norm : v0 ⬝ᵥ v0 = 1 := by
    have hn := e.orthonormal.1 r0
    have hsq : inner ℝ (e r0) (e r0) = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hsq
    simpa [v0] using hsq
  have hv0_eig : Hsec *ᵥ v0 = lam • v0 := hHsec.mulVec_eigenvectorBasis r0
  let wM : Idx → ℝ := fun p => M p.1.1 p.1.2
  have hM_emb : M = emb wM := by
    ext α β
    by_cases hab : pop α = a ∧ pop β = b
    · simp [emb, wM, hab]
    · simp only [emb, dif_neg hab]
      by_contra hne; exact hab (hsec α β hne)
  have hwM_norm : wM ⬝ᵥ wM = 1 := by
    rw [← hemb_frob, ← hM_emb, hM]
  have hlam_le : lam ≤ wM ⬝ᵥ Hsec *ᵥ wM := by
    let c : Idx → ℝ := fun r => (e.repr (WithLp.toLp 2 wM)).ofLp r
    have hrep : (∑ r, c r • (e r).ofLp) = wM := by
      have h := congr_arg WithLp.ofLp (e.sum_repr (WithLp.toLp 2 wM))
      simpa [c, WithLp.ofLp_sum, WithLp.ofLp_smul] using h
    have hortho : ∀ r s, (e r).ofLp ⬝ᵥ (e s).ofLp = if r = s then 1 else 0 := by
      intro r s
      by_cases hrs : r = s
      · subst hrs
        have hsq : inner ℝ (e r) (e r) = 1 := by
          rw [real_inner_self_eq_norm_sq, e.orthonormal.1 r, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hsq; simpa using hsq
      · have h0 : inner ℝ (e r) (e s) = 0 := e.orthonormal.2 hrs
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        rw [if_neg hrs, dotProduct_comm]
        simpa using h0
    have hbilinear (f g : Idx → ℝ) :
        (∑ r, f r • (e r).ofLp) ⬝ᵥ (∑ s, g s • (e s).ofLp) = ∑ r, f r * g r := by
      rw [sum_dotProduct]
      apply Finset.sum_congr rfl; intro r _
      rw [dotProduct_sum, Finset.sum_eq_single r]
      · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hortho r r, if_pos rfl]
        ring
      · intro s _ hs
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hortho r s,
          if_neg (Ne.symm hs), mul_zero, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    have hnorm_c : ∑ r, c r ^ 2 = 1 := by
      calc ∑ r, c r ^ 2
          = ∑ r, c r * c r := Finset.sum_congr rfl fun _ _ => sq _
        _ = (∑ r, c r • (e r).ofLp) ⬝ᵥ (∑ s, c s • (e s).ofLp) := (hbilinear c c).symm
        _ = wM ⬝ᵥ wM := by rw [hrep]
        _ = 1 := hwM_norm
    have hquad_c : wM ⬝ᵥ Hsec *ᵥ wM = ∑ r, hHsec.eigenvalues r * c r ^ 2 := by
      calc wM ⬝ᵥ Hsec *ᵥ wM
          = (∑ r, c r • (e r).ofLp) ⬝ᵥ Hsec *ᵥ (∑ s, c s • (e s).ofLp) := by rw [hrep]
        _ = (∑ r, c r • (e r).ofLp) ⬝ᵥ (∑ s, (c s * hHsec.eigenvalues s) • (e s).ofLp) := by
            congr 1
            rw [Matrix.mulVec_sum]
            apply Finset.sum_congr rfl; intro s _
            rw [Matrix.mulVec_smul, hHsec.mulVec_eigenvectorBasis s, smul_smul]
        _ = ∑ r, c r * (c r * hHsec.eigenvalues r) := hbilinear c (fun s => c s * hHsec.eigenvalues s)
        _ = ∑ r, hHsec.eigenvalues r * c r ^ 2 := by
            apply Finset.sum_congr rfl; intro r _; ring
    calc lam = lam * 1 := (mul_one lam).symm
      _ = lam * ∑ r, c r ^ 2 := by rw [hnorm_c]
      _ = ∑ r, lam * c r ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ r, hHsec.eigenvalues r * c r ^ 2 :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hr0_min r (mem_univ r)) (sq_nonneg _)
      _ = wM ⬝ᵥ Hsec *ᵥ wM := hquad_c.symm
  refine ⟨lam, emb v0, ?_, hemb_sec v0, ?_, ?_⟩
  · rw [hemb_frob, hv0_norm]
  · rw [hemb_opH, hv0_eig]
    ext α β
    rw [Matrix.smul_apply]
    dsimp only [emb]
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
  · calc lam ≤ wM ⬝ᵥ Hsec *ᵥ wM := hlam_le
      _ = frob (emb wM) (emb (Hsec *ᵥ wM)) := (hemb_frob _ _).symm
      _ = frob M (opH t M) := by rw [← hemb_opH, ← hM_emb]
      _ = energyPos t M := rfl

private lemma descend_to_balanced {L : ℕ} (hL : 4 ≤ L) (hL4 : L % 4 = 0)
    (t : Fin L → ℝ) (E : ℝ) :
    ∀ d : ℕ, ∀ a : ℕ, a = L / 2 + d → a ≤ L →
      (∃ M : Matrix (SpinState L) (SpinState L) ℝ,
        frob M M = 1 ∧ inSector a (L - a) M ∧ energyPos t M ≤ E) →
      ∃ M : Matrix (SpinState L) (SpinState L) ℝ,
        frob M M = 1 ∧ inSector (L / 2) (L / 2) M ∧ energyPos t M ≤ E := by
  intro d
  induction d with
  | zero =>
    intro a ha _ hEx
    have hL2 : L - L / 2 = L / 2 := by omega
    rw [ha, add_zero, hL2] at hEx
    exact hEx
  | succ d ih =>
    intro a ha haL ⟨M, hM, hsec, hE⟩
    obtain ⟨lam, M0, hM0, hsec0, heig0, hlam_le⟩ :=
      exists_sector_ground_eigenvector t a (L - a) M hM hsec
    set M' := spinLower M0
    have hnorm' : 0 < frob M' M' := by
      have hfn := frob_spinLower_norm a (L - a) M0 hsec0
      have hnn : 0 ≤ frob (spinRaise M0) (spinRaise M0) := frob_nonneg _
      have hgt : (0 : ℝ) < (a : ℝ) - ((L - a : ℕ) : ℝ) := by
        have hnat : L - a < a := by omega
        have : ((L - a : ℕ) : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hnat
        linarith
      rw [hM0, mul_one] at hfn
      linarith
    have heig' : opH t M' = lam • M' := by
      rw [← spinLower_comm_opH hL t M0, heig0]
      change (∑ j : Fin L, cOp j * (lam • M0) * cOp j) = lam • ∑ j : Fin L, cOp j * M0 * cOp j
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have hsec' : inSector (a - 1) (L - (a - 1)) M' := by
      have hsub : L - a + 1 = L - (a - 1) := by omega
      rw [← hsub]
      exact spinLower_inSector a (L - a) M0 hsec0
    set c := (Real.sqrt (frob M' M'))⁻¹
    have hunit : frob (c • M') (c • M') = 1 := by
      rw [frob_smul_left, frob_smul_right]
      have hsq : c * c = (frob M' M')⁻¹ := by
        simp only [c, ← mul_inv, Real.mul_self_sqrt hnorm'.le]
      rw [← mul_assoc, hsq, inv_mul_cancel₀ hnorm'.ne']
    have hsec_c : inSector (a - 1) (L - (a - 1)) (c • M') := by
      intro α β hne
      have : M' α β ≠ 0 := by intro h0; apply hne; simp [h0]
      exact hsec' α β this
    have hen_c : energyPos t (c • M') ≤ E := by
      have hop_c : opH t (c • M') = lam • (c • M') := by
        have : opH t (c • M') = c • opH t M' := by
          unfold opH
          rw [smul_add, smul_add, Finset.smul_sum]
          congr 1
          · congr 1
            · rw [Matrix.mul_smul]
            · rw [Matrix.smul_mul]
          · apply Finset.sum_congr rfl; intro j _
            rw [Matrix.mul_smul, Matrix.smul_mul]
        rw [this, heig', smul_comm]
      rw [energyPos, hop_c, frob_smul_right, hunit, mul_one]
      exact hlam_le.trans hE
    exact ih (a - 1) (by omega) (by omega) ⟨c • M', hunit, hsec_c, hen_c⟩

theorem hubbard_H1 :
    ∀ L : ℕ, 4 ≤ L → L % 4 = 0 → ∀ t : Fin L → ℝ, (∀ j, 0 < t j) →
      ∀ x : State L → ℝ, x ⬝ᵥ x = 1 →
        ∃ y : State L → ℝ, y ⬝ᵥ y = 1 ∧
          (∀ s, y s ≠ 0 → ∀ σ : Fin 2, (Finset.univ.filter fun j => s σ j = true).card = L / 2) ∧
          y ⬝ᵥ hubbard t 1 *ᵥ y ≤ x ⬝ᵥ hubbard t 1 *ᵥ x := by
  intro L hL hL4 t _ x hx
  set M := toMat x
  have hM_norm : frob M M = 1 := by
    rw [← dotProduct_ofMat, ofMat_toMat]; exact hx
  have hM_en : energyPos t M = x ⬝ᵥ hubbard t 1 *ᵥ x := by
    rw [← quad_hubbard_ofMat, ofMat_toMat]
  obtain ⟨a, b, M1, hM1_norm, hM1_sec, hM1_en⟩ := exists_sector_le t M hM_norm
  obtain ⟨k, M2, hkL, hM2_norm, hM2_sec, hM2_en⟩ :=
    reflection_positivity_step hL hL4 t a b M1 hM1_norm hM1_sec
  have hhalf : ∃ k' : ℕ, L / 2 ≤ k' ∧ k' ≤ L ∧
      ∃ M3 : Matrix (SpinState L) (SpinState L) ℝ,
        frob M3 M3 = 1 ∧ inSector k' (L - k') M3 ∧ energyPos t M3 ≤ energyPos t M := by
    by_cases hk : L / 2 ≤ k
    · exact ⟨k, hk, hkL, M2, hM2_norm, hM2_sec, hM2_en.trans hM1_en⟩
    · refine ⟨L - k, by omega, Nat.sub_le L k, M2ᵀ, ?_, ?_, ?_⟩
      · rw [frob_transpose, hM2_norm]
      · intro α β hne
        have hs := hM2_sec β α hne
        exact ⟨hs.2, by omega⟩
      · rw [energyPos_transpose]; exact hM2_en.trans hM1_en
  obtain ⟨k', hk'_ge, hk'_le, M3, hM3_norm, hM3_sec, hM3_en⟩ := hhalf
  obtain ⟨M4, hM4_norm, hM4_sec, hM4_en⟩ :=
    descend_to_balanced hL hL4 t (energyPos t M) (k' - L / 2) k' (by omega) hk'_le
      ⟨M3, hM3_norm, hM3_sec, hM3_en⟩
  refine ⟨ofMat M4, ?_, ?_, ?_⟩
  · rw [dotProduct_ofMat, hM4_norm]
  · intro s hs σ
    have hne : M4 (s 0) (s 1) ≠ 0 := hs
    obtain ⟨h0, h1⟩ := hM4_sec (s 0) (s 1) hne
    fin_cases σ
    · exact h0
    · exact h1
  · rw [quad_hubbard_ofMat, ← hM_en]; exact hM4_en

end HubbardH1Proof

theorem OMA.solution : OMA.R_peierls_hubbard_antiaromatic_rings_bond_alternation_R1.H1 :=
  HubbardH1Proof.hubbard_H1
