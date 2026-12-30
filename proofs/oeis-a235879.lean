import OMAStatements.S_oeis_a235879

/-! The row-transfer counting framework is from @jleguina, PR #29537. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/oeis-a235882.lean (row transfer and palette counts)

open OMA.S_oeis_a235879 PowerSeries Finset

abbrev Row := Fin 4 → Fin 3

/-- The window condition on the 2 X 2 block with top row (p, q) and bottom row (r, s). -/
def blockOK (p q r s : Fin 3) : Prop :=
  medEq (p).val (q).val (r).val (s).val = true

instance (p q r s : Fin 3) : Decidable (blockOK p q r s) := by unfold blockOK; infer_instance

/-- Row s may follow row r: every block between them satisfies blockOK. -/
def follows (r s : Fin 4 → Fin 3) : Prop :=
  ∀ j j' : Fin 4, j'.val = j.val + 1 → blockOK (r j) (r j') (s j) (s j')

instance : DecidableRel follows := fun r s => by unfold follows; infer_instance

/-- Consecutive rows allowed. -/
def valid {m : ℕ} (x : Fin m → Fin 4 → Fin 3) : Prop :=
  ∀ i i' : Fin m, i'.val = i.val + 1 → follows (x i) (x i')

instance {m : ℕ} : DecidablePred (@valid m) := fun x => by unfold valid; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def ways (n : ℕ) (r : Row) : ℕ :=
  ∑ y : Fin n → Row, if valid (Fin.cons r y) then 1 else 0

lemma valid_cons {n : ℕ} (r : Row) (g : Fin (n + 1) → Row) :
    valid (Fin.cons r g : Fin (n + 2) → Row) ↔ follows r (g 0) ∧ valid g := by
  simp [valid,Fin.forall_fin_succ (n := n+1),Fin.val_eq_zero_iff]

lemma count (n : ℕ) : a n = ∑ r : Row, ways n r := by
  rw [a,card_filter,← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type]
  rfl

lemma ways_zero (r : Row) : ways 0 r = 1 := by
  simp [ways, valid]

lemma ways_succ (n : ℕ) (r : Row) :
    ways (n + 1) r = ∑ s : Row, if follows r s then ways n s else 0 := by
  unfold ways
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  change (∑ y : Fin n → Row, if valid (Fin.cons r (Fin.cons s y)) then 1 else 0) = _
  simp only [valid_cons, Fin.cons_zero]
  by_cases hr : follows r s <;> simp [hr]

def edge (x y : Fin 3) : Finset (Fin 3) := if x = y then ∅ else {x,y}

theorem block_iff : ∀ p q r s, blockOK p q r s ↔ edge p r = edge q s := by decide

theorem follows_iff (r s : Row) : follows r s ↔
    ∀ j, edge (r j) (s j) = edge (r 0) (s 0) := by
  constructor
  · intro h j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact ((block_iff _ _ _ _).1 (h i.castSucc i.succ rfl)).symm.trans ih
  · intro h j j' _
    exact (block_iff _ _ _ _).2 ((h j).trans (h j').symm)

-- A successor exchanges two colors everywhere or leaves the row fixed.
-- Group rows by whether they contain one, two or more than two colors.
def allowed (r : Row) := univ.filter fun t => ∀ j, t = r 0 ∨ r j = r 0 ∨ r j = t
def exchange (r : Row) (t : Fin 3) := Equiv.swap (r 0) t ∘ r
def tag (r : Row) : Fin 3 :=
  if (univ.image r).card = 1 then 0 else if (univ.image r).card = 2 then 1 else 2
def choices : Fin 3 → ℕ := ![3,2,1]

lemma successors (r : Row) :
    univ.filter (follows r) = (allowed r).image (exchange r) := by
  have e : ∀ x y p t : Fin 3, edge x y = edge p t ↔
      (t = p ∨ x = p ∨ x = t) ∧ Equiv.swap p t x = y := by decide
  ext s
  simp only [mem_filter,mem_univ,true_and,follows_iff,e,mem_image,allowed,forall_and]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨s 0,h,funext g⟩
  · rintro ⟨t,h,rfl⟩
    simpa [exchange] using h

lemma ways_eq (n : ℕ) (r : Row) : ways n r = choices (tag r) ^ n := by
  induction n generalizing r with
  | zero => simp [ways_zero]
  | succ n ih =>
    have size : ∀ r : Row, (allowed r).card = choices (tag r) := by decide +kernel
    rw [ways_succ, ← sum_filter, successors, sum_image]
    · have h (t) : tag (exchange r t) = tag r := by
        unfold tag exchange
        rw [← image_image,card_image_of_injective _ (Equiv.swap _ _).injective]
      simp only [ih,h,sum_const,smul_eq_mul,size,pow_succ']
    · intro t _ u _ h
      simpa [exchange] using congrFun h 0

lemma formula (n : ℕ) : a n = 36 + 42 * 2 ^ n + 3 * 3 ^ n := by
  have freq : ∀ i : Fin 3, (univ.filter fun r => tag r = i).card =
      ![3,42,36] i := by decide +kernel
  rw [count]
  simp only [ways_eq]
  rw [← sum_fiberwise_of_maps_to' (g := tag) (t := univ) (fun _ _ => mem_univ _)
    (fun i => choices i ^ n)]
  simp only [sum_const,smul_eq_mul,freq]
  norm_num [Fin.sum_univ_succ,choices]
  ring

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a235879.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,formula,pow_add] <;>
      norm_num; ring
  · intro n _
    simp [formula,pow_add]
    ring
