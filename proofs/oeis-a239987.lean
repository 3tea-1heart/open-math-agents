import OMAStatements.S_oeis_a239987

namespace OMA.S_oeis_a239987

open PowerSeries Finset




lemma sum_Iio {m : ℕ} (j : Fin m) (h : Fin m → ℕ) :
    ∑ x ∈ Iio j, h x = ∑ x, if x < j then h x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

lemma sum_Iio_zero {m : ℕ} (h : Fin (m + 1) → ℕ) : ∑ x ∈ Iio (0 : Fin (m + 1)), h x = 0 := by
  rw [sum_Iio]
  simp

lemma sum_Iio_succ {m : ℕ} (t : Fin m) (h : Fin (m + 1) → ℕ) :
    ∑ x ∈ Iio t.succ, h x = h 0 + ∑ x ∈ Iio t, h x.succ := by
  rw [sum_Iio, sum_Iio, Fin.sum_univ_succ]
  simp only [Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]

/-- Entry p of D as a natural number, 0 past the end. -/
def dget (D : Fin 3 → Fin 4) (p : ℕ) : ℕ := if h : p < 3 then (D ⟨p, h⟩).val else 0

lemma dget_fin (D : Fin 3 → Fin 4) (s : Fin 3) : dget D s.val = (D s).val := by
  unfold dget
  rw [dif_pos s.isLt]

/-- The northwest-diagonal sum entering (t, s) when the slices g start from the diagonal sums D. -/
def dg (D : Fin 3 → Fin 4) {m : ℕ} (g : Fin m → Fin 3 → Fin 4) (t : Fin m) (s : Fin 3) : ℕ :=
  (if t.val ≤ s.val then dget D (s.val - t.val) else 0) +
    ∑ t' ∈ Iio t, ∑ s' ∈ Iio s, if t.val - t'.val = s.val - s'.val then (g t' s').val else 0

/-- The running sums after the slice v. -/
def nxt (A v : Fin 3 → Fin 4) : Fin 3 → Fin 4 := fun s => A s + v s

/-- The diagonal sums entering the slice after v. -/
def nxtD (D v : Fin 3 → Fin 4) : Fin 3 → Fin 4 := ![0, D 0 + v 0, D 1 + v 1]

lemma diag_step (D v : Fin 3 → Fin 4) (t : ℕ) (s : Fin 3) :
    ((if t + 1 ≤ s.val then dget D (s.val - (t + 1)) else 0) +
      ∑ s' ∈ Iio s, (if t + 1 = s.val - s'.val then (v s').val else 0)) % 4 =
    (if t ≤ s.val then dget (nxtD D v) (s.val - t) else 0) % 4 := by
  by_cases ht : t < 3
  · interval_cases t <;> fin_cases s <;>
      norm_num [sum_Iio, Fin.sum_univ_succ, dget, nxtD, Fin.val_add, Fin.lt_def]
  · rw [if_neg (by omega), if_neg (by omega)]
    simp [show ∀ j : Fin 3, t + 1 ≠ s.val - j.val by intro j; omega]

lemma diag_T {n : ℕ} (f : Fin 3 → Fin n → Fin 4) (i : Fin 3) (j : Fin n) :
    (∑ i' ∈ Iio i, ∑ j' ∈ Iio j, if i.val - i'.val = j.val - j'.val then (f i' j').val else 0) =
      ∑ j' ∈ Iio j, ∑ i' ∈ Iio i, if j.val - j'.val = i.val - i'.val then (f i' j').val else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun i' _ => ?_))
  split_ifs <;> omega

/-- The conditions on a slice v of any length when the running sums along the growing dimension
are A, the diagonal sums are D and the sums across start from off. -/
def colOKo {j : ℕ} (A D : Fin j → Fin 4) (off : ℕ) (v : Fin j → Fin 4) : Prop :=
  ∀ s : Fin j, (v s).val ≠ ((A s).val) % 4 ∧ (v s).val ≠ (off + ∑ s' ∈ Iio s, (v s').val) % 4 ∧
    (v s).val ≠ (1 + (D s).val) % 4

instance {j : ℕ} (A D : Fin j → Fin 4) (off : ℕ) : DecidablePred (colOKo A D off) := fun v => by
  unfold colOKo; infer_instance

lemma sum_cons {j : ℕ} (G : (Fin (j + 1) → Fin 4) → ℕ) :
    ∑ v, G v = ∑ x : Fin 4, ∑ w : Fin j → Fin 4, G (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 4) _ _ (fun p => rfl)).symm

lemma colOKo_cons {j : ℕ} (A D : Fin (j + 1) → Fin 4) (off : ℕ) (x : Fin 4) (w : Fin j → Fin 4) :
    colOKo A D off (Fin.cons x w : Fin (j + 1) → Fin 4) ↔
      (x.val ≠ ((A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (1 + (D 0).val) % 4) ∧
        colOKo (Fin.tail A) (Fin.tail D) (off + x.val) w := by
  unfold colOKo
  rw [Fin.forall_fin_succ]
  simp [sum_Iio_succ, sum_Iio_zero, Fin.tail, Nat.add_assoc]

/-- The allowed slices enumerated entry by entry: each entry runs over its allowed values, and the
finished slice goes to F. -/
def nest : (j : ℕ) → (Fin j → Fin 4) → (Fin j → Fin 4) → ℕ → ((Fin j → Fin 4) → ℕ) → ℕ
  | 0, _, _, _, F => F Fin.elim0
  | j + 1, A, D, off, F => ∑ x : Fin 4,
      if x.val ≠ ((A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (1 + (D 0).val) % 4 then
        nest j (Fin.tail A) (Fin.tail D) (off + x.val) (fun w => F (Fin.cons x w))
      else 0

lemma ssum_nest : ∀ (j : ℕ) (A D : Fin j → Fin 4) (off : ℕ) (F : (Fin j → Fin 4) → ℕ),
    (∑ v : Fin j → Fin 4, if colOKo A D off v then F v else 0) = nest j A D off F := by
  intro j
  induction j with
  | zero =>
    intro A D off F
    rw [Fintype.sum_unique]
    simp only [nest]
    split_ifs with hc
    · exact congrArg F (Subsingleton.elim _ _)
    · exact absurd (fun s => Fin.elim0 s) hc
  | succ j ih =>
    intro A D off F
    rw [sum_cons]
    simp only [nest]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hc : x.val ≠ ((A 0).val) % 4 ∧ x.val ≠ off % 4 ∧ x.val ≠ (1 + (D 0).val) % 4
    · rw [if_pos hc, ← ih (Fin.tail A) (Fin.tail D) (off + x.val) (fun w => F (Fin.cons x w))]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      simp only [colOKo_cons, hc, true_and, ne_eq, not_false_eq_true]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [if_neg]
      rw [colOKo_cons]
      exact fun h => hc h.1

/-- An array of slices is valid when started from the running sums A and the diagonal sums D. -/
def V (A D : Fin 3 → Fin 4) {m : ℕ} (g : Fin m → Fin 3 → Fin 4) : Prop :=
  ∀ t : Fin m, ∀ s : Fin 3,
    (g t s).val ≠ (((A s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 4 ∧
    (g t s).val ≠ (2 + ∑ s' ∈ Iio s, (g t s').val) % 4 ∧
    (g t s).val ≠ (1 + dg D g t s) % 4

instance (A D : Fin 3 → Fin 4) {m : ℕ} : DecidablePred (@V A D m) := fun g => by
  unfold V; infer_instance

lemma V_cons (A D : Fin 3 → Fin 4) {m : ℕ} (v : Fin 3 → Fin 4) (g : Fin m → Fin 3 → Fin 4) :
    V A D (Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) ↔ colOKo A D 2 v ∧ V (nxt A v) (nxtD D v) g := by
  have key : ∀ (t : Fin m) (s : Fin 3),
      (((A s).val + ∑ t' ∈ Iio t.succ, ((Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) t' s).val)) % 4 =
      (((nxt A v s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 4 := by
    intro t s
    rw [sum_Iio_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, nxt, Fin.val_add]
    omega
  have key0 : ∀ s : Fin 3,
      (((A s).val + ∑ t' ∈ Iio (0 : Fin (m + 1)), ((Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) t' s).val)) % 4 =
      ((A s).val) % 4 := by
    intro s
    rw [sum_Iio_zero, Nat.add_zero]
  have dkey0 : ∀ s : Fin 3, dg D (Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) 0 s = (D s).val := by
    intro s
    unfold dg
    rw [sum_Iio_zero, Nat.add_zero, Fin.val_zero, if_pos (Nat.zero_le _), Nat.sub_zero, dget_fin]
  have dkey : ∀ (t : Fin m) (s : Fin 3),
      (1 + dg D (Fin.cons v g : Fin (m + 1) → Fin 3 → Fin 4) t.succ s) % 4 =
      (1 + dg (nxtD D v) g t s) % 4 := by
    intro t s
    unfold dg
    rw [sum_Iio_succ]
    simp only [Fin.val_succ, Fin.val_zero, Nat.sub_zero, Nat.add_sub_add_right, Fin.cons_zero,
      Fin.cons_succ]
    have h := diag_step D v t.val s
    omega
  unfold V
  rw [Fin.forall_fin_succ]
  simp only [key0, key, dkey0, dkey, Fin.cons_zero, Fin.cons_succ, colOKo]

/-- W(m, A, D): the arrays of m slices valid from the state (A, D). -/
def W (m : ℕ) (A D : Fin 3 → Fin 4) : ℕ :=
  ((univ : Finset (Fin m → Fin 3 → Fin 4)).filter (V A D)).card

lemma W_zero (A D : Fin 3 → Fin 4) : W 0 A D = 1 := by
  have e : (univ : Finset (Fin 0 → Fin 3 → Fin 4)).filter (V A D) = univ :=
    Finset.filter_true_of_mem (fun g _ t => Fin.elim0 t)
  rw [W, e]
  simp

lemma W_succ (m : ℕ) (A D : Fin 3 → Fin 4) :
    W (m + 1) A D = ∑ v : Fin 3 → Fin 4, if colOKo A D 2 v then W m (nxt A v) (nxtD D v) else 0 := by
  unfold W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  · refine Finset.card_bij' (fun g _ => Fin.tail g) (fun g' _ => Fin.cons v g') ?_ ?_ ?_ ?_
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      have e : g = Fin.cons v (Fin.tail g) := by
        rw [← hg.2]
        exact (Fin.cons_self_tail g).symm
      have h1 := hg.1
      rw [e, V_cons] at h1
      exact h1.2
    · intro g' hg'
      simp only [mem_filter, mem_univ, true_and] at hg' ⊢
      exact ⟨(V_cons A D v g').2 ⟨hv, hg'⟩, by simp⟩
    · intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      rw [← hg.2]
      exact Fin.cons_self_tail g
    · intro g' _
      simp
  · rw [Finset.card_eq_zero]
    ext g
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hg h0
    have e : g = Fin.cons v (Fin.tail g) := by
      rw [← h0]
      exact (Fin.cons_self_tail g).symm
    rw [e, V_cons] at hg
    exact hv hg.1

lemma a_eq (n : ℕ) : a n = W n 0 0 := by
  unfold a W
  refine Finset.card_bij' (fun f _ => fun t s => f s t) (fun g _ => fun i j => g j i) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, good, V, dg, dget, Pi.zero_apply, Fin.val_zero,
      zero_add, dite_eq_ite, ite_self] at hf ⊢
    intro t s
    obtain ⟨h1, h2, h3⟩ := hf s t
    exact ⟨h1, h2, by rwa [diag_T] at h3⟩
  · intro g hg
    simp only [mem_filter, mem_univ, true_and, good, V, dg, dget, Pi.zero_apply, Fin.val_zero,
      zero_add, dite_eq_ite, ite_self] at hg ⊢
    intro i j
    obtain ⟨h1, h2, h3⟩ := hg j i
    exact ⟨h1, h2, by rwa [diag_T]⟩
  · intro f _
    rfl
  · intro g _
    rfl

/-- The all-zero vectors of arity 1..4, shared by the eight tables below. -/
def b1 : Fin 4 → Bool := ![false, false, false, false]

def b2 : Fin 4 → Fin 4 → Bool := ![b1, b1, b1, b1]

def b3 : Fin 4 → Fin 4 → Fin 4 → Bool := ![b2, b2, b2, b2]

def b4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool := ![b3, b3, b3, b3]

def z1 : Fin 4 → ℕ := ![0, 0, 0, 0]

def z2 : Fin 4 → Fin 4 → ℕ := ![z1, z1, z1, z1]

def z3 : Fin 4 → Fin 4 → Fin 4 → ℕ := ![z2, z2, z2, z2]

def z4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ := ![z3, z3, z3, z3]

/-- The reachable states, by A 0, ..., A 2, D 1, ..., D 2 (D 0 = 0). -/
def reach : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Bool :=
  ![![![![![true,false,false,false],b1,b1,b1],b2,b2,b2],b3,b3,b3],b4,b4,![![![![true,false,false,true],b1,b1,b1],![![true,false,false,true],b1,b1,b1],![![false,false,false,true],b1,b1,b1],![![true,
  false,false,true],b1,b1,b1]],![![![true,false,false,false],b1,b1,b1],![![true,false,false,false],b1,b1,b1],![![true,false,true,false],b1,b1,b1],![![true,false,false,false],b1,b1,b1]],![b2,b2,![b1,b1,
  b1,![false,false,true,false]],b2],![![![true,false,false,true],b1,b1,b1],![![true,false,false,true],b1,b1,b1],![![true,false,false,true],b1,b1,![false,false,false,true]],![![true,false,false,true],b1,
  b1,![false,false,false,true]]]]]

def q (x y : ℕ) : Fin 4 → ℕ := ![x, 0, 0, y]
def w (x y : ℕ) : Fin 4 → ℕ := ![x, 0, y, 0]
def A (x : ℕ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ := ![![![q x 0, z1, z1, z1], z2, z2, z2], z3, z3, z3]

def T1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![A 3,z4,z4,![![![q 2 2,z1,z1,z1],![q 3 2,z1,z1,z1],![q 0 1,z1,z1,z1],![q 2 1,z1,z1,z1]],![![q 3 0,z1,z1,z1],![q 5 0,z1,z1,z1],
  ![w 4 3,z1,z1,z1],![q 3 0,z1,z1,z1]],![z2,z2,![z1,z1,z1,w 0 3],z2],![![q 1 2,z1,z1,z1],![q 2 1,z1,z1,z1],![q 2 2,z1,z1,q 0 1],![q 1 1,z1,z1,q 0 2]]]]

def T2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![A 6,z4,z4,![![![q 3 3,z1,z1,z1],![q 4 3,z1,z1,z1],![q 0 1,z1,z1,z1],![q 2 1,z1,z1,z1]],![![q 5 0,z1,z1,z1],![q 13 0,z1,z1,
  z1],![w 12 8,z1,z1,z1],![q 6 0,z1,z1,z1]],![z2,z2,![z1,z1,z1,w 0 6],z2],![![q 1 3,z1,z1,z1],![q 3 1,z1,z1,z1],![q 4 3,z1,z1,q 0 2],![q 1 1,z1,z1,q 0 5]]]]

def T3 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![A 13,z4,z4,![![![q 4 4,z1,z1,z1],![q 5 4,z1,z1,z1],![q 0 1,z1,z1,z1],![q 2 1,z1,z1,z1]],![![q 8 0,z1,z1,z1],![q 25 0,z1,z1,
  z1],![w 29 19,z1,z1,z1],![q 10 0,z1,z1,z1]],![z2,z2,![z1,z1,z1,w 0 13],z2],![![q 1 4,z1,z1,z1],![q 4 1,z1,z1,z1],![q 7 4,z1,z1,q 0 2],![q 1 1,z1,z1,![0,0,0,
  7]]]]]

def T4 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![A 22,z4,z4,![![![q 5 5,z1,z1,z1],![q 6 5,z1,z1,z1],![q 0 1,z1,z1,z1],![q 2 1,z1,z1,z1]],![![q 12 0,z1,z1,z1],![q 42 0,z1,z1,
  z1],![w 59 40,z1,z1,z1],![q 15 0,z1,z1,z1]],![z2,z2,![z1,z1,z1,w 0 27],z2],![![q 1 5,z1,z1,z1],![q 5 1,z1,z1,z1],![q 11 5,z1,z1,q 0 2],![q 1 1,z1,z1,![0,0,0,
  9]]]]]

def T5 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![A 38,z4,z4,![![![q 6 6,z1,z1,z1],![q 7 6,z1,z1,z1],![q 0 1,z1,z1,z1],![q 2 1,z1,z1,z1]],![![q 17 0,z1,z1,z1],![q 65 0,z1,z1,
  z1],![w 107 75,z1,z1,z1],![q 21 0,z1,z1,z1]],![z2,z2,![z1,z1,z1,w 0 52],z2],![![q 1 6,z1,z1,z1],![q 6 1,z1,z1,z1],![q 16 6,z1,z1,q 0 2],![q 1 1,z1,z1,![0,0,0,
  11]]]]]

def T6 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![A 65,z4,z4,![![![q 7 7,z1,z1,z1],![q 8 7,z1,z1,z1],![q 0 1,z1,z1,z1],![q 2 1,z1,z1,z1]],![![q 23 0,z1,z1,z1],![q 95 0,z1,z1,
  z1],![w 179 129,z1,z1,z1],![q 28 0,z1,z1,z1]],![z2,z2,![z1,z1,z1,w 0 92],z2],![![q 1 7,z1,z1,z1],![q 7 1,z1,z1,z1],![q 22 7,z1,z1,q 0 2],![q 1 1,z1,z1,![0,0,0,
  13]]]]]

def T7 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![A 107,z4,z4,![![![q 8 8,z1,z1,z1],![q 9 8,z1,z1,z1],![q 0 1,z1,z1,z1],![q 2 1,z1,z1,z1]],![![q 30 0,z1,z1,z1],![q 133 0,z1,
  z1,z1],![w 282 208,z1,z1,z1],![q 36 0,z1,z1,z1]],![z2,z2,![z1,z1,z1,w 0 152],z2],![![q 1 8,z1,z1,z1],![q 8 1,z1,z1,z1],![q 29 8,z1,z1,q 0 2],![q 1 1,z1,z1,![0,
  0,0,15]]]]]

def T8 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![A 169,z4,z4,![![![q 9 9,z1,z1,z1],![q 10 9,z1,z1,z1],![q 0 1,z1,z1,z1],![q 2 1,z1,z1,z1]],![![q 38 0,z1,z1,z1],![q 180 0,z1,
  z1,z1],![w 424 319,z1,z1,z1],![q 45 0,z1,z1,z1]],![z2,z2,![z1,z1,z1,w 0 238],z2],![![q 1 9,z1,z1,z1],![q 9 1,z1,z1,z1],![q 37 9,z1,z1,q 0 2],![q 1 1,z1,z1,![0,
  0,0,17]]]]]

set_option maxHeartbeats 4000000 in
lemma closure : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 2
      (fun v => (fun B E => if reach (B 0) (B 1) (B 2) (E 1) (E 2) = true then 0 else 1) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = 0 := by
  decide +kernel

-- Tabulate the successive vectors on reachable states.
def TT (k : ℕ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℕ :=
  [(fun _ _ _ _ _ => 1), T1, T2, T3, T4, T5, T6, T7, T8].getD k T1

set_option maxHeartbeats 4000000 in
lemma check (k : ℕ) (hk : k < 8) : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => TT k (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) = TT (k+1) a0 a1 a2 d1 d2 := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
lemma base_check : ∀ a0 a1 a2 d1 d2 : Fin 4, reach a0 a1 a2 d1 d2 = true →
    nest 3 ![a0, a1, a2] ![0, d1, d2] 2 (fun v => (fun B E => T8 (B 0) (B 1) (B 2) (E 1) (E 2)) (nxt ![a0, a1, a2] v) (nxtD ![0, d1, d2] v)) + 5 * T5 a0 a1 a2 d1 d2 + 10 * T7 a0 a1 a2 d1 d2 = T4 a0 a1 a2 d1 d2 + 10 * T6 a0 a1 a2 d1 d2 + 5 * T8 a0 a1 a2 d1 d2 := by
  decide +kernel

lemma vec_eta (A : Fin 3 → Fin 4) : A = ![A 0, A 1, A 2] := by
  ext s
  fin_cases s <;> rfl

lemma vec_etaD (D : Fin 3 → Fin 4) (h : D 0 = 0) : D = ![0, D 1, D 2] := by
  funext s
  fin_cases s
  · exact h
  · rfl
  · rfl

/-- Reachable states. -/
def R (A D : Fin 3 → Fin 4) : Prop := D 0 = 0 ∧ reach (A 0) (A 1) (A 2) (D 1) (D 2) = true

lemma R_nxt (A D v : Fin 3 → Fin 4) (hA : R A D) (hv : colOKo A D 2 v) : R (nxt A v) (nxtD D v) := by
  have h := closure (A 0) (A 1) (A 2) (D 1) (D 2) hA.2
  rw [← ssum_nest, ← vec_eta A, ← vec_etaD D hA.1] at h
  have e := (Finset.sum_eq_zero_iff.mp h) v (Finset.mem_univ v)
  rw [if_pos hv] at e
  try dsimp only at e
  unfold R
  refine ⟨rfl, ?_⟩
  by_contra hc
  rw [if_neg hc] at e
  exact one_ne_zero e

lemma W_succ_R (m : ℕ) (A D : Fin 3 → Fin 4) (F : (Fin 3 → Fin 4) → (Fin 3 → Fin 4) → ℕ)
    (hF : ∀ B E, R B E → W m B E = F B E) (hA : R A D) :
    W (m + 1) A D = nest 3 A D 2 (fun v => F (nxt A v) (nxtD D v)) := by
  rw [W_succ, ← ssum_nest]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  · exact hF _ _ (R_nxt A D v hA hv)
  · rfl

lemma W_table (k : ℕ) (hk : k ≤ 8) (A D : Fin 3 → Fin 4) (hA : R A D) :
    W k A D = TT k (A 0) (A 1) (A 2) (D 1) (D 2) := by
  induction k generalizing A D with
  | zero => exact W_zero A D
  | succ k ih =>
    rw [W_succ_R k A D (fun B E => TT k (B 0) (B 1) (B 2) (E 1) (E 2)) (ih (by omega)) hA, vec_eta A, vec_etaD D hA.1]
    exact check k (by omega) _ _ _ _ _ hA.2

lemma W_rec (n : ℕ) (A D : Fin 3 → Fin 4) (hA : R A D) :
    W (n + 9) A D + 5 * W (n + 5) A D + 10 * W (n + 7) A D = W (n + 4) A D + 10 * W (n + 6) A D + 5 * W (n + 8) A D := by
  induction n generalizing A D with
  | zero =>
    simp only [Nat.zero_add]
    rw [W_succ_R 8 A D (fun B E => TT 8 (B 0) (B 1) (B 2) (E 1) (E 2)) (W_table _ le_rfl) hA]
    simp (disch := decide) only [fun k hk => W_table k hk A D hA]
    rw [vec_eta A, vec_etaD D hA.1]
    exact base_check _ _ _ _ _ hA.2
  | succ n ih =>
    rw [W_succ (n + 9), W_succ (n + 5), W_succ (n + 7), W_succ (n + 4), W_succ (n + 6), W_succ (n + 8)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : colOKo A D 2 v
    · simp only [if_pos hv]
      exact ih _ _ (R_nxt A D v hA hv)
    · simp [hv]

lemma R_zero : R 0 0 := by
  unfold R
  decide +kernel

lemma a_rec (n : ℕ) : a (n + 9) + 5 * a (n + 5) + 10 * a (n + 7) = a (n + 4) + 10 * a (n + 6) + 5 * a (n + 8) := by
  simp only [a_eq]
  exact W_rec n 0 0 R_zero

lemma a_zero : a 0 = 1 := by rw [a_eq, W_zero]
lemma a_1 : a 1 = 3 := by rw [a_eq, W_table 1 (by decide) 0 0 R_zero]; rfl
lemma a_2 : a 2 = 6 := by rw [a_eq, W_table 2 (by decide) 0 0 R_zero]; rfl
lemma a_3 : a 3 = 13 := by rw [a_eq, W_table 3 (by decide) 0 0 R_zero]; rfl
lemma a_4 : a 4 = 22 := by rw [a_eq, W_table 4 (by decide) 0 0 R_zero]; rfl
lemma a_5 : a 5 = 38 := by rw [a_eq, W_table 5 (by decide) 0 0 R_zero]; rfl
lemma a_6 : a 6 = 65 := by rw [a_eq, W_table 6 (by decide) 0 0 R_zero]; rfl
lemma a_7 : a 7 = 107 := by rw [a_eq, W_table 7 (by decide) 0 0 R_zero]; rfl
lemma a_8 : a 8 = 169 := by rw [a_eq, W_table 8 (by decide) 0 0 R_zero]; rfl

end OMA.S_oeis_a239987

open PowerSeries OMA.S_oeis_a239987 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239987.main := by
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_1,a_2,a_3,a_4,a_5,a_6,a_7,a_8] <;> try norm_num
    have h := a_rec m
    qify at h
    linear_combination h
  · rintro (_|_|_|_|_|_|_|_|_|m) hn <;> try omega
    have h := a_rec m
    zify at h
    simp [Nat.add_assoc]
    linear_combination h
