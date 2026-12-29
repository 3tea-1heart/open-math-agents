import OMAStatements.S_oeis_a239032

namespace OMA.S_oeis_a239032

open PowerSeries Finset




lemma sum_Iio {m : ℕ} (j : Fin m) (h : Fin m → ℕ) :
    ∑ x ∈ Iio j, h x = ∑ x, if x < j then h x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- The conditions on a slice v of any length when the running sums along the growing dimension
are A and the sums across start from off. -/
def colOKo {j : ℕ} (A : Fin j → Fin 3) (off : ℕ) (v : Fin j → Fin 3) : Prop :=
  ∀ s : Fin j, (v s).val ≠ (0 + (A s).val) % 3 ∧ (v s).val ≠ (off + ∑ s' ∈ Iio s, (v s').val) % 3

instance {j : ℕ} (A : Fin j → Fin 3) (off : ℕ) : DecidablePred (colOKo A off) := fun v => by
  unfold colOKo; infer_instance

/-- The running sums after the slice v. -/
def nxt {j : ℕ} (A v : Fin j → Fin 3) : Fin j → Fin 3 := fun s => A s + v s

lemma sum_cons {j : ℕ} (G : (Fin (j + 1) → Fin 3) → ℕ) :
    ∑ v, G v = ∑ x : Fin 3, ∑ w : Fin j → Fin 3, G (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma colOKo_cons {j : ℕ} (A : Fin (j + 1) → Fin 3) (off : ℕ) (x : Fin 3) (w : Fin j → Fin 3) :
    colOKo A off (Fin.cons x w : Fin (j + 1) → Fin 3) ↔
      (x.val ≠ (0 + (A 0).val) % 3 ∧ x.val ≠ off % 3) ∧ colOKo (Fin.tail A) (off + x.val) w := by
  have key : ∀ s : Fin j, (off + ∑ s' ∈ Iio s.succ, ((Fin.cons x w : Fin (j + 1) → Fin 3) s').val) % 3 =
      (off + x.val + ∑ s' ∈ Iio s, (w s').val) % 3 := by
    intro s
    rw [sum_Iio, sum_Iio, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]
    omega
  have key0 : (off + ∑ s' ∈ Iio (0 : Fin (j + 1)), ((Fin.cons x w : Fin (j + 1) → Fin 3) s').val) % 3 =
      off % 3 := by
    rw [sum_Iio]
    simp
  unfold colOKo
  rw [Fin.forall_fin_succ]
  simp only [key0, key, Fin.cons_zero, Fin.cons_succ, Fin.tail]

lemma nxt_cons {j : ℕ} (A : Fin (j + 1) → Fin 3) (x : Fin 3) (w : Fin j → Fin 3) :
    nxt A (Fin.cons x w : Fin (j + 1) → Fin 3) =
      (Fin.cons (A 0 + x) (nxt (Fin.tail A) w) : Fin (j + 1) → Fin 3) := by
  funext s
  cases s using Fin.cases <;> simp [nxt, Fin.tail]

/-- The allowed slices enumerated entry by entry: each entry runs over its allowed values. -/
def nest : (j : ℕ) → (Fin j → Fin 3) → ℕ → ((Fin j → Fin 3) → ℕ) → ℕ
  | 0, _, _, F => F Fin.elim0
  | j + 1, A, off, F => ∑ x : Fin 3,
      if x.val ≠ (0 + (A 0).val) % 3 ∧ x.val ≠ off % 3 then
        nest j (Fin.tail A) (off + x.val) (fun w => F (Fin.cons (A 0 + x) w : Fin (j + 1) → Fin 3))
      else 0

lemma ssum_nest : ∀ (j : ℕ) (A : Fin j → Fin 3) (off : ℕ) (F : (Fin j → Fin 3) → ℕ),
    (∑ v : Fin j → Fin 3, if colOKo A off v then F (nxt A v) else 0) = nest j A off F := by
  intro j
  induction j with
  | zero =>
    intro A off F
    rw [Fintype.sum_unique]
    simp only [nest]
    split_ifs with hc
    · congr 1
      funext s
      exact Fin.elim0 s
    · exact absurd (fun s => Fin.elim0 s) hc
  | succ j ih =>
    intro A off F
    rw [sum_cons]
    simp only [nest]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hc : x.val ≠ (0 + (A 0).val) % 3 ∧ x.val ≠ off % 3
    · rw [if_pos hc, ← ih (Fin.tail A) (off + x.val) (fun w => F (Fin.cons (A 0 + x) w))]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      simp only [colOKo_cons, nxt_cons, hc, true_and, ne_eq, not_false_eq_true]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      rw [if_neg]
      rw [colOKo_cons]
      exact fun h => hc h.1

/-- An array of slices is valid when started from the running sums A. -/
def V (A : Fin 5 → Fin 3) {m : ℕ} (g : Fin m → Fin 5 → Fin 3) : Prop :=
  ∀ t : Fin m, ∀ s : Fin 5,
    (g t s).val ≠ (((A s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 3 ∧
    (g t s).val ≠ (1 + ∑ s' ∈ Iio s, (g t s').val) % 3

instance (A : Fin 5 → Fin 3) {m : ℕ} : DecidablePred (@V A m) := fun g => by
  unfold V; infer_instance

lemma V_cons (A : Fin 5 → Fin 3) {m : ℕ} (v : Fin 5 → Fin 3) (g : Fin m → Fin 5 → Fin 3) :
    V A (Fin.cons v g : Fin (m + 1) → Fin 5 → Fin 3) ↔ colOKo A 1 v ∧ V (nxt A v) g := by
  have key : ∀ (t : Fin m) (s : Fin 5),
      (((A s).val + ∑ t' ∈ Iio t.succ, ((Fin.cons v g : Fin (m + 1) → Fin 5 → Fin 3) t' s).val)) % 3 =
      (((nxt A v s).val + ∑ t' ∈ Iio t, (g t' s).val)) % 3 := by
    intro t s
    rw [sum_Iio, sum_Iio, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff, nxt,
      Fin.val_add]
    omega
  have key0 : ∀ s : Fin 5,
      (((A s).val + ∑ t' ∈ Iio (0 : Fin (m + 1)), ((Fin.cons v g : Fin (m + 1) → Fin 5 → Fin 3) t' s).val)) % 3 =
      ((A s).val) % 3 := by
    intro s
    rw [sum_Iio]
    simp
  unfold V
  rw [Fin.forall_fin_succ]
  simp only [key0, key, Nat.zero_add, Fin.cons_zero, Fin.cons_succ, colOKo]

/-- W(m, A): the arrays of m slices valid from the running sums A. -/
def W (m : ℕ) (A : Fin 5 → Fin 3) : ℕ :=
  ((univ : Finset (Fin m → Fin 5 → Fin 3)).filter (V A)).card

lemma W_zero (A : Fin 5 → Fin 3) : W 0 A = 1 := by
  have e : (univ : Finset (Fin 0 → Fin 5 → Fin 3)).filter (V A) = univ :=
    Finset.filter_true_of_mem (fun g _ t => Fin.elim0 t)
  rw [W, e]
  simp

lemma W_succ (m : ℕ) (A : Fin 5 → Fin 3) :
    W (m + 1) A = ∑ v : Fin 5 → Fin 3, if colOKo A 1 v then W m (nxt A v) else 0 := by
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
      exact ⟨(V_cons A v g').2 ⟨hv, hg'⟩, by simp⟩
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

lemma a_eq (n : ℕ) : a n = W n 0 := by
  unfold a W
  refine Finset.card_bij' (fun f _ => fun t s => f s t) (fun g _ => fun i j => g j i) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, good, V, Pi.zero_apply, Fin.val_zero,
      zero_add] at hf ⊢
    intro t s
    exact hf s t
  · intro g hg
    simp only [mem_filter, mem_univ, true_and, good, V, Pi.zero_apply, Fin.val_zero,
      zero_add] at hg ⊢
    intro i j
    exact hg j i
  · intro f _
    rfl
  · intro g _
    rfl

/-- The reachable running sums. -/
def reach : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Bool :=
  ![![![![![true, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]]],
      ![![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]]],
      ![![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]]]],
    ![![![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]]],
      ![![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]]],
      ![![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]]]],
    ![![![![true, false, false], ![false, false, true], ![true, true, true]], ![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]]],
      ![![![false, false, false], ![false, false, false], ![false, false, false]], ![![false, false, false], ![false, false, false], ![false, false, false]], ![![true, false, false], ![false, false, true], ![true, true, true]]],
      ![![![true, true, true], ![false, false, true], ![false, true, false]], ![![true, false, false], ![false, false, true], ![true, true, true]], ![![true, true, true], ![true, true, true], ![true, true, true]]]]]
abbrev u : Fin 3 → Fin 3 → ℕ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]

def uu : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ := ![![u, u, u], ![u, u, u], ![u, u, u]]


def z : Fin 3 → ℕ := 0
def ra (x : ℕ) : Fin 3 → ℕ := ![x, 0, 0]
def rb (x : ℕ) : Fin 3 → ℕ := ![0, 0, x]
def rc (x y z : ℕ) : Fin 3 → ℕ := ![x, y, z]
def rd (x : ℕ) : Fin 3 → ℕ := ![0, x, 0]

def G (x : ℕ) : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ := ![![![ra x, z, z], u, u], ![u, u, u], ![u, u, u]]

def T1 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![G 4,
    uu,
    ![![![ra 4, rb 4, rc 4 4 4], u, u],
      ![u, u, ![ra 4, rb 4, rc 2 4 2]],
      ![![rc 2 3 3, rb 2, rd 2], ![ra 4, rb 4, rc 2 4 2], ![rc 2 1 1, rc 3 3 2, rc 1 2 1]]]]

def T2 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![G 16,
    uu,
    ![![![ra 11, rb 13, rc 6 10 6], u, u],
      ![u, u, ![ra 14, rb 16, rc 6 14 6]],
      ![![rc 4 8 4, rb 3, rd 3], ![ra 10, rb 13, rc 5 11 5], ![rc 3 1 1, rc 4 8 4, rc 1 3 1]]]]

def T3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![G 54,
    uu,
    ![![![ra 28, rb 31, rc 10 22 10], u, u],
      ![u, u, ![ra 36, rb 54, rc 12 36 12]],
      ![![rc 7 15 6, rb 4, rd 4], ![ra 22, rb 31, rc 9 28 9], ![rc 4 1 1, rc 6 15 7, rc 1 4 1]]]]

def T4 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![G 149,
    uu,
    ![![![ra 59, rb 66, rc 15 45 15], u, u],
      ![u, u, ![ra 80, rb 149, rc 22 80 22]],
      ![![rc 11 25 9, rb 5, rd 5], ![ra 45, rb 66, rc 15 59 15], ![rc 5 1 1, rc 9 25 11, rc 1 5 1]]]]

def T5 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![G 354,
    uu,
    ![![![ra 110, rb 131, rc 22 84 22], u, u],
      ![u, u, ![ra 162, rb 354, rc 37 162 37]],
      ![![rc 16 39 13, rb 6, rd 6], ![ra 84, rb 131, rc 24 110 24], ![rc 6 1 1, rc 13 39 16, rc 1 6 1]]]]

def T6 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![G 757,
    uu,
    ![![![ra 189, rb 244, rc 32 146 32], u, u],
      ![u, u, ![ra 305, rb 757, rc 59 305 59]],
      ![![rc 22 58 18, rb 7, rd 7], ![ra 146, rb 244, rc 37 189 37], ![rc 7 1 1, rc 18 58 22, rc 1 7 1]]]]

def T7 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![G 1495,
    uu,
    ![![![ra 306, rb 430, rc 46 240 46], u, u],
      ![u, u, ![ra 542, rb 1495, rc 91 542 91]],
      ![![rc 29 83 24, rb 8, rd 8], ![ra 240, rb 430, rc 55 306 55], ![rc 8 1 1, rc 24 83 29, rc 1 8 1]]]]

def T8 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
  ![G 2773,
    uu,
    ![![![ra 473, rb 723, rc 65 377 65], u, u],
      ![u, u, ![ra 919, rb 2773, rc 137 919 137]],
      ![![rc 37 115 31, rb 9, rd 9], ![ra 377, rb 723, rc 79 473 79], ![rc 9 1 1, rc 31 115 37, rc 1 9 1]]]]

set_option maxHeartbeats 4000000 in
lemma closure : ∀ a0 a1 a2 a3 a4 : Fin 3, reach a0 a1 a2 a3 a4 = true →
    nest 5 ![a0, a1, a2, a3, a4] 1 (fun B => if reach (B 0) (B 1) (B 2) (B 3) (B 4) = true then 0 else 1) = 0 := by
  decide +kernel

-- Tabulate the successive vectors on reachable states.
def TT (k : ℕ) : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℕ :=
  [(fun _ _ _ _ _ => 1), T1, T2, T3, T4, T5, T6, T7, T8].getD k T1

set_option maxHeartbeats 4000000 in
lemma check (k : ℕ) (hk : k < 8) : ∀ a0 a1 a2 a3 a4 : Fin 3, reach a0 a1 a2 a3 a4 = true →
    nest 5 ![a0, a1, a2, a3, a4] 1 (fun B => TT k (B 0) (B 1) (B 2) (B 3) (B 4)) = TT (k+1) a0 a1 a2 a3 a4 := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
lemma base_check : ∀ a0 a1 a2 a3 a4 : Fin 3, reach a0 a1 a2 a3 a4 = true →
    nest 5 ![a0, a1, a2, a3, a4] 1 (fun B => T8 (B 0) (B 1) (B 2) (B 3) (B 4)) + 7 * T3 a0 a1 a2 a3 a4 + 35 * T5 a0 a1 a2 a3 a4 + 21 * T7 a0 a1 a2 a3 a4 = T2 a0 a1 a2 a3 a4 + 21 * T4 a0 a1 a2 a3 a4 + 35 * T6 a0 a1 a2 a3 a4 + 7 * T8 a0 a1 a2 a3 a4 := by
  decide +kernel

lemma vec_eta (A : Fin 5 → Fin 3) : A = ![A 0, A 1, A 2, A 3, A 4] := by
  ext s
  fin_cases s <;> rfl

/-- Reachable running sums. -/
def R (A : Fin 5 → Fin 3) : Prop := reach (A 0) (A 1) (A 2) (A 3) (A 4) = true

lemma R_nxt (A v : Fin 5 → Fin 3) (hA : R A) (hv : colOKo A 1 v) : R (nxt A v) := by
  have h := closure (A 0) (A 1) (A 2) (A 3) (A 4) hA
  rw [← ssum_nest, ← vec_eta A] at h
  have e := (Finset.sum_eq_zero_iff.mp h) v (Finset.mem_univ v)
  rw [if_pos hv] at e
  try dsimp only at e
  unfold R
  by_contra hc
  rw [if_neg hc] at e
  exact one_ne_zero e

lemma W_succ_R (m : ℕ) (A : Fin 5 → Fin 3) (F : (Fin 5 → Fin 3) → ℕ) (hF : ∀ B, R B → W m B = F B) (hA : R A) :
    W (m + 1) A = nest 5 A 1 F := by
  rw [W_succ, ← ssum_nest]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs with hv
  · exact hF _ (R_nxt A v hA hv)
  · rfl

lemma W_table (k : ℕ) (hk : k ≤ 8) (A : Fin 5 → Fin 3) (hA : R A) :
    W k A = TT k (A 0) (A 1) (A 2) (A 3) (A 4) := by
  induction k generalizing A with
  | zero => exact W_zero A
  | succ k ih =>
    rw [W_succ_R k A (fun B => TT k (B 0) (B 1) (B 2) (B 3) (B 4)) (ih (by omega)) hA, vec_eta A]
    exact check k (by omega) _ _ _ _ _ hA

lemma W_rec (n : ℕ) (A : Fin 5 → Fin 3) (hA : R A) :
    W (n + 9) A + 7 * W (n + 3) A + 35 * W (n + 5) A + 21 * W (n + 7) A = W (n + 2) A + 21 * W (n + 4) A + 35 * W (n + 6) A + 7 * W (n + 8) A := by
  induction n generalizing A with
  | zero =>
    simp only [Nat.zero_add]
    rw [W_succ_R 8 A (fun B => TT 8 (B 0) (B 1) (B 2) (B 3) (B 4)) (W_table _ le_rfl) hA]
    simp (disch := decide) only [fun k hk => W_table k hk A hA]
    rw [vec_eta A]
    exact base_check _ _ _ _ _ hA
  | succ n ih =>
    rw [W_succ (n + 9), W_succ (n + 3), W_succ (n + 5), W_succ (n + 7), W_succ (n + 2), W_succ (n + 4), W_succ (n + 6), W_succ (n + 8)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : colOKo A 1 v
    · simp only [if_pos hv]
      exact ih _ (R_nxt A v hA hv)
    · simp [hv]

lemma R_zero : R 0 := by
  unfold R
  decide +kernel

lemma a_rec (n : ℕ) : a (n + 9) + 7 * a (n + 3) + 35 * a (n + 5) + 21 * a (n + 7) = a (n + 2) + 21 * a (n + 4) + 35 * a (n + 6) + 7 * a (n + 8) := by
  simp only [a_eq]
  exact W_rec n 0 R_zero

lemma a_zero : a 0 = 1 := by rw [a_eq, W_zero]
lemma a_1 : a 1 = 4 := by rw [a_eq, W_table 1 (by decide) 0 R_zero]; rfl
lemma a_2 : a 2 = 16 := by rw [a_eq, W_table 2 (by decide) 0 R_zero]; rfl
lemma a_3 : a 3 = 54 := by rw [a_eq, W_table 3 (by decide) 0 R_zero]; rfl
lemma a_4 : a 4 = 149 := by rw [a_eq, W_table 4 (by decide) 0 R_zero]; rfl
lemma a_5 : a 5 = 354 := by rw [a_eq, W_table 5 (by decide) 0 R_zero]; rfl
lemma a_6 : a 6 = 757 := by rw [a_eq, W_table 6 (by decide) 0 R_zero]; rfl
lemma a_7 : a 7 = 1495 := by rw [a_eq, W_table 7 (by decide) 0 R_zero]; rfl
lemma a_8 : a 8 = 2773 := by rw [a_eq, W_table 8 (by decide) 0 R_zero]; rfl

end OMA.S_oeis_a239032

open PowerSeries OMA.S_oeis_a239032 in
theorem OMA.solution : type_of% @OMA.S_oeis_a239032.main := by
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
