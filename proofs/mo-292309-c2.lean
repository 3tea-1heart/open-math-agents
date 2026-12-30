import OMAStatements.S_mo_292309_c2

namespace OMA.P_mo_292309_c2
open Matrix

variable {n : ℕ}

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

open ComplexOrder in
lemma cs (P Q : M n) :
    (P * Q).trace.re ≤ ((P * Pᴴ).trace.re + (Qᴴ * Q).trace.re) / 2 := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self (Pᴴ - Q)).trace_nonneg
  have h1 := (Complex.le_def.1 h).1
  have e : (Qᴴ * Pᴴ).trace.re = (P * Q).trace.re := by
    rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose]; simp
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Complex.zero_re] at h1
  linarith

/-- product of a word -/
def wp (X : Bool → M n) (w : List Bool) : M n := (w.map X).prod

/-- excess of a word -/
noncomputable def ex (X : Bool → M n) (k : ℕ) (w : List Bool) : ℝ :=
  (wp X w).trace.re - (w.map fun c => (X c ^ (2 * k)).trace.re / (2 * k)).sum

lemma wp_append (X : Bool → M n) (u v : List Bool) : wp X (u ++ v) = wp X u * wp X v := by
  simp [wp]

lemma wp_reverse (X : Bool → M n) (hX : ∀ c, (X c)ᴴ = X c) (u : List Bool) :
    wp X u.reverse = (wp X u)ᴴ := by
  induction u with
  | nil => simp [wp]
  | cons a t ih =>
    rw [List.reverse_cons, wp_append, ih]
    simp [wp, Matrix.conjTranspose_mul, hX]

lemma ex_comm (X : Bool → M n) (k : ℕ) (u v : List Bool) : ex X k (u ++ v) = ex X k (v ++ u) := by
  unfold ex
  rw [wp_append, wp_append, Matrix.trace_mul_comm]
  simp [add_comm]

lemma ex_cs (X : Bool → M n) (hX : ∀ c, (X c)ᴴ = X c) (k : ℕ) (u v : List Bool) :
    ex X k (u ++ v) ≤ (ex X k (u ++ u.reverse) + ex X k (v.reverse ++ v)) / 2 := by
  unfold ex
  have := cs (wp X u) (wp X v)
  simp only [wp_append, wp_reverse X hX, List.map_append, List.sum_append, List.map_reverse,
    List.sum_reverse]
  linarith

lemma ex_const (X : Bool → M n) (k : ℕ) (hk : 0 < k) (c : Bool) :
    ex X k (List.replicate (2 * k) c) = 0 := by
  have : (k : ℝ) ≠ 0 := by positivity
  simp [ex, wp]
  field_simp
  simp

lemma ex_nonpos (X : Bool → M n) (hX : ∀ c, (X c)ᴴ = X c) (k : ℕ) (hk : 0 < k)
    (w : List Bool) (hw : w.length = 2 * k) : ex X k w ≤ 0 := by
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image {l : List Bool | l.length = 2 * k} (ex X k)
    (List.finite_length_eq Bool (2 * k)) ⟨w, hw⟩
  simp only [Set.mem_ofPred_eq] at hm hmax
  have key : ∀ u v : List Bool, u.length = k → v.length = k → ex X k (u ++ v) = ex X k m →
      ex X k (u ++ u.reverse) = ex X k m := by
    intro u v hu hv h
    have h1 := ex_cs X hX k u v
    have h2 := hmax (u ++ u.reverse) (by simp; omega)
    have h3 := hmax (v.reverse ++ v) (by simp; omega)
    linarith
  obtain ⟨c, t, rfl⟩ : ∃ c t, m = c :: t := by
    cases m with
    | nil => simp at hm; omega
    | cons c t => exact ⟨c, t, rfl⟩
  have run : ∀ j, j + 1 ≤ k → ∃ s, (List.replicate (j + 1) c ++ s).length = 2 * k ∧
      ex X k (List.replicate (j + 1) c ++ s) = ex X k (c :: t) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨t, by simpa using hm, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨s, hs, he⟩ := ih (by omega)
      simp only [List.length_append, List.length_replicate] at hs
      set a := s.take (k - (j + 1)) with ha
      have hal : a.length = k - (j + 1) := by simp [ha]; omega
      have h1 := key (List.replicate (j + 1) c ++ a) (s.drop (k - (j + 1)))
        (by simp [hal]; omega) (by simp; omega)
        (by rw [List.append_assoc, ha, List.take_append_drop]; exact he)
      refine ⟨List.replicate j c ++ (a ++ a.reverse), by simp [hal]; omega, ?_⟩
      rw [← h1, List.reverse_append, List.reverse_replicate, ← List.append_assoc
        (List.replicate (j + 1) c ++ a), ex_comm X k _ (List.replicate (j + 1) c)]
      congr 1
      simp only [← List.append_assoc, ← List.replicate_add]
      congr 3
      omega
  obtain ⟨s, hs, he⟩ := run (k - 1) (by omega)
  rw [Nat.sub_add_cancel hk] at hs he
  have h1 := key _ s (by simp) (by simp at hs; omega) he
  rw [List.reverse_replicate, ← List.replicate_add, ← two_mul, ex_const X k hk] at h1
  rw [h1]
  exact hmax w hw

lemma bound (A B : M n) (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) (hk : 0 < k) :
    ((A * B) ^ k).trace.re ≤ (A ^ (2 * k)).trace.re / 2 + (B ^ (2 * k)).trace.re / 2 := by
  let X : Bool → M n := fun c => if c then A else B
  have hX : ∀ c, (X c)ᴴ = X c := by
    intro c; cases c
    · exact hB
    · exact hA
  have h := ex_nonpos X hX k hk (List.replicate k [true, false]).flatten (by simp; omega)
  have h1 : wp X (List.replicate k [true, false]).flatten = (A * B) ^ k := by
    simp [wp, List.map_flatten, List.prod_flatten, X]
  have h2 : ((List.replicate k [true, false]).flatten.map
      fun c => (X c ^ (2 * k)).trace.re / (2 * k)).sum =
      (A ^ (2 * k)).trace.re / 2 + (B ^ (2 * k)).trace.re / 2 := by
    have : (k : ℝ) ≠ 0 := by positivity
    simp [List.map_flatten, List.sum_flatten, X]
    field_simp
  unfold ex at h
  rw [h1, h2] at h
  linarith

lemma cfc_half (A : M n) (hA : A.IsHermitian) (k : ℕ) :
    (cfc (fun x : ℝ => x ^ (2 * k) / 2) A).trace.re = (A ^ (2 * k)).trace.re / 2 := by
  have hA' : IsSelfAdjoint A := hA
  have : cfc (fun x : ℝ => x ^ (2 * k) / 2) A = (2⁻¹ : ℝ) • A ^ (2 * k) := by
    rw [← cfc_pow_id (R := ℝ) A (2 * k), ← cfc_smul (2⁻¹ : ℝ) (fun x : ℝ => x ^ (2 * k)) A]
    congr 1; funext x; simp; ring
  rw [this, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; ring

end OMA.P_mo_292309_c2

open OMA.S_mo_292309_c2 OMA.P_mo_292309_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_292309_c2.main := by
  intro n k hn hk
  refine ⟨?_, ?_⟩
  · intro A B hA hB
    rw [cfc_half A hA, cfc_half B hB]
    exact bound A B hA hB k hk
  · intro f hf x
    have hs : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) x).IsHermitian :=
      IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all x)
    have h := hf _ _ hs hs
    have tr : ∀ y : ℝ, (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) y).trace.re = n * y := by
      intro y
      rw [Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Matrix.trace_one]
      simp [mul_comm]
    rw [cfc_algebraMap, ← map_mul, ← map_pow, tr, tr] at h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : (x * x) ^ k ≤ f x + f x := by
      refine le_of_mul_le_mul_left ?_ hn'
      linarith
    have h4 : x ^ (2 * k) = (x * x) ^ k := by rw [pow_mul, sq]
    show x ^ (2 * k) / 2 ≤ f x
    rw [h4]; linarith
