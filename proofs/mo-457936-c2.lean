import OMAStatements.S_mo_457936_c2

namespace OMA.P_mo_457936_c2
section words
open DyckStep
def pk : List DyckStep → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if a = U ∧ b = D then 1 else 0) + pk (b :: l)

@[simp] lemma pk_nil : pk [] = 0 := rfl
@[simp] lemma pk_single (a) : pk [a] = 0 := rfl
lemma pk_cons2 (a b l) : pk (a :: b :: l) = (if a = U ∧ b = D then 1 else 0) + pk (b :: l) := rfl
@[simp] lemma pk_D (l) : pk (D :: l) = pk l := by cases l <;> simp [pk_cons2]
@[simp] lemma pk_UU (l) : pk (U :: U :: l) = pk (U :: l) := by simp [pk_cons2]
@[simp] lemma pk_UD (l) : pk (U :: D :: l) = 1 + pk l := by simp [pk_cons2]

lemma pk_append (a b : List DyckStep) : pk (a ++ D :: b) = pk (a ++ [D]) + pk b := by
  induction a with
  | nil => simp
  | cons x a ih =>
    cases a with
    | nil => cases x <;> simp
    | cons y a =>
      simp only [List.cons_append] at ih ⊢
      rw [pk_cons2, pk_cons2, ih]; ring

lemma pk_take_succ (M : ℕ) (l : List DyckStep) : pk (l.take (M + 2)) =
    pk (l.take (M + 1)) + if l[M]? = some U ∧ l[M+1]? = some D then 1 else 0 := by
  induction M generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp
    · simp
    · cases a <;> cases b <;> simp
  | succ M ih =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp
    · simp
    · have := ih (b :: l)
      simp only [List.take_succ_cons, List.getElem?_cons_succ] at this ⊢
      rw [pk_cons2, pk_cons2, this]; ring

lemma card_peaks_le (l : List DyckStep) (M : ℕ) :
    ((Finset.Icc 1 M).filter (fun q => l[q - 1]? = some U ∧ l[q]? = some D)).card
      = pk (l.take (M + 1)) := by
  induction M with
  | zero => cases l <;> simp
  | succ M ih =>
    rw [pk_take_succ, ← ih, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
    simp only [Nat.add_sub_cancel]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl

def W : ℕ → Finset (List DyckStep)
  | 0 => {[]}
  | m + 1 => (W m).image (List.cons U) ∪ (W m).image (List.cons D)

lemma mem_W (m : ℕ) (l) : l ∈ W m ↔ l.length = m := by
  induction m generalizing l with
  | zero => simp [W]
  | succ m ih =>
    simp only [W, Finset.mem_union, Finset.mem_image, ih]
    rcases l with _ | ⟨a, l⟩
    · simp
    · cases a <;> simp

lemma sum_W (m : ℕ) (g : List DyckStep → ℝ) :
    ∑ l ∈ W (m+1), g l = ∑ l ∈ W m, g (U :: l) + ∑ l ∈ W m, g (D :: l) := by
  rw [W, Finset.sum_union, Finset.sum_image, Finset.sum_image]
  · intro a _ b _ h; simpa using h
  · intro a _ b _ h; simpa using h
  · rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_image] at ha hb
    obtain ⟨x, _, rfl⟩ := ha
    obtain ⟨y, _, h⟩ := hb
    simp at h

lemma sum_W_take (a b : ℕ) (g : List DyckStep → ℝ) :
    ∑ l ∈ W (a + b), g (l.take a) = 2 ^ b * ∑ l ∈ W a, g l := by
  induction a generalizing g with
  | zero =>
    have : (W b).card = 2 ^ b := by
      induction b with
      | zero => rfl
      | succ b ih =>
        have := sum_W b (fun _ => 1)
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
        have h2 : ((W (b+1)).card : ℝ) = ((2 ^ (b+1) : ℕ) : ℝ) := by
          rw [this, ih]; push_cast; ring
        exact_mod_cast h2
    simp [W, this]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by ring, sum_W, sum_W]
    simp only [List.take_succ_cons]
    rw [ih (fun l => g (U :: l)), ih (fun l => g (D :: l))]; ring

lemma mgf_aux (y : ℝ) (hy : 0 < y) (m : ℕ) :
    ∑ l ∈ W m, y ^ (2 * pk l) ≤ (1 + y⁻¹) * (1 + y) ^ m ∧
    ∑ l ∈ W m, y ^ (2 * pk (U :: l)) ≤ (1 + y⁻¹) * y * (1 + y) ^ m := by
  have hi : 0 < y⁻¹ := by positivity
  have hyy : y⁻¹ * y = 1 := by field_simp
  induction m with
  | zero => simp [W]; constructor <;> nlinarith
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [sum_W]; simp only [pk_D]
      calc _ ≤ _ := add_le_add h2 h1
        _ = _ := by ring
    · rw [sum_W]; simp only [pk_UU, pk_UD, mul_add, pow_add, ← Finset.mul_sum]
      calc _ ≤ (1 + y⁻¹) * y * (1 + y) ^ m + y ^ (2 * 1) * ((1 + y⁻¹) * (1 + y) ^ m) := by gcongr
        _ = _ := by ring

/-- moment generating function of the number of peaks of a random word -/
lemma mgf (s : ℝ) (hs : |s| ≤ 1) (m : ℕ) :
    ∑ l ∈ W m, Real.exp (2 * s * ((pk l : ℝ) - m / 4)) ≤ 4 * 2 ^ m * Real.exp (m * s ^ 2 / 8) := by
  have h := (mgf_aux (Real.exp s) (Real.exp_pos s) m).1
  have e1 : ∀ l : List DyckStep, Real.exp (2 * s * ((pk l : ℝ) - m / 4)) =
      Real.exp (-(s * m / 2)) * Real.exp s ^ (2 * pk l) := by
    intro l; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  simp_rw [e1, ← Finset.mul_sum]
  have h3 : 1 + (Real.exp s)⁻¹ ≤ 4 := by
    rw [← Real.exp_neg]
    have := Real.exp_le_exp.2 (show -s ≤ 1 by linarith [neg_abs_le s])
    linarith [Real.exp_one_lt_d9]
  have h4 : 1 + Real.exp s ≤ 2 * Real.exp (s / 2 + s ^ 2 / 8) := by
    have := Real.cosh_le_exp_half_sq (s / 2)
    rw [Real.exp_add]
    have e : 1 + Real.exp s = 2 * (Real.exp (s/2) * Real.cosh (s/2)) := by
      rw [Real.cosh_eq]
      have a1 : Real.exp (s/2) * Real.exp (s/2) = Real.exp s := by rw [← Real.exp_add]; ring_nf
      have a2 : Real.exp (s/2) * Real.exp (-(s/2)) = 1 := by rw [← Real.exp_add]; simp
      linear_combination -a1 - a2
    rw [e, show s ^ 2 / 8 = (s/2)^2/2 by ring]
    gcongr
  calc _ ≤ Real.exp (-(s * m / 2)) * (4 * (2 * Real.exp (s / 2 + s ^ 2 / 8)) ^ m) := by
        gcongr
        exact h.trans (by gcongr)
    _ = 4 * 2 ^ m * (Real.exp (-(s * m / 2)) * Real.exp (s / 2 + s ^ 2 / 8) ^ m) := by
        rw [mul_pow]; ring
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring

lemma mgf_take (s : ℝ) (hs : |s| ≤ 1) (m N : ℕ) (h : m ≤ N) :
    ∑ l ∈ W N, Real.exp (2 * s * ((pk (l.take m) : ℝ) - m / 4))
      ≤ 4 * 2 ^ N * Real.exp (N * s ^ 2 / 8) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_W_take m b (fun l => Real.exp (2 * s * ((pk l : ℝ) - m / 4)))]
  calc _ ≤ 2 ^ b * (4 * 2 ^ m * Real.exp (m * s ^ 2 / 8)) := by gcongr; exact mgf s hs m
    _ = 4 * 2 ^ (m + b) * Real.exp (m * s ^ 2 / 8) := by ring
    _ ≤ _ := by gcongr
end words
section dyck
open OMA.S_mo_457936_c2

lemma card_peaks (w : DyckWord) : (peaks w).card = pk w.toList := by
  rw [peaks, card_peaks_le, List.take_of_length_le (by omega)]

lemma card_peaks_filter (w : DyckWord) (M : ℕ) :
    ((peaks w).filter (fun q => q ≤ M)).card = pk (w.toList.take (M + 1)) := by
  rw [← card_peaks_le]
  congr 1
  ext q
  simp only [peaks, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1.1, h3⟩, h2⟩
  · rintro ⟨h1, h2⟩
    have : q < w.toList.length := (List.getElem?_eq_some_iff.1 h2.2).1
    exact ⟨⟨⟨h1.1, by omega⟩, h2⟩, h1.2⟩

lemma dyck_len (w : DyckWord) : w.toList.length = 2 * w.semilength := by simp

lemma pk_add (v w : DyckWord) (hv : v ≠ 0) :
    pk (v + w).toList = pk v.toList + pk w.toList := by
  have hv' := DyckWord.toList_ne_nil.2 hv
  have e : v.toList = v.toList.dropLast ++ [DyckStep.D] := by
    rw [← DyckWord.getLast_eq_D v hv', List.dropLast_append_getLast]
  have : (v + w).toList = v.toList ++ w.toList := rfl
  rw [this, e, List.append_assoc, List.singleton_append, pk_append]

lemma pk_nest (v : DyckWord) (hv : v ≠ 0) : pk v.nest.toList = pk v.toList := by
  have hv' := DyckWord.toList_ne_nil.2 hv
  have e : v.toList = v.toList.dropLast ++ [DyckStep.D] := by
    rw [← DyckWord.getLast_eq_D v hv', List.dropLast_append_getLast]
  have e1 : v.nest.toList = [DyckStep.U] ++ v.toList ++ [DyckStep.D] := rfl
  have e2 : pk (v.toList ++ [DyckStep.D]) = pk v.toList := by
    rw [e, List.append_assoc, List.singleton_append, pk_append]; simp
  rw [e1, ← e2]
  have h3 := DyckWord.head_eq_U v hv'
  rcases h : v.toList with _ | ⟨a, l⟩
  · exact absurd h hv'
  · simp only [h, List.head_cons] at h3
    subst h3; simp

lemma filler (d k : ℕ) : ∃ v : DyckWord, v ≠ 0 ∧ v.semilength = k + 1 + d ∧ pk v.toList = k + 1 := by
  induction d with
  | zero =>
    induction k with
    | zero => exact ⟨(0 : DyckWord).nest, by simp, by simp, rfl⟩
    | succ k ih =>
      obtain ⟨v, h1, h2, h3⟩ := ih
      refine ⟨(0 : DyckWord).nest + v, ?_, ?_, ?_⟩
      · intro h
        have := congrArg DyckWord.semilength h
        simp at this
      · simp [h2]; ring
      · rw [pk_add _ _ (by simp), h3]
        have : pk (0 : DyckWord).nest.toList = 1 := rfl
        rw [this]; ring
  | succ d ih =>
    obtain ⟨v, h1, h2, h3⟩ := ih
    exact ⟨v.nest, by simp, by simp [h2]; ring, by rw [pk_nest v h1, h3]⟩

lemma card_mono (n₁ k₁ n₂ k₂ : ℕ) (h1 : 1 ≤ k₂) (h2 : k₂ ≤ n₂) :
    (D n₁ k₁).card ≤ (D (n₁ + n₂) (k₁ + k₂)).card := by
  obtain ⟨v, hv, h3, h4⟩ := filler (n₂ - k₂) (k₂ - 1)
  apply Finset.card_le_card_of_injOn
    (fun w => ⟨v + w.1, by rw [DyckWord.semilength_add, h3, w.2]; omega⟩)
  · intro w hw
    simp only [D, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, card_peaks] at hw ⊢
    rw [pk_add _ _ hv, h4, hw]; omega
  · intro a _ b _ h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext (add_left_cancel h)

lemma exists_max (n : ℕ) (hn : 4 ≤ n) : ∃ k, 4 ^ n ≤ (2 * n + 1) ^ 3 * (D n k).card := by
  by_contra! hc
  have h1 : catalan n = ∑ k ∈ Finset.range (2 * n + 1), (D n k).card := by
    rw [← DyckWord.card_dyckWord_semilength_eq_catalan, ← Finset.card_univ]
    apply Finset.card_eq_sum_card_fiberwise
    intro w _
    have : (peaks w.1).card ≤ (Finset.Icc 1 (w.1.toList.length - 1)).card :=
      Finset.card_filter_le _ _
    rw [dyck_len, w.2, Nat.card_Icc] at this
    simp only [Finset.coe_range, Set.mem_Iio]; omega
  have h2 := Nat.four_pow_lt_mul_centralBinom n hn
  rw [← succ_mul_catalan_eq_centralBinom, h1] at h2
  have h3 : (2 * n + 1) ^ 3 * ∑ k ∈ Finset.range (2 * n + 1), (D n k).card ≤ (2 * n + 1) * 4 ^ n := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ k ∈ Finset.range (2 * n + 1), 4 ^ n := Finset.sum_le_sum fun k _ => (hc k).le
      _ = _ := by simp
  set C := ∑ k ∈ Finset.range (2 * n + 1), (D n k).card
  have h4 : (2 * n + 1) ^ 2 * C ≤ 4 ^ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * n + 1 by omega)
    calc _ = (2 * n + 1) ^ 3 * C := by ring
      _ ≤ _ := h3
  have h5 : n * ((n + 1) * C) ≤ (2 * n + 1) ^ 2 * C := by
    rw [← mul_assoc]; gcongr; nlinarith
  omega

lemma up (n k m : ℕ) (hm : m ≤ 2 * n) (s : ℝ) (hs : |s| ≤ 1) (hN : 0 < (D n k).card) :
    2 * s * ∑ w ∈ D n k, ((pk (w.1.toList.take m) : ℝ) - m / 4) ≤
      (D n k).card * (Real.log (4 * 4 ^ n / (D n k).card) + n * s ^ 2 / 4) := by
  have hN' : (0 : ℝ) < (D n k).card := by exact_mod_cast hN
  set L := Real.log (4 * 4 ^ n / (D n k).card) + n * s ^ 2 / 4 with hL
  have hLe : Real.exp L = 4 * 4 ^ n / (D n k).card * Real.exp (n * s ^ 2 / 4) := by
    rw [hL, Real.exp_add, Real.exp_log (by positivity)]
  have h1 := mgf_take s hs m (2 * n) hm
  have h2 : ∑ w ∈ D n k, Real.exp (2 * s * ((pk (w.1.toList.take m) : ℝ) - m / 4)) ≤
      ∑ l ∈ W (2 * n), Real.exp (2 * s * ((pk (l.take m) : ℝ) - m / 4)) := by
    rw [← Finset.sum_image (s := D n k) (g := fun w => w.1.toList)
      (f := fun l => Real.exp (2 * s * ((pk (l.take m) : ℝ) - m / 4)))]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hl
        rw [mem_W, dyck_len, w.2]
      · intros; positivity
    · intro a _ b _ h
      exact Subtype.ext (DyckWord.ext h)
  have h3 : ∑ w ∈ D n k, Real.exp (2 * s * ((pk (w.1.toList.take m) : ℝ) - m / 4)) ≤
      (D n k).card * Real.exp L := by
    refine (h2.trans h1).trans (le_of_eq ?_)
    rw [hLe, pow_mul]; push_cast
    field_simp
    norm_num
    ring
  have h4 : ∀ w ∈ D n k, 2 * s * ((pk (w.1.toList.take m) : ℝ) - m / 4) ≤
      L - 1 + Real.exp (-L) * Real.exp (2 * s * ((pk (w.1.toList.take m) : ℝ) - m / 4)) := by
    intro w _
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (-L + 2 * s * ((pk (w.1.toList.take m) : ℝ) - m / 4))]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum h4).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h5 : Real.exp (-L) * ∑ w ∈ D n k, Real.exp (2 * s * ((pk (w.1.toList.take m) : ℝ) - m / 4))
      ≤ (D n k).card := by
    calc _ ≤ Real.exp (-L) * ((D n k).card * Real.exp L) := by gcongr
      _ = (D n k).card * (Real.exp (-L) * Real.exp L) := by ring
      _ = _ := by rw [← Real.exp_add]; simp
  linarith
end dyck
section asym
open OMA.S_mo_457936_c2 Filter Topology MeasureTheory

lemma ev_log (c : ℝ) (hc : 0 < c) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    2 + 3 * Real.log (2 * n + 1) ≤ c * n := by
  have h1 := Real.isLittleO_log_id_atTop.def (show 0 < c / 12 by positivity)
  have h2 : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h3 := h2.eventually h1
  have h4 := tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 + c) * 2 / c)
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (h3.and h4)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨a, b⟩ := h n hn
  rw [div_le_iff₀ hc] at b
  simp only [id, Real.norm_eq_abs] at a
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * n + 1 by positivity)] at a
  have := le_abs_self (Real.log (2 * n + 1))
  nlinarith

lemma log4 : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast; linarith

lemma exists_mid (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ k : ℕ,
    0 < (D n k).card ∧ 4 ^ n ≤ (2 * n + 1) ^ 3 * (D n k).card ∧
    |(k : ℝ) - n / 2| ≤ ε * n := by
  obtain ⟨n₁, h⟩ := ev_log (ε ^ 2) (by positivity)
  refine ⟨max n₁ 4, fun n hn => ?_⟩
  obtain ⟨k, hk⟩ := exists_max n (le_trans (le_max_right _ _) hn)
  have hN : 0 < (D n k).card := by
    by_contra hN
    have : (D n k).card = 0 := by omega
    rw [this] at hk
    have : 0 < 4 ^ n := by positivity
    omega
  refine ⟨k, hN, hk, ?_⟩
  have hl := h n (le_trans (le_max_left _ _) hn)
  have hN' : (0 : ℝ) < (D n k).card := by exact_mod_cast hN
  have hsum : ∑ w ∈ D n k, ((pk (w.1.toList.take (2 * n)) : ℝ) - ((2 * n : ℕ) : ℝ) / 4)
      = (D n k).card * ((k : ℝ) - n / 2) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [List.take_of_length_le (by rw [dyck_len, w.2]), ← card_peaks, (Finset.mem_filter.1 hw).2]
    push_cast; ring
  have hlog : Real.log (4 * 4 ^ n / (D n k).card) ≤ 2 + 3 * Real.log (2 * n + 1) := by
    have hk' : (4 : ℝ) ^ n ≤ (2 * n + 1) ^ 3 * (D n k).card := by exact_mod_cast hk
    calc _ ≤ Real.log (4 * (2 * n + 1) ^ 3) := by
          apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ hN']; linarith
      _ = Real.log 4 + 3 * Real.log (2 * n + 1) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ _ := by linarith [log4]
  have key : ∀ s : ℝ, |s| ≤ 1 → 2 * s * ((k : ℝ) - n / 2) ≤ ε ^ 2 * n + n * s ^ 2 / 4 := by
    intro s hs
    have := up n k (2 * n) le_rfl s hs hN
    rw [hsum] at this
    have h5 : (D n k).card * (2 * s * ((k : ℝ) - n / 2)) ≤ (D n k).card *
      (Real.log (4 * 4 ^ n / (D n k).card) + n * s ^ 2 / 4) := by linarith
    have := le_of_mul_le_mul_left h5 hN'
    linarith
  have k1 := key ε (by rw [abs_of_pos h0]; exact h1)
  have k2 := key (-ε) (by rw [abs_neg, abs_of_pos h0]; exact h1)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rw [abs_le]
  constructor
  · by_contra! hc
    linarith [mul_lt_mul_of_pos_left hc h0, mul_nonneg (sq_nonneg ε) hn0]
  · by_contra! hc
    linarith [mul_lt_mul_of_pos_left hc h0, mul_nonneg (sq_nonneg ε) hn0]

lemma low_abs (N : ℕ → ℕ → ℕ)
    (mono : ∀ n₁ k₁ n₂ k₂, 1 ≤ k₂ → k₂ ≤ n₂ → N n₁ k₁ ≤ N (n₁ + n₂) (k₁ + k₂))
    (mid : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ k : ℕ,
      0 < N n k ∧ 4 ^ n ≤ (2 * n + 1) ^ 3 * N n k ∧ |(k : ℝ) - n / 2| ≤ ε * n)
    (δ : ℝ) (hδ : 0 < δ) : ∃ η > 0, ∃ n₀ : ℕ, ∀ n k : ℕ, n₀ ≤ n →
    |(k : ℝ) - n / 2| ≤ η * n →
    0 < N n k ∧ Real.log (4 * 4 ^ n / N n k) ≤ δ * n := by
  obtain ⟨d, hd0, hd1, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧ d ≤ δ / 8 :=
    ⟨min (1 / 2) (δ / 8), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨n₁, h1⟩ := mid (d / 8) (by positivity) (by linarith)
  obtain ⟨n₂, h2⟩ := ev_log (δ / 4) (by positivity)
  obtain ⟨n₃, h3⟩ := exists_nat_ge (4 / d)
  obtain ⟨n₄, h4⟩ := exists_nat_ge (8 / δ)
  refine ⟨d / 8, by positivity, 2 * n₁ + 4 + n₂ + n₃ + n₄, fun n k hn hk => ?_⟩
  have hnr : (2 * n₁ + 4 + n₂ + n₃ + n₄ : ℝ) ≤ n := by exact_mod_cast hn
  have p1 : (0 : ℝ) ≤ n₁ := by positivity
  have p2 : (0 : ℝ) ≤ n₂ := by positivity
  have p3 : (0 : ℝ) ≤ n₃ := by positivity
  have p4 : (0 : ℝ) ≤ n₄ := by positivity
  have q3 : 4 ≤ d * n := by
    rw [div_le_iff₀ hd0] at h3
    have := mul_le_mul_of_nonneg_left (show (n₃ : ℝ) ≤ n by linarith) hd0.le
    linarith
  have q4 : 8 ≤ δ * n := by
    rw [div_le_iff₀ hδ] at h4
    have := mul_le_mul_of_nonneg_left (show (n₄ : ℝ) ≤ n by linarith) hδ.le
    linarith
  obtain ⟨b, hb⟩ : ∃ b, b = ⌈d * n⌉₊ := ⟨_, rfl⟩
  have b1 : d * n ≤ b := hb ▸ Nat.le_ceil _
  have b2 : (b : ℝ) < d * n + 1 := hb ▸ Nat.ceil_lt_add_one (by positivity)
  have b3 : (b : ℝ) + n₁ ≤ n := by
    have := mul_le_mul_of_nonneg_right hd1 (show (0 : ℝ) ≤ n by positivity)
    linarith
  have b4 : b + n₁ ≤ n := by exact_mod_cast b3
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ n by omega)
  obtain ⟨j, j1, j2, j3⟩ := h1 a (by omega)
  have hl := h2 (b + a) (by omega)
  push_cast at hk hl hnr q3 q4 b1 b2
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb0 : (0 : ℝ) ≤ b := by positivity
  rw [abs_le] at hk j3
  have e1 : d / 8 * a ≤ d * (b + a) / 8 := by
    have := mul_nonneg hd0.le hb0
    linarith
  have k1 : (j : ℝ) + 1 ≤ k := by linarith
  have k2 : (k : ℝ) ≤ j + b := by linarith
  have k1' : j + 1 ≤ k := by exact_mod_cast k1
  have k2' : k ≤ j + b := by exact_mod_cast k2
  have hm := mono a j b (k - j) (by omega) (by omega)
  rw [show j + (k - j) = k by omega, add_comm a b] at hm
  have hN : 0 < N (b + a) k := by omega
  refine ⟨hN, ?_⟩
  clear h1 h2 mono mid
  generalize N (b + a) k = M at *
  generalize N a j = N₁ at *
  have hN' : (0 : ℝ) < M := by exact_mod_cast hN
  have j2' : (4 : ℝ) ^ a ≤ (2 * a + 1) ^ 3 * N₁ := by exact_mod_cast j2
  have hm' : (N₁ : ℝ) ≤ M := by exact_mod_cast hm
  calc _ ≤ Real.log (4 * 4 ^ b * (2 * (b + a) + 1) ^ 3) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ hN', pow_add]
        calc (4 : ℝ) * (4 ^ b * 4 ^ a) ≤ 4 * (4 ^ b * ((2 * (b + a) + 1) ^ 3 * M)) := by
              gcongr
              refine j2'.trans ?_
              gcongr
              linarith
          _ = _ := by ring
    _ = Real.log 4 + b * Real.log 4 + 3 * Real.log (2 * (b + a) + 1) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, Real.log_pow]; norm_num
    _ ≤ 2 + b * 2 + 3 * Real.log (2 * (b + a) + 1) := by
        have := log4
        gcongr
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hd2 (show (0 : ℝ) ≤ b + a by positivity)
        push_cast
        linarith

lemma low (δ : ℝ) (hδ : 0 < δ) : ∃ η > 0, ∃ n₀ : ℕ, ∀ n k : ℕ, n₀ ≤ n →
    |(k : ℝ) - n / 2| ≤ η * n →
    0 < (D n k).card ∧ Real.log (4 * 4 ^ n / (D n k).card) ≤ δ * n :=
  low_abs (fun n k => (D n k).card) card_mono exists_mid δ hδ

lemma conc (ε : ℝ) (hε : 0 < ε) : ∃ η > 0, ∃ n₀ : ℕ, ∀ n k : ℕ, n₀ ≤ n →
    |(k : ℝ) - n / 2| ≤ η * n →
    0 < (D n k).card ∧ ∀ m ≤ 2 * n,
      |∑ w ∈ D n k, ((pk (w.1.toList.take m) : ℝ) - m / 4)| ≤ ε * n * (D n k).card := by
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ ε :=
    ⟨min 1 ε, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨η, hη, n₀, h⟩ := low (s ^ 2) (by positivity)
  refine ⟨η, hη, n₀, fun n k hn hk => ?_⟩
  obtain ⟨hN, hl⟩ := h n k hn hk
  refine ⟨hN, fun m hm => ?_⟩
  have hN' : (0 : ℝ) < (D n k).card := by exact_mod_cast hN
  have u1 := up n k m hm s (by rw [abs_of_pos hs0]; exact hs1) hN
  have u2 := up n k m hm (-s) (by rw [abs_neg, abs_of_pos hs0]; exact hs1) hN
  set T := ∑ w ∈ D n k, ((pk (w.1.toList.take m) : ℝ) - m / 4)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h3 : (D n k).card * (Real.log (4 * 4 ^ n / (D n k).card) + n * s ^ 2 / 4) ≤
      2 * s * (s * n * (D n k).card) := by
    have : Real.log (4 * 4 ^ n / (D n k).card) + n * s ^ 2 / 4 ≤ 2 * s * (s * n) := by
      linarith [mul_nonneg (sq_nonneg s) hn0]
    calc _ ≤ (D n k).card * (2 * s * (s * n)) := by gcongr
      _ = _ := by ring
  have h4 : s * n * (D n k).card ≤ ε * n * (D n k).card := by gcongr
  rw [neg_sq] at u2
  rw [abs_le]
  constructor
  · have : 2 * s * (-T) ≤ 2 * s * (s * n * (D n k).card) := by linarith
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  · have : 2 * s * T ≤ 2 * s * (s * n * (D n k).card) := by linarith
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
end asym
section limit
open OMA.S_mo_457936_c2 Filter Topology MeasureTheory

lemma real_set (n k : ℕ) (s : Set ℝ) [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    (μ n k).real s = ((D n k).card : ℝ)⁻¹ * (k : ℝ)⁻¹ *
      ∑ w ∈ D n k, (((peaks w.1).filter (fun q : ℕ => (q : ℝ) / (2 * (n : ℝ)) ∈ s)).card : ℝ) := by
  have : (μ n k) s = ((D n k).card : ENNReal)⁻¹ * (k : ENNReal)⁻¹ *
      ((∑ w ∈ D n k, ((peaks w.1).filter (fun q : ℕ => (q : ℝ) / (2 * (n : ℝ)) ∈ s)).card : ℕ) : ENNReal) := by
    rw [μ, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Measure.finsetSum_apply, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Measure.dirac_apply' _ hs, Set.indicator_apply]; rfl
  rw [Measure.real, this, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  push_cast; rfl

lemma total (n k : ℕ) (hN : 0 < (D n k).card) (hk : 0 < k) (s : Set ℝ)
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (h : ∀ w ∈ D n k, ∀ q ∈ peaks w.1, (q : ℝ) / (2 * (n : ℝ)) ∈ s) : (μ n k).real s = 1 := by
  rw [real_set n k s hs, Finset.sum_congr rfl (g := fun _ => (k : ℝ))]
  · have : ((D n k).card : ℝ) ≠ 0 := by positivity
    have : (k : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  · intro w hw
    rw [Finset.filter_true_of_mem (h w hw), (Finset.mem_filter.1 hw).2]

lemma prob (n k : ℕ) (hN : 0 < (D n k).card) (hk : 0 < k) : IsProbabilityMeasure (μ n k) := by
  classical
  constructor
  have h := total n k hN hk Set.univ MeasurableSet.univ (by simp)
  rw [Measure.real] at h
  exact (ENNReal.toReal_eq_one_iff _).1 h

lemma peak_range (n : ℕ) (w : {w : DyckWord // w.semilength = n}) (q : ℕ) (hq : q ∈ peaks w.1) :
    1 ≤ q ∧ q < 2 * n := by
  have h := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1)
  rw [dyck_len, w.2] at h
  omega

lemma real_mid (n k : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) :
    (μ n k).real (Set.Iic x) = ((D n k).card : ℝ)⁻¹ * (k : ℝ)⁻¹ *
      ∑ w ∈ D n k, (pk (w.1.toList.take (⌊2 * (n : ℝ) * x⌋₊ + 1)) : ℝ) := by
  classical
  rw [real_set n k _ measurableSet_Iic]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← card_peaks_filter]
  congr 2
  refine Finset.filter_congr fun q _ => ?_
  rw [Set.mem_Iic, div_le_iff₀ (by positivity), Nat.le_floor_iff (by positivity), mul_comm x]

variable (n k : ℕ → ℕ) (hn : Tendsto n atTop atTop)
  (hk : Tendsto (fun j => (k j : ℝ) / (n j : ℝ)) atTop (𝓝 (1 / 2)))

include hn hk

lemma ev_near (η : ℝ) (hη : 0 < η) : ∀ᶠ j in atTop, |(k j : ℝ) - n j / 2| ≤ η * n j := by
  filter_upwards [hn.eventually_ge_atTop 1, Metric.tendsto_nhds.1 hk η hη] with j h1 h2
  have h1' : (0 : ℝ) < n j := by exact_mod_cast h1
  rw [Real.dist_eq] at h2
  have : (k j : ℝ) - n j / 2 = ((k j : ℝ) / n j - 1 / 2) * n j := by field_simp
  rw [this, abs_mul, abs_of_pos h1']
  gcongr

lemma ev_good : ∀ᶠ j in atTop, 0 < n j ∧ 0 < k j ∧ 0 < (D (n j) (k j)).card := by
  obtain ⟨η, hη, n₀, h⟩ := conc 1 one_pos
  filter_upwards [hn.eventually_ge_atTop (max n₀ 1), ev_near n k hn hk η hη,
    ev_near n k hn hk (1/4) (by norm_num)] with j h1 h2 h3
  have h1' : (1 : ℝ) ≤ n j := by exact_mod_cast le_trans (le_max_right _ _) h1
  refine ⟨le_trans (le_max_right _ _) h1, ?_, (h _ _ (le_trans (le_max_left _ _) h1) h2).1⟩
  have := (abs_le.1 h3).1
  have : (0 : ℝ) < k j := by linarith
  exact_mod_cast this

lemma lim_mid (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    Tendsto (fun j => (μ (n j) (k j)).real (Set.Iic x)) atTop (𝓝 x) := by
  set m : ℕ → ℕ := fun j => ⌊2 * (n j : ℝ) * x⌋₊ + 1 with hm
  set e : ℕ → ℝ := fun j => (∑ w ∈ D (n j) (k j), ((pk (w.1.toList.take (m j)) : ℝ) - (m j : ℝ) / 4)) /
    ((n j : ℝ) * (D (n j) (k j)).card) with he
  have hnr : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have h2 : Tendsto e atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, n₀, h⟩ := conc (ε / 2) (by positivity)
    filter_upwards [hn.eventually_ge_atTop n₀, ev_near n k hn hk η hη, ev_good n k hn hk] with j g1 g2 g3
    obtain ⟨g3, _, g4⟩ := g3
    have g3' : (0 : ℝ) < n j := by exact_mod_cast g3
    have g4' : (0 : ℝ) < (D (n j) (k j)).card := by exact_mod_cast g4
    have hmj : m j ≤ 2 * n j := by
      have : ⌊2 * (n j : ℝ) * x⌋₊ < 2 * n j := by
        rw [Nat.floor_lt (by positivity)]; push_cast
        nlinarith
      simp only [hm]; omega
    have := (h _ _ g1 g2).2 _ hmj
    rw [Real.dist_eq, sub_zero, he, abs_div, abs_of_pos (show 0 < (n j : ℝ) * (D (n j) (k j)).card by positivity),
      div_lt_iff₀ (by positivity)]
    have : 0 < ε * ((n j : ℝ) * (D (n j) (k j)).card) := by positivity
    linarith
  have h3 : Tendsto (fun j => (m j : ℝ) / (4 * n j)) atTop (𝓝 (x / 2)) := by
    have a1 : Tendsto (fun j => x / 2 + (1 / 4) * (n j : ℝ)⁻¹) atTop (𝓝 (x / 2 + (1 / 4) * 0)) :=
      tendsto_const_nhds.add (hnr.inv_tendsto_atTop.const_mul _)
    rw [mul_zero, add_zero] at a1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a1 ?_ ?_
    · filter_upwards [hn.eventually_gt_atTop 0] with j hj
      have hj' : (0 : ℝ) < n j := by exact_mod_cast hj
      rw [le_div_iff₀ (by positivity)]
      have := (Nat.lt_floor_add_one (2 * (n j : ℝ) * x)).le
      simp only [hm]; push_cast; linarith
    · filter_upwards [hn.eventually_gt_atTop 0] with j hj
      have hj' : (0 : ℝ) < n j := by exact_mod_cast hj
      rw [div_le_iff₀ (by positivity)]
      have := Nat.floor_le (show 0 ≤ 2 * (n j : ℝ) * x by positivity)
      have e : (x / 2 + 1 / 4 * (n j : ℝ)⁻¹) * (4 * n j) = 2 * n j * x + 1 := by field_simp; ring
      rw [e]
      simp only [hm]; push_cast; linarith
  have h4 := (h2.add h3).mul (hk.inv₀ (by norm_num))
  have h5 : (0 + x / 2) * (1 / 2 : ℝ)⁻¹ = x := by ring
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [ev_good n k hn hk] with j g
  obtain ⟨g1, g2, g3⟩ := g
  have g1' : (n j : ℝ) ≠ 0 := by positivity
  have g2' : (k j : ℝ) ≠ 0 := by positivity
  have g3' : ((D (n j) (k j)).card : ℝ) ≠ 0 := by positivity
  rw [real_mid _ _ g1 x h0, he]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  change _ = _ * ∑ w ∈ D (n j) (k j), (pk (w.1.toList.take (m j)) : ℝ)
  field_simp
  ring

lemma lim_all (x : ℝ) :
    Tendsto (fun j => (μ (n j) (k j)).real (Set.Iic x)) atTop (𝓝 (max 0 (min x 1))) := by
  classical
  rcases lt_or_ge x 0 with h | h
  · rw [max_eq_left (by rw [min_le_iff]; left; exact h.le)]
    refine tendsto_const_nhds.congr fun j => ?_
    rw [real_set _ _ _ measurableSet_Iic, Finset.sum_eq_zero, mul_zero]
    intro w _
    rw [Finset.filter_false_of_mem]; · simp
    intro q _ hq
    have : (0 : ℝ) ≤ (q : ℝ) / (2 * n j) := by positivity
    rw [Set.mem_Iic] at hq; linarith
  rcases lt_or_ge x 1 with h1 | h1
  · rw [min_eq_left h1.le, max_eq_right h]; exact lim_mid n k hn hk x h h1
  · rw [min_eq_right h1, max_eq_right zero_le_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ev_good n k hn hk] with j g
    refine (total _ _ g.2.2 g.2.1 _ measurableSet_Iic fun w _ q hq => ?_).symm
    have := (peak_range _ w q hq).2
    have h2 : (q : ℝ) ≤ 2 * n j := by exact_mod_cast this.le
    have h3 : (0 : ℝ) < n j := by exact_mod_cast g.1
    rw [Set.mem_Iic]
    exact ((div_le_one (by positivity)).2 h2).trans h1

omit hn hk in
lemma unif_Iic (x : ℝ) : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (Set.Iic x) = max 0 (min x 1) := by
  rw [measureReal_restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioc_inter_Iic,
    Real.volume_real_Ioc, sub_zero, max_comm, min_comm]

omit hn hk in
lemma real_Ioc (ν : Measure ℝ) [IsFiniteMeasure ν] (a b : ℝ) :
    ν.real (Set.Ioc a b) = max 0 (ν.real (Set.Iic b) - ν.real (Set.Iic a)) := by
  rcases le_total a b with h | h
  · rw [← Set.Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.2 h) measurableSet_Iic,
      max_eq_right]
    exact sub_nonneg.2 (measureReal_mono (Set.Iic_subset_Iic.2 h))
  · rw [Set.Ioc_eq_empty (not_lt.2 h), max_eq_left]; · simp
    exact sub_nonpos.2 (measureReal_mono (Set.Iic_subset_Iic.2 h))

theorem final (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun j => ∫ x, f x ∂(μ (n j) (k j))) atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  classical
  have hex : ∀ j, ∃ p : ProbabilityMeasure ℝ, IsProbabilityMeasure (μ (n j) (k j)) →
      (p : Measure ℝ) = μ (n j) (k j) := by
    intro j
    by_cases h : IsProbabilityMeasure (μ (n j) (k j))
    · exact ⟨⟨_, h⟩, fun _ => rfl⟩
    · exact ⟨⟨Measure.dirac 0, inferInstance⟩, fun h' => absurd h' h⟩
  choose P hP' using hex
  have hP : ∀ᶠ j in atTop, (P j : Measure ℝ) = μ (n j) (k j) := by
    filter_upwards [ev_good n k hn hk] with j g
    exact hP' j (prob _ _ g.2.2 g.2.1)
  have hu : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  let U : ProbabilityMeasure ℝ := ⟨volume.restrict (Set.Ioc (0 : ℝ) 1), hu⟩
  have key : Tendsto P atTop (𝓝 U) := by
    apply IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
      (S := {s | ∃ a b : ℝ, s = Set.Ioc a b})
    · rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _
      exact ⟨_, _, Set.Ioc_inter_Ioc⟩
    · rintro _ ⟨a, b, rfl⟩; exact measurableSet_Ioc
    · intro u hu x hx
      obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hu x hx
      refine ⟨_, ⟨x - ε / 2, x + ε / 2, rfl⟩, Ioc_mem_nhds (by linarith) (by linarith), ?_⟩
      intro y hy
      apply h
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    · rintro _ ⟨a, b, rfl⟩
      rw [← NNReal.tendsto_coe]
      change Tendsto (fun j => (P j : Measure ℝ).real (Set.Ioc a b)) atTop
        (𝓝 ((volume.restrict (Set.Ioc (0 : ℝ) 1)).real (Set.Ioc a b)))
      rw [real_Ioc, unif_Iic, unif_Iic]
      have := (tendsto_const_nhds (x := (0 : ℝ))).max ((lim_all n k hn hk b).sub (lim_all n k hn hk a))
      refine this.congr' ?_
      filter_upwards [hP] with j hj
      rw [real_Ioc, hj]
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 key) f
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine h2.congr' ?_
  filter_upwards [hP] with j hj
  rw [hj]
end limit
end OMA.P_mo_457936_c2

theorem OMA.solution : type_of% @OMA.S_mo_457936_c2.main := by
  intro n k hn hk f
  exact OMA.P_mo_457936_c2.final n k hn hk f
