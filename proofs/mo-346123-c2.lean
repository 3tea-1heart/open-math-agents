import OMAStatements.S_mo_346123_c2

namespace OMA.P_mo_346123_c2
open Finset Matrix

lemma chain_card (s : ℕ → ℕ) (hs : ∀ i j, i ≤ j → s i ∣ s j) (T : Finset ℕ) :
    ∏ i ∈ range T.card, s i ∣ ∏ i ∈ T, s i := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T ha ih =>
    have hn : a ∉ T := fun h => lt_irrefl _ (ha a h)
    rw [card_insert_of_notMem hn, prod_range_succ, prod_insert hn, mul_comm]
    apply mul_dvd_mul _ ih
    apply hs
    have : T ⊆ range a := fun x hx => mem_range.2 (ha x hx)
    simpa using card_le_card this

lemma minor_dvd {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : ι → κ → ℤ) (w : κ → ℤ)
    (Q : κ → ι → ℤ) (c : ℤ) (h : ∀ f : ι → κ, Function.Injective f → c ∣ ∏ i, w (f i)) :
    c ∣ (Matrix.of fun i j => ∑ l, P i l * w l * Q l j).det := by
  have h1 : (Matrix.of fun i j => ∑ l, P i l * w l * Q l j) =
      fun i => ∑ l, (P i l * w l) • Q l := by
    ext i j
    simp [Finset.sum_apply]
  have h2 : (Matrix.of fun i j => ∑ l, P i l * w l * Q l j).det =
      ∑ f : ι → κ, (∏ i, (P i (f i) * w (f i))) * Matrix.det (fun i => Q (f i)) := by
    rw [h1]
    change (Matrix.detRowAlternating (R := ℤ) (n := ι)).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [MultilinearMap.map_smul_univ]
    rfl
  rw [h2]
  apply Finset.dvd_sum
  intro f _
  by_cases hf : Function.Injective f
  · rw [Finset.prod_mul_distrib]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (h f hf) _) _
  · have : Matrix.det (fun i => Q (f i)) = 0 := by
      rw [Function.Injective] at hf
      push Not at hf
      obtain ⟨a, b, hab, hne⟩ := hf
      exact Matrix.det_zero_of_row_eq hne (by simp [hab])
    rw [this]; simp

/-- extension of a finite chain by `n` -/
def ext (m n : ℕ) (s : Fin m → ℕ) (i : ℕ) : ℕ := if h : i < m then s ⟨i, h⟩ else n

lemma ext_chain {m n : ℕ} {s : Fin m → ℕ} (hn : ∀ i, s i ∣ n) (hs : ∀ i j, i ≤ j → s i ∣ s j) :
    ∀ i j, i ≤ j → ext m n s i ∣ ext m n s j := by
  intro i j hij
  unfold ext
  split_ifs with h1 h2 h2
  · exact hs _ _ hij
  · exact hn _
  · omega
  · exact dvd_rfl

lemma ext_prod {m n : ℕ} (s : Fin m → ℕ) {k : ℕ} (hk : k ≤ m) :
    ∏ i ∈ range k, ext m n s i = ∏ i with i.val < k, s i := by
  have h1 : range k = (range m).filter (· < k) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [h1, prod_filter, prod_filter, Finset.prod_range]
  apply prod_congr rfl
  intro i _
  simp [ext]

lemma ext_prod_all {m n : ℕ} (s : Fin m → ℕ) :
    ∏ i ∈ range m, ext m n s i = ∏ i, s i := by
  rw [ext_prod s le_rfl]
  simp

lemma nec1 {m n : ℕ} (s e : Fin m → ℕ) (hn : ∀ i, s i ∣ n) (hs : ∀ i j, i ≤ j → s i ∣ s j)
    (A P Q E : Matrix (Fin m) (Fin m) ℤ) (hA : ∀ i j, i < j → A i j = 0) (hd : ∀ i, A i i = e i)
    (h : ∀ i j, A i j = ∑ l, P i l * s l * Q l j - n * E i j) (I : Finset (Fin m)) :
    (∏ i with i.val < I.card, s i) ∣ ∏ i ∈ I, e i := by
  have hdet : (A.submatrix (fun i : I => (i : Fin m)) (fun i : I => (i : Fin m))).det
      = ((∏ i ∈ I, e i : ℕ) : ℤ) := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp only [submatrix_apply, hd]
      push_cast
      exact Finset.prod_coe_sort I (fun i => (e i : ℤ))
    · intro i j hij
      exact hA _ _ (by simpa using hij)
  have key := minor_dvd (ι := I) (κ := Fin m ⊕ Fin m)
    (fun i => Sum.elim (fun l => P i l) (fun l => - E i l))
    (Sum.elim (fun l => (s l : ℤ)) (fun _ => (n : ℤ)))
    (fun l j => Sum.elim (fun l => Q l j) (fun l => if l = (j : Fin m) then 1 else 0) l)
    ((∏ i with i.val < I.card, s i : ℕ) : ℤ) (by
      intro f hf
      let g : Fin m ⊕ Fin m → ℕ := Sum.elim (fun l => l.val) (fun l => m + l.val)
      have hg : Function.Injective g := by
        rintro (a | a) (b | b) hab <;> simp [g] at hab ⊢ <;> omega
      have hw : ∀ x, (Sum.elim (fun l => (s l : ℤ)) (fun _ => (n : ℤ)) x) = (ext m n s (g x) : ℤ) := by
        rintro (a | a) <;> simp [g, ext]
      simp only [hw]
      rw [← Nat.cast_prod]
      apply Int.natCast_dvd_natCast.2
      have hc := chain_card _ (ext_chain hn hs) (univ.image (fun i => g (f i)))
      rw [Finset.card_image_of_injective _ (show Function.Injective (fun i => g (f i)) from hg.comp hf), Finset.prod_image (fun a _ b _ hab => hf (hg hab))] at hc
      rw [Finset.card_univ, Fintype.card_coe] at hc
      rwa [ext_prod s (by simpa using card_le_univ I)] at hc)
  have hM : (Matrix.of fun (i j : I) => ∑ l, (fun i : I => Sum.elim (fun l => P i l) (fun l => - E i l)) i l *
      (Sum.elim (fun l => (s l : ℤ)) (fun _ => (n : ℤ))) l *
      (fun l (j : I) => Sum.elim (fun l => Q l j) (fun l => if l = (j : Fin m) then 1 else 0) l) l j)
      = A.submatrix (fun i : I => (i : Fin m)) (fun i : I => (i : Fin m)) := by
    ext i j
    simp [h, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm]
  rw [hM, hdet] at key
  exact_mod_cast key

lemma det_congr {m n : ℕ} (s : Fin (m + 1) → ℕ) (hn : ∀ i, s i ∣ n)
    (hs : ∀ i j, i ≤ j → s i ∣ s j) (E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :
    (((∏ i : Fin m, s i.castSucc) * n : ℕ) : ℤ) ∣
      (Matrix.of fun i j => (Matrix.diagonal (fun i => (s i : ℤ))) i j + n * E i j).det - ((∏ i, s i : ℕ) : ℤ) := by
  have h1 : (Matrix.of fun i j => (Matrix.diagonal (fun i => (s i : ℤ))) i j + n * E i j) =
      (fun i => (Matrix.diagonal (fun i => (s i : ℤ))) i) + (fun i => (n : ℤ) • E i) := by
    ext i j; simp
  have h2 : (Matrix.of fun i j => (Matrix.diagonal (fun i => (s i : ℤ))) i j + n * E i j).det =
      ∑ T : Finset (Fin (m+1)), (∏ i, (if i ∈ T then (s i : ℤ) else n)) *
        Matrix.det (fun i => if i ∈ T then (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) i else E i) := by
    rw [h1]
    change (Matrix.detRowAlternating (R := ℤ) (n := Fin (m+1))).toMultilinearMap _ = _
    rw [MultilinearMap.map_add_univ]
    apply Finset.sum_congr rfl
    intro T _
    have : T.piecewise (fun i => (Matrix.diagonal (fun i => (s i : ℤ))) i) (fun i => (n : ℤ) • E i) =
        fun i => (if i ∈ T then (s i : ℤ) else n) • (if i ∈ T then (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) i else E i) := by
      ext i j
      by_cases hi : i ∈ T
      · simp [hi, Matrix.diagonal_apply, Matrix.one_apply]
      · simp [hi]
    rw [this, MultilinearMap.map_smul_univ]
    rfl
  rw [h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ univ)]
  have h3 : Matrix.det (fun i => if i ∈ (univ : Finset (Fin (m+1))) then (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) i else E i) = 1 := by
    have : (fun i => if i ∈ (univ : Finset (Fin (m+1))) then (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) i else E i) = (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) := by
      funext i; exact if_pos (mem_univ i)
    exact (congrArg Matrix.det this).trans det_one
  rw [h3]
  simp only [mem_univ, if_true, mul_one]
  push_cast
  rw [add_sub_cancel_left]
  apply Finset.dvd_sum
  intro T hT
  apply Dvd.dvd.mul_right
  have hT' : T ≠ univ := (Finset.mem_erase.1 hT).1
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ T := by
    by_contra hcon
    push Not at hcon
    exact hT' (Finset.eq_univ_iff_forall.2 hcon)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), if_neg hi0, mul_comm]
  apply mul_dvd_mul_left
  have h4 : (∏ i ∈ univ.erase i0, (s i : ℤ)) ∣ ∏ i ∈ univ.erase i0, (if i ∈ T then (s i : ℤ) else n) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    split_ifs
    · exact dvd_rfl
    · exact_mod_cast hn i
  refine dvd_trans ?_ h4
  have hc := chain_card _ (ext_chain hn hs) ((univ.erase i0).map Fin.valEmbedding)
  rw [Finset.card_map, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.prod_map, Nat.add_sub_cancel, Finset.prod_range] at hc
  have h5 : ∀ i : Fin m, ext (m+1) n s i = s i.castSucc := by
    intro i
    have : (i : ℕ) < m + 1 := by omega
    simp only [ext, this, dif_pos]; rfl
  have h6 : ∀ i : Fin (m+1), ext (m+1) n s (Fin.valEmbedding i) = s i := by
    intro i
    have := i.isLt
    simp only [Fin.valEmbedding_apply, ext, this, dif_pos]
  simp only [h5, h6] at hc
  exact_mod_cast hc

end OMA.P_mo_346123_c2

namespace OMA.P_mo_346123_c2
open Finset Matrix

lemma reduce_row {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (d : Fin m → ℤ) (hd : ∀ i, 0 < d i)
    (hB : ∀ i j, i < j → B i j = 0) (hBd : ∀ i, B i i = d i) (x : Fin m → ℤ) :
    ∃ c : Fin m → ℤ, ∀ j, 0 ≤ (x + c ᵥ* B) j ∧ (x + c ᵥ* B) j < d j := by
  have key : ∀ k ≤ m, ∃ c : Fin m → ℤ, ∀ j : Fin m, m - k ≤ j.val →
      0 ≤ (x + c ᵥ* B) j ∧ (x + c ᵥ* B) j < d j := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, fun j hj => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc⟩ := ih (by omega)
      let a : Fin m := ⟨m - (k + 1), by omega⟩
      let q := (x + c ᵥ* B) a / d a
      refine ⟨c + Pi.single a (-q), fun j hj => ?_⟩
      have e : (x + (c + Pi.single a (-q)) ᵥ* B) j = (x + c ᵥ* B) j - q * B a j := by
        rw [Matrix.add_vecMul]
        simp [Matrix.single_vecMul]
        ring
      rw [e]
      by_cases hja : j = a
      · subst hja
        rw [hBd]
        have h1 := Int.emod_nonneg ((x + c ᵥ* B) a) (hd a).ne'
        have h2 := Int.emod_lt_of_pos ((x + c ᵥ* B) a) (hd a)
        have h3 := Int.emod_def ((x + c ᵥ* B) a) (d a)
        have h4 : q * d a = d a * ((x + c ᵥ* B) a / d a) := mul_comm _ _
        rw [h4, ← h3]
        exact ⟨h1, h2⟩
      · have hlt : a < j := by
          rw [Fin.lt_def]
          have : j.val ≠ a.val := fun h => hja (Fin.ext h)
          simp only [a] at this ⊢
          omega
        rw [hB _ _ hlt, mul_zero, sub_zero]
        apply hc
        rw [Fin.lt_def] at hlt
        simp only [a] at hlt
        omega
  obtain ⟨c, hc⟩ := key m le_rfl
  exact ⟨c, fun j => hc j (by omega)⟩

/-- the bordered diagonal matrix with interlacing invariants -/
lemma border {m : ℕ} (s s' y r t : ℕ → ℤ) (h1 : ∀ i < m, s' i = t i * s i)
    (h2 : ∀ i < m, s (i + 1) = r i * s' i) (y0 : y 0 = s 0) (hy : ∀ i < m, y (i + 1) = y i * r i) :
    ∃ L V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsUnit L.det ∧ IsUnit V.det ∧
      (Matrix.of fun i j : Fin (m + 1) => if i.val = m then y j else if i = j then s' i else 0) * V =
        L * Matrix.diagonal (fun i : Fin (m + 1) => s i) := by
  refine ⟨Matrix.of fun i j : Fin (m + 1) => if i.val = m then (if j.val = 0 then 1 else 0)
      else if i.val = j.val then t i else if i.val + 1 = j.val then -1 else 0,
    Matrix.of fun i j : Fin (m + 1) => if i.val = j.val then 1 else if i.val + 1 = j.val then - r i else 0,
    ?_, ?_, ?_⟩
  · rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero (by intro i _; simp)]
    rw [Matrix.det_of_isLowerTriangular]
    · simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc,
        Fin.succAbove_zero, Fin.val_succ, Fin.val_last, Fin.val_zero, if_true]
      have : ∀ i : Fin m, (if i.val = m then (if i.val + 1 = 0 then (1 : ℤ) else 0)
          else if i.val = i.val + 1 then t i else -1) = -1 := by
        intro i
        have := i.isLt
        rw [if_neg (by omega), if_neg (by omega)]
      rw [Finset.prod_congr rfl (fun i _ => this i)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_zero, mul_one]
      exact (isUnit_neg_one.pow _).mul (isUnit_neg_one.pow _)
    · intro i j hij
      have hij' : i.val < j.val := by simpa using hij
      have := i.isLt
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_last, Fin.val_castSucc,
        Fin.succAbove_zero, Fin.val_succ]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hij
      have hij' : j.val < i.val := by simpa using hij
      simp only [Matrix.of_apply]
      rw [if_neg (by omega), if_neg (by omega)]
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [Finset.sum_eq_single 0]
      · simp only [Matrix.of_apply, Fin.val_zero, if_true, mul_one, y0]
        have := i.isLt
        by_cases him : i.val = m
        · simp [him]
        · by_cases hi0 : i = 0
          · subst hi0
            simp only [Fin.val_zero] at him ⊢
            simp [him, h1 0 (by omega)]
          · have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            simp [him, hi0]
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · have hj := j'.isLt
      have hV : ∀ k : Fin (m+1), (Matrix.of fun i j : Fin (m + 1) => if i.val = j.val then (1:ℤ) else if i.val + 1 = j.val then - r i else 0) k j'.succ
          = (if k = j'.succ then 1 else 0) + (if k = j'.castSucc then - r j' else 0) := by
        intro k
        simp only [Matrix.of_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> first | omega | simp_all
      simp only [hV, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      simp only [Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      have hi := i.isLt
      by_cases him : i.val = m
      · simp only [him, if_true]
        rw [hy _ hj, if_neg (by omega)]; ring
      · simp only [him, if_false]
        by_cases h3 : i.val = j'.val + 1
        · rw [if_pos h3, if_neg (by omega), if_pos h3, h3, h1 _ (by omega)]; ring
        · by_cases h4 : i.val = j'.val
          · rw [if_neg h3, if_pos h4, if_neg h3, if_pos (by omega), h4, h2 _ hj]; ring
          · rw [if_neg h3, if_neg h4, if_neg h3, if_neg (by omega)]; ring

lemma suff : ∀ (m : ℕ) (d s : ℕ → ℕ), (∀ i < m, 0 < d i) → (∀ i < m, 0 < s i) →
    (∀ i, i + 1 < m → s i ∣ s (i + 1)) →
    (∀ I ⊆ range m, ∏ i ∈ range I.card, s i ∣ ∏ i ∈ I, d i) →
    ∏ i ∈ range m, s i = ∏ i ∈ range m, d i →
    ∃ A P Q : Matrix (Fin m) (Fin m) ℤ, (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = d i) ∧
      (∀ i j, j < i → 0 ≤ A i j ∧ A i j < d j) ∧ IsUnit P.det ∧ IsUnit Q.det ∧
      A * Q = P * Matrix.diagonal (fun i : Fin m => (s i : ℤ)) := by
  intro m
  induction m with
  | zero =>
    intro d s _ _ _ _ _
    exact ⟨1, 1, 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp, by simp,
      by ext i; exact i.elim0⟩
  | succ m ih =>
    intro d s hd hs hch hI hprod
    set D := d m with hD
    have hDpos : 0 < D := hd m (by omega)
    have gpos : ∀ k, 0 < Nat.gcd (s k) D := fun k => Nat.gcd_pos_of_pos_right _ hDpos
    let s' : ℕ → ℕ := fun k => s (k + 1) * Nat.gcd (s k) D / Nat.gcd (s (k + 1)) D
    have hs' : ∀ k, s' k * Nat.gcd (s (k + 1)) D = s (k + 1) * Nat.gcd (s k) D := fun k =>
      Nat.div_mul_cancel (Dvd.dvd.mul_right (Nat.gcd_dvd_left _ _) _)
    have hs'1 : ∀ k < m, s k ∣ s' k := by
      intro k hk
      apply Nat.dvd_of_mul_dvd_mul_right (gpos (k + 1))
      rw [hs', ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      apply Nat.dvd_gcd
      · exact (Nat.gcd_dvd_left _ _).trans (by rw [mul_comm])
      · exact (Nat.gcd_dvd_right _ _).trans (Nat.mul_dvd_mul_right (hch k (by omega)) _)
    have hs'2 : ∀ k < m, s' k ∣ s (k + 1) := by
      intro k hk
      apply Nat.dvd_of_mul_dvd_mul_right (gpos (k + 1))
      rw [hs']
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_gcd_of_dvd_left _ (hch k (by omega)))
    have hs'pos : ∀ k < m, 0 < s' k := fun k hk =>
      Nat.pos_of_dvd_of_pos (hs'2 k hk) (hs _ (by omega))
    have hs0 : s 0 ∣ D := by
      have := hI {m} (by simp)
      simpa using this
    have tele : ∀ k ≤ m, (∏ i ∈ range k, s' i) * Nat.gcd (s k) D = ∏ i ∈ range (k + 1), s i := by
      intro k
      induction k with
      | zero => intro _; simp [Nat.gcd_eq_left hs0]
      | succ k ihk =>
        intro hk
        rw [prod_range_succ, mul_assoc, hs', prod_range_succ _ (k + 1), ← ihk (by omega)]
        ring
    have hDs : D ∣ s m := by
      have h := hI (range m) (by simp)
      rw [card_range] at h
      obtain ⟨c, hc⟩ := h
      rw [prod_range_succ, prod_range_succ, hc] at hprod
      have hpos : 0 < ∏ i ∈ range m, s i := prod_pos (fun i hi => hs i (by simp at hi; omega))
      refine ⟨c, Nat.eq_of_mul_eq_mul_left hpos ?_⟩
      rw [hprod]; ring
    have hprod' : (∏ i ∈ range m, s' i) * D = ∏ i ∈ range (m + 1), s i := by
      have := tele m le_rfl
      rwa [Nat.gcd_eq_right hDs] at this
    obtain ⟨A', P', Q', hA1, hA2, hA3, hP', hQ', hAQ⟩ := ih d s' (fun i hi => hd i (by omega)) hs'pos
      (fun i hi => (hs'2 i (by omega)).trans (hs'1 (i + 1) hi))
      (by
        intro I hIm
        have hmI : m ∉ I := fun h => by simpa using hIm h
        have hcard : I.card ≤ m := by simpa using card_le_card hIm
        have e1 := hI I (hIm.trans (range_subset_range.2 (by omega)))
        have e2 := hI (insert m I) (by
          intro x hx
          rcases mem_insert.1 hx with h | h
          · simp [h]
          · have := hIm h
            simp at this ⊢; omega)
        rw [card_insert_of_notMem hmI, prod_insert hmI] at e2
        apply Nat.dvd_of_mul_dvd_mul_right (gpos I.card)
        rw [tele _ hcard, ← Nat.gcd_mul_left]
        apply Nat.dvd_gcd
        · rw [prod_range_succ]
          exact Nat.mul_dvd_mul_right e1 _
        · rwa [mul_comm])
      (by
        rw [prod_range_succ _ m, prod_range_succ _ m] at hprod
        apply Nat.eq_of_mul_eq_mul_right hDpos
        rw [hprod', prod_range_succ, hprod])
    let r : ℕ → ℕ := fun k => s (k + 1) / s' k
    let t : ℕ → ℕ := fun k => s' k / s k
    let y : ℕ → ℕ := fun k => s 0 * ∏ i ∈ range k, r i
    have hyS : ∀ k ≤ m, y k * ∏ i ∈ range k, s' i = ∏ i ∈ range (k + 1), s i := by
      intro k
      induction k with
      | zero => intro _; simp [y]
      | succ k ihk =>
        intro hk
        have hr : r k * s' k = s (k + 1) := Nat.div_mul_cancel (hs'2 k (by omega))
        rw [prod_range_succ _ (k + 1), ← ihk (by omega), ← hr]
        simp only [y, prod_range_succ]
        ring
    have hym : y m = D := by
      have h := hyS m le_rfl
      rw [← hprod', mul_comm] at h
      exact Nat.eq_of_mul_eq_mul_left (prod_pos (fun i hi => hs'pos i (by simpa using hi))) h
    obtain ⟨L, V, hL, hV, hLV⟩ := border (m := m) (fun i => (s i : ℤ)) (fun i => (s' i : ℤ))
      (fun i => (y i : ℤ)) (fun i => (r i : ℤ)) (fun i => (t i : ℤ))
      (fun i hi => by
        have : t i * s i = s' i := Nat.div_mul_cancel (hs'1 i hi)
        exact_mod_cast this.symm)
      (fun i hi => by
        have : r i * s' i = s (i + 1) := Nat.div_mul_cancel (hs'2 i hi)
        exact_mod_cast this.symm)
      (by simp [y]) (fun i _ => by simp [y, prod_range_succ, mul_assoc])
    obtain ⟨c, hc⟩ := reduce_row A' (fun i => (d i : ℤ)) (fun i => by exact_mod_cast hd i (by omega))
      hA1 hA2 ((fun i : Fin m => (y i : ℤ)) ᵥ* Q'⁻¹)
    set x : Fin m → ℤ := (fun i : Fin m => (y i : ℤ)) ᵥ* Q'⁻¹ + c ᵥ* A' with hx
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    let A0 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ :=
      fromBlocks A' 0 (Matrix.of fun _ j => x j) (Matrix.of fun _ _ => (D : ℤ))
    let Q0 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ := fromBlocks Q' 0 0 1
    let P0 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ :=
      fromBlocks P' 0 (Matrix.of fun _ j => (c ᵥ* P') j) 1
    let M0 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ :=
      fromBlocks (Matrix.diagonal (fun i : Fin m => (s' i : ℤ))) 0 (Matrix.of fun _ j => (y j : ℤ))
        (Matrix.of fun _ _ => (D : ℤ))
    have h0 : A0 * Q0 = P0 * M0 := by
      simp only [A0, Q0, P0, M0, fromBlocks_multiply]
      congr 1
      · simp [hAQ]
      · simp
      · have hQ1 : Q'⁻¹ * Q' = 1 := Matrix.nonsing_inv_mul _ hQ'
        have e1 : x ᵥ* Q' = (fun i : Fin m => (y i : ℤ)) + (c ᵥ* P') ᵥ* Matrix.diagonal (fun i : Fin m => (s' i : ℤ)) := by
          rw [hx, Matrix.add_vecMul, Matrix.vecMul_vecMul, hQ1, Matrix.vecMul_one, Matrix.vecMul_vecMul,
            Matrix.vecMul_vecMul, hAQ]
        ext i j
        have := congrFun e1 j
        simp only [Matrix.vecMul, dotProduct, Pi.add_apply] at this
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, Matrix.one_mul, Matrix.vecMul, dotProduct]
        rw [this]
        ring
      · simp
    have hM0 : reindex e e M0 = (Matrix.of fun i j : Fin (m + 1) => if i.val = m then (y j : ℤ) else if i = j then (s' i : ℤ) else 0) := by
      ext i j
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
      rcases i with i | i <;> rcases j with j | j
      · have := i.isLt
        simp [M0, e, Matrix.diagonal_apply, this.ne, Fin.ext_iff]
      · have := i.isLt
        simp [M0, e, this.ne, Fin.ext_iff]
      · simp [M0, e]
      · simp [M0, e, hym]
    refine ⟨reindex e e A0, reindex e e P0 * L, reindex e e Q0 * V, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
      rcases i with i | i <;> rcases j with j | j
      · exact hA1 i j (by simpa only [e, finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] using hij)
      · rfl
      · exfalso; have := j.isLt; simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij; omega
      · exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
    · intro i
      obtain ⟨i, rfl⟩ := e.surjective i
      rw [reindex_apply, submatrix_apply, e.symm_apply_apply]
      rcases i with i | i
      · simp [A0, e, hA2]
      · simp [A0, e, D]
    · intro i j hij
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
      rcases i with i | i <;> rcases j with j | j
      · have := hA3 i j (by simpa only [e, finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] using hij)
        simpa [A0, e] using this
      · exfalso; have := i.isLt; simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij; omega
      · simpa [A0, e] using hc j
      · exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
    · rw [det_mul, det_reindex_self]
      refine IsUnit.mul ?_ hL
      simp only [P0, det_fromBlocks_zero₁₂, det_one, mul_one]; exact hP'
    · rw [det_mul, det_reindex_self]
      refine IsUnit.mul ?_ hV
      simp only [Q0, det_fromBlocks_zero₁₂, det_one, mul_one]; exact hQ'
    · have h7 : reindex e e A0 * reindex e e Q0 = reindex e e P0 * reindex e e M0 := by
        simp only [reindex_apply, submatrix_mul_equiv, h0]
      rw [← mul_assoc, h7, hM0, mul_assoc, hLV, mul_assoc]

end OMA.P_mo_346123_c2

namespace OMA.P_mo_346123_c2
open Finset Matrix

lemma dvd_val_iff {n g : ℕ} [NeZero n] (hg : g ∣ n) (x : ZMod n) :
    g ∣ x.val ↔ ZMod.castHom hg (ZMod g) x = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

lemma unit_gcd {n : ℕ} [NeZero n] (a : ZMod n) :
    ∃ u : ZMod n, IsUnit u ∧ a = u * ((Nat.gcd a.val n : ℕ) : ZMod n) := by
  obtain ⟨d, hd, u, hu, rfl⟩ := a.eq_unit_mul_divisor
  refine ⟨u, hu, ?_⟩
  have : Nat.gcd (u * (d : ZMod n)).val n = d := by
    apply Nat.dvd_antisymm
    · have h1 := (dvd_val_iff (Nat.gcd_dvd_right (u * (d : ZMod n)).val n) (u * (d : ZMod n))).1
        (Nat.gcd_dvd_left _ _)
      rw [map_mul, map_natCast] at h1
      rw [← ZMod.natCast_eq_zero_iff]
      exact ((hu.map (ZMod.castHom (Nat.gcd_dvd_right (u * (d : ZMod n)).val n) _)).mul_right_eq_zero).1 h1
    · apply Nat.dvd_gcd _ hd
      rw [dvd_val_iff hd, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff d d).2 dvd_rfl, mul_zero]
  rw [this]

lemma chain_pow {m p : ℕ} (s : ℕ → ℕ)
    (hs : ∀ i j, i ≤ j → j < m → s i ∣ s j) (h : ∏ i ∈ range m, s i = p ^ m) {k : ℕ} (hk : k ≤ m) :
    ∏ i ∈ range k, s i ∣ p ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain rfl : k = 0 := by omega
    simp
  have h1 := Finset.prod_range_mul_prod_Ico s hk
  have h2 : (∏ i ∈ range k, s i) ^ (m - k) ∣ (∏ i ∈ Ico k m, s i) ^ k := by
    have e1 : (∏ i ∈ range k, s i) ^ (m - k) = ∏ i ∈ range k, ∏ j ∈ Ico k m, s i := by
      simp [Finset.prod_pow]
    have e2 : (∏ i ∈ Ico k m, s i) ^ k = ∏ i ∈ range k, ∏ j ∈ Ico k m, s j := by simp
    rw [e1, e2]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    simp only [mem_range, mem_Ico] at hi hj
    exact hs i j (by omega) hj.2
  rw [← Nat.pow_dvd_pow_iff hm.ne', ← pow_mul, mul_comm k m, pow_mul, ← h, ← h1, mul_pow]
  calc (∏ i ∈ range k, s i) ^ m = (∏ i ∈ range k, s i) ^ k * (∏ i ∈ range k, s i) ^ (m - k) := by
        rw [← pow_add]; congr 1; omega
    _ ∣ _ := Nat.mul_dvd_mul_left _ h2

end OMA.P_mo_346123_c2


namespace OMA.P_mo_346123_c2
open Finset Matrix OMA.S_mo_346123_c2

lemma smith_of {R : Type} [CommRing R] {m : ℕ} (A P Q : Matrix (Fin m) (Fin m) R) (s : Fin m → ℕ)
    (hs : ∀ i j, i ≤ j → s i ∣ s j) (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : A * Q = P * Matrix.diagonal (fun i => (s i : R))) : HasSmithForm A s := by
  refine ⟨hs, P⁻¹, Q, ?_, hQ, ?_⟩
  · exact (Matrix.isUnit_nonsing_inv_det_iff).2 hP
  · rw [mul_assoc, h, ← mul_assoc, Matrix.nonsing_inv_mul _ hP, one_mul]

lemma forward {n m : ℕ} [NeZero n] (d : Fin (m + 1) → ZMod n) (s : Fin (m + 1) → ℕ)
    (hsn : ∀ i, s i ∣ n) (hch : ∀ i j, i ≤ j → s i ∣ s j)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod n)) (hA : IsLowerWithDiag A d)
    (hS : HasSmithForm A s) :
    (∀ I : Finset (Fin (m + 1)),
          (∏ i with i.val < I.card, s i) ∣ ∏ i ∈ I, Nat.gcd (d i).val n) ∧
        Nat.gcd (∏ i, Nat.gcd (d i).val n) ((∏ i : Fin m, s i.castSucc) * n) = ∏ i, s i := by
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨-, U, V, hU, hV, hUV⟩ := hS
  choose u hu hdu using fun i => unit_gcd (d i)
  set e : Fin (m + 1) → ℕ := fun i => Nat.gcd (d i).val n with he
  have hue : ∀ i, d i = u i * (e i : ZMod n) := hdu
  let v : Fin (m + 1) → ZMod n := fun i => (u i)⁻¹
  have hvu : ∀ i, u i * v i = 1 := fun i => ZMod.mul_inv_of_unit _ (hu i)
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j =>
    if i < j then 0 else if i = j then (e i : ℤ) else ((v i * A i j).val : ℤ)
  have hL : ∀ i j, ((L i j : ℤ) : ZMod n) = v i * A i j := by
    intro i j
    simp only [L, Matrix.of_apply]
    split_ifs with h1 h2
    · simp [hA1 i j h1]
    · subst h2
      rw [hA2, hue, ← mul_assoc, mul_comm (v i), hvu, one_mul, Int.cast_natCast]
    · simp
  have hL1 : ∀ i j, i < j → L i j = 0 := fun i j h => by simp [L, h]
  have hL2 : ∀ i, L i i = e i := fun i => by simp [L]
  let lift : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod n) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    fun X => Matrix.of fun i j => ((X i j).val : ℤ)
  have hlift : ∀ X i j, ((lift X i j : ℤ) : ZMod n) = X i j := fun X i j => by simp [lift]
  have hUi : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul _ hU
  have hVi : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ hV
  have hA' : A = U⁻¹ * Matrix.diagonal (fun i => (s i : ZMod n)) * V⁻¹ := by
    rw [← hUV]
    calc A = (U⁻¹ * U) * A * (V * V⁻¹) := by rw [hUi, hVi, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  let P := lift (Matrix.of fun i j => v i * U⁻¹ i j)
  let Q := lift V⁻¹
  have h1 : ∀ i j, (n : ℤ) ∣ (∑ l, P i l * s l * Q l j) - L i j := by
    intro i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hL]
    simp only [P, Q, hlift, Matrix.of_apply]
    have e0 : A i j = ∑ l, U⁻¹ i l * (s l : ZMod n) * V⁻¹ l j := by
      rw [congrFun (congrFun hA' i) j, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
    rw [e0, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  choose E hE using h1
  have c1 := nec1 s e hsn hch L P Q E hL1 hL2 (fun i j => by rw [← hE i j]; ring)
  refine ⟨c1, ?_⟩
  let U' := lift (Matrix.of fun i j => U i j * u j)
  let V' := lift V
  have h2 : ∀ i j, (n : ℤ) ∣ (U' * L * V') i j - (Matrix.diagonal (fun i => (s i : ℤ))) i j := by
    intro i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e1 := congrFun (congrFun hUV i) j
    simp only [Matrix.mul_apply] at e1
    simp only [Matrix.mul_apply]
    push_cast
    simp only [hL, U', V', hlift, Matrix.of_apply]
    rw [sub_eq_zero]
    have e2 : ((Matrix.diagonal (fun i => (s i : ℤ)) i j : ℤ) : ZMod n) = Matrix.diagonal (fun i => (s i : ZMod n)) i j := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [e2, ← e1]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    calc U i k * u k * (v k * A k l) = U i k * (u k * v k) * A k l := by ring
      _ = _ := by rw [hvu, mul_one]
  choose F hF using h2
  have c2 := det_congr s hsn hch F
  have h3 : (Matrix.of fun i j => (Matrix.diagonal (fun i => (s i : ℤ))) i j + n * F i j) = U' * L * V' := by
    ext i j
    rw [Matrix.of_apply, ← hF i j]; ring
  have hLd : L.det = ((∏ i, e i : ℕ) : ℤ) := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp only [hL2]; push_cast; rfl
    · intro i j hij
      exact hL1 _ _ (by simpa using hij)
  rw [h3, det_mul, det_mul, hLd] at c2
  have hall := c1 univ
  have hf : (∏ i with i.val < (univ : Finset (Fin (m + 1))).card, s i) = ∏ i, s i := by
    rw [Finset.filter_true_of_mem]
    intro i _
    rw [Finset.card_univ, Fintype.card_fin]
    exact i.isLt
  rw [hf] at hall
  apply Nat.dvd_antisymm
  · have g1 : ((Nat.gcd (∏ i, e i) ((∏ i : Fin m, s i.castSucc) * n) : ℕ) : ℤ) ∣ ((∏ i, e i : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
    have g2 := (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right (∏ i, e i) ((∏ i : Fin m, s i.castSucc) * n))).trans c2
    have g3 := (dvd_sub_right ((g1.mul_left U'.det).mul_right V'.det)).1 g2
    exact Int.natCast_dvd_natCast.1 g3
  · apply Nat.dvd_gcd hall
    rw [Fin.prod_univ_castSucc]
    exact Nat.mul_dvd_mul_left _ (hsn _)

lemma backward {n m : ℕ} [NeZero n] (d : Fin (m + 1) → ZMod n) (s : Fin (m + 1) → ℕ)
    (hsn : ∀ i, s i ∣ n) (hch : ∀ i j, i ≤ j → s i ∣ s j)
    (h1 : ∀ I : Finset (Fin (m + 1)),
          (∏ i with i.val < I.card, s i) ∣ ∏ i ∈ I, Nat.gcd (d i).val n)
    (h2 : Nat.gcd (∏ i, Nat.gcd (d i).val n) ((∏ i : Fin m, s i.castSucc) * n) = ∏ i, s i) :
    ∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod n),
          IsLowerWithDiag A d ∧ HasSmithForm A s := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  choose u hu hdu using fun i => unit_gcd (d i)
  set e : Fin (m + 1) → ℕ := fun i => Nat.gcd (d i).val n with he
  have hue : ∀ i, d i = u i * (e i : ZMod n) := hdu
  have hepos : ∀ i, 0 < e i := fun i => Nat.gcd_pos_of_pos_right _ hn
  have hspos : ∀ i, 0 < s i := fun i => Nat.pos_of_dvd_of_pos (hsn i) hn
  set Sm := ∏ i : Fin m, s i.castSucc with hSm
  have hSmpos : 0 < Sm := prod_pos (fun i _ => hspos _)
  have hS : ∏ i, s i = Sm * s (Fin.last m) := Fin.prod_univ_castSucc _
  have hSP : Sm * s (Fin.last m) ∣ ∏ i, e i := by rw [← hS, ← h2]; exact Nat.gcd_dvd_left _ _
  have hSmP : Sm ∣ ∏ i, e i := (Dvd.intro _ rfl).trans hSP
  set τ := (∏ i, e i) / Sm with hτ
  have hτ1 : Sm * τ = ∏ i, e i := Nat.mul_div_cancel' hSmP
  have hτpos : 0 < τ := Nat.div_pos (Nat.le_of_dvd (prod_pos (fun i _ => hepos i)) hSmP) hSmpos
  have hτ2 : s (Fin.last m) ∣ τ := by
    rw [← hτ1] at hSP; exact Nat.dvd_of_mul_dvd_mul_left hSmpos hSP
  have hτ3 : Nat.gcd τ n = s (Fin.last m) := by
    rw [← hτ1, Nat.gcd_mul_left, hS] at h2
    exact Nat.eq_of_mul_eq_mul_left hSmpos h2
  let σ : ℕ → ℕ := fun i => if h : i < m then s ⟨i, by omega⟩ else τ
  have hσ1 : ∀ i : Fin m, σ i = s i.castSucc := fun i => by simp only [σ, i.isLt, dif_pos]; rfl
  have hσ2 : σ m = τ := by simp [σ]
  have hσp : ∏ i ∈ range m, σ i = Sm := by
    rw [Finset.prod_range]; exact Finset.prod_congr rfl (fun i _ => hσ1 i)
  let d' : ℕ → ℕ := ext (m + 1) 1 e
  have hd' : ∀ i : Fin (m + 1), d' i = e i := fun i => by
    have := i.isLt
    simp only [d', ext, this, dif_pos]
  have hd'p : ∏ i ∈ range (m + 1), d' i = ∏ i, e i := ext_prod_all e
  have htot : ∏ i ∈ range (m + 1), σ i = ∏ i ∈ range (m + 1), d' i := by
    rw [hd'p, prod_range_succ, hσp, hσ2, hτ1]
  obtain ⟨A, P, Q, hA1, hA2, -, hP, hQ, hAQ⟩ := suff (m + 1) d' σ
    (fun i hi => by rw [show d' i = e ⟨i, hi⟩ from hd' ⟨i, hi⟩]; exact hepos _)
    (fun i hi => by simp only [σ]; split_ifs; exacts [hspos _, hτpos])
    (fun i hi => by
      simp only [σ]
      rw [dif_pos (by omega)]
      split_ifs with h
      · exact hch _ _ (by simp [Fin.le_def])
      · exact (hch _ _ (Fin.le_last _)).trans hτ2)
    (fun I hI => by
      have hc : I.card ≤ m + 1 := by simpa using card_le_card hI
      rcases Nat.lt_or_ge I.card (m + 1) with hlt | hge
      · let J : Finset (Fin (m + 1)) := univ.filter (fun i => i.val ∈ I)
        have hJ : J.map Fin.valEmbedding = I := by
          ext x
          simp only [J, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hx; exact ⟨⟨x, by simpa using hI hx⟩, hx, rfl⟩
        have hJc : J.card = I.card := by rw [← hJ, card_map]
        have h3 := h1 J
        rw [hJc, ← ext_prod (n := 1) s hc] at h3
        have e1 : ∏ i ∈ range I.card, σ i = ∏ i ∈ range I.card, ext (m + 1) 1 s i := by
          refine Finset.prod_congr rfl (fun i hi => ?_)
          have hi' := mem_range.1 hi
          simp only [σ, ext]
          rw [dif_pos (by omega), dif_pos (by omega)]
        have e2 : ∏ i ∈ I, d' i = ∏ i ∈ J, e i := by
          rw [← hJ, prod_map]
          exact Finset.prod_congr rfl (fun i _ => hd' i)
        rw [e1, e2]; exact h3
      · have : I = range (m + 1) := Finset.eq_of_subset_of_card_le hI (by simpa using hge)
        rw [this, card_range, htot])
    htot
  -- units relating the last invariants
  obtain ⟨w, hw, hτw⟩ := unit_gcd (n := n) (τ : ZMod n)
  rw [ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm, hτ3] at hτw
  let v : Fin (m + 1) → ZMod n := fun i => if i.val < m then 1 else w
  have hv : ∀ i, IsUnit (v i) := fun i => by simp only [v]; split_ifs; exacts [isUnit_one, hw]
  have hσv : ∀ i : Fin (m + 1), (σ i : ZMod n) = v i * s i := by
    intro i
    by_cases hi : i.val < m
    · simp only [σ, v, hi, dif_pos, if_true, one_mul]
    · have : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      subst this
      simp only [σ, v, hi, dif_neg, if_false, not_false_eq_true]
      exact hτw
  let c := Int.castRingHom (ZMod n)
  have hAQ' : A.map c * Q.map c = P.map c * Matrix.diagonal (fun i : Fin (m + 1) => (σ i : ZMod n)) := by
    have := congrArg (fun M => M.map c) hAQ
    simp only [Matrix.map_mul] at this
    rw [this]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [c]
    · simp [hij]
  have hPu : IsUnit (P.map c).det := by
    have := hP.map c; rwa [RingHom.map_det] at this
  have hQu : IsUnit (Q.map c).det := by
    have := hQ.map c; rwa [RingHom.map_det] at this
  refine ⟨Matrix.diagonal u * A.map c, ⟨?_, ?_⟩,
    smith_of _ (Matrix.diagonal u * P.map c * Matrix.diagonal v) (Q.map c) s hch ?_ hQu ?_⟩
  · intro i j hij
    simp [Matrix.diagonal_mul, hA1 i j hij]
  · intro i
    rw [Matrix.diagonal_mul, Matrix.map_apply, hA2, hd', hue]
    simp [c]
  · rw [det_mul, det_mul, det_diagonal, det_diagonal]
    have hpu : ∀ f : Fin (m + 1) → ZMod n, (∀ i, IsUnit (f i)) → IsUnit (∏ i, f i) := by
      intro f hf
      exact Finset.prod_induction f IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun i _ => hf i)
    exact ((hpu u hu).mul hPu).mul (hpu v hv)
  · rw [mul_assoc, hAQ', mul_assoc, mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [hσv]

end OMA.P_mo_346123_c2

open OMA.P_mo_346123_c2 OMA.S_mo_346123_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_346123_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n m hn d s hsn hch
    have : NeZero n := ⟨by omega⟩
    constructor
    · rintro ⟨A, hA, hS⟩
      exact forward d s hsn hch A hA hS
    · rintro ⟨h1, h2⟩
      exact backward d s hsn hch h1 h2
  · intro p m hp s hch
    constructor
    · rintro ⟨A, ⟨hA1, hA2⟩, -, -, U, V, hU, hV, hUV⟩
      have h := congrArg Matrix.det hUV
      have hAd : A.det = (p : ℤ) ^ m := by
        rw [Matrix.det_of_isLowerTriangular]
        · simp [hA2]
        · intro i j hij
          exact hA1 _ _ (by simpa using hij)
      rw [Matrix.det_mul, Matrix.det_mul, hAd, Matrix.det_diagonal] at h
      have h' := congrArg Int.natAbs h
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hU, Int.isUnit_iff_natAbs_eq.1 hV,
        one_mul, mul_one, Int.natAbs_pow, Int.natAbs_natCast] at h'
      rw [h', ← Nat.cast_prod, Int.natAbs_natCast]
    · intro h
      let σ := ext m 0 s
      have hσ : ∀ i : Fin m, σ i = s i := fun i => by simp [σ, ext]
      have hch' : ∀ i j, i ≤ j → j < m → σ i ∣ σ j := by
        intro i j hij hj
        simp only [σ, ext]
        rw [dif_pos (by omega), dif_pos hj]
        exact hch _ _ hij
      have hprod : ∏ i ∈ Finset.range m, σ i = p ^ m := by rw [← h]; exact ext_prod_all s
      have hpos : ∀ i < m, 0 < σ i := by
        intro i hi
        apply Nat.pos_of_dvd_of_pos (Finset.dvd_prod_of_mem σ (Finset.mem_range.2 hi))
        rw [hprod]; exact Nat.pow_pos hp
      obtain ⟨A, P, Q, hA1, hA2, hA3, hP, hQ, hAQ⟩ := suff m (fun _ => p) σ (fun _ _ => hp) hpos
        (fun i hi => hch' i (i + 1) (by omega) hi)
        (fun I hI => by
          rw [Finset.prod_const]
          exact chain_pow σ hch' hprod (by simpa using Finset.card_le_card hI))
        (by rw [hprod]; simp)
      refine ⟨A, ⟨hA1, hA2⟩, hA3, smith_of A P Q s hch hP hQ ?_⟩
      rw [hAQ]
      simp only [hσ]
