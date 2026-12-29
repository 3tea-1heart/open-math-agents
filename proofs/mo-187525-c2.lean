import OMAStatements.S_mo_187525_c2

namespace OMA.P_mo_187525_c2
open OMA.S_mo_187525_c2

/-- A labelling of the cells whose fibres are nonempty monochromatic rectangles. -/
def Lab {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) (ι : Type) : Prop :=
  ∃ f : Fin n → Fin n → ι, (∀ r, ∃ i j, f i j = r) ∧
    (∀ i j i' j', f i j = f i' j' → f i j' = f i j) ∧
    (∀ i j i' j', f i j = f i' j' → A i j = A i' j')

theorem lab_equiv {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool} {ι κ : Type} (e : ι ≃ κ)
    (h : Lab A ι) : Lab A κ := by
  obtain ⟨f, h1, h2, h3⟩ := h
  refine ⟨fun i j => e (f i j), fun r => ?_, fun i j i' j' h => ?_, fun i j i' j' h => ?_⟩
  · obtain ⟨i, j, hij⟩ := h1 (e.symm r)
    exact ⟨i, j, by simp [hij]⟩
  · exact congrArg e (h2 i j i' j' (e.injective h))
  · exact h3 i j i' j' (e.injective h)

theorem lab_split {n k : ℕ} {A : Matrix (Fin n) (Fin n) Bool} (hk : k < n * n)
    (h : Lab A (Fin k)) : Lab A (Fin (k + 1)) := by
  classical
  obtain ⟨f, h1, h2, h3⟩ := h
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin n × Fin n => f x.1 x.2) (by simpa using hk)
  simp only at hab
  refine lab_equiv (finSuccEquiv k).symm ?_
  by_cases haa : a = a'
  · have hbb : b ≠ b' := fun h => hne (by rw [haa, h])
    refine ⟨fun x y => if f x y = f a b ∧ y = b then none else some (f x y), ?_, ?_, ?_⟩
    · rintro (_ | r)
      · exact ⟨a, b, by simp⟩
      · by_cases hr : r = f a b
        · exact ⟨a', b', by beta_reduce; rw [if_neg (fun h => hbb h.2.symm), hr, hab]⟩
        · obtain ⟨i, j, hij⟩ := h1 r
          exact ⟨i, j, by beta_reduce; rw [if_neg (fun h => hr (hij ▸ h.1)), hij]⟩
    · intro i j i' j' h
      have := h2 i j i' j'
      grind
    · intro i j i' j' h
      have := h3 i j i' j'
      grind
  · refine ⟨fun x y => if f x y = f a b ∧ x = a then none else some (f x y), ?_, ?_, ?_⟩
    · rintro (_ | r)
      · exact ⟨a, b, by simp⟩
      · by_cases hr : r = f a b
        · exact ⟨a', b', by beta_reduce; rw [if_neg (fun h => haa h.2.symm), hr, hab]⟩
        · obtain ⟨i, j, hij⟩ := h1 r
          exact ⟨i, j, by beta_reduce; rw [if_neg (fun h => hr (hij ▸ h.1)), hij]⟩
    · intro i j i' j' h
      have := h2 i j i' j'
      grind
    · intro i j i' j' h
      have := h3 i j i' j'
      grind

theorem lab_refine {n k K : ℕ} {A : Matrix (Fin n) (Fin n) Bool} (hkK : k ≤ K)
    (h : Lab A (Fin k)) (hK : K ≤ n * n) : Lab A (Fin K) := by
  induction K, hkK using Nat.le_induction with
  | base => exact h
  | succ K _ ih => exact lab_split (by omega) (ih (by omega))

theorem partition_of_lab {n k : ℕ} {A : Matrix (Fin n) (Fin n) Bool} (h : Lab A (Fin k)) :
    HasMonochromaticPartition A k := by
  classical
  obtain ⟨f, h1, h2, h3⟩ := h
  choose u v huv using h1
  have key : ∀ r i j, ((∃ y, f i y = r) ∧ (∃ x, f x j = r)) ↔ f i j = r := by
    intro r i j
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
      rw [h2 i y x j (hy.trans hx.symm), hy]
    · intro h
      exact ⟨⟨j, h⟩, ⟨i, h⟩⟩
  refine ⟨fun r => Finset.univ.filter (fun i => ∃ y, f i y = r),
    fun r => Finset.univ.filter (fun j => ∃ x, f x j = r), fun r => A (u r) (v r), ?_, ?_, ?_⟩
  · intro r
    exact ⟨⟨u r, by simpa using ⟨v r, huv r⟩⟩, ⟨v r, by simpa using ⟨u r, huv r⟩⟩⟩
  · intro i j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, key]
    exact ⟨f i j, rfl, fun r hr => hr.symm⟩
  · intro r i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact h3 _ _ _ _ (((key r i j).1 ⟨hi, hj⟩).trans (huv r).symm)

/-- The host: rows and columns carry subsets of the `T` rectangle indices, read off modulo `2^T`. -/
theorem host {T m N K : ℕ} (hN : m * 2 ^ T ≤ N) (hK1 : 2 ^ T * 2 ^ T ≤ K) (hK2 : K ≤ N * N) :
    ∃ A : Matrix (Fin N) (Fin N) Bool, HasMonochromaticPartition A K ∧
      ∀ B : Matrix (Fin m) (Fin m) Bool, HasMonochromaticPartition B T → Occurs B A := by
  classical
  have e : Finset (Fin T) ≃ Fin (2 ^ T) := Fintype.equivFinOfCardEq (by simp)
  have hpos : 0 < 2 ^ T := by positivity
  let p : Fin N → Finset (Fin T) := fun x => e.symm ⟨x.1 % 2 ^ T, Nat.mod_lt _ hpos⟩
  let A : Matrix (Fin N) (Fin N) Bool := fun x y => decide (∃ r, r ∈ p x ∧ r ∈ p y)
  refine ⟨A, partition_of_lab ?_, ?_⟩
  · have h0 : Lab A (Set.range p × Set.range p) := by
      refine ⟨fun x y => (⟨p x, x, rfl⟩, ⟨p y, y, rfl⟩), ?_, ?_, ?_⟩
      · rintro ⟨⟨_, x, rfl⟩, ⟨_, y, rfl⟩⟩
        exact ⟨x, y, rfl⟩
      · intro i j i' j' h
        have hq : p j = p j' := congrArg (fun z => z.2.1) h
        exact Prod.ext rfl (Subtype.ext hq.symm)
      · intro i j i' j' h
        have hp : p i = p i' := congrArg (fun z => z.1.1) h
        have hq : p j = p j' := congrArg (fun z => z.2.1) h
        change decide (∃ r, r ∈ p i ∧ r ∈ p j) = decide (∃ r, r ∈ p i' ∧ r ∈ p j')
        rw [hp, hq]
    refine lab_refine ?_ (lab_equiv (Fintype.equivFin _) h0) hK2
    refine le_trans ?_ hK1
    have : Fintype.card (Set.range p) ≤ 2 ^ T :=
      (Fintype.card_le_of_injective (Subtype.val : Set.range p → Finset (Fin T))
        Subtype.val_injective).trans_eq (by simp)
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul this this
  · rintro B ⟨R, C, col, -, h2, h3⟩
    let emb : (Fin m → Finset (Fin T)) → Fin m → Fin N := fun P i =>
      ⟨i.1 * 2 ^ T + (e (P i)).1, by
        have h1 := (e (P i)).2
        have h2 : (i.1 + 1) * 2 ^ T ≤ m * 2 ^ T := Nat.mul_le_mul_right _ i.2
        rw [add_mul] at h2
        omega⟩
    have hmono : ∀ P, StrictMono (emb P) := by
      intro P i j hij
      have h1 := (e (P i)).2
      have h2 : (i.1 + 1) * 2 ^ T ≤ j.1 * 2 ^ T := Nat.mul_le_mul_right _ hij
      rw [add_mul] at h2
      change i.1 * 2 ^ T + (e (P i)).1 < j.1 * 2 ^ T + (e (P j)).1
      omega
    have hp : ∀ P i, p (emb P i) = P i := by
      intro P i
      simp only [p, emb]
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [Nat.mod_eq_of_lt (e (P i)).2]
    have hAe : ∀ P Q i j, A.submatrix (emb P) (emb Q) i j = decide (∃ r, r ∈ P i ∧ r ∈ Q j) := by
      intro P Q i j
      change decide (∃ r, r ∈ p (emb P i) ∧ r ∈ p (emb Q j)) = _
      rw [hp, hp]
    refine ⟨emb fun i => Finset.univ.filter (fun r => i ∈ R r ∧ col r = true),
      emb fun j => Finset.univ.filter (fun r => j ∈ C r), hmono _, hmono _, ?_⟩
    ext i j
    rw [hAe]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := h2 i j
    rw [h3 r i hr1 j hr2]
    cases hc : col r
    · simp only [decide_eq_false_iff_not]
      rintro ⟨s, ⟨hs1, hs2⟩, hs3⟩
      rw [hr3 s ⟨hs1, hs3⟩, hc] at hs2
      exact absurd hs2 (by simp)
    · simp only [decide_eq_true_eq]
      exact ⟨r, ⟨hr1, hc⟩, hr2⟩

theorem side_bound (T m : ℕ) (hm : 3 ≤ m) :
    m * 2 ^ T ≤ side m ((4 * T + 1 : ℕ) : ℝ) ∧ 2 ^ (T * T) ≤ side m ((4 * T + 1 : ℕ) : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set L := Real.logb 2 (m : ℝ) with hL
  have hL1 : (3 / 2 : ℝ) ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) hm0]
    have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    refine le_trans ?_ h3
    have h8 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 / 2 : ℝ)]
  have hb : (1 + T : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * T) := by
    have := one_add_mul_le_pow (a := (5 / 4 : ℝ)) (by norm_num) T
    rw [pow_mul]
    norm_num at this ⊢
    have hT : (0 : ℝ) ≤ T := by positivity
    linarith
  have hT : (0 : ℝ) ≤ T := by positivity
  have hpow : L * (1 + T) ^ 2 ≤ L ^ (4 * T + 1) := by
    have h1 : (1 + T : ℝ) ^ 2 ≤ L ^ (4 * T) := by
      calc (1 + T : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) ^ (2 * T)) ^ 2 := by gcongr
        _ = (3 / 2 : ℝ) ^ (4 * T) := by rw [← pow_mul]; congr 1; ring
        _ ≤ L ^ (4 * T) := by gcongr
    calc L * (1 + T) ^ 2 ≤ L * L ^ (4 * T) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = L ^ (4 * T + 1) := by ring
  have hA : L + T ≤ L ^ (4 * T + 1) := by nlinarith [mul_nonneg hT hT]
  have hB : ((T * T : ℕ) : ℝ) ≤ L ^ (4 * T + 1) := by
    push_cast
    nlinarith [mul_nonneg hT hT]
  unfold side
  rw [← hL, Real.rpow_natCast]
  constructor
  · apply Nat.le_floor
    push_cast
    calc (m : ℝ) * 2 ^ T = 2 ^ (L + T) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast, hL,
            Real.rpow_logb (by norm_num) (by norm_num) hm0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hA
  · apply Nat.le_floor
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hB

end OMA.P_mo_187525_c2

open OMA.S_mo_187525_c2 OMA.P_mo_187525_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_187525_c2.main := by
  intro T hT
  refine ⟨((4 * T + 1 : ℕ) : ℝ), ((2 * T : ℕ) : ℝ), by positivity,
    by exact_mod_cast (by omega : 0 < 2 * T), fun m hm => ?_⟩
  obtain ⟨h1, h2⟩ := side_bound T m hm
  have h3 : T ^ T ≤ side m ((4 * T + 1 : ℕ) : ℝ) := by
    refine le_trans ?_ h2
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le T
  obtain ⟨A, hA, hB⟩ := host (K := T ^ (2 * T)) h1
    (by rw [← mul_pow, pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) T)
    (by rw [two_mul, pow_add]; exact Nat.mul_le_mul h3 h3)
  exact ⟨A, T ^ (2 * T), by rw [Real.rpow_natCast]; push_cast; rfl, hA, hB⟩
