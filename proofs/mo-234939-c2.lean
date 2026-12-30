import OMAStatements.S_mo_234939_c2

open Polynomial

namespace OMA.P_mo_234939_c2

/-- state after a reduced nonempty word with first letter `(i,e)` acting on `(0,1)` -/
def PInv {F α : Type} [Field F] (s : α → F) (n : ℕ) (i : α) (e : F) (x y : F[X]) : Prop :=
  ∃ (k d : ℕ) (x' y' : F[X]), 1 ≤ k ∧ k ≤ n ∧ d + 1 ≤ n ∧ x'.natDegree ≤ d ∧ y'.natDegree ≤ d ∧
    (C (s i) * x' - y').coeff d ≠ 0 ∧
    x = x' + C (k * e) * X * (C (s i) * x' - y') ∧ y = y' + C (k * e * s i) * X * (C (s i) * x' - y')

theorem PInv.same {F α : Type} [Field F] (s : α → F) (n : ℕ) (i : α) (e : F) (x y : F[X])
    (h : PInv s n i e x y) :
    PInv s (n+1) i e (x + C e * X * (C (s i) * x - y)) (y + C (e * s i) * X * (C (s i) * x - y)) := by
  obtain ⟨k, d, x', y', h1, h2, h3, h4, h5, h6, rfl, rfl⟩ := h
  refine ⟨k+1, d, x', y', by omega, by omega, by omega, h4, h5, h6, ?_, ?_⟩ <;>
  · simp only [C_mul, Nat.cast_add, C_add, Nat.cast_one, C_1]; ring

theorem PInv.new {F α : Type} [Field F] (s : α → F) (n : ℕ) (i j : α) (hij : s i ≠ s j) (e e' : F)
    (he : e ≠ 0) (x y : F[X]) (hk : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : F) ≠ 0) (h : PInv s n i e x y) :
    PInv s (n+1) j e' (x + C e' * X * (C (s j) * x - y))
      (y + C (e' * s j) * X * (C (s j) * x - y)) := by
  obtain ⟨k, d, x', y', h1, h2, h3, h4, h5, h6, hx, hy⟩ := h
  have hp : (C (s i) * x' - y').natDegree ≤ d := by compute_degree <;> omega
  refine ⟨1, d+1, x, y, le_rfl, by omega, by omega, ?_, ?_, ?_, by simp, by simp⟩
  · rw [hx]; compute_degree <;> omega
  · rw [hy]; compute_degree <;> omega
  · have e1 : C (s j) * x - y =
        (C (s j) * x' - y') + C (k * e * (s j - s i)) * X * (C (s i) * x' - y') := by
      rw [hx, hy]; simp only [C_mul, C_sub]; ring
    have e2 : (C (s j) * x' - y').coeff (d+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by compute_degree <;> omega : _ ≤ d) (by omega))
    rw [e1, coeff_add, e2, mul_assoc, coeff_C_mul, coeff_X_mul, zero_add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hk k h1 h2) he) (sub_ne_zero.2 hij.symm)) h6

theorem PInv.fst {F α : Type} [Field F] (s : α → F) (n : ℕ) (i : α) (e : F) (he : e ≠ 0)
    (x y : F[X]) (hk : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : F) ≠ 0) (h : PInv s n i e x y) :
    x ≠ 0 ∧ x.natDegree ≤ n := by
  obtain ⟨k, d, x', y', h1, h2, h3, h4, h5, h6, hx, hy⟩ := h
  have hp : (C (s i) * x' - y').natDegree ≤ d := by compute_degree <;> omega
  constructor
  · intro h0
    have hc : x.coeff (d+1) = k * e * (C (s i) * x' - y').coeff d := by
      rw [hx, coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : x'.natDegree < d+1),
        mul_assoc, coeff_C_mul, coeff_X_mul, zero_add]
    rw [h0, coeff_zero] at hc
    exact mul_ne_zero (mul_ne_zero (hk k h1 h2) he) h6 hc.symm
  · rw [hx]; compute_degree <;> omega

theorem card_SL (p : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≤ p^3 := by
  classical
  let f : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) → ZMod p × ZMod p × ZMod p := fun g =>
    (g.1 0 0, g.1 1 0, if g.1 0 0 = 0 then g.1 1 1 else g.1 0 1)
  have hf : Function.Injective f := by
    intro g h hgh
    have dg := g.2; have dh := h.2
    rw [Matrix.det_fin_two] at dg dh
    simp only [f, Prod.mk.injEq] at hgh
    obtain ⟨h1, h2, h3⟩ := hgh
    rw [h1] at h3 dg
    rw [h2] at dg
    have key : g.1 0 1 = h.1 0 1 ∧ g.1 1 1 = h.1 1 1 := by
      split_ifs at h3 with h0
      · refine ⟨?_, h3⟩
        have hc : h.1 1 0 ≠ 0 := by intro h'; simp [h0, h'] at dh
        apply mul_right_cancel₀ hc
        rw [h0] at dg dh; linear_combination dh - dg
      · refine ⟨h3, mul_left_cancel₀ h0 ?_⟩
        rw [h3] at dg; linear_combination dg - dh
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, key.1, key.2]
  have := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_prod, pow_succ, mul_assoc] using this

def sg {F : Type} [Field F] (b : Bool) : F := if b then 1 else -1

theorem sg_ne {F : Type} [Field F] (b : Bool) : (sg b : F) ≠ 0 := by
  cases b <;> simp [sg]

noncomputable def act {F α : Type} [Field F] (s : α → F) : List (α × Bool) → F[X] × F[X]
  | [] => (0, 1)
  | a :: l => ((act s l).1 + C (sg a.2) * X * (C (s a.1) * (act s l).1 - (act s l).2),
      (act s l).2 + C (sg a.2 * s a.1) * X * (C (s a.1) * (act s l).1 - (act s l).2))

theorem act_inv {F α : Type} [Field F] (s : α → F) (n : ℕ)
    (hk : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : F) ≠ 0) :
    ∀ (l : List (α × Bool)) (a : α × Bool), FreeGroup.IsReduced (a :: l) →
      (∀ b ∈ a :: l, ∀ c ∈ a :: l, s b.1 = s c.1 → b.1 = c.1) → (a :: l).length ≤ n →
      PInv s (a :: l).length a.1 (sg a.2) (act s (a :: l)).1 (act s (a :: l)).2 := by
  intro l
  induction l with
  | nil =>
    intro a _ _ _
    exact ⟨1, 0, 0, 1, le_rfl, le_rfl, le_rfl, by simp, by simp, by simp, by simp [act],
      by simp [act]⟩
  | cons b l ih =>
    intro a hr hs hn
    have hr' := hr
    unfold FreeGroup.IsReduced at hr'
    rw [List.isChain_cons_cons] at hr'
    have h := ih b hr'.2 (fun c hc d hd => hs c (List.mem_cons_of_mem _ hc) d
      (List.mem_cons_of_mem _ hd)) (by simp only [List.length_cons] at hn ⊢; omega)
    by_cases hab : a.1 = b.1
    · have h2 := hr'.1 hab
      have := PInv.same s _ _ _ _ _ h
      rw [← hab, ← h2] at this
      exact this
    · have hne : s b.1 ≠ s a.1 := fun h' => hab (hs b (by simp) a (by simp) h').symm
      exact PInv.new s _ _ _ hne _ (sg a.2) (sg_ne _) _ _
        (fun k h1 h2 => hk k h1 (by simp only [List.length_cons] at hn h2 ⊢; omega)) h

/-- the image of a generator -/
def gen {F : Type} [Field F] (c t : F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![1 + c * t, -t; c ^ 2 * t, 1 - c * t], by rw [Matrix.det_fin_two_of]; ring⟩

theorem act_eval {F α : Type} [Field F] (s : α → F) (t : F) (l : List (α × Bool)) :
    (FreeGroup.lift (fun i => gen (s i) t) (FreeGroup.mk l)).1 0 1 = (act s l).1.eval t ∧
    (FreeGroup.lift (fun i => gen (s i) t) (FreeGroup.mk l)).1 1 1 = (act s l).2.eval t := by
  rw [FreeGroup.lift_mk]
  induction l with
  | nil => simp [act]
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    obtain ⟨h1, h2⟩ := ih
    simp only [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, h2]
    cases b
    · change ((gen (s i) t)⁻¹).1 0 0 * _ + ((gen (s i) t)⁻¹).1 0 1 * _ = _ ∧
        ((gen (s i) t)⁻¹).1 1 0 * _ + ((gen (s i) t)⁻¹).1 1 1 * _ = _
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp [act, sg, gen]
      constructor <;> ring
    · change (gen (s i) t).1 0 0 * _ + (gen (s i) t).1 0 1 * _ = _ ∧
        (gen (s i) t).1 1 0 * _ + (gen (s i) t).1 1 1 * _ = _
      simp [act, sg, gen]
      constructor <;> ring

end OMA.P_mo_234939_c2

open OMA.P_mo_234939_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_234939_c2.main := by
  intro α _ A hA h1
  classical
  set L := ∑ w ∈ A, w.norm with hL
  have hpos : ∀ w ∈ A, 1 ≤ w.norm := by
    intro w hw
    rw [Nat.one_le_iff_ne_zero]
    intro h
    exact h1 (FreeGroup.norm_eq_zero.1 h ▸ hw)
  have hle : ∀ w ∈ A, w.norm ≤ L := fun w hw =>
    Finset.single_le_sum (f := fun w : FreeGroup α => w.norm) (fun _ _ => Nat.zero_le _) hw
  have hL1 : L ≠ 0 := by
    obtain ⟨w, hw⟩ := hA
    have := hpos w hw; have := hle w hw; omega
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul L hL1
  haveI : Fact p.Prime := ⟨hp⟩
  have hk : ∀ k : ℕ, 1 ≤ k → k ≤ L → (k : ZMod p) ≠ 0 := by
    intro k hk1 hk2 h
    have := Nat.le_of_dvd hk1 ((ZMod.natCast_eq_zero_iff k p).1 h)
    omega
  let S : Finset α := A.biUnion fun w => (w.toWord.map Prod.fst).toFinset
  have hS : S.card ≤ (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    refine le_trans (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (g := fun w => w.norm) ?_)) hp1.le
    intro w _
    exact (List.toFinset_card_le _).trans (by simp [FreeGroup.norm])
  obtain ⟨s, -, hs⟩ := S.finite_toSet.exists_injOn_of_encard_le
    (t := ((Finset.univ : Finset (ZMod p)) : Set (ZMod p)))
    (by rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hS)
  have hP : ∀ w ∈ A, (act s w.toWord).1 ≠ 0 ∧ (act s w.toWord).1.natDegree ≤ w.norm := by
    intro w hw
    have hr := FreeGroup.isReduced_toWord (x := w)
    have hn := hle w hw
    have hn1 := hpos w hw
    have hmem : ∀ b ∈ w.toWord, b.1 ∈ S := fun b hb => by
      simp only [S, Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
      exact ⟨w, hw, b, hb, rfl⟩
    unfold FreeGroup.norm at hn hn1 ⊢
    generalize w.toWord = l at *
    cases l with
    | nil => simp at hn1
    | cons a l =>
      have h := act_inv s L hk l a hr (fun b hb c hc h => hs (hmem b hb) (hmem c hc) h) hn
      exact PInv.fst s _ _ _ (sg_ne _) _ _ (fun k h1 h2 => hk k h1 (h2.trans hn)) h
  have hQ : (∏ w ∈ A, (act s w.toWord).1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w hw => (hP w hw).1
  have hQd : (∏ w ∈ A, (act s w.toWord).1).natDegree < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact lt_of_le_of_lt ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun w hw => (hP w hw).2)) hp1
  obtain ⟨t, ht⟩ : ∃ t : ZMod p, (∏ w ∈ A, (act s w.toWord).1).eval t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := id) Function.injective_id
      (fun i => hcon i) hQd)
  rw [eval_prod, Finset.prod_ne_zero_iff] at ht
  let ρ : FreeGroup α →* Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
    FreeGroup.lift (fun i => gen (s i) t)
  have hidx : ρ.ker.index = Nat.card ρ.range := Subgroup.index_ker ρ
  refine ⟨ρ.ker, inferInstance, ?_, ?_, ?_⟩
  · intro w hw hmem
    rw [MonoidHom.mem_ker] at hmem
    have h := (act_eval s t w.toWord).1
    rw [FreeGroup.mk_toWord] at h
    change (ρ w).1 0 1 = _ at h
    rw [hmem] at h
    exact ht w hw (by rw [← h]; simp)
  · exact ⟨by rw [hidx]; exact Nat.card_pos.ne'⟩
  · rw [hidx]
    calc Nat.card ρ.range ≤ Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ p ^ 3 := card_SL p
      _ ≤ (2 * L) ^ 3 := Nat.pow_le_pow_left hp2 3
      _ = 8 * L ^ 3 := by ring
