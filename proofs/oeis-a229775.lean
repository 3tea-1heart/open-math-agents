import OMAStatements.S_oeis_a229775

namespace OMA.S_oeis_a229775

open PowerSeries





/-- Comparing two consecutive rows via the first column. Once
    they differ there, the remaining lower bound becomes (0,0). -/
def pair (b c e f : ℕ) := b < e ∨ b = e ∧ c ≤ f
instance (b c e f : ℕ) : Decidable (pair b c e f) := by unfold pair; infer_instance

lemma row (a b c d e f : ℕ) :
    lexLE a b c d e f ↔ a ≤ d ∧ pair (if a=d then b else 0) (if a=d then c else 0) e f := by
  unfold lexLE pair
  split <;> omega

lemma col (a b c d e f : ℕ) :
    lexLE a b c d e f ↔ a ≤ d ∧ (a=d → b ≤ e) ∧ (a=d ∧ b=e → c ≤ f) := by
  unfold lexLE
  omega

def S : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => S n f + f n

lemma S_eq (n : ℕ) (f : ℕ → ℕ) : S n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => rfl
  | succ n ih => rw [S,ih,Finset.sum_range_succ]

def keep (p : Bool) (f : Bool → ℕ) := match p with
  | true => f true
  | false => f false

def bounds (p : Bool) (x y : ℕ) (f : ℕ → ℕ → ℕ) := match p with
  | true => f x y
  | false => f 0 0

lemma keep_eq (p : Bool) (f : Bool → ℕ) : keep p f = f p := by cases p <;> rfl
lemma bounds_eq (p : Bool) (x y : ℕ) (f : ℕ → ℕ → ℕ) :
    bounds p x y f = f (if p then x else 0) (if p then y else 0) := by cases p <;> rfl

/-- Only columns tied on earlier rows constrain later rows. -/
def lastTwo (N g e f : ℕ) (p q : Bool) : ℕ :=
  S N fun h => S N fun i =>
    if pair e f h i ∧ (p → h ≤ g) ∧ (q → i ≤ h) then 1 else 0

def lastRow (N d e f : ℕ) (p q : Bool) : ℕ :=
  S N fun g => if d ≤ g then
    bounds (decide (d=g)) e f fun r s => lastTwo N g r s p q else 0

def middle (N d b c : ℕ) (p q : Bool) : ℕ :=
  S N fun e => S N fun f =>
    if pair b c e f ∧ (p → e ≤ d) ∧ (q → f ≤ e) then
      keep (p && decide (d=e)) fun u => keep (q && decide (e=f)) fun v => lastRow N d e f u v else 0

def total (N : ℕ) : ℕ :=
  S N fun a => S N fun b => S N fun c => S N fun d =>
    if b ≤ a ∧ c ≤ b ∧ a ≤ d then
      bounds (decide (a=d)) b c fun r s =>
        keep (decide (a=b)) fun p => keep (decide (b=c)) fun q => middle N d r s p q else 0

set_option maxHeartbeats 1800000 in
lemma total_eq (n : ℕ) : a n = total (n+1) := by
  have r (P : Prop) [Decidable P] (f : Fin (n+1) → ℕ) :
      (if P then ∑ i, f i else 0) = ∑ i, if P then f i else 0 := by
    by_cases h : P <;> simp [h]
  rw [a,Finset.card_filter,total]
  simp only [S_eq,middle,lastRow,lastTwo,keep_eq,bounds_eq,decide_eq_true_eq,r]
  iterate 9
    rw [← (Fin.consEquiv fun _ => Fin (n+1)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Fintype.sum_unique,← ite_and]
  rename_i a _ b _ c _ d _ e _ f _ g _ h _ i _
  refine if_congr ?_ rfl rfl
  change good ![a.val,b.val,c.val,d.val,e.val,f.val,g.val,h.val,i.val] ↔ _
  simp only [good,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  rw [row,row,col,col]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  simp only [eq_comm (a:=b.val) (b:=a.val),eq_comm (a:=c.val) (b:=b.val),eq_comm (a:=e.val) (b:=d.val),eq_comm (a:=f.val) (b:=e.val)]
  tauto

section Patterns

variable {k : ℕ} (P : (Fin k → ℕ) → Prop) [DecidablePred P]

/-- The number of surjective patterns g : Fin k → Fin j with the property. -/
def pc (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun g : Fin k → Fin j => Function.Surjective g ∧ P (fun i => (g i : ℕ)))).card

variable {P}

/-- The arrays with image S correspond to the surjective patterns onto Fin S.card. -/
theorem fiber_card (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i)))
    {n : ℕ} (S : Finset (Fin (n + 1))) :
    ((Finset.univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).filter
      (fun x => Finset.univ.image x = S)).card = pc P S.card := by
  symm
  unfold pc
  apply Finset.card_bij (fun g _ => fun i => S.orderEmbOfFin rfl (g i))
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨hs, hp⟩ := hg
    refine ⟨?_, ?_⟩
    · have h := hP S.card ((S.orderEmbOfFin rfl).trans (Fin.valOrderEmb (n + 1)))
        (Fin.valOrderEmb S.card) g
      simp only [RelEmbedding.trans_apply, Fin.valOrderEmb_apply] at h
      exact h.2 hp
    · ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (g i)
      · intro hy
        have hy' : y ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hy
        obtain ⟨j, hj⟩ := hy'
        obtain ⟨i, hi⟩ := hs j
        exact ⟨i, by rw [hi, hj]⟩
  · intro g₁ _ g₂ _ h
    funext i
    exact (S.orderEmbOfFin rfl).injective (congrFun h i)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hp, himg⟩ := hx
    have hmem : ∀ i, x i ∈ S := fun i => by
      rw [← himg]
      exact Finset.mem_image_of_mem x (Finset.mem_univ i)
    have hx_eq : ∀ i, S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩) = x i := by
      intro i
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    refine ⟨fun i => (S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro j
        have hj : S.orderEmbOfFin rfl j ∈ Finset.univ.image x := by
          rw [himg]
          exact Finset.orderEmbOfFin_mem S rfl j
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨i, hi⟩ := hj
        refine ⟨i, ?_⟩
        apply (S.orderEmbOfFin rfl).injective
        show S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩) = S.orderEmbOfFin rfl j
        rw [hx_eq]
        exact hi
      · have h := hP S.card ((S.orderEmbOfFin rfl).trans (Fin.valOrderEmb (n + 1)))
          (Fin.valOrderEmb S.card) (fun i => (S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩)
        simp only [RelEmbedding.trans_apply, Fin.valOrderEmb_apply, hx_eq] at h
        exact h.1 hp
    · funext i
      exact hx_eq i

/-- The count of arrays as a sum over pattern sizes. -/
theorem count_eq (hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin k → Fin m),
      P (fun i => e₁ (g i)) ↔ P (fun i => e₂ (g i))) (n : ℕ) :
    (Finset.univ.filter (fun x : Fin k → Fin (n + 1) => P (fun i => (x i : ℕ)))).card =
      ∑ j ∈ Finset.range (k + 1), (n + 1).choose j * pc P j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin k → Fin (n + 1) => Finset.univ.image x)
    (t := Finset.univ) (by intro x _; simp)]
  refine (Finset.sum_congr rfl (fun S _ => fiber_card hP S)).trans ?_
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (f := pc P)]
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hz : ∀ j, k < j → pc P j = 0 := by
    intro j hj
    unfold pc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro g - ⟨hs, -⟩
    have := Fintype.card_le_of_surjective g hs
    simp only [Fintype.card_fin] at this
    omega
  have e1 : ∑ m ∈ Finset.range (n + 1 + 1), (n + 1).choose m * pc P m =
      ∑ m ∈ Finset.range (n + k + 2), (n + 1).choose m * pc P m := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have e2 : ∑ m ∈ Finset.range (k + 1), (n + 1).choose m * pc P m =
      ∑ m ∈ Finset.range (n + k + 2), (n + 1).choose m * pc P m := by
    apply Finset.sum_subset (Finset.range_subset_range.2 (by omega))
    intro m _ hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [hz m (by omega), mul_zero]
  rw [e1, e2]

end Patterns

lemma hP : ∀ (m : ℕ) (e₁ e₂ : Fin m ↪o ℕ) (g : Fin 9 → Fin m),
    good (fun i => e₁ (g i)) ↔ good (fun i => e₂ (g i)) := by
  intro m e₁ e₂ g
  simp only [good, lexLE, OrderEmbedding.lt_iff_lt, OrderEmbedding.le_iff_le,
    EmbeddingLike.apply_eq_iff_eq]

lemma expand (n : ℕ) :
    a n = ∑ j ∈ Finset.range 10, (n+1).choose j * pc good j := count_eq hP n

private def bt : Fin 9 → ℕ := ![1,20,322,3232,21331,103222,397460,1287672,3647349]

set_option maxHeartbeats 2500000 in
lemma bv (i : Fin 9) : a i = bt i := by
  rw [total_eq]
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 1800000 in
lemma samples (p : ℕ → ℕ) (p0 : p 0 = 0) (u : ℕ → ℕ)
    (exp : ∀ n : ℕ, u n = ∑ j ∈ Finset.range 10, (n+1).choose j * p j)
    (h : ∀ i : Fin 9, u i = bt i) :
    u 1 = 20 ∧ u 2 = 322 ∧ u 3 = 3232 ∧ u 4 = 21331 ∧ u 5 = 103222 ∧ u 6 = 397460 ∧ u 7 = 1287672 ∧ u 8 = 3647349 ∧ u 9 = 9281272 ∧ u 10 = 21642038 := by
  have h0 : u 0 = 1 := h 0
  have h1 : u 1 = 20 := h 1
  have h2 : u 2 = 322 := h 2
  have h3 : u 3 = 3232 := h 3
  have h4 : u 4 = 21331 := h 4
  have h5 : u 5 = 103222 := h 5
  have h6 : u 6 = 397460 := h 6
  have h7 : u 7 = 1287672 := h 7
  have h8 : u 8 = 3647349 := h 8
  simp only [exp,Finset.sum_range_succ,Finset.sum_range_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  norm_num [Nat.choose] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  omega

lemma values : a 1 = 20 ∧ a 2 = 322 ∧ a 3 = 3232 ∧ a 4 = 21331 ∧ a 5 = 103222 ∧ a 6 = 397460 ∧ a 7 = 1287672 ∧ a 8 = 3647349 ∧ a 9 = 9281272 ∧ a 10 = 21642038 :=
  samples (pc good) (by decide +kernel) a expand bv

set_option maxHeartbeats 3800000 in
theorem recurrence (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) - 210 * a (n - 4) + 252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) + 10 * a (n - 9) - a (n - 10) := by
  obtain ⟨q,rfl⟩ : ∃ q, n=q+11 := ⟨n-11,by omega⟩
  simp only [Nat.reduceSubDiff,expand,Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [Nat.choose_succ_succ,Nat.choose_zero_right]
  push_cast
  ring

set_option maxHeartbeats 2300000 in
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 10 =
      X * (20 + 122 * X + 912 * X ^ 2 + 1101 * X ^ 3 + 912 * X ^ 4 - 125 * X ^ 5 + 118 * X ^ 6 - 45 * X ^ 7 + 10 * X ^ 8 - X ^ 9) := by
  obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := values
  ext (_|_|_|_|_|_|_|_|_|_|_|m) <;>
    simp [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,pow_succ,mul_add,mul_sub,sub_mul,← mul_assoc,
      coeff_succ_mul_X,coeff_mul_C,coeff_X,-eq_intCast,← map_ofNat (C : ℤ →+* _)]
  have h := recurrence (m+11) (by omega)
  simp only [Nat.reduceSubDiff] at h
  linear_combination h

end OMA.S_oeis_a229775

open OMA.S_oeis_a229775 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229775.main := ⟨recurrence,gf⟩
