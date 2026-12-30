import OMAStatements.S_mo_179443

namespace OMA.S_mo_179443

open Finset

private abbrev Mask (n : ℕ) := Fin n → Bool

private lemma stage_cost_le {α β : Type} [Fintype β] (gate : β → Gate α) (k : ℕ)
    (h : ∀ i, (gate i).cost ≤ k) :
    (Circuit.stage inferInstance gate).cost ≤ Fintype.card β * k := by
  change (∑ i : β, (gate i).cost) ≤ _
  simpa using (Finset.sum_le_sum (s := (univ : Finset β)) fun i _ => h i)

/-- For each successive input register, append the table with that input added. -/
private def subsetSums : (n : ℕ) → Circuit (Fin n) (Mask n)
  | 0 => .stage inferInstance (fun _ => .zero)
  | n + 1 =>
      .seq (.wire (Sum.elim (fun _ : Unit => 0) Fin.succ))
        (.seq (.keep (subsetSums n)) (.stage inferInstance fun s =>
          if s 0 then .add (.inl ()) (.inr (Fin.tail s)) else .copy (.inr (Fin.tail s))))

private lemma subsetSums_eval (n : ℕ) (x : Fin n → ℂ) (s : Mask n) :
    (subsetSums n).eval x s = ∑ i : Fin n, if s i then x i else 0 := by
  induction n with
  | zero => simp [subsetSums, Circuit.eval, Gate.eval]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [subsetSums, Circuit.eval]
    cases s 0 <;> simp [Gate.eval, ih, Fin.tail] <;> rfl

private lemma subsetSums_cost (n : ℕ) : (subsetSums n).cost ≤ 2 * 2 ^ n := by
  induction n with
  | zero => simp [subsetSums, Circuit.cost, Gate.cost]
  | succ n ih =>
    change 0 + ((subsetSums n).cost + (Circuit.stage inferInstance _).cost) ≤ _
    refine (Nat.add_le_add_left (Nat.add_le_add ih
      (stage_cost_le _ 1 fun s => by split <;> simp [Gate.cost])) 0).trans ?_
    simp [pow_succ]
    omega

private def conjugates (n : ℕ) : Circuit (Input n) (Input n ⊕ Entry n) :=
  .stage inferInstance (Sum.elim Gate.copy (fun ij => .conj (.inl ij)))

private def entries (n : ℕ) : Circuit (Input n ⊕ Entry n) ((Fin n × Fin n) × Fin n) :=
  .stage inferInstance fun ((l, j), k) =>
    .prod [.inl (.inl (j, l)), .inr (k, l), .inl (.inr (k, j))]

private def rectangle (n : ℕ) : Circuit (Input n) ((Fin n × Mask n) × Mask n) :=
  .seq (conjugates n) <| .seq (entries n) <|
    .seq (.batch (ι := Fin n × Fin n) inferInstance (subsetSums n)) <|
    .seq (.wire (fun ((l, r), j) => ((l, j), r)))
      (.batch (ι := Fin n × Mask n) inferInstance (subsetSums n))

private def products (n : ℕ) : Circuit ((Fin n × Mask n) × Mask n) (Mask n × Mask n) :=
  .stage inferInstance fun (s, r) => .prod (.ofFn fun l => ((l, r), s))

private noncomputable def sign {n : ℕ} (s : Mask n) : ℂ := ∏ j, if s j then 1 else -1

private noncomputable def applySigns (n : ℕ) : Circuit (Mask n × Mask n) (Mask n × Mask n) :=
  .stage inferInstance fun p => if sign p.1 * sign p.2 = 1 then .copy p else .neg p

private noncomputable def total (n : ℕ) : Circuit (Mask n × Mask n) Unit :=
  .stage inferInstance fun _ => .sum univ.toList

private noncomputable def algorithm (n : ℕ) : Circuit (Input n) Unit :=
  .seq (rectangle n) <| .seq (products n) <| .seq (applySigns n) (total n)

private lemma algorithm_eval {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ) :
    (algorithm n).eval (inputs M T) () =
      ∑ r : Mask n, sign r * ∑ s : Mask n, sign s *
        ∏ l, ∑ j, ∑ k, if s j && r k then M j l * star (M k l) * T k j else 0 := by
  have h (s r : Mask n) : (sign s * sign r) ^ 2 = 1 := by
    simp [mul_pow, sign, ← prod_pow, ite_pow]
  have hr (l : Fin n) (s r : Mask n) : (rectangle n).eval (inputs M T) ((l, r), s) =
      ∑ j, ∑ k, if s j && r k then M j l * star (M k l) * T k j else 0 := by
    simp only [rectangle, Circuit.eval, subsetSums_eval]
    refine sum_congr rfl fun j _ => ?_
    cases s j <;> simp [entries, conjugates, Circuit.eval, Gate.eval, inputs, mul_assoc]
  simp only [algorithm, Circuit.eval, total, Gate.eval, sum_map_toList,
    Fintype.sum_prod_type_right, mul_sum (s := univ) _ (sign _)]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, mul_comm (sign r)]
  by_cases hs : sign s * sign r = 1
  rotate_left
  rw [(sq_eq_one_iff.1 (h s r)).resolve_left hs]
  all_goals simp [applySigns, products, Circuit.eval, Gate.eval, hs, Function.comp_def, hr, List.prod_ofFn]

private lemma cover_sum {n : ℕ} (F : (Fin n → Fin n) → ℂ) :
    (∑ s : Mask n, sign s * ∑ f, if ∀ l, s (f l) then F f else 0) =
      ∑ σ : Equiv.Perm (Fin n), F σ := by
  have h (f : Fin n → Fin n) : (∑ s : Mask n, sign s * if ∀ l, s (f l) then F f else 0) =
      if Function.Surjective f then F f else 0 := by
    have hp (s : Mask n) : (sign s * if ∀ l, s (f l) then F f else 0) =
        (∏ j, (if s j then 1 else -1) * if ∀ l, f l = j → s j then 1 else 0) * F f := by
      simp [sign, Fintype.prod_ite_zero]
    have hj (j : Fin n) : (∑ b : Bool, (if b then 1 else -1) * if ∀ l, f l = j → b then (1:ℂ) else 0) =
        if ∃ l, f l = j then 1 else 0 := by
      by_cases h : ∃ l, f l = j <;> simp [← not_exists, h]
    simp only [hp, ← sum_mul]
    rw [← Fintype.prod_sum fun j (b : Bool) => (if b then 1 else -1) * if ∀ l, f l = j → b then (1:ℂ) else 0]
    simp only [hj, Fintype.prod_ite_zero, prod_const_one, boole_mul]
    exact if_congr Iff.rfl rfl rfl
  simp only [mul_sum]
  rw [sum_comm]
  simp only [h]
  rw [eq_comm]
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin n) => ⇑σ) DFunLike.coe_injective _ _
    (fun f hf => if_neg fun hs => hf ?_) fun σ => (if_pos σ.surjective).symm
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.1 hs), rfl⟩

private lemma ryser {n : ℕ} (M T : Matrix (Fin n) (Fin n) ℂ) :
    (∑ r : Mask n, sign r * ∑ s : Mask n, sign s *
      ∏ l, ∑ j, ∑ k, if s j && r k then M j l * star (M k l) * T k j else 0) =
      tensorPermanent M T := by
  have h (s r : Mask n) :
      (∏ l, ∑ j, ∑ k, if s j && r k then M j l * star (M k l) * T k j else 0) =
        ∑ f : Fin n → Fin n, if ∀ l, s (f l) then ∑ g : Fin n → Fin n,
          if ∀ l, r (g l) then ∏ l, M (f l) l * star (M (g l) l) * T (g l) (f l) else 0 else 0 := by
    simp [Fintype.prod_sum, Fintype.prod_ite_zero, ite_and, sum_ite_irrel]
    congr!
  simp only [h, cover_sum]
  simp only [mul_sum (s := univ) _ (sign _)]
  rw [sum_comm]
  simp only [← mul_sum, cover_sum]
  rw [tensorPermanent]
  conv_rhs => rw [sum_comm]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun f =>
    Fintype.sum_equiv (Equiv.mulRight f⁻¹) _ _ fun g => Fintype.prod_equiv f _ _ fun l => by simp

private lemma algorithm_cost (n : ℕ) : (algorithm n).cost ≤ 16 * (n + 1) * 4 ^ n := by
  have hc : (conjugates n).cost ≤ _ := stage_cost_le _ 1 fun i => by cases i <;> simp [Gate.cost]
  have he : (entries n).cost ≤ _ := stage_cost_le _ 3 fun _ => le_rfl
  have hp : (products n).cost ≤ _ := stage_cost_le _ n fun _ => by simp [Gate.cost]
  have ha : (applySigns n).cost ≤ _ := stage_cost_le _ 1 fun _ => by split <;> simp [Gate.cost]
  have ht : (total n).cost ≤ _ := stage_cost_le _ (2 ^ n * 2 ^ n) fun _ => by simp [Gate.cost]
  have h1 := Nat.mul_le_mul_left (n * n) (subsetSums_cost n)
  have h2 := Nat.mul_le_mul_left (n * 2 ^ n) (subsetSums_cost n)
  simp only [algorithm, rectangle, Circuit.cost, zero_add]
  change (conjugates n).cost + ((entries n).cost +
    (Fintype.card (Fin n × Fin n) * (subsetSums n).cost +
      Fintype.card (Fin n × Mask n) * (subsetSums n).cost)) +
    ((products n).cost + ((applySigns n).cost + (total n).cost)) ≤ _
  simp [Entry, Input] at hc he hp ha ht ⊢
  have h : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h3 := Nat.mul_le_mul h h
  have h4 := Nat.mul_le_mul_left n h3
  have h5 := Nat.mul_le_mul_left (n * 2 ^ n) h
  rw [show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n]
  ring_nf at *
  omega

end OMA.S_mo_179443

open OMA.S_mo_179443 in
theorem OMA.solution : type_of% @OMA.S_mo_179443.main := by
  refine ⟨algorithm, fun n M T _ _ => by rw [algorithm_eval, ryser],
    fun m => ⟨32 * m + 1, fun n hn => (Nat.mul_le_mul_left m (algorithm_cost n)).trans ?_⟩⟩
  rw [← mul_assoc, sq]
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left m (show 16 * (n + 1) ≤ 32 * n by omega)).trans ?_)
  rw [← mul_assoc, mul_comm m]
  exact Nat.mul_le_mul_right n (by omega)
