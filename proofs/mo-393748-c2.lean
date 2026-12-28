import OMAStatements.S_mo_393748_c2
namespace OMA.P_mo_393748_c2
section combinatorics
open Equiv Equiv.Perm Finset

section comb
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def clen (σ : Perm α) (x : α) : ℕ := (univ.filter fun y => σ.SameCycle x y).card
def L (σ : Perm α) : ℕ := univ.sup fun x => clen σ x

lemma same_step (σ : Perm (Option α)) (z : α) :
    σ.SameCycle (some z) (some (removeNone σ z)) := by
  cases h : σ (some z) with
  | none =>
    refine ⟨2, ?_⟩
    rw [removeNone_none σ h, ← h]
    rfl
  | some w =>
    refine ⟨1, ?_⟩
    rw [removeNone_some σ ⟨w, h⟩]
    simp

lemma same_rem (σ : Perm (Option α)) (x y : α) :
    SameCycle (removeNone σ : Perm α) x y ↔ σ.SameCycle (some x) (some y) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    clear hn h
    induction n with
    | zero => rw [pow_zero]; exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (same_step σ _)
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    clear h
    induction n using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      match n, hn with
      | 0, hn => 
        have : x = y := by simpa using hn
        rw [this]
      | n+1, hn =>
        rw [pow_succ, Perm.mul_apply] at hn
        have h1 : SameCycle (removeNone σ : Perm α) x (removeNone σ x) := ⟨1, by simp⟩
        cases h : σ (some x) with
        | some w =>
          have hw : removeNone σ x = w := by
            have := removeNone_some σ ⟨w, h⟩
            rw [h] at this
            exact Option.some_inj.mp this
          rw [h] at hn
          rw [hw] at h1
          exact h1.trans (ih n (by omega) w hn)
        | none =>
          rw [h] at hn
          match n, hn with
          | 0, hn => simp at hn
          | k+1, hn =>
            rw [pow_succ, Perm.mul_apply, ← removeNone_none σ h] at hn
            exact h1.trans (ih k (by omega) _ hn)

lemma clen_rem (σ : Perm (Option α)) (x : α) :
    clen σ (some x) = clen (removeNone σ : Perm α) x + if σ.SameCycle (some x) none then 1 else 0 := by
  unfold clen
  rw [card_filter, card_filter, Fintype.sum_option, add_comm]
  simp only [same_rem]

lemma same_congr (e : α ≃ β) (σ : Perm α) (x y : α) :
    SameCycle (e.permCongr σ) (e x) (e y) ↔ σ.SameCycle x y := by
  have h : ∀ i : ℤ, (e.permCongr σ) ^ i = e.permCongr (σ ^ i) := fun i =>
    (map_zpow e.permCongrHom σ i).symm
  unfold SameCycle
  simp [h]

lemma clen_congr (e : α ≃ β) (σ : Perm α) (x : α) :
    clen (e.permCongr σ) (e x) = clen σ x := by
  unfold clen
  symm
  apply Finset.card_equiv e
  intro y
  simp only [mem_filter, mem_univ, true_and]
  exact (same_congr e σ x y).symm

lemma clen_same (σ : Perm α) {x y : α} (h : σ.SameCycle x y) : clen σ x = clen σ y := by
  unfold clen
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

lemma clen_pos (σ : Perm α) (x : α) : 0 < clen σ x :=
  Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, SameCycle.refl _ _⟩⟩

lemma le_L (σ : Perm α) (x : α) : clen σ x ≤ L σ := Finset.le_sup (f := fun x => clen σ x) (mem_univ x)

lemma L_le_card (σ : Perm α) : L σ ≤ Fintype.card α :=
  Finset.sup_le fun _ _ => Finset.card_le_univ _

lemma L_congr (e : α ≃ β) (σ : Perm α) : L (e.permCongr σ) = L σ := by
  apply le_antisymm
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [clen_congr]; exact le_L _ _
  · refine Finset.sup_le fun x _ => ?_
    rw [← clen_congr e]; exact le_L _ _

lemma avg_point (σ : Perm (Option α)) :
    Fintype.card α * L σ ≤ ∑ i : Option α,
      L (removeNone ((swap none i).permCongr σ) : Perm α) := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_sup (univ : Finset (Option α)) univ_nonempty
    (fun x => clen σ x)
  have hL : L σ = clen σ x0 := hx0
  have key : ∀ i : Option α, L σ ≤ L (removeNone ((swap none i).permCongr σ) : Perm α)
      + if σ.SameCycle x0 i then 1 else 0 := by
    intro i
    by_cases hy : ∃ y, y ≠ i ∧ σ.SameCycle x0 y
    · obtain ⟨y, hyi, hy⟩ := hy
      have h1 : swap none i y ≠ none := by
        intro h
        apply hyi
        have := congrArg (swap none i) h
        simpa using this
      obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp h1
      have h2 := clen_rem ((swap none i).permCongr σ) x'
      rw [← hx', clen_congr, ← clen_same σ hy, ← hL] at h2
      have h3 : SameCycle ((swap none i).permCongr σ) (swap none i y) none ↔ σ.SameCycle x0 i := by
        have := same_congr (swap none i) σ y i
        rw [swap_apply_right] at this
        rw [this]
        exact ⟨fun h => hy.trans h, fun h => hy.symm.trans h⟩
      simp only [h3] at h2
      rw [h2]
      gcongr
      exact le_L _ _
    · push Not at hy
      have h1 : x0 = i := by
        by_contra h
        exact hy x0 h (SameCycle.refl _ _)
      have h2 : clen σ x0 ≤ 1 := by
        unfold clen
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [mem_filter, mem_univ, true_and] at ha hb
        have ha' : a = i := by by_contra h; exact hy a h ha
        have hb' : b = i := by by_contra h; exact hy b h hb
        rw [ha', hb']
      rw [hL, if_pos (h1 ▸ SameCycle.refl _ _)]
      omega
  have h := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Option α))) => key i
  rw [Finset.sum_add_distrib, ← card_filter] at h
  change _ ≤ _ + clen σ x0 at h
  rw [← hL] at h
  simp only [sum_const, card_univ, Fintype.card_option, smul_eq_mul] at h
  nlinarith

lemma sum_dec {M : Type} [AddCommMonoid M] (F : Perm (Option α) → M) :
    ∑ σ, F σ = ∑ o : Option α, ∑ τ : Perm α, F (decomposeOption.symm (o, τ)) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp decomposeOption.symm]

lemma dec_none (o : Option α) (τ : Perm α) : decomposeOption.symm (o, τ) none = o := by
  have := congrArg Prod.fst (decomposeOption.apply_symm_apply (o, τ))
  simpa using this

lemma dec_rem (o : Option α) (τ : Perm α) : removeNone (decomposeOption.symm (o, τ)) = τ := by
  have := congrArg Prod.snd (decomposeOption.apply_symm_apply (o, τ))
  simpa using this

lemma avg_sum : Fintype.card α * ∑ σ : Perm (Option α), L σ ≤
    (Fintype.card α + 1) ^ 2 * ∑ τ : Perm α, L τ := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun σ _ => avg_point σ).trans ?_
  rw [Finset.sum_comm]
  have h : ∀ i : Option α, ∑ σ : Perm (Option α), L (removeNone ((swap none i).permCongr σ) : Perm α)
      = (Fintype.card α + 1) * ∑ τ : Perm α, L τ := by
    intro i
    rw [Equiv.sum_comp ((swap none i).permCongr) (fun σ => L (removeNone σ : Perm α)), sum_dec]
    simp only [dec_rem, sum_const, card_univ, Fintype.card_option, smul_eq_mul]
  simp only [h, sum_const, card_univ, Fintype.card_option, smul_eq_mul]
  apply le_of_eq; ring

variable (α) in
def A (m : ℕ) : ℕ := (univ.filter fun σ : Perm α => ∀ x, clen σ x ≤ m).card
def G (a : α) (k m : ℕ) : ℕ :=
  (univ.filter fun σ : Perm α => clen σ a = k ∧ ∀ x, ¬ σ.SameCycle a x → clen σ x ≤ m).card

lemma A_congr (e : α ≃ β) (m : ℕ) : A α m = A β m := by
  apply Finset.card_equiv e.permCongr
  intro σ
  simp only [mem_filter, mem_univ, true_and]
  rw [← e.forall_congr_right (q := fun y => clen (e.permCongr σ) y ≤ m)]
  simp only [clen_congr]

lemma G_congr (e : α ≃ β) (a : α) (k m : ℕ) : G a k m = G (e a) k m := by
  apply Finset.card_equiv e.permCongr
  intro σ
  simp only [mem_filter, mem_univ, true_and]
  rw [← e.forall_congr_right (q := fun y => ¬ SameCycle (e.permCongr σ) (e a) y →
    clen (e.permCongr σ) y ≤ m)]
  simp only [clen_congr, same_congr]

lemma G_zero (a : α) (m : ℕ) : G a 0 m = 0 := by
  unfold G
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ h
  have := clen_pos σ a
  omega

lemma G_none (k m : ℕ) : G (none : Option α) (k+1) m =
    (if k = 0 then A α m else 0) + ∑ a : α, G a k m := by
  unfold G A
  rw [card_filter, sum_dec, Fintype.sum_option]
  congr 1
  · have h1 : ∀ τ : Perm α, ∀ y, SameCycle (decomposeOption.symm (none, τ)) none y ↔ y = none := by
      intro τ y
      constructor
      · intro h
        have : Function.IsFixedPt (decomposeOption.symm (none, τ)) none := dec_none none τ
        exact (h.eq_of_left this).symm
      · rintro rfl; exact SameCycle.refl _ _
    have h2 : ∀ τ : Perm α, clen (decomposeOption.symm (none, τ)) none = 1 := by
      intro τ
      unfold clen
      rw [Finset.card_eq_one]
      exact ⟨none, by ext y; rw [mem_filter, h1, mem_singleton]; simp⟩
    have h3 : ∀ τ : Perm α, ∀ x, clen (decomposeOption.symm (none, τ)) (some x) = clen τ x := by
      intro τ x
      rw [clen_rem, dec_rem, if_neg, add_zero]
      intro h
      have := (h1 τ _).mp h.symm
      simp at this
    simp only [h2, h1, Option.forall, h3]
    by_cases hk : k = 0
    · subst hk
      rw [if_pos rfl, card_filter]
      apply Finset.sum_congr rfl
      intro τ _
      congr 1
      simp
    · have : ¬ (1 = k + 1) := by omega
      simp [this, hk]
  · apply Finset.sum_congr rfl
    intro a _
    rw [card_filter]
    apply Finset.sum_congr rfl
    intro τ _
    have h0 : SameCycle (decomposeOption.symm (some a, τ)) none (some a) :=
      ⟨1, by rw [zpow_one]; exact dec_none _ _⟩
    have h1 : clen (decomposeOption.symm (some a, τ)) none = clen τ a + 1 := by
      rw [clen_same _ h0, clen_rem, dec_rem, if_pos h0.symm]
    have h2 : ∀ x, SameCycle (decomposeOption.symm (some a, τ)) none (some x) ↔ SameCycle τ a x := by
      intro x
      have := same_rem (decomposeOption.symm (some a, τ)) a x
      rw [dec_rem] at this
      rw [this]
      exact ⟨fun h => h0.symm.trans h, fun h => h0.trans h⟩
    have h3 : ∀ x, ¬ SameCycle τ a x → clen (decomposeOption.symm (some a, τ)) (some x) = clen τ x := by
      intro x hx
      rw [clen_rem, dec_rem, if_neg, add_zero]
      intro h
      exact hx ((h2 x).mp h.symm)
    congr 1
    simp only [h1, Option.forall, h2, add_left_inj, SameCycle.refl, not_true_eq_false,
      IsEmpty.forall_iff, true_and, eq_iff_iff]
    refine and_congr_right fun _ => forall_congr' fun x => ?_
    exact ⟨fun h hx => h3 x hx ▸ h hx, fun h hx => (h3 x hx).symm ▸ h hx⟩

lemma A_fiber (a : α) (m : ℕ) : A α m = ∑ k ∈ range m, G a (k+1) m := by
  unfold A G
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => clen σ a - 1) (t := range m)]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    congr 1
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    have hp := clen_pos σ a
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, fun x _ => h1 x⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun x => ?_, by omega⟩
      by_cases hx : σ.SameCycle a x
      · rw [← clen_same σ hx]; omega
      · exact h2 x hx
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ
    have hp := clen_pos σ a
    have := hσ a
    simp only [coe_range, Set.mem_Iio]
    omega

end comb

/-- probability that all cycles have length at most `m`. -/
noncomputable def p (n m : ℕ) : ℝ := (A (Fin n) m : ℝ) / (n.factorial : ℝ)

lemma g_succ (n k m : ℕ) : G (0 : Fin (n+1)) (k+1) m =
    (if k = 0 then A (Fin n) m else 0) + ∑ a : Fin n, G a k m := by
  rw [← G_none, G_congr (finSuccEquiv n).symm]
  simp

lemma g_real (n k m : ℕ) : (G (0 : Fin (n+1)) (k+1) m : ℝ) / (n.factorial : ℝ) =
    if k ≤ n then p (n - k) m else 0 := by
  induction k generalizing n with
  | zero =>
    rw [g_succ]
    simp [G_zero, p]
  | succ k ih =>
    rw [g_succ]
    cases n with
    | zero => simp
    | succ n =>
      have h : ∀ a : Fin (n+1), G a (k+1) m = G (0 : Fin (n+1)) (k+1) m := by
        intro a
        rw [G_congr (swap a 0)]
        simp
      simp only [h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have := ih n
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, zero_add,
        Nat.add_le_add_iff_right, Nat.add_sub_add_right]
      rw [← this, Nat.factorial_succ]
      push_cast
      have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp

lemma p_rec (n m : ℕ) : ((n : ℝ) + 1) * p (n+1) m =
    ∑ k ∈ range m, if k ≤ n then p (n - k) m else 0 := by
  simp only [← g_real]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← A_fiber, p, Nat.factorial_succ]
  push_cast
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma p_zero (m : ℕ) : p 0 m = 1 := by
  simp [p, A]

lemma p_nonneg (n m : ℕ) : 0 ≤ p n m := by unfold p; positivity

lemma p_le_one (n m : ℕ) : p n m ≤ 1 := by
  unfold p
  rw [div_le_one (by positivity)]
  have : A (Fin n) m ≤ Fintype.card (Perm (Fin n)) := Finset.card_le_univ _
  rw [Fintype.card_perm, Fintype.card_fin] at this
  exact_mod_cast this

noncomputable def E (n : ℕ) : ℝ := (∑ π : Perm (Fin n), (L π : ℝ)) / (n.factorial : ℝ)

lemma E_eq (n : ℕ) : HasSum (fun m => 1 - p n m) (E n) := by
  have h0 : ∀ m, 1 - p n m = (∑ π : Perm (Fin n), if m < L π then (1:ℝ) else 0) / (n.factorial : ℝ) := by
    intro m
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) = ∑ π : Perm (Fin n), (1:ℝ) := by
      simp [Fintype.card_perm]
    have h3 : (A (Fin n) m : ℝ) = ∑ π : Perm (Fin n), if L π ≤ m then (1:ℝ) else 0 := by
      unfold A
      rw [card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro π _
      congr 1
      simp [L, Finset.sup_le_iff]
    unfold p
    rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1, one_mul, h3]
    nth_rw 1 [h2]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro π _
    by_cases h : L π ≤ m
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  simp only [h0]
  unfold E
  apply HasSum.div_const
  apply hasSum_sum
  intro π _
  have : (L π : ℝ) = ∑ m ∈ range (L π), if m < L π then (1:ℝ) else 0 := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))]
    · simp
    · intro m hm; simp [mem_range.mp hm]
  rw [this]
  apply hasSum_sum_of_ne_finset_zero
  intro m hm
  simp at hm
  simp [hm]

lemma E_nonneg (n : ℕ) : 0 ≤ E n := by unfold E; positivity

lemma E_le (n : ℕ) : E n ≤ n := by
  unfold E
  rw [div_le_iff₀ (by positivity)]
  calc ∑ π : Perm (Fin n), (L π : ℝ) ≤ ∑ π : Perm (Fin n), (n : ℝ) := by
        apply Finset.sum_le_sum
        intro π _
        have := L_le_card π
        rw [Fintype.card_fin] at this
        exact_mod_cast this
    _ = _ := by simp [Fintype.card_perm, mul_comm]

lemma E_anti (n : ℕ) : (n:ℝ) * E (n+1) ≤ (n+1) * E n := by
  have h := avg_sum (α := Fin n)
  have h2 : ∑ σ : Perm (Option (Fin n)), L σ = ∑ σ : Perm (Fin (n+1)), L σ := by
    rw [← Equiv.sum_comp (finSuccEquiv n).symm.permCongr]
    simp only [L_congr]
  rw [h2, Fintype.card_fin] at h
  have h' : (n:ℝ) * ∑ σ : Perm (Fin (n+1)), (L σ : ℝ) ≤ (n+1)^2 * ∑ σ : Perm (Fin n), (L σ : ℝ) := by
    exact_mod_cast h
  unfold E
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ]
  push_cast
  have : (0:ℝ) < n.factorial := by positivity
  nlinarith

end combinatorics
end OMA.P_mo_393748_c2
namespace OMA.P_mo_393748_c2
section analysis
open MeasureTheory Filter Topology Set

lemma hs_congr {f h : ℕ → ℝ} {a b : ℝ} (H : HasSum f a) (hf : ∀ n, h n = f n) (hab : b = a) :
    HasSum h b := by
  have : h = f := funext hf
  rw [this, hab]; exact H

lemma gf (m : ℕ) (q : ℕ → ℝ) (h0 : q 0 = 1) (hb : ∀ n, |q n| ≤ 1)
    (hr : ∀ n : ℕ, ((n:ℝ)+1) * q (n+1) = ∑ k ∈ Finset.range m, if k ≤ n then q (n-k) else 0)
    {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => q n * z ^ n) (Real.exp (∑ k ∈ Finset.range m, z ^ (k+1) / ((k:ℝ)+1))) := by
  have hs : ∀ y : ℝ, |y| < 1 → Summable (fun n => q n * y ^ n) := by
    intro y hy
    apply Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg y) hy)
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_left (by positivity) (hb n)
  set f : ℝ → ℝ := fun y => ∑' n, q n * y ^ n with hf
  have hd : ∀ y : ℝ, |y| < 1 → HasDerivAt f ((∑ k ∈ Finset.range m, y ^ k) * f y) y := by
    intro y hy
    obtain ⟨r, hr1, hr2⟩ := exists_between hy
    have hr0 : 0 < r := (abs_nonneg y).trans_lt hr1
    have hu : Summable (fun n : ℕ => (n:ℝ) * r ^ (n-1)) := by
      rw [← summable_nat_add_iff 1]
      have h1 : Summable (fun n : ℕ => (n:ℝ) * r ^ n) :=
        (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_pos hr0])).summable
      have h2 := h1.add (summable_geometric_of_lt_one hr0.le hr2)
      refine h2.congr fun n => ?_
      have e : n + 1 - 1 = n := rfl
      rw [e]
      push_cast
      ring
    have key := hasDerivAt_tsum_of_isPreconnected (g := fun (n:ℕ) (y:ℝ) => q n * y ^ n)
      (g' := fun (n:ℕ) (y:ℝ) => q n * ((n:ℝ) * y ^ (n-1))) (y₀ := 0) (y := y) hu
      (Metric.isOpen_ball (x := (0:ℝ)) (ε := r)) (convex_ball _ _).isPreconnected
      (fun n y _ => (hasDerivAt_pow n y).const_mul (q n))
      (by
        intro n y hy
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
        calc |q n| * ((n:ℝ) * |y| ^ (n-1)) ≤ 1 * ((n:ℝ) * r ^ (n-1)) := by
              gcongr
              exact hb n
          _ = _ := one_mul _)
      (by simpa using hr0) (hs 0 (by simp)) (by simpa using hr1)
    have hsd : Summable (fun n : ℕ => q n * ((n:ℝ) * y ^ (n-1))) := by
      apply Summable.of_norm_bounded hu
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      calc |q n| * ((n:ℝ) * |y| ^ (n-1)) ≤ 1 * ((n:ℝ) * r ^ (n-1)) := by
            gcongr
            exact hb n
        _ = _ := one_mul _
    have e1 : ∑' n : ℕ, q n * ((n:ℝ) * y ^ (n-1)) = (∑ k ∈ Finset.range m, y ^ k) * f y := by
      rw [hsd.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
      have e2 : ∀ k : ℕ, HasSum (fun n => if k ≤ n then q (n-k) * y ^ n else 0) (y ^ k * f y) := by
        intro k
        have h1 := ((hs y hy).hasSum.mul_left (y ^ k))
        have h2 := (hasSum_nat_add_iff (f := fun n => if k ≤ n then q (n-k) * y ^ n else 0) k
          (g := y ^ k * f y)).mp (by
            refine hs_congr h1 (fun n => ?_) rfl
            rw [if_pos (Nat.le_add_left k n), Nat.add_sub_cancel, pow_add]
            ring)
        have h3 : ∑ i ∈ Finset.range k, (if k ≤ i then q (i-k) * y ^ i else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [if_neg]
          have := Finset.mem_range.mp hi
          omega
        rwa [h3, add_zero] at h2
      have e3 := hasSum_sum (s := Finset.range m) (fun k _ => e2 k)
      rw [Finset.sum_mul, ← e3.tsum_eq]
      apply tsum_congr
      intro n
      have := hr n
      push_cast
      calc q (n+1) * (((n:ℝ)+1) * y ^ n) = (((n:ℝ)+1) * q (n+1)) * y ^ n := by ring
        _ = _ := by
          rw [this, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          split_ifs <;> simp
    rw [e1] at key
    exact key
  set P : ℝ → ℝ := fun y => ∑ k ∈ Finset.range m, y ^ (k+1) / ((k:ℝ)+1) with hP
  have hPd : ∀ y : ℝ, HasDerivAt P (∑ k ∈ Finset.range m, y ^ k) y := by
    intro y
    apply HasDerivAt.fun_sum
    intro k _
    have h := (hasDerivAt_pow (k+1) y).div_const ((k:ℝ)+1)
    refine h.congr_deriv ?_
    have : (k:ℝ)+1 ≠ 0 := by positivity
    have e : k + 1 - 1 = k := rfl
    rw [e]
    push_cast
    field_simp
  have hH : ∀ y : ℝ, |y| < 1 → HasDerivAt (fun y => f y * Real.exp (-P y)) 0 y := by
    intro y hy
    have h := (hd y hy).mul ((hPd y).neg.exp)
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hc := IsOpen.is_const_of_deriv_eq_zero (f := fun y => f y * Real.exp (-P y))
    (s := Metric.ball (0:ℝ) 1) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected
    (fun y hy => ((hH y (by simpa using hy)).differentiableAt).differentiableWithinAt)
    (fun y hy => (hH y (by simpa using hy)).deriv)
    (x := z) (y := 0) (by simpa using hz) (by simp)
  have hf0 : f 0 = 1 := by
    rw [hf]
    simp only
    rw [tsum_eq_single 0]
    · simp [h0]
    · intro n hn; simp [hn]
  have hP0 : P 0 = 0 := by simp [hP]
  simp only [hf0, hP0, neg_zero, Real.exp_zero, mul_one] at hc
  have h2 : f z = Real.exp (P z) := by
    rw [Real.exp_neg] at hc
    have := Real.exp_pos (P z)
    field_simp at hc
    exact hc
  rw [← h2]
  exact (hs z hz).hasSum

lemma int_le_sum {φ : ℝ → ℝ} {a S : ℝ} {c : ℕ → ℝ} (hφ : AntitoneOn φ (Ici a))
    (hi : IntegrableOn φ (Ioi a)) (hc : ∀ i : ℕ, φ (a + i) ≤ c i) (hS : HasSum c S) :
    ∫ x in Ioi a, φ x ≤ S := by
  have h1 := intervalIntegral_tendsto_integral_Ioi a hi
    (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
  refine le_of_tendsto_of_tendsto' h1 hS.tendsto_sum_nat fun N => ?_
  exact (AntitoneOn.integral_le_sum (hφ.mono Icc_subset_Ici_self)).trans
    (Finset.sum_le_sum fun i _ => hc i)

lemma sum_le_int {φ : ℝ → ℝ} {a S : ℝ} {c : ℕ → ℝ} (hφ : AntitoneOn φ (Ici a))
    (hi : IntegrableOn φ (Ioi a)) (hc : ∀ i : ℕ, c i ≤ φ (a + (i + 1 : ℕ))) (hS : HasSum c S) :
    S ≤ ∫ x in Ioi a, φ x := by
  have h1 := intervalIntegral_tendsto_integral_Ioi a hi
    (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
  refine le_of_tendsto_of_tendsto' hS.tendsto_sum_nat h1 fun N => ?_
  exact (Finset.sum_le_sum fun i _ => hc i).trans
    (AntitoneOn.sum_le_integral (hφ.mono Icc_subset_Ici_self))

noncomputable def E1 (t : ℝ) : ℝ := ∫ u in Ioi t, Real.exp (-u) / u
noncomputable def g (t : ℝ) : ℝ := 1 - Real.exp (-E1 t)

lemma E1_int {t : ℝ} (ht : 0 < t) : IntegrableOn (fun u => Real.exp (-u) / u) (Ioi t) := by
  have h := (integrableOn_exp_neg_Ioi t).div_const t
  refine Integrable.mono' h ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact (ht.trans hx).ne'
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
    have hu' : t < u := hu
    have : 0 < u := ht.trans hu'
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    gcongr

lemma E1_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ E1 t := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  have : 0 < u := ht.trans_lt hu
  positivity

lemma E1_anti : AntitoneOn E1 (Ioi 0) := by
  intro a ha b hb hab
  apply setIntegral_mono_set (E1_int ha)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
    have : 0 < u := lt_trans ha hu
    simp only [Pi.zero_apply]
    positivity
  · exact (Ioi_subset_Ioi hab).eventuallyLE

lemma E1_le {t : ℝ} (ht : 1 ≤ t) : E1 t ≤ Real.exp (-t) := by
  rw [← integral_exp_neg_Ioi t]
  apply setIntegral_mono_on (E1_int (by linarith)) (integrableOn_exp_neg_Ioi t) measurableSet_Ioi
  intro u hu
  have : t < u := hu
  exact div_le_self (Real.exp_pos _).le (by linarith)

lemma E1_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt E1 (-(Real.exp (-t) / t)) t := by
  have hc : ContinuousOn (fun u => Real.exp (-u) / u) (Ioi 0) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact (ne_of_gt hx)
  have h1 : ∀ᶠ x in 𝓝 t, E1 1 - ∫ u in (1:ℝ)..x, Real.exp (-u) / u = E1 x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have := intervalIntegral.integral_Ioi_sub_Ioi' (f := fun u => Real.exp (-u) / u) (μ := volume)
      (a := 1) (b := x) (E1_int one_pos) (E1_int hx)
    unfold E1
    linarith
  have h2 : HasDerivAt (fun x => ∫ u in (1:ℝ)..x, Real.exp (-u) / u) (Real.exp (-t) / t) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      apply hc.mono
      intro x hx
      rw [uIcc, mem_Icc] at hx
      exact lt_of_lt_of_le (lt_min one_pos ht) hx.1
    · exact hc.stronglyMeasurableAtFilter isOpen_Ioi t ht
    · exact hc.continuousAt (Ioi_mem_nhds ht)
  exact (h2.const_sub (E1 1)).congr_of_eventuallyEq (h1.mono fun x hx => hx.symm)

lemma g_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  unfold g
  have : Real.exp (-E1 t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [E1_nonneg ht])
  linarith

lemma g_le_one (t : ℝ) : g t ≤ 1 := by
  unfold g
  linarith [Real.exp_pos (-E1 t)]

lemma g_le {t : ℝ} : g t ≤ Real.exp (1 - t) := by
  rcases le_total t 1 with h | h
  · exact (g_le_one t).trans (Real.one_le_exp (by linarith))
  · have h1 := E1_le h
    have h2 := Real.add_one_le_exp (-E1 t)
    have h3 : Real.exp (-t) ≤ Real.exp (1 - t) := Real.exp_le_exp.mpr (by linarith)
    unfold g
    linarith

lemma g_anti : AntitoneOn g (Ioi 0) := by
  intro a ha b hb hab
  have := E1_anti ha hb hab
  unfold g
  gcongr

lemma g_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt g (-(Real.exp (-t - E1 t) / t)) t := by
  have h := ((E1_deriv ht).neg.exp).const_sub 1
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  rw [sub_eq_add_neg (-t), Real.exp_add]
  ring

lemma exp_one_sub_int : IntegrableOn (fun t => Real.exp (1 - t)) (Ioi 0) := by
  have h := (integrableOn_exp_neg_Ioi 0).const_mul (Real.exp 1)
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only
  rw [← Real.exp_add]; congr 1

lemma g_int : IntegrableOn g (Ioi 0) := by
  refine Integrable.mono' exp_one_sub_int ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact fun t ht => (g_deriv ht).continuousAt.continuousWithinAt
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg (le_of_lt hu))]
    exact g_le

lemma gd_eq : ∫ t in Ioi (0:ℝ), Real.exp (-t - E1 t) = ∫ t in Ioi (0:ℝ), g t := by
  have hi : IntegrableOn (fun t => Real.exp (-t - E1 t)) (Ioi 0) := by
    refine Integrable.mono' (integrableOn_exp_neg_Ioi 0) ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro t ht
      have := (E1_deriv ht).continuousAt
      apply ContinuousAt.continuousWithinAt
      fun_prop
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by linarith [E1_nonneg (le_of_lt hu)])
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t => t * g t)
    (f' := fun t => g t - Real.exp (-t - E1 t)) (a := 0) (m := 0) ?_ ?_ (g_int.sub hi) ?_
  · rw [integral_sub g_int hi] at h
    simp only [zero_mul, sub_zero] at h
    linarith
  · unfold ContinuousWithinAt
    simp only [zero_mul]
    have h1 : Tendsto (fun t : ℝ => t) (𝓝[Ici 0] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_nonneg ht (g_nonneg ht)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_le_of_le_one_right ht (g_le_one t)
  · intro t ht
    have ht' : 0 < t := ht
    have h := (hasDerivAt_id t).mul (g_deriv ht')
    refine h.congr_deriv ?_
    have e : t * -(Real.exp (-t - E1 t) / t) = -Real.exp (-t - E1 t) := by field_simp
    simp only [id]
    rw [e]
    ring
  · have h1 : Tendsto (fun t : ℝ => Real.exp 1 * (t ^ 1 * Real.exp (-t))) atTop (𝓝 (Real.exp 1 * 0)) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul _
    rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonneg ht (g_nonneg ht)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      have := mul_le_mul_of_nonneg_left (g_le (t := t)) ht
      rw [sub_eq_add_neg, Real.exp_add] at this
      linarith

/-- the tail of the logarithm series. -/
noncomputable def T (s : ℝ) (m : ℕ) : ℝ := ∑' k : ℕ, Real.exp (-s) ^ (k + m + 1) / (((k + m : ℕ) : ℝ) + 1)

lemma T_hasSum {s : ℝ} (hs : 0 < s) (m : ℕ) :
    HasSum (fun k : ℕ => Real.exp (-s) ^ (k + m + 1) / (((k + m : ℕ) : ℝ) + 1)) (T s m) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-s))
    (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith))
  exact ((summable_nat_add_iff m).mpr h.summable).hasSum

lemma T_add {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∑ k ∈ Finset.range m, Real.exp (-s) ^ (k + 1) / ((k : ℝ) + 1) + T s m
      = - Real.log (1 - Real.exp (-s)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-s))
    (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith))
  rw [← h.tsum_eq]
  exact h.summable.sum_add_tsum_nat_add m

lemma phi_eq {s x : ℝ} (hs : 0 < s) :
    s * (Real.exp (-(s * x)) / (s * x)) = Real.exp (-(s * x)) / x := by
  field_simp

lemma phi_int {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    IntegrableOn (fun x => Real.exp (-(s * x)) / x) (Ioi a) ∧
    ∫ x in Ioi a, Real.exp (-(s * x)) / x = E1 (s * a) := by
  have h1 := (integrableOn_Ioi_comp_mul_left_iff (fun u => Real.exp (-u) / u) a hs).mpr
    (E1_int (mul_pos hs ha))
  have h2 := integral_comp_mul_left_Ioi (fun u => Real.exp (-u) / u) a hs
  constructor
  · exact Integrable.congr (h1.const_mul s) (Eventually.of_forall fun x => phi_eq hs)
  · have h3 : ∫ x in Ioi a, Real.exp (-(s * x)) / x = ∫ x in Ioi a, s * (Real.exp (-(s * x)) / (s * x)) := by
      simp only [phi_eq hs]
    rw [h3, integral_const_mul, h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rfl

lemma phi_anti {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    AntitoneOn (fun x => Real.exp (-(s * x)) / x) (Ici a) := by
  intro x hx y hy hxy
  have hx' : 0 < x := lt_of_lt_of_le ha hx
  simp only
  gcongr

lemma T_ge {s : ℝ} (hs : 0 < s) (m : ℕ) : E1 (s * (1 + m)) ≤ T s m := by
  have hm : (0:ℝ) < 1 + m := by positivity
  rw [← (phi_int hs hm).2]
  apply int_le_sum (phi_anti hs hm) (phi_int hs hm).1 _ (T_hasSum hs m)
  intro i
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  push_cast
  congr 1
  · congr 1; ring
  · ring

lemma T_le {s : ℝ} (hs : 0 < s) (m : ℕ) : T s (m+1) ≤ E1 (s * (1 + m)) := by
  have hm : (0:ℝ) < 1 + m := by positivity
  rw [← (phi_int hs hm).2]
  apply sum_le_int (phi_anti hs hm) (phi_int hs hm).1 _ (T_hasSum hs (m+1))
  intro i
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  push_cast
  congr 1
  · congr 1; ring
  · ring

lemma gs_anti {s : ℝ} (hs : 0 < s) : AntitoneOn (fun x => g (s * x)) (Ici 1) := by
  intro x hx y hy hxy
  have hx' : (0:ℝ) < x := lt_of_lt_of_le one_pos hx
  have hy' : (0:ℝ) < y := lt_of_lt_of_le one_pos hy
  have h1 : s * x ∈ Ioi (0:ℝ) := mul_pos hs hx'
  have h2 : s * y ∈ Ioi (0:ℝ) := mul_pos hs hy'
  have h3 : s * x ≤ s * y := mul_le_mul_of_nonneg_left hxy hs.le
  exact g_anti h1 h2 h3

lemma gs_int {s : ℝ} (hs : 0 < s) : IntegrableOn (fun x => g (s * x)) (Ioi 1) ∧
    s * ∫ x in Ioi (1:ℝ), g (s * x) = ∫ t in Ioi s, g t := by
  have h0 : (0:ℝ) ≤ s * 1 := by linarith
  have h2 : IntegrableOn g (Ioi (s * 1)) := g_int.mono_set (Ioi_subset_Ioi h0)
  have h1 := (integrableOn_Ioi_comp_mul_left_iff g 1 hs).mpr h2
  refine ⟨h1, ?_⟩
  have h3 := integral_comp_mul_left_Ioi g 1 hs
  rw [h3, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_one]

lemma Q_bounds {s Q : ℝ} (hs : 0 < s) (hQ : HasSum (fun m => 1 - Real.exp (-T s m)) Q) :
    ∫ t in Ioi s, g t ≤ s * Q ∧ s * Q ≤ 2 * s + ∫ t in Ioi s, g t := by
  rw [← (gs_int hs).2]
  constructor
  · gcongr
    apply int_le_sum (gs_anti hs) (gs_int hs).1 _ hQ
    intro i
    unfold g
    have := T_ge hs i
    gcongr
  · have h2 := (hasSum_nat_add_iff' 2).mpr hQ
    have h3 := sum_le_int (gs_anti hs) (gs_int hs).1 (c := fun i => 1 - Real.exp (-T s (i+2))) (by
      intro i
      unfold g
      have := T_le hs (i+1)
      have e : i + 2 = i + 1 + 1 := rfl
      rw [e]
      gcongr) h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3
    have h4 := Real.exp_pos (-T s 0)
    have h5 := Real.exp_pos (-T s 1)
    nlinarith

lemma Q_lim (Q : ℝ → ℝ) (hQ : ∀ s, 0 < s → HasSum (fun m => 1 - Real.exp (-T s m)) (Q s)) :
    Tendsto (fun s => (1 - Real.exp (-s)) * Q s) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0:ℝ), g t)) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun s => ∫ t in Ioi s, g t) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0:ℝ), g t)) := by
    have h : Tendsto (fun s => (∫ t in Ioi (0:ℝ), g t) - ∫ t in (0:ℝ)..s, g t) (𝓝[>] 0)
        (𝓝 ((∫ t in Ioi (0:ℝ), g t) - 0)) := by
      apply Tendsto.const_sub
      apply squeeze_zero_norm' _ hid
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (0:ℝ) < s := hs
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := 1) (f := g) (by
        intro x hx
        rw [uIoc_of_le hs'.le] at hx
        rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg hx.1.le)]
        exact g_le_one x)
      rwa [sub_zero, one_mul, abs_of_pos hs'] at this
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have := intervalIntegral.integral_Ioi_sub_Ioi' (f := g) (μ := volume)
      (a := 0) (b := s) g_int (g_int.mono_set (Ioi_subset_Ioi (le_of_lt hs)))
    rw [← this, sub_sub_cancel]
  have h2 : Tendsto (fun s => 2 * s + ∫ t in Ioi s, g t) (𝓝[>] 0) (𝓝 (2 * 0 + ∫ t in Ioi (0:ℝ), g t)) :=
    (hid.const_mul 2).add h1
  rw [mul_zero, zero_add] at h2
  have h3 : Tendsto (fun s => s * Q s) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0:ℝ), g t)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (Q_bounds hs (hQ s hs)).1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (Q_bounds hs (hQ s hs)).2
  have h4 : Tendsto (fun s : ℝ => (1 - Real.exp (-s)) / s) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) 1 0 := by
      have := ((hasDerivAt_neg (0:ℝ)).exp).const_sub 1
      simpa using this
    have := hd.tendsto_slope_zero_right
    refine this.congr fun s => ?_
    simp
    ring
  have h5 := h4.mul h3
  rw [one_mul] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have : s ≠ 0 := ne_of_gt hs
  field_simp

/-- the analytic conclusion. -/
lemma analytic (p : ℕ → ℕ → ℝ) (E : ℕ → ℝ) (p0 : ∀ m, p 0 m = 1) (pn : ∀ n m, 0 ≤ p n m)
    (p1 : ∀ n m, p n m ≤ 1)
    (pr : ∀ n m : ℕ, ((n:ℝ)+1) * p (n+1) m = ∑ k ∈ Finset.range m, if k ≤ n then p (n-k) m else 0)
    (hE : ∀ n, HasSum (fun m => 1 - p n m) (E n)) (E0 : ∀ n, 0 ≤ E n) (En : ∀ n, E n ≤ n)
    (Ea : ∀ n : ℕ, (n:ℝ) * E (n+1) ≤ (n+1) * E n) :
    Tendsto (fun n : ℕ => E n / n) atTop (𝓝 (∫ t in Ioi (0:ℝ), Real.exp (-t - E1 t))) := by
  rw [gd_eq]
  -- the limit exists
  have hanti : Antitone (fun n : ℕ => E (n+1) / ((n+1 : ℕ) : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := Ea (n+1)
    push_cast at this ⊢
    linarith
  have hbd : BddBelow (range (fun n : ℕ => E (n+1) / ((n+1 : ℕ) : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (E0 _) (by positivity)
  have hl := tendsto_atTop_ciInf hanti hbd
  set l := ⨅ n : ℕ, E (n+1) / ((n+1 : ℕ) : ℝ) with hldef
  have hl' : Tendsto (fun n : ℕ => E n / n) atTop (𝓝 l) :=
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => E n / n) 1).mp hl
  have hl0 : 0 ≤ l := ge_of_tendsto' hl' fun n => div_nonneg (E0 _) (by positivity)
  have hlow : ∀ n : ℕ, l * n ≤ E n := by
    intro n
    cases n with
    | zero => simpa using E0 0
    | succ n =>
      have := ciInf_le hbd n
      rwa [le_div_iff₀ (by positivity)] at this
  -- generating function
  have hW : ∀ s : ℝ, 0 < s → Summable (fun n => E n * Real.exp (-s) ^ n) := by
    intro s hs
    have hz1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (E0 n) (by positivity))
      (fun n => mul_le_mul_of_nonneg_right (En n) (by positivity))
    exact (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])).summable
  set W : ℝ → ℝ := fun s => ∑' n, E n * Real.exp (-s) ^ n with hWdef
  have hQ : ∀ s : ℝ, 0 < s →
      HasSum (fun m => 1 - Real.exp (-T s m)) ((1 - Real.exp (-s)) * W s) := by
    intro s hs
    have hz0 := Real.exp_pos (-s)
    have hz1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hza : |Real.exp (-s)| < 1 := by rwa [abs_of_pos hz0]
    have h1 : ∀ m, HasSum (fun n => (1 - p n m) * Real.exp (-s) ^ n)
        ((1 - Real.exp (-s))⁻¹ * (1 - Real.exp (-T s m))) := by
      intro m
      have a := hasSum_geometric_of_lt_one hz0.le hz1
      have b := gf m (fun n => p n m) (p0 m)
        (fun n => by rw [abs_of_nonneg (pn n m)]; exact p1 n m) (fun n => pr n m) hza
      have c := a.sub b
      have d : Real.exp (∑ k ∈ Finset.range m, Real.exp (-s) ^ (k+1) / ((k:ℝ)+1)) =
          (1 - Real.exp (-s))⁻¹ * Real.exp (-T s m) := by
        have := T_add hs m
        have e : ∑ k ∈ Finset.range m, Real.exp (-s) ^ (k+1) / ((k:ℝ)+1) =
          - Real.log (1 - Real.exp (-s)) + -T s m := by linarith
        rw [e, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith)]
      rw [d] at c
      exact hs_congr c (fun n => by ring) (by ring)
    have hf0 : 0 ≤ (fun x : ℕ × ℕ => (1 - p x.1 x.2) * Real.exp (-s) ^ x.1) := by
      intro x
      have := p1 x.1 x.2
      exact mul_nonneg (by linarith) (by positivity)
    have h2 : ∀ n, HasSum (fun m => (1 - p n m) * Real.exp (-s) ^ n) (E n * Real.exp (-s) ^ n) :=
      fun n => (hE n).mul_right _
    have hsum : Summable (fun x : ℕ × ℕ => (1 - p x.1 x.2) * Real.exp (-s) ^ x.1) := by
      rw [summable_prod_of_nonneg hf0]
      refine ⟨fun n => (h2 n).summable, ?_⟩
      refine (hW s hs).congr fun n => ?_
      exact (h2 n).tsum_eq.symm
    have h3 := hsum.hasSum.prod_fiberwise h2
    have h4 : HasSum (fun x : ℕ × ℕ => (1 - p x.2 x.1) * Real.exp (-s) ^ x.2) (W s) := by
      have h5 := hsum.hasSum
      have h6 := h3.unique (hW s hs).hasSum
      rw [h6] at h5
      exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h5
    have h7 := (h4.prod_fiberwise h1).mul_left (1 - Real.exp (-s))
    refine hs_congr h7 (fun m => ?_) rfl
    rw [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  have hlim := Q_lim _ hQ
  have hz : ∀ s : ℝ, 0 < s → HasSum (fun n : ℕ => (n:ℝ) * Real.exp (-s) ^ n)
      (Real.exp (-s) / (1 - Real.exp (-s)) ^ 2) := fun s hs =>
    hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith))
  have hexp : Tendsto (fun s : ℝ => Real.exp (-s)) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun s : ℝ => Real.exp (-s)) 0 := by fun_prop
    have h := this.tendsto
    simp only [neg_zero, Real.exp_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have hge : l ≤ ∫ t in Ioi (0:ℝ), g t := by
    have h1 : Tendsto (fun s : ℝ => l * Real.exp (-s)) (𝓝[>] 0) (𝓝 (l * 1)) := hexp.const_mul l
    rw [mul_one] at h1
    refine le_of_tendsto_of_tendsto h1 hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0:ℝ) < s := hs
    have hz1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hp : 0 < 1 - Real.exp (-s) := by linarith
    have h2 := hasSum_le (fun n => by
      have := mul_le_mul_of_nonneg_right (hlow n) (by positivity : 0 ≤ Real.exp (-s) ^ n)
      rwa [mul_assoc] at this) ((hz s hs').mul_left l) (hW s hs').hasSum
    calc l * Real.exp (-s) = (1 - Real.exp (-s)) * ((1 - Real.exp (-s)) *
          (l * (Real.exp (-s) / (1 - Real.exp (-s)) ^ 2))) := by field_simp
      _ ≤ _ := by gcongr
  have hle : ∫ t in Ioi (0:ℝ), g t ≤ l := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hl'.eventually (gt_mem_nhds (show l < l + ε by linarith)))
    have hup : ∀ n : ℕ, E n ≤ (l + ε) * n + N := by
      intro n
      rcases le_or_gt N n with h | h
      · rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          have := En 0
          simp at this ⊢
          have : (0:ℝ) ≤ N := by positivity
          linarith
        · have := hN n h
          rw [div_lt_iff₀ (by exact_mod_cast h0)] at this
          have h3 : (0:ℝ) ≤ N := by positivity
          linarith
      · have h1 := En n
        have h2 : (n:ℝ) ≤ N := by exact_mod_cast h.le
        have h3 : 0 ≤ (l + ε) * n := by positivity
        linarith
    have h1 : Tendsto (fun s : ℝ => (l + ε) * Real.exp (-s) + N * (1 - Real.exp (-s))) (𝓝[>] 0)
        (𝓝 ((l + ε) * 1 + N * (1 - 1))) :=
      (hexp.const_mul _).add ((hexp.const_sub 1).const_mul _)
    have h1' : (l + ε) * 1 + (N:ℝ) * (1 - 1) = l + ε := by ring
    rw [h1'] at h1
    refine le_of_tendsto_of_tendsto hlim h1 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0:ℝ) < s := hs
    have hz1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hp : 0 < 1 - Real.exp (-s) := by linarith
    have h2 := hasSum_le (fun n => by
      have := mul_le_mul_of_nonneg_right (hup n) (by positivity : 0 ≤ Real.exp (-s) ^ n)
      rwa [add_mul, mul_assoc] at this) (hW s hs').hasSum
      (((hz s hs').mul_left (l + ε)).add
        ((hasSum_geometric_of_lt_one (Real.exp_pos (-s)).le hz1).mul_left (N:ℝ)))
    calc (1 - Real.exp (-s)) * ((1 - Real.exp (-s)) * W s) ≤ (1 - Real.exp (-s)) *
          ((1 - Real.exp (-s)) * ((l + ε) * (Real.exp (-s) / (1 - Real.exp (-s)) ^ 2) +
            N * (1 - Real.exp (-s))⁻¹)) := by gcongr
      _ = _ := by field_simp
  rw [le_antisymm hle hge]
  exact hl'

end analysis
end OMA.P_mo_393748_c2

theorem OMA.solution : type_of% @OMA.S_mo_393748_c2.main := by
  have ht : Filter.Tendsto (fun n : ℕ => OMA.S_mo_393748_c2.E n / n) Filter.atTop
      (nhds OMA.S_mo_393748_c2.golombDickman) :=
    OMA.P_mo_393748_c2.analytic OMA.P_mo_393748_c2.p OMA.P_mo_393748_c2.E
      OMA.P_mo_393748_c2.p_zero OMA.P_mo_393748_c2.p_nonneg OMA.P_mo_393748_c2.p_le_one
      OMA.P_mo_393748_c2.p_rec OMA.P_mo_393748_c2.E_eq OMA.P_mo_393748_c2.E_nonneg
      OMA.P_mo_393748_c2.E_le OMA.P_mo_393748_c2.E_anti
  exact ⟨ht.limsup_eq, ht⟩
