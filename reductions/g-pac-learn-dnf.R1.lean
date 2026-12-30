import OMAStatements.S_g_pac_learn_dnf

-- Reduction g-pac-learn-dnf.R1
-- Credit: @TheBeems
-- A finite-range Occam argument. The cover may depend on the target, but
-- must work for every sample. No description of the target is given to L.
namespace OMA.R_g_pac_learn_dnf_R1

open OMA.S_g_pac_learn_dnf

theorem allMass {X : Type} [Fintype X] (m : ℕ) (D : X → ℝ)
    (p : X → Prop) [DecidablePred p] :
    (∑ S : Fin m → X, if ∀ i, p (S i) then ∏ i, D (S i) else 0) =
      (∑ x, if p x then D x else 0)^m := by
  calc
    _ = ∑ S : Fin m → X, ∏ i, if p (S i) then D (S i) else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      exact (Fintype.prod_ite_zero (p := fun i : Fin m => p (S i))
        (f := fun i : Fin m => D (S i))).symm
    _ = _ := (Fintype.sum_pow (fun x : X => if p x then D x else 0) m).symm

def H1 : Prop :=
  ∃ (L : List Bool → List Bool) (E : List Bool → Bool) (M : Polynomial ℕ),
    PolyTimeFun L ∧ PolyTimeBool E ∧
    ∀ (n s a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ f : DNF n, f.length ≤ s →
      ∃ (k : ℕ) (C : Finset (List Bool)), C.card ≤ 2^k ∧
        a * (k + b) ≤ M.eval (n+s+a+b) ∧
        ∀ S : Fin (M.eval (n+s+a+b)) → Fin n → Bool,
          let h := L (learnerInput s a b f S (fun _ : Fin 0 => false))
          h ∈ C ∧ ∀ i, E (pair h (List.ofFn (S i))) = f.eval (S i)

def H2 : Prop :=
  ∀ (a b k m : ℕ), 1 ≤ a → 1 ≤ b → a * (k+b) ≤ m →
    (2:ℝ)^k * (1 - 1 / (a:ℝ))^m ≤ 1 / (b:ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_g_pac_learn_dnf.main := by
  classical
  rintro ⟨L,E,M,hL,hE,fit⟩ tail
  refine ⟨L,E,M,0,hL,hE,?_⟩
  intro n s a b ha hb f hf D hD
  obtain ⟨k,C,hC,hm,hfit⟩ := fit n s a b ha hb f hf
  let m := M.eval (n+s+a+b)
  let W := fun S : Fin m → Fin n → Bool => ∏ i, D (S i)
  let out := fun S : Fin m → Fin n → Bool =>
    L (learnerInput s a b f S (fun _ : Fin 0 => false))
  let ok := fun h x => E (pair h (List.ofFn x)) = f.eval x
  let B := C.filter fun h => ¬ error E D f h ≤ 1 / (a:ℝ)
  let hit := fun h (S : Fin m → Fin n → Bool) =>
    if ∀ i, ok h (S i) then W S else 0
  have hw (S) : 0 ≤ W S := Finset.prod_nonneg fun i _ => hD.1 (S i)
  have hhit (h S) : 0 ≤ hit h S := by
    unfold hit
    split
    · exact hw S
    · exact le_rfl
  have hone : ∑ S, W S = 1 := by
    change (∑ S : Fin m → Fin n → Bool, ∏ i, D (S i)) = 1
    rw [← Fintype.sum_pow, hD.2, one_pow]
  have bound (h) (hh : h ∈ B) : ∑ S, hit h S ≤ (1 - 1 / (a:ℝ))^m := by
    have bad := lt_of_not_ge (Finset.mem_filter.mp hh).2
    have mass : (∑ x, if ok h x then D x else 0) + error E D f h = 1 := by
      unfold error
      rw [← Finset.sum_add_distrib, ← hD.2]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hq : E (pair h (List.ofFn x)) = f.eval x <;> simp [ok, hq]
    change (∑ S : Fin m → Fin n → Bool,
      if ∀ i, ok h (S i) then ∏ i, D (S i) else 0) ≤ _
    rw [allMass m D (ok h)]
    refine pow_le_pow_left₀ ?_ ?_ m
    · apply Finset.sum_nonneg
      intro x _
      split
      · exact hD.1 x
      · exact le_rfl
    · linarith
  have risk : (∑ S, ∑ h ∈ B, hit h S) ≤ 1 / (b:ℝ) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _h ∈ B, (1 - 1 / (a:ℝ))^m := Finset.sum_le_sum bound
      _ = (B.card:ℝ) * (1 - 1 / (a:ℝ))^m := by simp
      _ ≤ (2:ℝ)^k * (1 - 1 / (a:ℝ))^m := by
        have hc : B.card ≤ 2^k := (Finset.card_filter_le _ _).trans hC
        have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
          (pow_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one ha' |>.trans
            (by simp))) _)
      _ ≤ _ := tail a b k m ha hb hm
  simp only [Polynomial.eval_zero, pow_zero, div_one]
  let score := fun S : Fin m → Fin n → Bool =>
    W S * (((Finset.univ.filter fun coins : Fin 0 → Bool =>
      error E D f (L (learnerInput s a b f S coins)) ≤ 1 / (a:ℝ)).card : ℝ))
  have total : 1 ≤ (∑ S, score S) + ∑ S, ∑ h ∈ B, hit h S := by
    rw [← hone, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    by_cases hg : error E D f (out S) ≤ 1 / (a:ℝ)
    · apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun h _ => hhit h S)
      have all (coins : Fin 0 → Bool) :
          error E D f (L (learnerInput s a b f S coins)) ≤ 1 / (a:ℝ) := by
        rw [Subsingleton.elim coins (fun _ : Fin 0 => false)]
        exact hg
      simp [score, all]
    · have hb' : out S ∈ B := Finset.mem_filter.mpr ⟨(hfit S).1,hg⟩
      have he : hit (out S) S = W S := if_pos (hfit S).2
      apply le_add_of_nonneg_of_le (show 0 ≤ score S from
        mul_nonneg (hw S) (Nat.cast_nonneg _))
      exact he.ge.trans (Finset.single_le_sum (f := fun h => hit h S)
        (fun h _ => hhit h S) hb')
  change 1 - 1 / (b:ℝ) ≤ ∑ S, score S
  linarith

end OMA.R_g_pac_learn_dnf_R1
