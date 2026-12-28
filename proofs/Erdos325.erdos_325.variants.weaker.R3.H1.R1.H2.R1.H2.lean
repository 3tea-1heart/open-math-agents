import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1_H2_R1

-- Problem: Erdos325.erdos_325.variants.weaker.R3.H1.R1.H2.R1.H2
-- Credit: @parton69
-- Uses: @palvimaki's R3 two_power_count and divisor_root, including the
-- fiberwise counting argument and choice of constant from the R3 proof.
-- Uses: @Genovia35 for the degree split and @walterreade for the ε range.
-- Source: https://www.erdosproblems.com/325

open Finset
open OMA.R_Erdos325_erdos_325_variants_weaker_R3

/- Restrict the first coordinate in each triple. For two shifts the
   corresponding energy is at most the unshifted two-variable energy:
   sum 2ab ≤ sum (a²+b²) over all possible values. -/

private lemma mixed_eq {α : Type*} [DecidableEq α] (S : Finset α)
    (f g : α → ℕ) (W : Finset ℕ) (hf : ∀ a ∈ S, f a ∈ W) :
    ((S ×ˢ S).filter (fun p => f p.1 = g p.2)).card =
      ∑ n ∈ W, (S.filter (fun a => f a = n)).card * (S.filter (fun a => g a = n)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := W)]
  · refine sum_congr rfl fun n _ => ?_
    rw [← card_product]
    congr 1
    ext ⟨a,b⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hab⟩,hn⟩
      exact ⟨⟨ha,hn⟩,hb,hab.symm.trans hn⟩
    · rintro ⟨⟨ha,hna⟩,hb,hnb⟩
      exact ⟨⟨⟨ha,hb⟩,hna.trans hnb.symm⟩,hna⟩
  · intro p hp
    exact hf _ (mem_product.mp (mem_filter.mp hp).1).1

private lemma shift_le {α : Type*} [DecidableEq α] (S : Finset α) (F : α → ℕ) (u v : ℕ) :
    ((S ×ˢ S).filter (fun p => u + F p.1 = v + F p.2)).card ≤
    ((S ×ˢ S).filter (fun p => F p.1 = F p.2)).card := by
  let f := fun a => u + F a
  let g := fun a => v + F a
  let W := S.image f ∪ S.image g
  have hf : ∀ a ∈ S, f a ∈ W := fun _ h => mem_union.mpr (.inl (mem_image_of_mem f h))
  have hg : ∀ a ∈ S, g a ∈ W := fun _ h => mem_union.mpr (.inr (mem_image_of_mem g h))
  have le : 2 * ((S ×ˢ S).filter (fun p => f p.1 = g p.2)).card ≤
      ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card +
      ((S ×ˢ S).filter (fun p => g p.1 = g p.2)).card := by
    rw [mixed_eq S f g W hf, mixed_eq S f f W hf, mixed_eq S g g W hg,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    simpa only [sq, mul_assoc] using two_mul_le_add_sq
      (S.filter (fun a => f a = n)).card (S.filter (fun a => g a = n)).card
  simp only [f,g,add_right_inj] at le
  omega

private lemma shift_count (B k : ℕ) :
    (((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j).card ≤
    B ^ 2 * (((Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B)).filter
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ k + q.1.2 ^ k = q.2.1 ^ k + q.2.2 ^ k)).card := by
  let A := Fintype.piFinset fun _ : Fin 3 => Icc 1 B
  let S := Icc 1 B ×ˢ Icc 1 B
  let F := fun x : ℕ × ℕ => x.1 ^ k + x.2 ^ k
  let D := (A ×ˢ A).filter fun p =>
    (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j
  let T := (S ×ˢ S).filter fun p => F p.1 = F p.2
  let firstPair := fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (p.1 0,p.2 0)
  have size : S.card = B ^ 2 := by simp [S, Nat.card_Icc, sq]
  change D.card ≤ B ^ 2 * T.card
  rw [card_eq_sum_card_fiberwise (f := firstPair) (t := S)]
  · calc
      _ ≤ ∑ _ ∈ S, T.card := by
        refine sum_le_sum fun v _ => ?_
        refine le_trans ?_ (shift_le S F (v.1 ^ k) (v.2 ^ k))
        refine Finset.card_le_card_of_injOn
          (fun p => ((p.1 1,p.1 2),(p.2 1,p.2 2))) ?_ ?_
        · intro p hp
          obtain ⟨hd,hv⟩ := mem_filter.mp hp
          obtain ⟨hm,heq,_⟩ := mem_filter.mp hd
          obtain ⟨ha,hb⟩ := mem_product.mp hm
          refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨
            mem_product.mpr ⟨Fintype.mem_piFinset.mp ha 1, Fintype.mem_piFinset.mp ha 2⟩,
            mem_product.mpr ⟨Fintype.mem_piFinset.mp hb 1, Fintype.mem_piFinset.mp hb 2⟩⟩, ?_⟩)
          rw [← hv]
          simpa only [firstPair,F,Fin.sum_univ_three,add_assoc] using heq
        · intro p hp q hq he
          have hz := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
          simp only [firstPair,Prod.mk.injEq] at hz he
          exact Prod.ext (funext fun i => by fin_cases i <;> first | exact hz.1 | exact he.1.1 | exact he.1.2)
            (funext fun i => by fin_cases i <;> first | exact hz.2 | exact he.2.1 | exact he.2.2)
      _ = _ := by simp [size]
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp ha 0, Fintype.mem_piFinset.mp hb 0⟩

private lemma energy_bound (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 1 < ε) :
    ∃ C : ℝ, ∀ B : ℕ, 1 ≤ B →
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j).card : ℝ) ≤
      C * (B : ℝ) ^ (3 + ε) := by
  have hd : 0 < ε - 1 := sub_pos.mpr he
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  let N := Nat.ceil ((k : ℝ) / (ε - 1))
  have hN0 : 0 < N := Nat.ceil_pos.mpr (div_pos hkR hd)
  have hN1 : 1 ≤ N := hN0
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN0
  have hkN : (k : ℝ) / (N : ℝ) ≤ ε - 1 := by
    have q : (k : ℝ) / (ε - 1) ≤ (N : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hNR,mul_comm]
    exact (div_le_iff₀ hd).mp q
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (((N ^ N) ^ (2 ^ N) : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hc : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
    intro n
    by_cases hn : 1 ≤ n
    · rw [hcdef]
      exact divisor_root N n hN1 hn
    · have hn0 : n = 0 := by
        omega
      subst hn0
      rw [Nat.divisors_zero]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hc0 (Real.rpow_nonneg (le_refl 0) _)
  refine ⟨1 + 2*c, ?_⟩
  intro B hB
  have hb : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hb' : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hb
  let T := ((Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ k + q.1.2 ^ k = q.2.1 ^ k + q.2.2 ^ k)
  have hT := two_power_count k B N hk hB c hc0 hc T (fun _ => Finset.mem_filter)
  have cap := (Nat.cast_le (α := ℝ)).mpr (shift_count B k)
  rw [Nat.cast_mul, Nat.cast_pow] at cap
  have hpow : 1 ≤ (B : ℝ) ^ (ε - 1) := Real.one_le_rpow hb hd.le
  have hsum : 1 + 2*c*(B : ℝ) ^ ((k : ℝ) / (N : ℝ)) ≤
      (1 + 2*c)*(B : ℝ) ^ (ε - 1) := by
    rw [add_mul,one_mul]
    exact add_le_add hpow (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hb hkN) (by positivity))
  refine cap.trans ?_
  calc
    (B : ℝ)^2 * (T.card : ℝ) ≤ (B : ℝ)^2 * ((B : ℝ)^2 *
        ((1 + 2*c)*(B : ℝ) ^ (ε - 1))) :=
      mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))) (sq_nonneg _)
    _ = (1 + 2*c)*(B : ℝ) ^ (3 + ε) := by
      have hh : (3:ℝ) + ε = ((4 : ℕ) : ℝ) + (ε - 1) := by norm_num; ring
      rw [hh, Real.rpow_add hb', Real.rpow_natCast]
      ring

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R3_H1_R1_H2_R1.H2 := by
  intro ε _ he k hk _
  exact energy_bound k (by omega) ε he
