import OMAReductions.R_Erdos535_erdos_535_R2_H1_R1
import Mathlib

/-
# From sunflower-free families to words

Choose a coloring maximizing the number of rainbow sets. Inverting the color
bijection on a rainbow set recovers its unique member of each color. We can
therefore test membership in the set by reading a single letter of its word.

Adapted and specialized from OpenAI's sunflower formalization (Apache-2.0,
copyright OpenAI), including the double count and the inverse encoding.
The previous target proof by @Salofe supplies the exponential estimate.
-/
-- Source: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sunflower/ColorCount.lean
-- Source: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sunflower/Transfer.lean
-- Source: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sunflower/Basic.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1987c66dfdda96df968c701a32d83fa49168a979/proofs/Erdos535.erdos_535.R2.H1.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/Erdos535.erdos_535.variants.sunflower_strong.R2.lean#L7313-L7337 (via LTS Wiki)

open Finset

private theorem rainbow {k : ℕ} (hk : 0 < k) (F : Finset (Finset ℕ))
    (hu : ∀ A ∈ F, A.card = k) :
    ∃ (c : ℕ → Fin k) (G : Finset (Finset ℕ)), G ⊆ F ∧ F.card ≤ 3 ^ k * G.card ∧
      ∀ A ∈ G, Function.Bijective (fun x : A => c x) := by
  classical
  let U := F.biUnion id
  let ext (f : U → Fin k) (x : ℕ) := if h : x ∈ U then f ⟨x,h⟩ else ⟨0,hk⟩
  let good (f : U → Fin k) (A : Finset ℕ) := Function.Bijective (fun x : A => ext f x)
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨c, _, hmax⟩ := (univ : Finset (U → Fin k)).exists_max_image
    (fun f => (F.filter (good f)).card) univ_nonempty
  refine ⟨ext c, F.filter (good c), filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2⟩
  -- Color A bijectively, then color its complement arbitrarily.
  have count (A) (ha : A ∈ F) :
      k.factorial * k ^ U.card ≤ (univ.filter (fun f => good f A)).card * k ^ k := by
    have sub : A ⊆ U := subset_biUnion_of_mem id ha
    let join (p : (A ≃ Fin k) × ((U \ A : Finset ℕ) → Fin k)) (u : U) :=
      if h : u.val ∈ A then p.1 ⟨u,h⟩ else p.2 ⟨u,mem_sdiff.mpr ⟨u.property,h⟩⟩
    have ok p : good (join p) A := by
      change Function.Bijective (fun x : A => ext (join p) x)
      convert p.1.bijective using 1
      funext x
      simp [ext, join, x.property, sub x.property]
    have inj : Function.Injective join := by
      intro p q e
      refine Prod.ext (Equiv.ext fun x => ?_) (funext fun x => ?_)
      · simpa [join, x.property] using congrFun e (⟨x, sub x.property⟩ : U)
      · obtain ⟨hx, h⟩ := mem_sdiff.mp x.property
        simpa [join, h] using congrFun e (⟨x,hx⟩ : U)
    have h := Fintype.card_le_of_injective
      (fun p => (⟨join p, ok p⟩ : {f // good f A})) (fun _ _ e => inj (congrArg Subtype.val e))
    rw [Fintype.card_prod, Fintype.card_equiv (A.equivFinOfCardEq (hu A ha)),
      Fintype.card_fun, Fintype.card_of_subtype (univ.filter (fun f => good f A)) (by simp)] at h
    simp only [Fintype.card_coe, Fintype.card_fin, hu A ha] at h
    have eq : (U \ A).card + k = U.card := hu A ha ▸ card_sdiff_add_card_eq_card sub
    rw [← eq, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ h
  have total := sum_le_sum count
  conv_rhs at total => rw [← sum_mul]
  have swap : (∑ A ∈ F, (univ.filter (fun f => good f A)).card) =
      ∑ f : U → Fin k, (F.filter (good f)).card := by simp only [card_filter]; rw [sum_comm]
  rw [swap] at total
  replace total := total.trans (Nat.mul_le_mul_right _ (sum_le_sum hmax))
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe] at total
  have loss : k ^ k ≤ 3 ^ k * k.factorial := by
    have e := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
    rw [div_le_iff₀ (by positivity), ← Real.exp_one_pow] at e
    have h : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact_mod_cast e.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le h _) (by positivity))
  apply Nat.le_of_mul_le_mul_right (c := k.factorial * k ^ U.card) (b := _)
  · exact (total.trans (Nat.mul_le_mul_left _ loss)).trans_eq (by ring)
  · positivity

theorem OMA.solution : OMA.R_Erdos535_erdos_535_R2_H1_R1.H2 := by
  classical
  intro r k hk F hu hfree
  obtain ⟨c, G, sub, size, hc⟩ := rainbow hk F hu
  let U := G.biUnion id
  let e (A : G) : (A : Finset ℕ) ≃ Fin k := Equiv.ofBijective _ (hc A A.property)
  let word (A : G) (j : Fin k) := U.equivFin
    ⟨(e A).symm j, mem_biUnion.mpr ⟨A, A.property, ((e A).symm j).property⟩⟩
  let read (z : Fin U.card) : ℕ := U.equivFin.symm z
  have mem (A : G) (x : ℕ) : x ∈ (A : Finset ℕ) ↔ read (word A (c x)) = x := by
    simp only [read, word, Equiv.symm_apply_apply]
    constructor
    · intro hx
      change ((e A).symm (e A ⟨x,hx⟩)).val = x
      rw [Equiv.symm_apply_apply]
    · intro h
      exact h ▸ ((e A).symm (c x)).property
  have inj : Function.Injective word := by
    intro A B h
    apply Subtype.ext
    ext x
    rw [mem, mem, h]
  refine ⟨U.card, univ.image word, by simpa [card_image_of_injective _ inj] using size, ?_⟩
  intro w hw hadm a b
  by_contra ne
  have wi : Function.Injective w := by
    intro i j he
    by_contra hij
    apply ne
    funext z
    exact (hadm z).elim (fun h => h a b) (fun h => (hij (h (congrFun he z))).elim)
  choose A _ hA using fun i => mem_image.mp (hw i)
  let s (i) : Finset ℕ := A i
  have si : Function.Injective s := by
    intro i j h
    apply wi
    rw [← hA i, ← hA j, show A i = A j from Subtype.ext h]
  have test (i x) : x ∈ s i ↔ read (w i (c x)) = x := by rw [← hA]; exact mem _ _
  apply hfree
  refine ⟨univ.image s, image_subset_iff.mpr (fun i _ => sub (A i).property),
    by simp [card_image_of_injective _ si], (s a).filter (fun x => ∀ i, x ∈ s i), ?_⟩
  intro X hx Y hy hxy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  ext x
  simp only [mem_inter, mem_filter, test]
  refine ⟨fun ⟨hi,hj⟩ => ?_, fun h => ⟨h.2 i,h.2 j⟩⟩
  have eq := (show Function.Injective read from Subtype.val_injective.comp U.equivFin.symm.injective)
    (hi.trans hj.symm)
  rcases hadm (c x) with h | h
  · exact ⟨(congrArg read (h a i)).trans hi, fun t => (congrArg read (h t i)).trans hi⟩
  · exact (hxy (congrArg s (h eq))).elim
