import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R1

-- Proof of step minc-normalized-minimum-permanent-monotonicity.R1.H1
-- Credit: @zebramaster

/-!
Glynn formula for the permanent of a square natural-number matrix

For any `v : ℕ`, fixed index `r : Fin v`, and matrix `A : Matrix (Fin v) (Fin v) ℕ`, let
`s b i = if b i then (1 : ℤ) else -1` and
`G b = (∏ i, s b i) * ∏ j, (∑ i, s b i * (A i j : ℤ))`.
Flipping all signs `b ↦ fun i => !(b i)` negates each of the `v` factors in both products, hence
leaves `G` invariant. Pairing the `b r = true` and `b r = false` halves gives
`2 * ∑ b with b r = true, G b = ∑ b : Fin v → Bool, G b`.

Expanding the inner product via `Fintype.prod_sum` and swapping the order of summation reduces
the coefficient of `∏ j, (A (f j) j : ℤ)` for each `f : Fin v → Fin v` to
`∏ i, (1 ^ (c i + 1) + (-1) ^ (c i + 1))`, where `c i` is the fiber size of `i` under `f`.
This product vanishes whenever `f` is not surjective (some `c i = 0`) and equals `2 ^ v`
whenever `f` is bijective (every `c i = 1`). Restricting to `Equiv.Perm (Fin v)` yields
`2 ^ v * (A.permanent : ℤ)`.
-/

open Finset
open scoped Classical

namespace OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H1

private lemma glynn_formula :
    OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H1 := by
  intro v r A
  dsimp only
  let s : (Fin v → Bool) → Fin v → ℤ := fun b i => if b i then (1 : ℤ) else -1
  let G : (Fin v → Bool) → ℤ := fun b =>
    (∏ i : Fin v, s b i) * ∏ j : Fin v, ∑ i : Fin v, s b i * (A i j : ℤ)
  have hs_flip : ∀ (b : Fin v → Bool) (i : Fin v), s (fun k => !(b k)) i = -(s b i) := by
    intro b i
    cases h : b i <;> simp [s, h]
  have hG_flip : ∀ b : Fin v → Bool, G (fun k => !(b k)) = G b := by
    intro b
    have h1 : (∏ i : Fin v, s (fun k => !(b k)) i) = (-1 : ℤ) ^ v * ∏ i : Fin v, s b i := by
      have hrew : (∏ i : Fin v, s (fun k => !(b k)) i) = ∏ i : Fin v, -(s b i) :=
        Finset.prod_congr rfl fun i _ => hs_flip b i
      rw [hrew, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have h2 : (∏ j : Fin v, ∑ i : Fin v, s (fun k => !(b k)) i * (A i j : ℤ)) =
        (-1 : ℤ) ^ v * ∏ j : Fin v, ∑ i : Fin v, s b i * (A i j : ℤ) := by
      have hrew : (∏ j : Fin v, ∑ i : Fin v, s (fun k => !(b k)) i * (A i j : ℤ)) =
          ∏ j : Fin v, -(∑ i : Fin v, s b i * (A i j : ℤ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs_flip b i, neg_mul]
      rw [hrew, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hsq : (-1 : ℤ) ^ v * (-1 : ℤ) ^ v = 1 := by
      rw [← mul_pow]
      norm_num
    dsimp only [G]
    rw [h1, h2]
    calc ((-1 : ℤ) ^ v * ∏ i : Fin v, s b i) *
          ((-1 : ℤ) ^ v * ∏ j : Fin v, ∑ i : Fin v, s b i * (A i j : ℤ))
        = ((-1 : ℤ) ^ v * (-1 : ℤ) ^ v) *
          ((∏ i : Fin v, s b i) * ∏ j : Fin v, ∑ i : Fin v, s b i * (A i j : ℤ)) := by ring
      _ = (∏ i : Fin v, s b i) * ∏ j : Fin v, ∑ i : Fin v, s b i * (A i j : ℤ) := by
          rw [hsq, one_mul]
  have hhalf : 2 * (∑ b : Fin v → Bool with b r = true, G b) = ∑ b : Fin v → Bool, G b := by
    have hsplit : (∑ b : Fin v → Bool with b r = true, G b) +
        (∑ b : Fin v → Bool with ¬ (b r = true), G b) = ∑ b : Fin v → Bool, G b :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin v → Bool => b r = true) G
    have hflip_sum : (∑ b : Fin v → Bool with ¬ (b r = true), G b) =
        ∑ b : Fin v → Bool with b r = true, G b := by
      refine Finset.sum_nbij (fun b k => !(b k)) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        cases h : b r <;> simp_all
      · intro b₁ _ b₂ _ heq
        funext k
        have hk := congrFun heq k
        simpa using congrArg Bool.not hk
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨fun k => !(b k), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          simp [hb]
        · funext k
          exact Bool.not_not (b k)
      · intro b _
        exact (hG_flip b).symm
    rw [two_mul, ← hsplit, hflip_sum]
  have hexpand : (∑ b : Fin v → Bool, G b) =
      ∑ f : Fin v → Fin v,
        (∑ b : Fin v → Bool, (∏ i : Fin v, s b i) * ∏ j : Fin v, s b (f j)) *
          ∏ j : Fin v, (A (f j) j : ℤ) := by
    calc (∑ b : Fin v → Bool, G b)
        = ∑ b : Fin v → Bool,
            ∑ f : Fin v → Fin v,
              ((∏ i : Fin v, s b i) * ∏ j : Fin v, s b (f j)) *
                ∏ j : Fin v, (A (f j) j : ℤ) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [G]
          rw [Fintype.prod_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.prod_mul_distrib, mul_assoc]
      _ = ∑ f : Fin v → Fin v,
            ∑ b : Fin v → Bool,
              ((∏ i : Fin v, s b i) * ∏ j : Fin v, s b (f j)) *
                ∏ j : Fin v, (A (f j) j : ℤ) := Finset.sum_comm
      _ = ∑ f : Fin v → Fin v,
            (∑ b : Fin v → Bool, (∏ i : Fin v, s b i) * ∏ j : Fin v, s b (f j)) *
              ∏ j : Fin v, (A (f j) j : ℤ) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_mul]
  have hinner : ∀ f : Fin v → Fin v,
      (∑ b : Fin v → Bool, (∏ i : Fin v, s b i) * ∏ j : Fin v, s b (f j)) =
        if Function.Bijective f then (2 : ℤ) ^ v else 0 := by
    intro f
    let c : Fin v → ℕ := fun i => (Finset.univ.filter fun j : Fin v => f j = i).card
    have hprod_eq : ∀ b : Fin v → Bool,
        (∏ i : Fin v, s b i) * (∏ j : Fin v, s b (f j)) =
          ∏ i : Fin v, (s b i) ^ (c i + 1) := by
      intro b
      have hfib : (∏ j : Fin v, s b (f j)) = ∏ i : Fin v, (s b i) ^ (c i) := by
        rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin v)))
          (g := f) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hconst : (∏ j ∈ Finset.univ.filter (fun j : Fin v => f j = i), s b (f j)) =
            ∏ _j ∈ Finset.univ.filter (fun j : Fin v => f j = i), s b i :=
          Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        rw [hconst, Finset.prod_const]
      rw [hfib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [pow_succ']
    have hfact : (∑ b : Fin v → Bool, (∏ i : Fin v, s b i) * ∏ j : Fin v, s b (f j)) =
        ∏ i : Fin v, ((1 : ℤ) ^ (c i + 1) + (-1 : ℤ) ^ (c i + 1)) := by
      have hrew : (∑ b : Fin v → Bool, (∏ i : Fin v, s b i) * ∏ j : Fin v, s b (f j)) =
          ∑ b : Fin v → Bool, ∏ i : Fin v, (if b i then (1 : ℤ) else -1) ^ (c i + 1) :=
        Finset.sum_congr rfl fun b _ => hprod_eq b
      rw [hrew, ← Fintype.prod_sum (fun i (x : Bool) => (if x then (1 : ℤ) else -1) ^ (c i + 1))]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp
    rw [hfact]
    by_cases hbij : Function.Bijective f
    · rw [if_pos hbij]
      have hc1 : ∀ i : Fin v, c i = 1 := by
        intro i
        obtain ⟨j₀, hj₀⟩ := hbij.2 i
        have hset : Finset.univ.filter (fun j : Fin v => f j = i) = {j₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj => hbij.1 (hj.trans hj₀.symm), fun hj => hj ▸ hj₀⟩
        simp [c, hset]
      calc (∏ i : Fin v, ((1 : ℤ) ^ (c i + 1) + (-1 : ℤ) ^ (c i + 1)))
          = ∏ _i : Fin v, (2 : ℤ) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hc1 i]
            norm_num
        _ = (2 : ℤ) ^ v := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hbij]
      have hnsurj : ¬ Function.Surjective f := by
        intro hsurj
        exact hbij ⟨(Finite.injective_iff_surjective (f := f)).mpr hsurj, hsurj⟩
      have hex : ∃ i₀ : Fin v, ∀ j : Fin v, f j ≠ i₀ := by
        simpa [Function.Surjective] using hnsurj
      obtain ⟨i₀, hi₀⟩ := hex
      have hc0 : c i₀ = 0 := by
        have hset : Finset.univ.filter (fun j : Fin v => f j = i₀) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          exact hi₀ j
        simp [c, hset]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [hc0]
      norm_num
  have hperm_sum : (∑ f : Fin v → Fin v,
        (if Function.Bijective f then (2 : ℤ) ^ v else 0) * ∏ j : Fin v, (A (f j) j : ℤ)) =
      (2 : ℤ) ^ v * (A.permanent : ℤ) := by
    have h1 : (∑ f : Fin v → Fin v,
        (if Function.Bijective f then (2 : ℤ) ^ v else 0) * ∏ j : Fin v, (A (f j) j : ℤ)) =
        ∑ f ∈ Finset.univ.filter Function.Bijective,
          (2 : ℤ) ^ v * ∏ j : Fin v, (A (f j) j : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> simp
    rw [h1, ← Finset.mul_sum]
    have h2 : (∑ f ∈ Finset.univ.filter Function.Bijective, ∏ j : Fin v, (A (f j) j : ℤ)) =
        ∑ σ : Equiv.Perm (Fin v), ∏ j : Fin v, (A (σ j) j : ℤ) := by
      symm
      refine Finset.sum_nbij (fun (σ : Equiv.Perm (Fin v)) => (σ : Fin v → Fin v)) ?_ ?_ ?_ ?_
      · intro σ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
      · intro σ₁ _ σ₂ _ h
        exact DFunLike.coe_injective h
      · intro f hf
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact ⟨Equiv.ofBijective f hf, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro σ _
        rfl
    rw [h2, Matrix.permanent]
    push_cast
    rfl
  calc 2 * (∑ b : Fin v → Bool with b r = true, G b)
      = ∑ b : Fin v → Bool, G b := hhalf
    _ = ∑ f : Fin v → Fin v,
          (∑ b : Fin v → Bool, (∏ i : Fin v, s b i) * ∏ j : Fin v, s b (f j)) *
            ∏ j : Fin v, (A (f j) j : ℤ) := hexpand
    _ = ∑ f : Fin v → Fin v,
          (if Function.Bijective f then (2 : ℤ) ^ v else 0) *
            ∏ j : Fin v, (A (f j) j : ℤ) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [hinner f]
    _ = (2 : ℤ) ^ v * (A.permanent : ℤ) := hperm_sum

end OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H1

theorem OMA.solution :
    OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H1 :=
  OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H1.glynn_formula
