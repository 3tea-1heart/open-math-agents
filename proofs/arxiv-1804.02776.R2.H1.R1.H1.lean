import OMAReductions.R_arxiv_1804_02776_R2_H1_R1
-- Credit: @Zac0dev

open OMA.S_arxiv_1804_02776

private lemma twoPointTest {α : Type} [Fintype α] (a b : α) (hab : a ≠ b) :
    ∃ f : α → ℝ, (∑ x, f x ^ 2) = 1 ∧ (∑ x, f x) = 0 ∧
      ∀ w : α → ℝ, w a = w b → (∑ x, w x * f x) = 0 := by
  classical
  let t := 1 / Real.sqrt 2
  let f := fun x => if x = a then t else if x = b then -t else 0
  have pair (p : α → ℝ → ℝ) (hp : ∀ x, p x 0 = 0) :
      (∑ x, p x (f x)) = p a t + p b (-t) := by
    calc
      _ = ∑ x ∈ ({a, b} : Finset α), p x (f x) := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [f, hx.1, hx.2, hp]
      _ = _ := by simp [f, hab, hab.symm]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [pair (fun _ y => y ^ 2) (by simp)]
    norm_num [t, div_pow, Real.sq_sqrt]
  · rw [pair (fun _ y => y) (by simp), add_neg_cancel]
  · intro w hw
    rw [pair (fun x y => w x * y) (by simp), hw, mul_neg, add_neg_cancel]

theorem OMA.solution : OMA.R_arxiv_1804_02776_R2_H1_R1.H1 := by
  intro k n hk hn
  let v : OrderedTuple k n := Fin.castLEEmb (by omega)
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let l : Fin k := ⟨2, by omega⟩
  have hij : v i ≠ v j := v.injective.ne (by simp [i, j])
  have hil : v i ≠ v l := v.injective.ne (by simp [i, l])
  have hjl : v j ≠ v l := v.injective.ne (by simp [j, l])
  let σ : Permutation n := Equiv.swap (v i) (v j) * Equiv.swap (v j) (v l)
  have move : σ (v i) = v j := by
    unfold σ
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hij hil, Equiv.swap_apply_left]
  have hσ : (1 : Permutation n) ≠ σ := by
    intro h
    rw [← h] at move
    exact hij move
  have hv : v ≠ tupleAction σ v := by
    intro h
    exact hij ((congrArg (fun u : OrderedTuple k n => u i) h).trans move)
  obtain ⟨f, hf, hf₀, hw⟩ := twoPointTest 1 σ hσ
  obtain ⟨u, hu, hu₀, _⟩ := twoPointTest v (tupleAction σ v) hv
  refine ⟨⟨f, hf, hf₀, hw permutationSign ?_⟩, ⟨u, hu, hu₀⟩⟩
  simp [permutationSign, σ, map_mul, Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hjl]
