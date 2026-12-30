import OMAReductions.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1

open Finset Matrix

private def signVec {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℤ :=
  if x i then (-1 : ℤ) else 1

private lemma signVec_sq {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    signVec x i * signVec x i = 1 := by
  unfold signVec
  cases x i <;> simp

private lemma signVec_not {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    signVec (fun j => !x j) i = -signVec x i := by
  unfold signVec
  cases h : x i <;> simp [h]

private lemma prod_signVec_eq_one_or_neg_one {n : ℕ} (x : Fin n → Bool) (s : Finset (Fin n)) :
    (∏ j ∈ s, signVec x j) = 1 ∨ (∏ j ∈ s, signVec x j) = -1 := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have ha' : signVec x a = 1 ∨ signVec x a = -1 := by
      unfold signVec
      cases x a <;> simp
    rcases ha' with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]

private lemma prod_signVec_flip {n : ℕ} (x : Fin n → Bool) (j₀ : Fin n) :
    (∏ j : Fin n, signVec (Function.update x j₀ (!x j₀)) j) = -(∏ j : Fin n, signVec x j) := by
  rw [← mul_prod_erase univ _ (mem_univ j₀), ← mul_prod_erase univ _ (mem_univ j₀)]
  have hrest :
      (∏ j ∈ univ.erase j₀, signVec (Function.update x j₀ (!x j₀)) j) =
        ∏ j ∈ univ.erase j₀, signVec x j := by
    apply prod_congr rfl
    intro j hj
    have hne : j ≠ j₀ := (mem_erase.mp hj).1
    simp [signVec, Function.update_of_ne hne]
  have hhead : signVec (Function.update x j₀ (!x j₀)) j₀ = -signVec x j₀ := by
    simp only [signVec, Function.update_self]
    cases x j₀ <;> simp
  rw [hrest, hhead, neg_mul]

private lemma flip_invol {n : ℕ} (j₀ : Fin n) (x : Fin n → Bool) :
    Function.update (Function.update x j₀ (!x j₀)) j₀ (!(Function.update x j₀ (!x j₀) j₀)) = x := by
  funext j
  by_cases hj : j = j₀
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

private lemma sum_signVec_nonbij {n : ℕ} (f : Fin n → Fin n) (hf : ¬ Function.Bijective f) :
    (∑ x : Fin n → Bool, (∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i)) = 0 := by
  have hns : ¬ Function.Surjective f := fun hs =>
    hf ⟨(Finite.injective_iff_surjective).2 hs, hs⟩
  simp only [Function.Surjective, not_forall] at hns
  obtain ⟨j₀, hj₀⟩ := hns
  let φ : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x j₀ (!x j₀)
  have hφ_neg : ∀ x : Fin n → Bool,
      ((∏ j : Fin n, signVec (φ x) j) * ∏ i : Fin n, signVec (φ x) (f i)) =
        -((∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i)) := by
    intro x
    have h1 : (∏ j : Fin n, signVec (φ x) j) = -(∏ j : Fin n, signVec x j) :=
      prod_signVec_flip x j₀
    have h2 : (∏ i : Fin n, signVec (φ x) (f i)) = ∏ i : Fin n, signVec x (f i) := by
      apply prod_congr rfl
      intro i _
      have hne : f i ≠ j₀ := fun h => hj₀ ⟨i, h⟩
      simp [φ, signVec, Function.update_of_ne hne]
    rw [h1, h2, neg_mul]
  have hsum :
      (∑ x : Fin n → Bool, (∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i)) =
        ∑ x : Fin n → Bool, (∏ j : Fin n, signVec (φ x) j) * ∏ i : Fin n, signVec (φ x) (f i) := by
    symm
    refine sum_nbij φ (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x _ y _ hxy
      have := congrArg φ hxy
      simpa [φ, flip_invol] using this
    · intro y _
      exact ⟨φ y, mem_univ _, flip_invol j₀ y⟩
  have hneg :
      (∑ x : Fin n → Bool, (∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i)) =
        -(∑ x : Fin n → Bool, (∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i)) := by
    calc
      (∑ x : Fin n → Bool, (∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i))
          = ∑ x : Fin n → Bool, (∏ j : Fin n, signVec (φ x) j) * ∏ i : Fin n, signVec (φ x) (f i) := hsum
      _ = ∑ x : Fin n → Bool, -((∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i)) := by
        apply sum_congr rfl; intro x _; exact hφ_neg x
      _ = -(∑ x : Fin n → Bool, (∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i)) := by
        rw [sum_neg_distrib]
  omega

private lemma sum_signVec_bij {n : ℕ} (f : Fin n → Fin n) (hf : Function.Bijective f) :
    (∑ x : Fin n → Bool, (∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i)) =
      (2 : ℤ) ^ n := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hf
  have hterm : ∀ x : Fin n → Bool,
      (∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i) = 1 := by
    intro x
    have hprod : (∏ i : Fin n, signVec x (f i)) = ∏ j : Fin n, signVec x j := by
      exact Fintype.prod_equiv σ (fun i => signVec x (f i)) (fun j => signVec x j) (fun _ => rfl)
    rw [hprod, ← prod_mul_distrib]
    simp [signVec_sq]
  simp_rw [hterm, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  simp

private lemma glynn_full {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (∑ x : Fin n → Bool, (∏ j : Fin n, signVec x j) * ∏ i : Fin n, (B *ᵥ signVec x) i) =
      (2 : ℤ) ^ n * B.permanent := by
  have hexp : ∀ x : Fin n → Bool,
      (∏ j : Fin n, signVec x j) * ∏ i : Fin n, (B *ᵥ signVec x) i =
        ∑ f : Fin n → Fin n,
          (∏ i : Fin n, B i (f i)) *
            ((∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i)) := by
    intro x
    have h1 : (∏ i : Fin n, (B *ᵥ signVec x) i) =
        ∑ f : Fin n → Fin n, ∏ i : Fin n, (B i (f i) * signVec x (f i)) := by
      simp_rw [mulVec, dotProduct]
      exact Fintype.prod_sum (fun i j => B i j * signVec x j)
    rw [h1, mul_sum]
    apply sum_congr rfl
    intro f _
    rw [prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [sum_comm]
  have hfactor : ∀ f : Fin n → Fin n,
      (∑ x : Fin n → Bool,
        (∏ i : Fin n, B i (f i)) *
          ((∏ j : Fin n, signVec x j) * ∏ i : Fin n, signVec x (f i))) =
      if Function.Bijective f then (2 : ℤ) ^ n * ∏ i : Fin n, B i (f i) else 0 := by
    intro f
    rw [← mul_sum]
    by_cases hf : Function.Bijective f
    · rw [if_pos hf, sum_signVec_bij f hf, mul_comm]
    · rw [if_neg hf, sum_signVec_nonbij f hf, mul_zero]
  simp_rw [hfactor]
  rw [← sum_filter]
  have hperm : B.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, B i (σ i) := by
    unfold Matrix.permanent
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ ?_
    intro σ
    exact Fintype.prod_equiv σ (fun i => B (σ i) i) (fun j => B j (σ⁻¹ j)) (fun i => by simp)
  rw [hperm, mul_sum]
  symm
  refine sum_nbij (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    exact mem_filter.mpr ⟨mem_univ _, σ.bijective⟩
  · intro σ₁ _ σ₂ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    have hbij : Function.Bijective f := (mem_filter.mp hf).2
    exact ⟨Equiv.ofBijective f hbij, mem_univ _, rfl⟩

private lemma card_E {n : ℕ} (hn : Even n) (z : Fin n) :
    (4 : ℤ) * ((univ.filter (fun x : Fin n → Bool =>
      signVec x z = 1 ∧ (∏ j, signVec x j) = 1)).card : ℤ) = (2 : ℤ) ^ n := by
  have hnge : 2 ≤ n := by
    obtain ⟨m, hm⟩ := hn
    have hpos : 0 < n := Fin.pos z
    omega
  let w : Fin n := if z.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hwz : w ≠ z := by
    intro h
    dsimp only [w] at h
    split_ifs at h with hz0
    · have hv : (1 : ℕ) = z.val := congrArg Fin.val h
      omega
    · have hv : (0 : ℕ) = z.val := congrArg Fin.val h
      exact hz0 hv.symm
  let S := univ.filter (fun x : Fin n → Bool => signVec x z = 1)
  let S' := univ.filter (fun x : Fin n → Bool => signVec x z = -1)
  let E := univ.filter (fun x : Fin n → Bool => signVec x z = 1 ∧ (∏ j, signVec x j) = 1)
  let E' := univ.filter (fun x : Fin n → Bool => signVec x z = 1 ∧ (∏ j, signVec x j) = -1)
  have hS_eq : S.card = S'.card := by
    refine card_nbij (fun x => Function.update x z (!x z)) ?_ ?_ ?_
    · intro x hx
      have hxz : x z = false := by
        have := (mem_filter.mp hx).2
        unfold signVec at this
        cases h : x z <;> simp_all
      exact mem_filter.mpr ⟨mem_univ _, by simp [signVec, hxz]⟩
    · intro x _ y _ hxy
      have := congrArg (fun f => Function.update f z (!f z)) hxy
      simpa [flip_invol] using this
    · intro y hy
      have hyz : y z = true := by
        have := (mem_filter.mp hy).2
        unfold signVec at this
        cases h : y z <;> simp_all
      refine ⟨Function.update y z (!y z), mem_filter.mpr ⟨mem_univ _, by simp [signVec, hyz]⟩, ?_⟩
      exact flip_invol z y
  have hS_union : S.card + S'.card = 2 ^ n := by
    have hdisj : Disjoint S S' := by
      rw [disjoint_filter]
      intro x _ h1 h2
      omega
    have hunion : S ∪ S' = univ := by
      ext x
      simp only [S, S', mem_union, mem_filter, mem_univ, true_and, iff_true]
      unfold signVec
      cases x z <;> simp
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hE_eq : E.card = E'.card := by
    refine card_nbij (fun x => Function.update x w (!x w)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxz, hprod⟩ := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simpa [signVec, Function.update_of_ne hwz.symm] using hxz
      · rw [prod_signVec_flip, hprod]
    · intro x _ y _ hxy
      have := congrArg (fun f => Function.update f w (!f w)) hxy
      simpa [flip_invol] using this
    · intro y hy
      obtain ⟨hyz, hprod⟩ := (mem_filter.mp hy).2
      refine ⟨Function.update y w (!y w), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, flip_invol w y⟩
      · simpa [signVec, Function.update_of_ne hwz.symm] using hyz
      · rw [prod_signVec_flip, hprod]; ring
  have hE_union : E.card + E'.card = S.card := by
    have hdisj : Disjoint E E' := by
      rw [disjoint_filter]
      intro x _ h1 h2
      omega
    have hunion : E ∪ E' = S := by
      ext x
      simp only [E, E', S, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases prod_signVec_eq_one_or_neg_one x univ with hp | hp
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, hp⟩
    rw [← card_union_of_disjoint hdisj, hunion]
  have hnat : 4 * E.card = 2 ^ n := by omega
  exact_mod_cast hnat

private lemma pair_sum {n : ℕ} (hn : Even n) (B : Matrix (Fin n) (Fin n) ℤ)
    (z : Fin n) (hcol : ∀ i, B i z = 1) :
    (∑ x : Fin n → Bool, (∏ j : Fin n, signVec x j) * ∏ i : Fin n, (B *ᵥ signVec x) i) =
      2 * ∑ x ∈ univ.filter (fun x : Fin n → Bool =>
        signVec x z = 1 ∧ (∏ j, signVec x j) = 1),
        ((∏ i, (B *ᵥ signVec x) i) - ∏ i, ((B *ᵥ signVec x) i - 2)) := by
  let F : (Fin n → Bool) → ℤ :=
    fun x => (∏ j : Fin n, signVec x j) * ∏ i : Fin n, (B *ᵥ signVec x) i
  let S := univ.filter (fun x : Fin n → Bool => signVec x z = 1)
  let S' := univ.filter (fun x : Fin n → Bool => signVec x z = -1)
  let E := univ.filter (fun x : Fin n → Bool => signVec x z = 1 ∧ (∏ j, signVec x j) = 1)
  let E' := univ.filter (fun x : Fin n → Bool => signVec x z = 1 ∧ (∏ j, signVec x j) = -1)
  have hneg_pow : (-1 : ℤ) ^ n = 1 := Even.neg_one_pow hn
  have hF_not : ∀ x : Fin n → Bool, F (fun j => !x j) = F x := by
    intro x
    dsimp only [F]
    have h1 : (∏ j : Fin n, signVec (fun k => !x k) j) = ∏ j : Fin n, signVec x j := by
      simp_rw [signVec_not, prod_neg, card_univ, Fintype.card_fin, hneg_pow, one_mul]
    have h2 : (∏ i : Fin n, (B *ᵥ signVec (fun k => !x k)) i) =
        ∏ i : Fin n, (B *ᵥ signVec x) i := by
      have hmv : ∀ i : Fin n, (B *ᵥ signVec (fun k => !x k)) i = -(B *ᵥ signVec x) i := by
        intro i
        simp only [mulVec, dotProduct, signVec_not, mul_neg, sum_neg_distrib]
      simp_rw [hmv, prod_neg, card_univ, Fintype.card_fin, hneg_pow, one_mul]
    rw [h1, h2]
  have hS_split : (∑ x : Fin n → Bool, F x) = 2 * ∑ x ∈ S, F x := by
    have hdisj : Disjoint S S' := by
      rw [disjoint_filter]
      intro x _ h1 h2; omega
    have hunion : S ∪ S' = univ := by
      ext x
      simp only [S, S', mem_union, mem_filter, mem_univ, true_and, iff_true]
      unfold signVec; cases x z <;> simp
    have hbij : (∑ x ∈ S', F x) = ∑ x ∈ S, F x := by
      symm
      refine sum_nbij (fun x j => !x j) ?_ ?_ ?_ (fun x _ => (hF_not x).symm)
      · intro x hx
        have hxz : signVec x z = 1 := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _, by rw [signVec_not, hxz]⟩
      · intro x _ y _ hxy
        funext j
        have := congrFun hxy j
        simpa using this
      · intro y hy
        have hyz : signVec y z = -1 := (mem_filter.mp hy).2
        refine ⟨fun j => !y j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [signVec_not, hyz]; ring
        · funext j; simp
    have htot : (∑ x : Fin n → Bool, F x) = (∑ x ∈ S, F x) + ∑ x ∈ S', F x := by
      rw [← sum_union hdisj, hunion]
    rw [htot, hbij, two_mul]
  let ψ : (Fin n → Bool) → (Fin n → Bool) := fun x j => if j = z then x z else !x j
  have hψ_invol : ∀ x, ψ (ψ x) = x := by
    intro x; funext j
    by_cases hj : j = z
    · subst hj; simp [ψ]
    · simp [ψ, hj]
  have hψ_prod : ∀ x, (∏ j : Fin n, signVec (ψ x) j) = -(∏ j : Fin n, signVec x j) := by
    intro x
    rw [← mul_prod_erase univ _ (mem_univ z), ← mul_prod_erase univ _ (mem_univ z)]
    have hhead : signVec (ψ x) z = signVec x z := by simp [ψ, signVec]
    have htail : (∏ j ∈ univ.erase z, signVec (ψ x) j) =
        -(∏ j ∈ univ.erase z, signVec x j) := by
      have hpoint : ∀ j ∈ univ.erase z, signVec (ψ x) j = -signVec x j := by
        intro j hj
        have hne : j ≠ z := (mem_erase.mp hj).1
        simp only [ψ, if_neg hne, signVec]
        cases x j <;> simp
      rw [prod_congr rfl hpoint, prod_neg, card_erase_of_mem (mem_univ z), card_univ,
        Fintype.card_fin]
      have hodd : (-1 : ℤ) ^ (n - 1) = -1 := by
        obtain ⟨m, hm⟩ := hn
        have hpos : 0 < n := Fin.pos z
        have hodd' : Odd (n - 1) := ⟨m - 1, by omega⟩
        exact Odd.neg_one_pow hodd'
      rw [hodd, neg_one_mul]
    rw [hhead, htail, mul_neg]
  have hψ_mv : ∀ x ∈ E, ∀ i : Fin n,
      (B *ᵥ signVec (ψ x)) i = -((B *ᵥ signVec x) i - 2) := by
    intro x hx i
    have hxz : signVec x z = 1 := (mem_filter.mp hx).2.1
    have hdiff : (B *ᵥ signVec (ψ x)) i + (B *ᵥ signVec x) i = 2 := by
      simp only [mulVec, dotProduct, ← sum_add_distrib]
      rw [← add_sum_erase _ _ (mem_univ z)]
      have htail : (∑ j ∈ univ.erase z,
          (B i j * signVec (ψ x) j + B i j * signVec x j)) = 0 := by
        apply sum_eq_zero
        intro j hj
        have hne : j ≠ z := (mem_erase.mp hj).1
        have hsn : signVec (ψ x) j = -signVec x j := by
          simp only [ψ, if_neg hne, signVec]; cases x j <;> simp
        rw [hsn]; ring
      have hhead : B i z * signVec (ψ x) z + B i z * signVec x z = 2 := by
        have hsz : signVec (ψ x) z = signVec x z := by simp [ψ, signVec]
        rw [hcol i, hsz, hxz]; ring
      rw [htail, add_zero, hhead]
    linarith
  have hE_split : (∑ x ∈ S, F x) =
      ∑ x ∈ E, ((∏ i, (B *ᵥ signVec x) i) - ∏ i, ((B *ᵥ signVec x) i - 2)) := by
    have hdisj : Disjoint E E' := by
      rw [disjoint_filter]
      intro x _ h1 h2; omega
    have hunion : E ∪ E' = S := by
      ext x
      simp only [E, E', S, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases prod_signVec_eq_one_or_neg_one x univ with hp | hp
        · exact Or.inl ⟨h, hp⟩
        · exact Or.inr ⟨h, hp⟩
    have hE'_sum : (∑ x ∈ E', F x) =
        ∑ x ∈ E, -(∏ i, ((B *ᵥ signVec x) i - 2)) := by
      symm
      refine sum_nbij ψ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxz, hprod⟩ := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · simpa [ψ, signVec] using hxz
        · rw [hψ_prod, hprod]
      · intro x _ y _ hxy
        have := congrArg ψ hxy
        simpa [hψ_invol] using this
      · intro y hy
        obtain ⟨hyz, hprod⟩ := (mem_filter.mp hy).2
        refine ⟨ψ y, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hψ_invol y⟩
        · simpa [ψ, signVec] using hyz
        · rw [hψ_prod, hprod]; ring
      · intro x hx
        dsimp only [F]
        have hprod : (∏ j : Fin n, signVec (ψ x) j) = -1 := by
          rw [hψ_prod, (mem_filter.mp hx).2.2]
        have hmv : (∏ i : Fin n, (B *ᵥ signVec (ψ x)) i) =
            ∏ i : Fin n, ((B *ᵥ signVec x) i - 2) := by
          have hpt : ∀ i ∈ (univ : Finset (Fin n)),
              (B *ᵥ signVec (ψ x)) i = -((B *ᵥ signVec x) i - 2) :=
            fun i _ => hψ_mv x hx i
          rw [prod_congr rfl hpt, prod_neg, card_univ, Fintype.card_fin, hneg_pow, one_mul]
        rw [hprod, hmv, neg_one_mul]
    rw [← hunion, sum_union hdisj, hE'_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    dsimp only [F]
    rw [(mem_filter.mp hx).2.2, one_mul]
    ring
  rw [hS_split, hE_split]

end OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1

theorem OMA.solution : OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1.H1 := by
  intro n hn B z hcol
  refine ⟨OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1.card_E hn z, ?_⟩
  rw [← OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1.glynn_full B]
  exact OMA.P_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1_H1.pair_sum hn B z hcol
