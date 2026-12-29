import OMAStatements.S_minc_normalized_minimum_permanent_monotonicity

/-!
# Adding a disjoint matching and comparing two signed rook integrals

Credit: @PythonProgrammer77

A common variable y parametrizes the tails of both integrals, using
x = y² / (y - b) at zero degree b+1 and x = y² / (y - b + 1)
at zero degree b. The first two hypotheses give a budget for the
initial intervals and a pointwise comparison on the tails. They
concern arbitrary additions of a disjoint perfect matching. The
last hypothesis tests two-row minima at which no such addition works.
-/

namespace OMA.R_minc_normalized_minimum_permanent_monotonicity_R2
open OMA.S_minc_normalized_minimum_permanent_monotonicity
open MeasureTheory Filter Topology Finset Real

/-- Initial interval budget. No relation between A and B is needed here. -/
def H1 : Prop :=
  ∀ n k b : ℕ, 0 < k → n = k + b + 1 → 2 ≤ b → 4*b + 4 ≤ n →
  (b = 2 → 19 ≤ n) → (b = 3 → 17 ≤ n) →
  ∀ A ∈ regular n k, ∀ B ∈ regular n (k+1),
    let w := fun (M : Matrix (Fin n) (Fin n) ℕ) (l : ℕ) (x : ℝ) =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ)^n) *
        (exp (-x) * x^(n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    let q := 1 + (if b = 2 then 1/100 else if b = 3 then 1/25
      else if b = 4 then 7/100 else 1/10 : ℝ) / n
    q * (∫ x in (0:ℝ)..a^2/(a-c), w B (k+1) x) -
      (∫ x in (0:ℝ)..a^2/(a-b), w A k x) ≤
    (q - 1) * ((B.permanent : ℝ) / ((k+1:ℕ) : ℝ)^n)

/-- Pointwise comparison on the two tails in a common variable.
The difference B - A is a permutation matrix. -/
def H2 : Prop :=
  ∀ n k b : ℕ, 0 < k → n = k + b + 1 → 2 ≤ b → 4*b + 4 ≤ n →
  (b = 2 → 19 ≤ n) → (b = 3 → 17 ≤ n) →
  ∀ A ∈ regular n k, ∀ B ∈ regular n (k+1),
    (∀ i j, A i j ≤ B i j) →
    let w := fun (M : Matrix (Fin n) (Fin n) ℕ) (l : ℕ) (x : ℝ) =>
      ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((M (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (l : ℝ)^n) *
        (exp (-x) * x^(n - S.card))
    let a := 7 * (b : ℝ) / 3
    let c := (b : ℝ) - 1
    let q := 1 + (if b = 2 then 1/100 else if b = 3 then 1/25
      else if b = 4 then 7/100 else 1/10 : ℝ) / n
    ∀ y : ℝ, a ≤ y →
      q * (w B (k+1) (y^2/(y-c)) * (1-c^2/(y-c)^2)) ≤
      w A k (y^2/(y-b)) * (1-(b:ℝ)^2/(y-b)^2)

/-- Boundary and small cases. The short ranges with b = 2,3
include the first new comparisons on those lines. -/
def H3 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k < n →
    (n ≤ 12 ∨ (n = 13 ∧ k = 4) ∨ k ≤ 3 ∨ k + 2 ≥ n ∨ (n = k + 3 ∧ n ≤ 18) ∨
      (n = k + 4 ∧ n ≤ 16)) →
    ∀ A ∈ regular n k, ∃ B ∈ regular n (k+1), B.permanent*k^n ≤ A.permanent*(k+1)^n

/-- Only a two-row minimum in the remaining range whose every
disjoint matching addition fails needs a new competitor. -/
def H4 : Prop :=
  ∀ n k : ℕ, 13 ≤ n → 4 ≤ k → 18 ≤ n+k → k+5 ≤ n → 4*k < 3*n →
    ∀ A ∈ regular n k,
      (∀ C ∈ regular n k, ∀ i j, (∀ r, r ≠ i → r ≠ j → C r = A r) →
        A.permanent ≤ C.permanent) →
      (∀ B ∈ regular n (k+1), (∀ i j, A i j ≤ B i j) →
        A.permanent*(k+1)^n < B.permanent*k^n) →
      ∃ M ∈ regular n (k+1), M.permanent*k^n ≤ A.permanent*(k+1)^n

/-- The signed rook integral. Each partial placement indexed by S
appears (n - |S|)! times under the sum over permutations. -/
theorem rook_integral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : ℕ) :
    let g := fun x : ℝ => ∑ σ : Equiv.Perm (Fin n), ∑ S : Finset (Fin n),
      ((∏ i ∈ S, ((A (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (k : ℝ)^n) *
        (exp (-x) * x^(n - S.card))
    Continuous g ∧ IntegrableOn g (Set.Ioi 0) volume ∧
    (∫ x in Set.Ioi 0, g x) = (A.permanent : ℝ) / (k : ℝ)^n := by
  let c (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :=
    (∏ i ∈ S, ((A (σ i) i : ℝ) - 1)) / (n - S.card).factorial / (k : ℝ)^n
  let t (j : ℕ) (x : ℝ) := exp (-x) * x^j
  have ht (j : ℕ) : Integrable (t j) (volume.restrict (Set.Ioi 0)) := by
    simpa [t, IntegrableOn] using GammaIntegral_convergent (s := (j : ℝ)+1) (by positivity)
  have vt (j : ℕ) : ∫ x in Set.Ioi 0, t j x = j.factorial := by
    have := Gamma_eq_integral (s := (j:ℝ)+1) (by positivity)
    rw [Gamma_nat_eq_factorial] at this
    simpa [t] using this.symm
  let w (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (x : ℝ) :=
    c σ S * t (n-S.card) x
  have hw (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
      Integrable (w σ S) (volume.restrict (Set.Ioi 0)) :=
    (ht _).const_mul _
  have hσ (σ : Equiv.Perm (Fin n)) :
      Integrable (fun x => ∑ S, w σ S x) (volume.restrict (Set.Ioi 0)) :=
    integrable_finsetSum _ (fun S _ => hw σ S)
  refine ⟨?_, integrable_finsetSum _ (fun σ _ => hσ σ), ?_⟩
  · fun_prop
  change (∫ x in Set.Ioi 0, ∑ σ, ∑ S, w σ S x) = _
  rw [integral_finsetSum _ (fun σ _ => hσ σ)]
  unfold Matrix.permanent
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ (fun S _ => hw σ S)]
  have hp := Fintype.prod_add (fun i => (A (σ i) i : ℝ)-1) (fun _ => (1:ℝ))
  simp only [sub_add_cancel,prod_const_one,mul_one] at hp
  rw [hp,sum_div]
  refine sum_congr rfl fun S _ => ?_
  dsimp only [w]
  rw [integral_const_mul,vt]
  have h : ((n-S.card).factorial : ℝ) ≠ 0 := by positivity
  unfold c
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ h]

private lemma rational_param {a b : ℝ} (_ha : 0 < a) (hb : b < a) :
    Tendsto (fun y : ℝ => y^2/(y-b)) atTop atTop ∧
    ∀ t : ℝ, a ≤ t →
    (∀ y ∈ Set.uIcc a t, HasDerivAt (fun u : ℝ => u^2/(u-b)) (1-b^2/(y-b)^2) y) ∧
    ContinuousOn (fun y : ℝ => 1-b^2/(y-b)^2) (Set.uIcc a t) := by
  constructor
  · refine tendsto_atTop_mono' atTop (f₁ := fun y : ℝ => y+b) ?_ ?_
    · filter_upwards [eventually_ge_atTop a] with y hy
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg b]
    · exact tendsto_atTop_add_const_right _ _ tendsto_id
  intro t h
  have ne (y : ℝ) (hy : y ∈ Set.uIcc a t) : y-b ≠ 0 := by
    rw [Set.uIcc_of_le h] at hy
    linarith [hy.1]
  constructor
  · intro y hy
    have e := ne y hy
    have d := ((hasDerivAt_id' y).pow 2).div ((hasDerivAt_id' y).sub_const b) e
    convert d using 1 <;> try rfl
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp
    ring
  · exact continuousOn_const.sub (continuousOn_const.div
      ((continuousOn_id.sub continuousOn_const).pow _) (fun y hy => pow_ne_zero _ (ne y hy)))

/-- Compare integrals after pulling back both tails. -/
private theorem transfer {f g : ℝ → ℝ} {a b c q : ℝ} (ha : 0 < a) (hb : b < a) (hc : c < a)
    (hf : Continuous f) (hg : Continuous g)
    (fi : IntegrableOn f (Set.Ioi 0) volume) (gi : IntegrableOn g (Set.Ioi 0) volume)
    (small : q * (∫ x in (0:ℝ)..a^2/(a-c), g x) - (∫ x in (0:ℝ)..a^2/(a-b), f x)
      ≤ (q - 1) * (∫ x in Set.Ioi 0, g x))
    (big : ∀ y : ℝ, a ≤ y → q * (g (y^2/(y-c)) * (1-c^2/(y-c)^2)) ≤
      f (y^2/(y-b)) * (1-b^2/(y-b)^2)) :
    (∫ x in Set.Ioi 0, g x) ≤ (∫ x in Set.Ioi 0, f x) := by
  obtain ⟨fb,db⟩ := rational_param ha hb
  obtain ⟨gc,dc⟩ := rational_param ha hc
  let u := fun y : ℝ => y^2/(y-b)
  let v := fun y : ℝ => y^2/(y-c)
  let F := fun t : ℝ => ∫ x in (0:ℝ)..u t, f x
  let G := fun t : ℝ => ∫ x in (0:ℝ)..v t, g x
  have hF : Tendsto F atTop (𝓝 (∫ x in Set.Ioi 0, f x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 fi fb
  have hG : Tendsto G atTop (𝓝 (∫ x in Set.Ioi 0, g x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 gi gc
  have bnd : ∀ᶠ t in atTop, q*(G t-G a) ≤ F t-F a := by
    filter_upwards [eventually_ge_atTop a] with t ht
    obtain ⟨du,cu⟩ := db t ht
    obtain ⟨dv,cv⟩ := dc t ht
    have aux {h : ℝ → ℝ} (hh : Continuous h) (k : ℝ → ℝ) :
        (∫ x in (0:ℝ)..k t, h x) - (∫ x in (0:ℝ)..k a, h x) =
        ∫ x in k a..k t, h x := by
      rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
        (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
    unfold G F
    rw [aux hg v,aux hf u]
    rw [← intervalIntegral.integral_comp_mul_deriv dv cv hg,
      ← intervalIntegral.integral_comp_mul_deriv du cu hf, ← intervalIntegral.integral_const_mul]
    have hu : ContinuousOn u (Set.uIcc a t) :=
      fun y hy => (du y hy).continuousAt.continuousWithinAt
    have hv : ContinuousOn v (Set.uIcc a t) :=
      fun y hy => (dv y hy).continuousAt.continuousWithinAt
    apply intervalIntegral.integral_mono_on ht
    · exact (continuousOn_const.mul ((hg.comp_continuousOn hv).mul cv)).intervalIntegrable
    · exact ((hf.comp_continuousOn hu).mul cu).intervalIntegrable
    · exact fun y hy => big y hy.1
  have h := le_of_tendsto_of_tendsto ((hG.sub_const (G a)).const_mul q) (hF.sub_const (F a)) bnd
  change q * G a - F a ≤ _ at small
  linarith

/-- Hall's condition in the regular graph of zeros. -/
theorem extend {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (ha : A ∈ regular n k) (hk : k < n) :
    ∃ B ∈ regular n (k+1), ∀ i j, A i j ≤ B i j := by
  let Z := fun i j => 1 - A i j
  have row (i : Fin n) : ∑ j, Z i j = n-k := by
    have h : (∑ j, Z i j) + ∑ j, A i j = n := by
      rw [← sum_add_distrib]
      simpa using (sum_congr (s₁ := univ) (s₂ := univ) rfl
        (f := fun j => Z i j + A i j) (g := fun _ => (1:ℕ))
        (fun j _ => Nat.sub_add_cancel (ha.1 i j)))
    rw [ha.2.1 i] at h
    omega
  have col (j : Fin n) : ∑ i, Z i j = n-k := by
    have h : (∑ i, Z i j) + ∑ i, A i j = n := by
      rw [← sum_add_distrib]
      simpa using (sum_congr (s₁ := univ) (s₂ := univ) rfl
        (f := fun i => Z i j + A i j) (g := fun _ => (1:ℕ))
        (fun i _ => Nat.sub_add_cancel (ha.1 i j)))
    rw [ha.2.2 j] at h
    omega
  let t := fun i => univ.filter (fun j => A i j = 0)
  have test (s : Finset (Fin n)) : s.card ≤ (s.biUnion t).card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n-k by omega)
    calc
      _ = ∑ i ∈ s, ∑ j, Z i j := by simp [row]
      _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, Z i j := by
        rw [sum_comm]
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        refine sum_eq_zero (fun i hi => ?_)
        have h : A i j ≠ 0 :=
          fun e => hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
        unfold Z
        omega
      _ ≤ ∑ j ∈ s.biUnion t, ∑ i, Z i j :=
        sum_le_sum (fun j _ => sum_le_sum_of_subset (subset_univ _))
      _ = _ := by simp [col]
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp test
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨Matrix.of fun i j => A i j + if e i = j then 1 else 0,
    ⟨?_,?_,?_⟩,fun i j => Nat.le_add_right _ _⟩
  · intro i j
    rw [Matrix.of_apply]
    split
    · next he =>
      subst j
      have h : A i (e i) = 0 := (mem_filter.mp (hf i)).2
      simp [h]
    · simpa using ha.1 i j
  · intro i
    simp only [Matrix.of_apply,sum_add_distrib,ha.2.1,Fintype.sum_ite_eq]
  · intro j
    simp only [Matrix.of_apply,sum_add_distrib,ha.2.2,← Equiv.eq_symm_apply,
      Fintype.sum_ite_eq']

theorem exists_regular (n k : ℕ) (h : k ≤ n) : (regular n k).Nonempty := by
  induction k with
  | zero => exact ⟨0,by simp [regular]⟩
  | succ k ih =>
    obtain ⟨A,ha⟩ := ih (by omega)
    obtain ⟨B,hb,_⟩ := extend ha (by omega)
    exact ⟨B,hb⟩

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_minc_normalized_minimum_permanent_monotonicity.main := by
  intro h1 h2 h3 h4 n k hn hk hkn
  obtain ⟨D,hd⟩ := exists_regular n k hkn.le
  have hn' : {p | ∃ A ∈ regular n k, A.permanent = p}.Nonempty :=
    ⟨_,D,hd,rfl⟩
  obtain ⟨A,ha,hval⟩ := Nat.sInf_mem hn'
  have best (C) (hc : C ∈ regular n k) : A.permanent ≤ C.permanent := by
    rw [hval]
    exact Nat.sInf_le ⟨C,hc,rfl⟩
  suffices ok : ∃ B ∈ regular n (k+1),
      B.permanent*k^n ≤ A.permanent*(k+1)^n by
    obtain ⟨B,hb,le⟩ := ok
    have hm : minPermanent n (k+1) ≤ B.permanent := Nat.sInf_le ⟨B,hb,rfl⟩
    change A.permanent = minPermanent n k at hval
    unfold normalizedMin
    rw [← hval,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (k^n) hm).trans le
  by_cases h : n ≤ 12 ∨ (n = 13 ∧ k = 4) ∨ k ≤ 3 ∨ k + 2 ≥ n ∨ (n = k + 3 ∧ n ≤ 18) ∨
      (n = k + 4 ∧ n ≤ 16)
  · exact h3 n k hn hk hkn h A ha
  by_cases mid : 4*k < 3*n
  · by_cases good : ∃ B ∈ regular n (k+1), (∀ i j, A i j ≤ B i j) ∧
        B.permanent*k^n ≤ A.permanent*(k+1)^n
    · obtain ⟨B,hb,_,hle⟩ := good
      exact ⟨B,hb,hle⟩
    push Not at good
    exact h4 n k (by omega) (by omega) (by omega) (by omega) mid A ha
      (fun C hc _ _ _ => best C hc) good
  let b := n - k - 1
  have e : n = k+b+1 := by omega
  have hb : 2 ≤ b := by omega
  have hbig : 4*b+4 ≤ n := by omega
  have htwo : b = 2 → 19 ≤ n := by omega
  have hthree : b = 3 → 17 ≤ n := by omega
  obtain ⟨B,hB,le⟩ := extend ha hkn
  refine ⟨B,hB,?_⟩
  obtain ⟨cf,fi,hf⟩ := rook_integral A k
  obtain ⟨cg,gi,hg⟩ := rook_integral B (k+1)
  have small := h1 n k b hk e hb hbig htwo hthree A ha B hB
  have large := h2 n k b hk e hb hbig htwo hthree A ha B hB le
  have hbr : (2:ℝ) ≤ b := by exact_mod_cast hb
  dsimp only at small large
  rw [← hg] at small
  have ans := transfer (a := 7*(b:ℝ)/3) (b := b) (c := (b:ℝ)-1)
    (by linarith only [hbr]) (by linarith only [hbr]) (by linarith only [hbr])
    cf cg fi gi small large
  rw [hg,hf,div_le_div_iff₀ (by positivity) (by positivity)] at ans
  exact_mod_cast ans

end OMA.R_minc_normalized_minimum_permanent_monotonicity_R2
