import OMAStatements.S_minc_normalized_minimum_permanent_monotonicity

/-!
Minc 6 via multiplicities of column supports and a signed integer sum.

A profile h counts each support once with its multiplicity. There are v
columns in total and each point has degree k. This eliminates the order
of the columns, even when some columns agree. H3 excludes disconnected
profiles at degree at least two by a two-column switch. In H4 a fixed sign at r
leaves 2^(v-1) terms per profile. No permanent, minimum or division
occurs in the comparison between connected profiles. A zero signed sum on any used support kills
the term, particularly useful at even degree.

The degree-one comparison follows from positivity and the product
of the column sums. The signed expansion in H1 is Glynn's formula, cleared of denominators.
D. G. Glynn, The permanent of a square matrix, European J. Combin. 31
(2010), 1887-1891. See https://mathworld.wolfram.com/GlynnFormula.html
-/

namespace OMA.R_minc_normalized_minimum_permanent_monotonicity_R1

open Finset OMA.S_minc_normalized_minimum_permanent_monotonicity

private theorem regularExists (v k : ℕ) (hv : 0 < v) (hk : k ≤ v) :
    ∃ A, A ∈ regular v k := by
  let _ : NeZero v := ⟨hv.ne'⟩
  let f (x : Fin v) : ℕ := if x.val < k then 1 else 0
  have hf : ∑ x, f x = k := by
    unfold f
    rw [sum_boole, Nat.cast_id]
    refine Eq.trans ?_ (Finset.card_fin k)
    refine card_bij' (fun x hx => (⟨x.val,(mem_filter.mp hx).2⟩ : Fin k))
      (fun x _ => (⟨x.val,lt_of_lt_of_le x.isLt hk⟩ : Fin v)) ?_ ?_ ?_ ?_
    · intros; exact mem_univ _
    · intro x _; exact mem_filter.mpr ⟨mem_univ _, x.isLt⟩
    · intros; rfl
    · intros; rfl
  refine ⟨Matrix.of fun i j => f (i+j), ?_, ?_, ?_⟩
  · intro i j
    simp [f]; split <;> decide
  · intro i
    exact (Equiv.sum_comp (Equiv.addLeft i) f).trans hf
  · intro j
    exact (Equiv.sum_comp (Equiv.addRight j) f).trans hf

private theorem profileOf {v k : ℕ} (A : Matrix (Fin v) (Fin v) ℕ)
    (ha : A ∈ regular v k) :
    let good := fun (v k : ℕ) (h : Finset (Fin v) → ℕ) =>
      (∑ T, h T) = v ∧ (∀ T, h T ≠ 0 → T.card = k) ∧
      ∀ i : Fin v, (∑ T, if i ∈ T then h T else 0) = k
    let profile := fun (v : ℕ) (A : Matrix (Fin v) (Fin v) ℕ) (T : Finset (Fin v)) =>
      (univ.filter fun j => (univ.filter fun i => A i j = 1) = T).card
    good v k (profile v A) := by
  let col (j : Fin v) := univ.filter (fun i => A i j = 1)
  have bin (i j : Fin v) : (if i ∈ col j then 1 else 0) = A i j := by
    have := ha.1 i j
    simp only [col, mem_filter, mem_univ, true_and]
    split <;> omega
  change (∑ T, (univ.filter fun j => col j = T).card) = v ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · simpa using sum_fiberwise univ col (fun _ => (1 : ℕ))
  · intro T ht
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero ht)
    have hj' : col j = T := (mem_filter.mp hj).2
    rw [← hj']
    calc
      (col j).card = ∑ i, if i ∈ col j then 1 else 0 := by simp
      _ = ∑ i, A i j := sum_congr rfl fun i _ => bin i j
      _ = k := ha.2.2 j
  · intro i
    have h := sum_fiberwise' univ col (fun T => if i ∈ T then (1 : ℕ) else 0)
    simp only [sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    exact h.trans ((sum_congr rfl fun j _ => bin i j).trans (ha.2.1 i))

private theorem scoreOf {v k : ℕ} (r : Fin v) (A : Matrix (Fin v) (Fin v) ℕ)
    (ha : A ∈ regular v k) :
    let profile := fun (v : ℕ) (A : Matrix (Fin v) (Fin v) ℕ) (T : Finset (Fin v)) =>
      (univ.filter fun j => (univ.filter fun i => A i j = 1) = T).card
    let score := fun (v : ℕ) (r : Fin v) (h : Finset (Fin v) → ℕ) =>
      ∑ b : Fin v → Bool with b r = true,
        (∏ i, if b i then (1 : ℤ) else -1) *
          ∏ T : Finset (Fin v), (∑ i ∈ T, if b i then (1 : ℤ) else -1) ^ h T
    let s := fun (b : Fin v → Bool) i => if b i then (1 : ℤ) else -1
    score v r (profile v A) = ∑ b : Fin v → Bool with b r = true,
      (∏ i, s b i) * ∏ j, (∑ i, s b i * (A i j : ℤ)) := by
  intro profile score s
  let col (j : Fin v) := univ.filter (fun i => A i j = 1)
  apply sum_congr rfl
  intro b _
  apply congrArg ((∏ i, s b i) * ·)
  have f := prod_fiberwise' univ col (fun T => ∑ i ∈ T, s b i)
  simp only [prod_const] at f
  refine f.trans (prod_congr rfl ?_)
  intro j _
  unfold col
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  have hb := ha.1 i j
  rcases (show A i j = 0 ∨ A i j = 1 by omega) with hz | hz <;> simp [hz]

private theorem comparePair {v k : ℕ} (hk : 1 ≤ k) (p q : ℕ) (x y : ℤ)
    (hx : 2*x = 2^v * (p : ℤ)) (hy : 2*y = 2^v * (q : ℤ)) :
    (k : ℤ)^v * y ≤ ((k : ℤ)+1)^v * x ↔
      (q : ℝ) / ((k : ℝ)+1)^v ≤ (p : ℝ) / (k : ℝ)^v := by
  have pos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have scale : (2 : ℤ) * ((k : ℤ)^v * y) = 2^v * ((q : ℤ) * (k : ℤ)^v) := by
    rw [← mul_assoc, mul_comm 2, mul_assoc, hy]
    ring
  have scale' : (2 : ℤ) * (((k : ℤ)+1)^v * x) =
      2^v * ((p : ℤ) * ((k : ℤ)+1)^v) := by
    rw [← mul_assoc, mul_comm 2, mul_assoc, hx]
    ring
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0 : ℤ) < 2), scale, scale',
    mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℤ)^v)]
  norm_cast

private theorem attains (v k : ℕ) (hv : 0 < v) (hk : k ≤ v) :
    ∃ A ∈ regular v k, A.permanent = minPermanent v k := by
  obtain ⟨A,hA⟩ := regularExists v k hv hk
  apply Nat.sInf_mem (s := {p | ∃ B ∈ regular v k, B.permanent = p})
  exact ⟨A.permanent,A,hA,rfl⟩

private theorem minLE {v k : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) (h : A ∈ regular v k) :
    minPermanent v k ≤ A.permanent :=
  Nat.sInf_le (s := {p | ∃ B ∈ regular v k, B.permanent = p}) ⟨A,h,rfl⟩

private theorem permUpper {v k : ℕ} (A : Matrix (Fin v) (Fin v) ℕ)
    (h : A ∈ regular v k) : A.permanent ≤ k^v := by
  let f := fun (p : Fin v → Fin v) => ∏ j, A (p j) j
  have e : (∑ p, f p) = k^v := by
    unfold f
    rw [← Fintype.prod_sum (κ := fun _ : Fin v => Fin v) (fun j i => A i j)]
    simp [h.2.2]
  rw [← e, Matrix.permanent]
  let g (p : Equiv.Perm (Fin v)) := (p : Fin v → Fin v)
  have hg : Function.Injective g := fun _ _ he => Equiv.ext (congrFun he)
  refine Eq.trans_le ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image g)) (fun _ _ _ => Nat.zero_le _))
  rw [sum_image hg.injOn]

private theorem crossingProfile {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ)
    (cross : ∀ S : Finset (Fin v), S.Nonempty → S ≠ univ →
      ∃ j a b, A a j = 1 ∧ A b j = 1 ∧ a ∈ S ∧ b ∉ S) :
    let profile := fun (v : ℕ) (A : Matrix (Fin v) (Fin v) ℕ) (T : Finset (Fin v)) =>
      (univ.filter fun j => (univ.filter fun i => A i j = 1) = T).card
    ∀ S : Finset (Fin v), S.Nonempty → S ≠ univ →
      ∃ T, profile v A T ≠ 0 ∧ ∃ a ∈ T, ∃ b ∈ T, a ∈ S ∧ b ∉ S := by
  intro profile S hs hn
  obtain ⟨j,a,b,ha,hb,ia,ib⟩ := cross S hs hn
  refine ⟨univ.filter fun i => A i j = 1, ?_, a, by simp [ha], b, by simp [hb], ia, ib⟩
  exact Nat.ne_of_gt (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

def H1 : Prop := ∀ (v : ℕ) (r : Fin v) (A : Matrix (Fin v) (Fin v) ℕ),
  let s := fun (b : Fin v → Bool) i => if b i then (1 : ℤ) else -1
  2 * (∑ b : Fin v → Bool with b r = true,
    (∏ i, s b i) * ∏ j, (∑ i, s b i * (A i j : ℤ))) =
    2^v * (A.permanent : ℤ)

def H2 : Prop :=
  let good := fun (v k : ℕ) (h : Finset (Fin v) → ℕ) =>
    (∑ T, h T) = v ∧ (∀ T, h T ≠ 0 → T.card = k) ∧
    ∀ i : Fin v, (∑ T, if i ∈ T then h T else 0) = k
  let profile := fun (v : ℕ) (A : Matrix (Fin v) (Fin v) ℕ) (T : Finset (Fin v)) =>
    (univ.filter fun j => (univ.filter fun i => A i j = 1) = T).card
  ∀ (v k : ℕ) (h : Finset (Fin v) → ℕ), good v k h →
    ∃ A ∈ regular v k, profile v A = h

def H3 : Prop := ∀ (v k : ℕ), 1 ≤ k → ∀ A ∈ regular v k,
  A.permanent = minPermanent v k →
  0 < A.permanent ∧ (2 ≤ k →
    ∀ S : Finset (Fin v), S.Nonempty → S ≠ univ →
      ∃ j a b, A a j = 1 ∧ A b j = 1 ∧ a ∈ S ∧ b ∉ S)

def H4 : Prop :=
  let good := fun (v k : ℕ) (h : Finset (Fin v) → ℕ) =>
    (∑ T, h T) = v ∧ (∀ T, h T ≠ 0 → T.card = k) ∧
    (∀ i : Fin v, (∑ T, if i ∈ T then h T else 0) = k) ∧
    ∀ S : Finset (Fin v), S.Nonempty → S ≠ univ →
      ∃ T, h T ≠ 0 ∧ ∃ a ∈ T, ∃ b ∈ T, a ∈ S ∧ b ∉ S
  let score := fun (v : ℕ) (r : Fin v) (h : Finset (Fin v) → ℕ) =>
    ∑ b : Fin v → Bool with b r = true,
      (∏ i, if b i then (1 : ℤ) else -1) *
        ∏ T : Finset (Fin v), (∑ i ∈ T, if b i then (1 : ℤ) else -1) ^ h T
  ∀ (v k : ℕ), 2 ≤ v → 2 ≤ k → k < v → ∀ (r : Fin v) (h : Finset (Fin v) → ℕ),
    good v k h → ∃ g, good v (k+1) g ∧
      (k : ℤ)^v * score v r g ≤ ((k : ℤ)+1)^v * score v r h

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_minc_normalized_minimum_permanent_monotonicity.main := by
  intro signs build minimal step v k hv hk hkv
  let r : Fin v := ⟨0,by omega⟩
  let profile := fun (v : ℕ) (A : Matrix (Fin v) (Fin v) ℕ) (T : Finset (Fin v)) =>
    (univ.filter fun j => (univ.filter fun i => A i j = 1) = T).card
  let score := fun (v : ℕ) (r : Fin v) (h : Finset (Fin v) → ℕ) =>
    ∑ b : Fin v → Bool with b r = true,
      (∏ i, if b i then (1 : ℤ) else -1) *
        ∏ T : Finset (Fin v), (∑ i ∈ T, if b i then (1 : ℤ) else -1) ^ h T
  obtain ⟨A,hA,hp⟩ := attains v k (by omega) hkv.le
  have hmin := minimal v k hk A hA hp
  by_cases hk2 : 2 ≤ k
  case neg =>
    have ek : k = 1 := by omega
    subst k
    obtain ⟨B,hB,hq⟩ := attains v (1+1) (by omega) hkv
    have low : 1 ≤ (minPermanent v 1 : ℝ) := by
      exact_mod_cast (show 1 ≤ minPermanent v 1 by rw [← hp]; exact hmin.1)
    have up := permUpper B hB
    rw [hq] at up
    unfold normalizedMin
    rw [Nat.cast_one,one_pow,div_one]
    refine le_trans ?_ low
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast up
  obtain ⟨tot,sz,deg⟩ := profileOf A hA
  obtain ⟨g,hg,le⟩ := step v k hv hk2 hkv r (profile v A)
    ⟨tot,sz,deg,crossingProfile A (hmin.2 hk2)⟩
  obtain ⟨B,hB,he⟩ := build v (k+1) g ⟨hg.1,hg.2.1,hg.2.2.1⟩
  subst g
  have idA : 2 * score v r (profile v A) = 2^v * (A.permanent : ℤ) :=
    (congrArg (2 * ·) (scoreOf r A hA)).trans (signs v r A)
  have idB : 2 * score v r (profile v B) = 2^v * (B.permanent : ℤ) :=
    (congrArg (2 * ·) (scoreOf r B hB)).trans (signs v r B)
  have result := (comparePair hk _ _ _ _ idA idB).mp le
  rw [hp] at result
  unfold normalizedMin
  rw [Nat.cast_add,Nat.cast_one]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (minLE B hB)) (by positivity)).trans result

end OMA.R_minc_normalized_minimum_permanent_monotonicity_R1
