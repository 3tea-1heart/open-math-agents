import OMAStatements.S_mo_373131
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases

/-!
Normalize the one-dimensional corners in descending row order. The unique
right-socle endpoint determines a compatible diagonal change of basis. A
unital algebra isomorphism permutes the diagonal characters, and the trace
of the map z ↦ (x z) y recovers each corner dimension. The final component
gives a finite Boolean test for existence of a multiplication table.
Source: https://mathoverflow.net/questions/373131
-/


namespace OMA.S_mo_373131

variable {n m : ℕ} {K : Type} [Field K] {C : Pattern n} {D : Pattern m} {t : Table n K}

/-- The maximum of the supported row is a nonzero product endpoint for every corner. -/
theorem rowEndpoint (hC : shape C) (ht : algebraTable C t) (i : Fin n) :
    ∃ r, C i r = true ∧ ∀ j, C i j = true → j ≤ r ∧ t i j r ≠ 0 := by
  obtain ⟨r, hr, hu⟩ := ht.1.2.2 i
  have reach : ∀ j, C i j = true → t i j r ≠ 0 := fun j => by
    induction j using WellFoundedGT.induction with
    | ind j ih =>
      intro hj
      by_cases h : j = r
      · simp [h, ht.2.2.1, hr.1]
      obtain ⟨k, hkj, hk⟩ : ∃ k, k ≠ j ∧ t i j k ≠ 0 := by
        by_contra hex
        exact h (hu j ⟨hj, fun k hkj hk => hex ⟨k, hkj, hk⟩⟩)
      have hs := ht.1.1 i j k hk
      have hn := mul_ne_zero hk (ih k ((hC.2.2.1 j k hs.2.1).lt_of_ne hkj.symm) hs.2.2)
      rw [ht.2.2.2] at hn
      exact right_ne_zero_of_mul hn
  exact ⟨r, hr.1, fun j hj => ⟨hC.2.2.1 j r (ht.1.1 i j r (reach j hj)).2.1, reach j hj⟩⟩

/-- Diagonal change of basis for two algebra tables having the same triangular shape. -/
theorem gauge {u : Table n K} (hC : shape C) (ht : algebraTable C t) (hu : algebraTable C u) :
    ∃ s : Fin n → Fin n → K, (∀ i j, s i j ≠ 0) ∧ (∀ i, s i i = 1) ∧
      ∀ i j k, C i j = true → C j k = true → C i k = true →
        t i j k * s i k = s i j * s j k * u i j k := by
  choose E hE h using rowEndpoint hC ht
  choose F hF h' using rowEndpoint hC hu
  obtain rfl : E = F := funext fun i => le_antisymm (h' i _ (hE i)).1 (h i _ (hF i)).1
  let s : Fin n → Fin n → K := wellFounded_gt.fix fun i s j =>
    if c : C i j = true ∧ i < j then t i j (E i) / (s j c.2 (E i) * u i j (E i)) else 1
  have hs i j : s i j = if C i j = true ∧ i < j then t i j (E i) / (s j (E i) * u i j (E i)) else 1 := by
    simp only [s]
    rw [wellFounded_gt.fix_eq]
    rfl
  have ne i j : s i j ≠ 0 := by
    induction i using WellFoundedGT.induction generalizing j with
    | ind i ih =>
      rw [hs]
      split_ifs with c
      exacts [div_ne_zero (h i j c.1).2 (mul_ne_zero (ih j c.2 _) (h' i j c.1).2), one_ne_zero]
  have diag i : s i i = 1 := by simp [hs i i]
  have norm i j (c : C i j = true) (l : i < j) : s i j * (s j (E i) * u i j (E i)) = t i j (E i) := by
    rw [hs i j, if_pos ⟨c, l⟩, div_mul_cancel₀ _ (mul_ne_zero (ne _ _) (h' i j c).2)]
  refine ⟨s, ne, diag, fun i => ?_⟩
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro j k hij hjk hik
    rcases (hC.2.2.1 i j hij).eq_or_lt with rfl | l
    · simp [ht.2.1, hu.2.1, hik, diag]
    apply mul_right_cancel₀ (mul_ne_zero (ne k (E i)) (h' i k hik).2)
    linear_combination t i j k * norm i k hik (l.trans_le (hC.2.2.1 j k hjk)) + ht.2.2.2 i j k (E i)
      - t j k (E i) * norm i j hij l
      + s i j * u i j (E i) * ih j l k (E i) hjk (ht.1.1 _ _ _ (h i k hik).2).2.1
          (ht.1.1 _ _ _ (h i j hij).2).2.1
      - s i j * s j k * s k (E i) * hu.2.2.2 i j k (E i)

abbrev Cell {n : ℕ} (C : Pattern n) := {ij : Fin n × Fin n // C ij.1 ij.2 = true}

theorem of_sameCartan {u : Table m K} (hC : shape C) (ht : algebraTable C t)
    (hu : algebraTable D u) (heq : sameCartan C D) : isomorphic C D t u := by
  obtain ⟨p, h⟩ := heq
  have pulled : algebraTable C fun i j k => u (p i) (p j) (p k) := by
    obtain ⟨⟨hs, hcols, hrows⟩, hL, hR, hA⟩ := hu
    refine ⟨⟨fun i j k a => by simpa only [h] using hs _ _ _ a, fun j => ?_, fun i => ?_⟩,
      fun i j => h i j ▸ hL _ _, fun i j => h i j ▸ hR _ _, fun i j k l => hA _ _ _ _⟩
    exacts [(p.existsUnique_congr fun a => and_congr (by rw [h]) (p.forall_congr (by simp))).mpr
        (hcols (p j)),
      (p.existsUnique_congr fun a => and_congr (by rw [h]) (p.forall_congr (by simp))).mpr
        (hrows (p i))]
  obtain ⟨s, hs, hd, hg⟩ := gauge hC ht pulled
  let E : Cell C ≃ Cell D := (p.prodCongr p).subtypeEquiv fun z => by simp [h]
  let F : Carrier C K ≃ₗ[K] Carrier D K :=
    (LinearEquiv.piCongrRight fun k => LinearEquiv.smulOfNeZero K K _ (hs k.val.1 k.val.2)).trans
      (LinearEquiv.funCongrLeft K K E.symm)
  have hF x k : F x (E k) = s k.val.1 k.val.2 * x k :=
    congrArg (fun w => s w.val.1 w.val.2 * x w) (E.symm_apply_apply k)
  have hc x i j : coeff (F x) (p i) (p j) = s i j * coeff x i j := by
    by_cases c : C i j = true
    · rw [coeff, coeff, dif_pos c, dif_pos ((h i j).symm.trans c)]
      exact hF x ⟨(i,j), c⟩
    · simp [coeff, c, ← h]
  refine ⟨F, ?_, fun x y => ?_⟩ <;> funext z <;> obtain ⟨k, rfl⟩ := E.surjective z <;> rw [hF]
  · simp +contextual [unitVec, E, hd]
  · rw [product, product, Finset.mul_sum]
    refine Fintype.sum_equiv p _ _ fun j => ?_
    rw [show (E k).val = (p k.val.1, p k.val.2) from rfl, hc, hc]
    by_cases hj : C k.val.1 j = true
    · by_cases hl : C j k.val.2 = true
      · linear_combination coeff x k.val.1 j * coeff y j k.val.2 * hg _ _ _ hj hl k.2
      · simp [coeff, hl]
    · simp [coeff, hj]

theorem coeff_single (a : Cell C) (i j : Fin n) :
    coeff (Pi.single a 1 : Carrier C K) i j = if a.val = (i,j) then 1 else 0 := by
  obtain ⟨b, hb⟩ := a
  by_cases e : b = (i,j)
  · subst e; simp [coeff, hb]
  · simp [coeff, e, Ne.symm e]

theorem single_right (t : Table n K) (x : Carrier C K) (a b : Cell C) :
    product t x (Pi.single a 1) b = if a.val.2 = b.val.2 then
      coeff x b.val.1 a.val.1 * t b.val.1 a.val.1 b.val.2 else 0 := by
  simp [product, coeff_single, Prod.ext_iff, ite_and]

theorem single_left (t : Table n K) (y : Carrier C K) (a b : Cell C) :
    product t (Pi.single a 1) y b = if a.val.1 = b.val.1 then
      coeff y a.val.2 b.val.2 * t b.val.1 a.val.2 b.val.2 else 0 := by
  simp [product, coeff_single, Prod.ext_iff, ite_and]

def vertex (hc : shape C) (i : Fin n) : Carrier C K := Pi.single ⟨(i,i), hc.2.1 i⟩ 1

theorem vertex_diag (hc : shape C) (i j : Fin n) :
    coeff (vertex hc i : Carrier C K) j j = if i = j then 1 else 0 := by
  simp [vertex, coeff_single]

/-- A unital multiplicative linear functional is a diagonal evaluation. -/
theorem character (hc : shape C) (ht : algebraTable C t)
    (χ : Carrier C K →ₗ[K] K) (h1 : χ (unitVec C K) = 1)
    (hm : ∀ x y, χ (product t x y) = χ x * χ y) :
    ∃ i, ∀ x, χ x = coeff x i i := by
  have expand : unitVec C K = ∑ i, vertex hc i := by
    funext ⟨⟨r,s⟩, c⟩
    simp [unitVec, vertex, Pi.single_apply, ite_and, eq_comm]
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := .univ) (f := fun i => χ (vertex hc i))
    (by rw [← map_sum, ← expand, h1]; exact one_ne_zero)
  have key x : χ (vertex hc i) * χ x = coeff x i i := by
    have corner : product t (product t (vertex hc i) x) (vertex hc i) = coeff x i i • vertex hc i := by
      funext ⟨⟨r,s⟩, c⟩
      by_cases hr : i = r <;> by_cases hs : i = s <;>
        simp_all [vertex, single_right, single_left, coeff, ht.2.1, hc.2.1]
    apply mul_right_cancel₀ hi
    simpa only [hm, map_smul, smul_eq_mul] using congrArg χ corner
  have one := key (unitVec C K)
  simp only [h1, mul_one] at one
  exact ⟨i, fun x => by simpa [one, coeff, unitVec, hc.2.1] using key x⟩

theorem pullback (hc : shape C) (hd : shape D) {u : Table m K}
    (ht : algebraTable C t) (hu : algebraTable D u) (f : Carrier C K ≃ₗ[K] Carrier D K)
    (h1 : f (unitVec C K) = unitVec D K)
    (hm : ∀ x y, f (product t x y) = product u (f x) (f y)) (r : Fin m) :
    ∃ i, ∀ x, coeff (f x) r r = coeff x i i := by
  let χ := (LinearMap.proj ⟨(r,r), hd.2.1 r⟩ : Carrier D K →ₗ[K] K) ∘ₗ f.toLinearMap
  have he x : χ x = coeff (f x) r r := by
    rw [coeff, dif_pos (hd.2.1 r)]
    rfl
  have prod (x y : Carrier D K) : coeff (product u x y) r r = coeff x r r * coeff y r r := by
    rw [coeff, dif_pos (hd.2.1 r)]
    refine (Finset.sum_eq_single r (fun j _ hj => ?_) (by simp)).trans (by simp [hu.2.1, hd.2.1])
    rw [show u r j r = 0 from by_contra fun h => hj (le_antisymm
      (hd.2.2.1 _ _ (hu.1.1 _ _ _ h).2.1) (hd.2.2.1 _ _ (hu.1.1 _ _ _ h).1)), mul_zero]
  obtain ⟨i, hi⟩ := character hc ht χ (by simp [he, h1, coeff, unitVec, hd.2.1])
    fun x y => by rw [he, he, he, hm, prod]
  exact ⟨i, fun x => (he x).symm.trans (hi x)⟩

theorem diag_separates (hc : shape C) {i j : Fin n}
    (h : ∀ x : Carrier C K, coeff x i i = coeff x j j) : i = j := by
  simpa [vertex_diag, eq_comm] using h (vertex hc i)

def mulMap (t : Table n K) : Carrier C K →ₗ[K] Carrier C K →ₗ[K] Carrier C K := by
  have add (x y : Carrier C K) (i j) : coeff (x+y) i j = coeff x i j + coeff y i j := by
    unfold coeff; split <;> simp
  have smul (c : K) (x : Carrier C K) (i j) : coeff (c • x) i j = c * coeff x i j := by
    unfold coeff; split <;> simp
  refine LinearMap.mk₂ K (product t) ?_ ?_ ?_ ?_ <;> intros <;> funext <;>
    simp [product, add, smul, add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc, mul_left_comm]

def sandwichMap (t : Table n K) (x y : Carrier C K) : Carrier C K →ₗ[K] Carrier C K :=
  (mulMap t).flip y ∘ₗ mulMap t x

theorem sandwich_trace (ht : algebraTable C t) (x y : Carrier C K) :
    LinearMap.trace K _ (sandwichMap t x y) =
      ∑ a : Cell C, coeff x a.val.1 a.val.1 * coeff y a.val.2 a.val.2 := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Cell C))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  obtain ⟨⟨i,j⟩, c⟩ := a
  have inner k : coeff (product t x (Pi.single ⟨(i,j), c⟩ 1)) i k = if j = k then coeff x i i else 0 := by
    by_cases h : C i k = true
    · rw [coeff, dif_pos h, single_right]
      simp [ht.2.1, h]
    · rw [coeff, dif_neg h, if_neg fun e : j = k => h (e ▸ c)]
  change ∑ k, coeff (product t x (Pi.single ⟨(i,j), c⟩ 1)) i k * coeff y k j * t i k j = _
  simp [inner, ht.2.2.1, c]

theorem count (r s : Fin m) :
    ∑ a : Cell D, (if r = a.val.1 then (1:K) else 0) * (if s = a.val.2 then 1 else 0) =
      if D r s = true then 1 else 0 := by
  simp only [ite_mul, one_mul, zero_mul, ← ite_and, ← Prod.mk_inj]
  rw [← Finset.sum_subtype (Finset.univ.filter fun z => D z.1 z.2 = true) (by simp)
    fun z => if (r,s) = z then (1:K) else 0]
  simp

/-- The forward implication of Question 2, over an arbitrary field. -/
theorem sameCartan_of_isomorphic {u : Table m K}
    (hc : shape C) (hd : shape D) (ht : algebraTable C t) (hu : algebraTable D u)
    (hf : isomorphic C D t u) : sameCartan C D := by
  obtain ⟨f, h1, hm⟩ := hf
  choose g hg using pullback hc hd ht hu f h1 hm
  choose h hh using pullback hd hc hu ht f.symm (by rw [← h1, f.symm_apply_apply])
    fun x y => f.injective (by simp [hm])
  have gh i : g (h i) = i := diag_separates (K := K) hc fun x => by rw [← hg, ← hh, f.symm_apply_apply]
  have inj : g.Injective := fun r s e => diag_separates (K := K) hd fun y => by
    rw [← f.apply_symm_apply y, hg, hg, e]
  let p : Fin n ≃ Fin m := ⟨h, g, gh, fun r => inj (gh _)⟩
  refine ⟨p, fun i j => ?_⟩
  have he i r : coeff (f (vertex hc i)) r r = if p i = r then 1 else 0 := by
    obtain ⟨v, rfl⟩ := p.surjective r
    rw [hg, show g (p v) = v from gh v]
    simp [vertex_diag]
  have htrace := LinearMap.trace_conj' (sandwichMap t (vertex hc i) (vertex hc j)) f
  rw [show f.conj (sandwichMap t (vertex hc i) (vertex hc j)) =
      sandwichMap u (f (vertex hc i)) (f (vertex hc j)) by
    refine LinearMap.ext fun a => ?_
    simp [LinearEquiv.conj_apply, sandwichMap, mulMap, hm],
    sandwich_trace hu, sandwich_trace ht] at htrace
  simp only [he, vertex_diag, count] at htrace
  revert htrace
  cases C i j <;> cases D (p i) (p j) <;> simp

/-- Every possible multiplication has a zero pattern. Conversely a consistent
zero pattern gives a multiplication taking only the values zero and one. -/
theorem recognition (K : Type) [Field K] (n : ℕ) (C : Pattern n) :
    (∃ t : Table n K, algebraTable C t) ↔ ∃ b : Table n Bool, certificate C b := by
  classical
  constructor
  · rintro ⟨t, hS, hL, hR, hA⟩
    refine ⟨fun i j k => decide (t i j k ≠ 0), by simpa using hS, fun i j => ?_, fun i j => ?_,
      fun i j k l => by
        simpa [mul_ne_zero_iff] using congrArg (fun z : K => decide (z ≠ 0)) (hA i j k l)⟩
    all_goals cases c : C i j <;> simp [hL, hR, c]
  · rintro ⟨b, hS, hL, hR, hA⟩
    refine ⟨fun i j k => if b i j k then 1 else 0, by simpa using hS, fun i j => by simp [hL],
      fun i j => by simp [hR], fun i j k l => ?_⟩
    have := hA i j k l
    dsimp only
    split_ifs <;> simp_all

end OMA.S_mo_373131

theorem OMA.solution : type_of% @OMA.S_mo_373131.main := by
  exact ⟨fun K _ n m C D t u hc hd ht hu => ⟨OMA.S_mo_373131.sameCartan_of_isomorphic hc hd ht hu,
      OMA.S_mo_373131.of_sameCartan hc ht hu⟩,
    fun K _ n C _ => OMA.S_mo_373131.recognition K n C⟩
