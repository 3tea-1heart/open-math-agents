import OMAStatements.S_evans_lanoue_tree_from_random_subtree_lengths

/-!
# Reconstructing a weighted tree from the law of random subtree lengths

Credit: @yuka30240. The argument builds on
* S. N. Evans and D. Lanoue, Question 1.1, https://arxiv.org/abs/1506.01091
* F. Lin, Question 1.2 and Lemma 2.2, https://arxiv.org/abs/2612.02091
* @JasonZhu314, Left to Solve discussion of this problem, especially notes 3233535,
  3237101, 3283749 and 3284063 through 3284097 on Lie tests and tree reconstruction.
  The real-to-integer transfer at the end adapts this contributor's accepted reduction
  and first step, with their sources identified there.

## Proof outline

The tree is represented by compatible, oriented weighted splits of its leaves.
A history is a formal sum of gain words over all permutations. The given joint law
determines the unrooted history. A marked tree has an additional point to span.
Its history determines its rooted subset polynomial and hence the marked tree by
Eisenstein and unique factorization. We use X = 1 + x and Y = 1 - y for subset size
and length variables, so specializing at Y = 0 gives a monomial in X.

A terminal Lie test is a derivation for shuffle. On a history it deletes exactly
one side of an edge and weights the remaining history by a test on the deleted
planted side. A particular test reads the stem length. Different tests together
give the primitive projection. On a known unrooted tree this projection identifies
the attachment point: compare chains of larger-than-half sides starting at two
markings, reading the least total gain in each successive difference. The final
ambiguity on a balanced central edge can only reflect interchangeable halves.

The main induction is word_induction, followed by all_words. A balanced edge
requires a separate pair argument (sameCuts_of_balance). Otherwise the biggest
small sides are exactly the largest arms at the leaf centroid. We recover the
multiset of stems and handle one or two arms directly. Different total lengths
allow us to select a whole group by deletion. With equal total lengths, the
retained total in the complementary test identifies a stem class. Class moments
and a final two-arm identity then detect a common planted arm or force all
primitive projections to be proportional for unequal stems. With positive
residual the first highest gain identifies sums excluding a marked arm. With
empty residual the first two highest gains give low elementary symmetric
functions and a degree bound forces a common arm. For equal stems and empty
residual we instead interpolate the arms at their highest derivatives, then
identify which individual factors of the planted polynomials belong to each arm.

The law-to-cuts implication and the cuts-to-graph isomorphism are combined in
iso_of_cutReconstruction. The final additive change of lengths is injective on
the finite edge alphabets of both trees together.
-/


/-! ## Rooted subset polynomials and irreducibility -/

namespace EvansTree
open Polynomial
abbrev K := Polynomial ℚ
abbrev B := Polynomial K
inductive Branch where
  | leaf (s : ℕ)
  | node (s n : ℕ) (children : Fin (n+2) → Branch)

def Branch.stem : Branch → ℕ
  | .leaf s => s+1
  | .node s _ _ => s+1

def Branch.size : Branch → ℕ
  | .leaf _ => 1
  | .node _ _ c => ∑ i, (c i).size

noncomputable def plant (s : ℕ) (p : B) : B :=
  1 + C ((1 - X : K)^s) * (p - 1)

noncomputable def Branch.poly : Branch → B
  | .leaf s => plant (s+1) X
  | .node s _ c => plant (s+1) (∏ i, (c i).poly)

theorem Branch.size_pos (t : Branch) : 0 < t.size := by
  induction t with
  | leaf s => simp [size]
  | node s n c ih => exact Finset.sum_pos (fun i _ => ih i) Finset.univ_nonempty

theorem Branch.stem_pos (t : Branch) : 0 < t.stem := by cases t <;> simp [stem]

theorem eval_plant (s : ℕ) (p : B) (h : eval 1 p = 1) : eval 1 (plant s p) = 1 := by
  simp [plant, h]

theorem Branch.eval_one (t : Branch) : eval 1 t.poly = 1 := by
  induction t with
  | leaf s => exact eval_plant _ _ (by simp)
  | node s n c ih =>
    apply eval_plant
    change evalRingHom (1 : K) (∏ i, (c i).poly) = 1
    rw [map_prod]
    exact Finset.prod_eq_one (fun i _ => ih i)

theorem Branch.nonzero (t : Branch) : t.poly ≠ 0 := by
  intro h
  have := t.eval_one
  simp [h] at this

theorem map_plant (s : ℕ) (p : B) :
    Polynomial.map (evalRingHom 0) (plant s p) = Polynomial.map (evalRingHom 0) p := by
  simp [plant]

theorem Branch.specialize (t : Branch) : Polynomial.map (evalRingHom 0) t.poly = X ^ t.size := by
  induction t with
  | leaf s => rw [poly, map_plant]; simp [size]
  | node s n c ih =>
    rw [poly, map_plant, size, Polynomial.map_prod, Finset.prod_congr rfl
      (show ∀ i ∈ Finset.univ, Polynomial.map (evalRingHom 0) (c i).poly = X ^ (c i).size
        from fun i _ => ih i), Finset.prod_pow_eq_pow_sum]

theorem plant_deg (s : ℕ) (p : B) : (plant s p).natDegree ≤ p.natDegree := by
  unfold plant
  apply natDegree_add_le_of_degree_le
  · simp
  · apply le_trans (natDegree_C_mul_le _ _)
    apply le_trans (natDegree_sub_le _ _)
    simp

theorem Branch.degree_eq (t : Branch) : t.poly.natDegree = t.size := by
  apply le_antisymm
  · induction t with
    | leaf s =>
      apply le_trans (plant_deg _ _)
      simp [size]
    | node s n c ih =>
      apply le_trans (plant_deg _ _)
      apply le_trans (natDegree_prod_le _ _)
      exact Finset.sum_le_sum (fun i _ => ih i)
  · have h := natDegree_map_le (f := evalRingHom (0 : ℚ)) (p := t.poly)
    rwa [specialize, natDegree_X_pow] at h

theorem Branch.constant_vanish (t : Branch) : (t.poly.coeff 0).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  change evalRingHom (0 : ℚ) (t.poly.coeff 0) = 0
  rw [← coeff_map, specialize, coeff_X_pow, if_neg t.size_pos.ne]

theorem one_sub_pow (s : ℕ) : ((1 - X : K)^s).coeff 1 = -(s : ℚ) := by
  induction s with
  | zero => simp [coeff_one]
  | succ s ih =>
    rw [pow_succ, mul_coeff_one, ih, coeff_zero_eq_eval_zero]
    simp [coeff_one]

theorem plant_stem (s : ℕ) (p : B) (h0 : (p.coeff 0).coeff 0 = 0)
    (h1 : (p.coeff 0).coeff 1 = 0) : ((plant s p).coeff 0).coeff 1 = (s : ℚ) := by
  simp only [plant, coeff_add, coeff_C_mul, coeff_sub, coeff_one_zero, mul_coeff_one,
    one_sub_pow, h0, h1]
  simp [coeff_one]

theorem Branch.stem_eq (t : Branch) : (t.poly.coeff 0).coeff 1 = (t.stem : ℚ) := by
  cases t with
  | leaf s =>
    rw [poly, stem]
    apply plant_stem <;> simp
  | node s n c =>
    rw [poly, stem]
    have hd : (X : K)^2 ∣ (∏ i, (c i).poly).coeff 0 := by
      rw [coeff_zero_eq_eval_zero]
      change (X : K)^2 ∣ evalRingHom (0 : K) (∏ i, (c i).poly)
      rw [map_prod]
      have hdvd : ∀ i : Fin (n+2), (X : K) ∣ evalRingHom (0 : K) (c i).poly := by
        intro i
        change (X : K) ∣ eval 0 (c i).poly
        rw [← coeff_zero_eq_eval_zero, X_dvd_iff]
        exact constant_vanish _
      refine dvd_trans (b := ∏ _ : Fin (n+2), (X : K)) ?_
        (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hdvd i)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_dvd_pow _ (by omega)
    apply plant_stem
    · exact (X_pow_dvd_iff.mp hd) 0 (by decide)
    · exact (X_pow_dvd_iff.mp hd) 1 (by decide)

theorem Branch.primitive (t : Branch) : t.poly.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  rintro r ⟨q,hq⟩
  apply isUnit_of_dvd_one
  use eval 1 q
  have h := t.eval_one
  rw [hq, eval_mul, eval_C] at h
  exact h.symm

theorem Branch.irred (t : Branch) : Irreducible t.poly := by
  have hp : (Ideal.span {(X : K)}).IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have h (n : ℕ) : (t.poly.coeff n).coeff 0 = if n = t.size then 1 else 0 := by
    rw [coeff_zero_eq_eval_zero]
    change evalRingHom (0 : ℚ) (t.poly.coeff n) = _
    rw [← coeff_map, specialize, coeff_X_pow]
  apply irreducible_of_eisenstein_criterion hp _ _ _ _ t.primitive
  · rw [leadingCoeff, degree_eq, Ideal.mem_span_singleton, X_dvd_iff, h, if_pos rfl]
    exact one_ne_zero
  · intro n hn
    rw [Ideal.mem_span_singleton, X_dvd_iff, h, if_neg]
    exact (coe_lt_degree.mp hn).ne.trans_eq t.degree_eq
  · rw [← natDegree_pos_iff_degree_pos, degree_eq]
    exact size_pos _
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro he
    have hz := he 1 (by decide)
    rw [stem_eq, Nat.cast_eq_zero] at hz
    exact t.stem_pos.ne' hz

theorem Branch.eq_of_associated (a b : Branch) (h : Associated a.poly b.poly) :
    a.poly = b.poly := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hr] at hu
  have he := congrArg (eval (1 : K)) hu
  rw [eval_mul, a.eval_one, b.eval_one, eval_C, one_mul] at he
  simpa [he] using hu

theorem eq_prod_equiv {I J : Type} [Fintype I] [Fintype J]
    (a : I → Branch) (b : J → Branch)
    (h : ∏ i, (a i).poly = ∏ j, (b j).poly) :
    ∃ e : I ≃ J, ∀ i, (a i).poly = (b (e i)).poly := by
  classical
  let f := fun i => (a i).poly
  let g := fun j => (b j).poly
  have hr : Multiset.Rel Associated (Finset.univ.val.map f) (Finset.univ.val.map g) := by
    refine UniqueFactorizationMonoid.factors_unique ?_ ?_ ?_
    · intro p hp
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hp
      exact (a i).irred
    · intro p hp
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hp
      exact (b j).irred
    · rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod] at h
      exact Associated.of_eq h
  rw [Multiset.rel_map_left, Multiset.rel_map_right] at hr
  have he : Finset.univ.val.map f = Finset.univ.val.map g := by
    rw [← Multiset.rel_eq, Multiset.rel_map_left, Multiset.rel_map_right]
    exact hr.mono (fun i _ j _ hij => Branch.eq_of_associated (a i) (b j) hij)
  have hf (p : B) : Fintype.card {i // f i = p} = Fintype.card {j // g j = p} := by
    have he' := congrArg (Multiset.count p) he
    rw [Multiset.count_map, Multiset.count_map] at he'
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val]
    simpa only [eq_comm] using he'
  let e := fun p => Fintype.equivOfCardEq (hf p)
  refine ⟨Equiv.ofFiberEquiv e, fun i => ?_⟩
  exact ((e (f i)) ⟨i, rfl⟩).property.symm

inductive Branch.Same : Branch → Branch → Prop
  | leaf (s) : Same (.leaf s) (.leaf s)
  | node {s n m} {a : Fin (n+2) → Branch} {b : Fin (m+2) → Branch}
      (e : Fin (n+2) ≃ Fin (m+2)) (h : ∀ i, Same (a i) (b (e i))) :
      Same (.node s n a) (.node s m b)

theorem child_size (n : ℕ) (c : Fin (n+2) → Branch) :
    2 ≤ ∑ i, (c i).size := by
  calc
    2 ≤ ∑ _ : Fin (n+2), (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => (c i).size_pos)

theorem Branch.same_of_poly (a b : Branch) (h : a.poly = b.poly) : Same a b := by
  have hs : a.stem = b.stem := by
    have he := congrArg (fun p : B => (p.coeff 0).coeff 1) h
    simp only [stem_eq, Nat.cast_inj] at he
    exact he
  have hn : a.size = b.size := by rw [← a.degree_eq, ← b.degree_eq, h]
  induction a generalizing b with
  | leaf s =>
    cases b with
    | leaf t =>
      simp [stem] at hs
      subst t
      exact Same.leaf _
    | node t n c =>
      rw [size, size] at hn
      have := child_size n c
      omega
  | node s n a ih =>
    cases b with
    | leaf t =>
      rw [size, size] at hn
      have := child_size n a
      omega
    | node t m b =>
      simp [stem] at hs
      subst t
      rw [poly, poly, plant, plant, add_right_inj] at h
      have hne : (1 - X : K) ≠ 0 := by
        intro he
        have := congrArg (eval (0 : ℚ)) he
        simp at this
      have he := mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero (s+1) hne)) h
      obtain ⟨e, he⟩ := eq_prod_equiv a b (sub_left_inj.mp he)
      refine Same.node e (fun i => ih i _ (he i) ?_ ?_)
      · have hs1 := congrArg (fun p : B => (p.coeff 0).coeff 1) (he i)
        simpa only [stem_eq, Nat.cast_inj] using hs1
      · rw [← degree_eq, ← degree_eq, he i]
end EvansTree


/-! ## The shuffle product on gain words and its cancellation law -/

namespace EvansWord

abbrev W := List ℕ →₀ ℚ

noncomputable def atom (w : List ℕ) : W := Finsupp.single w 1

noncomputable def push (a : ℕ) : W →ₗ[ℚ] W :=
  Finsupp.linearCombination ℚ (fun w => atom (a :: w))

noncomputable def strip (a : ℕ) : W →ₗ[ℚ] W :=
  Finsupp.linearCombination ℚ (fun w => match w with
    | [] => 0
    | b :: t => if b = a then atom t else 0)

@[simp] theorem push_atom (a : ℕ) (w : List ℕ) :
    push a (atom w) = atom (a :: w) := by
  simp [push, atom]

@[simp] theorem strip_atom_nil (a : ℕ) : strip a (atom []) = 0 := by
  simp [strip, atom]

@[simp] theorem strip_atom (a b : ℕ) (t : List ℕ) :
    strip a (atom (b :: t)) = if b = a then atom t else 0 := by
  simp [strip, atom]

theorem on_atoms {P : W → Prop} (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (r : ℚ) w, P w → P (r • w)) (hw : ∀ w, P (atom w)) (x : W) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact hz
  | add f g hf hg => exact ha f g hf hg
  | single a b => simpa [atom, Finsupp.smul_single] using hs b _ (hw a)

theorem strip_eval (a : ℕ) (x : W) (w : List ℕ) :
    strip a x w = x (a :: w) := by
  apply on_atoms (P := fun x => strip a x w = x (a :: w)) <;> try simp
  · intro x y hx hy; simp [hx, hy]
  · intro r x hx; simp [hx]
  · intro v
    cases v with
    | nil => rw [strip_atom_nil]; simp [atom]
    | cons b t =>
      rw [strip_atom]
      by_cases h : b = a <;> simp [h, atom, Finsupp.single_apply]

@[simp] theorem strip_push (a b : ℕ) (x : W) :
    strip a (push b x) = if b = a then x else 0 := by
  by_cases h : b = a
  · subst b
    simp only [ite_true]
    apply on_atoms (P := fun x => strip a (push a x) = x)
    · simp
    · intro x y hx hy; simp [hx, hy]
    · intro r x hx; simp [hx]
    · simp
  · simp only [if_neg h]
    apply on_atoms (P := fun x => strip a (push b x) = 0)
    · simp
    · intro x y hx hy; simp [hx, hy]
    · intro r x hx; simp [hx]
    · simp [h]

noncomputable def mix : List ℕ → List ℕ → W
  | [], w => atom w
  | a :: v, [] => atom (a :: v)
  | a :: v, b :: w => push a (mix v (b :: w)) + push b (mix (a :: v) w)
termination_by v w => v.length + w.length
decreasing_by all_goals simp

noncomputable def sh : W →ₗ[ℚ] W →ₗ[ℚ] W :=
  Finsupp.linearCombination ℚ (fun u => Finsupp.linearCombination ℚ (mix u))

@[simp] theorem sh_atom (v w : List ℕ) : sh (atom v) (atom w) = mix v w := by
  simp [sh, atom]

theorem sh_nil (x : W) : sh (atom []) x = x := by
  apply on_atoms (P := fun x => sh (atom []) x = x)
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro r x hx; simp [hx]
  · intro v; rw [sh_atom, mix]

theorem mix_comm (u v : List ℕ) : mix u v = mix v u := by
  cases u with
  | nil => cases v <;> simp [mix]
  | cons a u =>
    cases v with
    | nil => simp [mix]
    | cons b v =>
      rw [mix]
      conv_rhs => rw [mix]
      rw [mix_comm u (b :: v), mix_comm (a :: u) v, add_comm]
termination_by u.length + v.length
decreasing_by all_goals simp

theorem sh_comm (x y : W) : sh x y = sh y x := by
  apply on_atoms (P := fun x => sh x y = sh y x)
  · simp
  · intro x z hx hz; simp [hx, hz]
  · intro r x hx; simp [hx]
  · intro u
    apply on_atoms (P := fun y => sh (atom u) y = sh y (atom u))
    · simp
    · intro x z hx hz; simp [hx, hz]
    · intro r x hx; simp [hx]
    · intro v; rw [sh_atom, sh_atom, mix_comm]

theorem strip_sh (a : ℕ) (x y : W) :
    strip a (sh x y) = sh (strip a x) y + sh x (strip a y) := by
  apply on_atoms (P := fun x => strip a (sh x y) = sh (strip a x) y + sh x (strip a y))
  · simp
  · intro x z hx hz; simp [hx, hz]; abel
  · intro r x hx; simp [hx, smul_add]
  · intro u
    apply on_atoms (P := fun y => strip a (sh (atom u) y) =
        sh (strip a (atom u)) y + sh (atom u) (strip a y))
    · simp
    · intro x z hx hz; simp [hx, hz]; abel
    · intro r x hx; simp [hx, smul_add]
    · intro v
      cases u with
      | nil => simp only [strip_atom_nil, sh_nil]; simp
      | cons b u =>
        cases v with
        | nil => rw [sh_comm (atom (b :: u)), sh_nil, strip_atom_nil,
                         sh_comm (strip a _), sh_nil]; simp
        | cons c v =>
          rw [sh_atom, mix, map_add, strip_push, strip_push, strip_atom, strip_atom]
          split_ifs <;> simp

@[simp] theorem push_nil (a : ℕ) (x : W) : push a x [] = 0 := by
  apply on_atoms (P := fun x => push a x [] = 0)
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro r x hx; simp [hx]
  · intro u; rw [push_atom]; simp [atom]

theorem sh_empty (x y : W) : sh x y [] = x [] * y [] := by
  apply on_atoms (P := fun x => sh x y [] = x [] * y [])
  · simp
  · intro x z hx hz; simp [hx, hz, add_mul]
  · intro r x hx; simp [hx, mul_assoc]
  · intro u
    apply on_atoms (P := fun y => sh (atom u) y [] = atom u [] * y [])
    · simp
    · intro x z hx hz; simp [hx, hz, mul_add]
    · intro r x hx; simp [hx]; ring
    · intro v
      rw [sh_atom]
      cases u <;> cases v <;> rw [mix] <;> simp [atom]

theorem sh_assoc (x y z : W) : sh (sh x y) z = sh x (sh y z) := by
  ext w
  induction w generalizing x y z with
  | nil => simp only [sh_empty, mul_assoc]
  | cons a w ih =>
    rw [← strip_eval, ← strip_eval a (sh x _)]
    simp only [strip_sh, map_add, LinearMap.add_apply, Finsupp.add_apply, ih, add_assoc]

def cap (n : ℕ) (x : W) : Prop := ∀ w, n < w.length → x w = 0

theorem cap_exists (x : W) : ∃ n, cap n x := by
  classical
  refine ⟨x.support.sup List.length, fun w h => ?_⟩
  by_contra hn
  exact (not_le_of_gt h) (Finset.le_sup (f := List.length) (Finsupp.mem_support_iff.mpr hn))

theorem cap_strip {n : ℕ} {x : W} (h : cap (n+1) x) (a : ℕ) :
    cap n (strip a x) := by
  intro w hw
  rw [strip_eval]
  apply h
  simpa using hw

theorem cap_zero {x : W} (h : cap 0 x) : x = x [] • atom [] := by
  ext w
  cases w with
  | nil => simp [atom]
  | cons a v => simp [h (a :: v) (by simp), atom]

theorem top_strip (a : ℕ) {x : W} (hx : x ≠ 0) {n : ℕ} (hn : cap n x) :
    ∃ j : ℕ, (strip a)^[j] x ≠ 0 ∧ strip a ((strip a)^[j] x) = 0 := by
  induction n generalizing x with
  | zero =>
    refine ⟨0, hx, ?_⟩
    simp only [Function.iterate_zero_apply]
    rw [cap_zero hn, map_smul, strip_atom_nil, smul_zero]
  | succ n ih =>
    by_cases h : strip a x = 0
    · exact ⟨0, hx, h⟩
    obtain ⟨j, hj, he⟩ := ih h (cap_strip hn a)
    exact ⟨j+1, by rw [Function.iterate_succ_apply]; exact hj,
      by rw [Function.iterate_succ_apply]; exact he⟩

theorem iter_add (a : ℕ) (n : ℕ) (x y : W) :
    (strip a)^[n] (x + y) = (strip a)^[n] x + (strip a)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem iter_sh_top (a : ℕ) (k l : ℕ) (x y : W)
    (hx : strip a ((strip a)^[k] x) = 0)
    (hy : strip a ((strip a)^[l] y) = 0) :
    (strip a)^[k+l] (sh x y) =
      ((Nat.choose (k+l) k : ℕ) : ℚ) • sh ((strip a)^[k] x) ((strip a)^[l] y) := by
  induction k generalizing x l y with
  | zero =>
    induction l generalizing y with
    | zero => simp
    | succ l ih =>
      rw [Nat.zero_add, Function.iterate_succ_apply, strip_sh, show strip a x = 0 from hx]
      rw [Function.iterate_succ_apply] at hy
      simpa [Function.iterate_succ_apply] using ih (strip a y) hy
  | succ k ih =>
    induction l generalizing y with
    | zero =>
      rw [Nat.add_zero, Function.iterate_succ_apply, strip_sh, show strip a y = 0 from hy]
      rw [Function.iterate_succ_apply] at hx
      simpa [Function.iterate_succ_apply] using ih 0 (strip a x) y hx hy
    | succ l il =>
      rw [show k+1+(l+1)=k+1+l+1 by omega, Function.iterate_succ_apply,
        strip_sh, iter_add]
      rw [Function.iterate_succ_apply] at hx hy
      have h1 := ih (l+1) (strip a x) y hx (by rw [Function.iterate_succ_apply]; exact hy)
      have h2 := il (strip a y) hy
      rw [show k+(l+1)=k+1+l by omega] at h1
      rw [h1, h2, Nat.choose_succ_succ, Nat.cast_add, add_smul,
        Function.iterate_succ_apply (strip a) k, Function.iterate_succ_apply (strip a) l]

theorem cap_previous {x : W} {n : ℕ} (hx : cap n x) (a : ℕ) (j : ℕ) :
    cap n ((strip a)^[j] x) := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    intro w hw
    rw [Function.iterate_succ_apply', strip_eval]
    apply ih
    simp
    omega

theorem sh_ne_zero_cap (n : ℕ) (x : W) (hn : cap n x) (hx : x ≠ 0) (y : W) (hy : y ≠ 0) :
    sh x y ≠ 0 := by
  induction n generalizing x y with
  | zero =>
    have he := cap_zero hn
    have h : x [] ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at he
      exact hx he
    rw [he, map_smul, LinearMap.smul_apply, sh_nil]
    exact smul_ne_zero h hy
  | succ n ih =>
    by_cases ha : ∃ a, strip a x ≠ 0
    · obtain ⟨a, ha⟩ := ha
      obtain ⟨k, hk, he⟩ := top_strip a ha (cap_strip hn a)
      obtain ⟨m, hm⟩ := cap_exists y
      obtain ⟨l, hl, hf⟩ := top_strip a hy hm
      have hz := ih _ (cap_previous (cap_strip hn a) a k) hk _ hl
      have eq := iter_sh_top a (k+1) l x y (by rw [Function.iterate_succ_apply]; exact he) hf
      rw [Function.iterate_succ_apply (strip a) k] at eq
      intro h
      rw [h, show (strip a)^[k+1+l] 0 = 0 from
        Function.iterate_fixed (map_zero (strip a)) _] at eq
      have ht : (Nat.choose (k+1+l) (k+1) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right (k+1) l)))
      exact (smul_ne_zero ht hz) eq.symm
    · push Not at ha
      apply ih x _ hx y hy
      intro w hw
      cases w with
      | nil => simp at hw
      | cons a w => rw [← strip_eval, ha]; rfl

theorem sh_ne_zero {x y : W} (hx : x ≠ 0) (hy : y ≠ 0) : sh x y ≠ 0 := by
  obtain ⟨n, hn⟩ := cap_exists x
  exact sh_ne_zero_cap n x hn hx y hy

theorem sh_cancel {x y z : W} (hx : x ≠ 0) (h : sh x y = sh x z) : y = z := by
  by_contra hh
  exact sh_ne_zero hx (sub_ne_zero.mpr hh) (by rw [map_sub, h, sub_self])

end EvansWord


/-! ## Reading the rooted polynomial from histories -/

namespace EvansWord
open EvansTree Polynomial

noncomputable def anti (p : B) : B :=
  p.sum fun n c => monomial (n+1) (c * C (((n:ℚ)+1)⁻¹))

theorem anti_deriv (p : B) : derivative (anti p) = p := by
  unfold anti
  rw [Polynomial.sum_def, map_sum]
  conv_rhs => rw [← sum_monomial_eq p, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro n _
  rw [derivative_monomial_succ]
  have hi : C (((n:ℚ)+1)⁻¹) * ((n : K)+1) = 1 := by
    have h : (n : ℚ)+1 ≠ 0 := by positivity
    simpa using congrArg (C : ℚ →+* K) (inv_mul_cancel₀ h)
  rw [mul_assoc, hi, mul_one]

theorem poly_ext {p q : B} (hd : derivative p = derivative q) (he : eval 1 p = eval 1 q) :
    p = q := by
  have h := eq_C_of_derivative_eq_zero (show derivative (p-q) = 0 by rw [map_sub, hd, sub_self])
  have hv : eval 1 (p-q) = 0 := by rw [eval_sub, he, sub_self]
  rw [h, eval_C] at hv
  exact sub_eq_zero.mp (by rw [h, hv, map_zero])

noncomputable def massWord (w : List ℕ) : ℚ := (w.length.factorial : ℚ)⁻¹
noncomputable def mass : W →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ massWord

noncomputable def momentWord : List ℕ → B
  | [] => 1
  | a :: w =>
    let p := anti (C ((1-X : K)^a) * momentWord w)
    p + C (C (massWord (a::w)) - eval 1 p)

noncomputable def moment : W →ₗ[ℚ] B := Finsupp.linearCombination ℚ momentWord

@[simp] theorem mass_atom (w : List ℕ) : mass (atom w) = massWord w := by simp [mass, atom]
@[simp] theorem moment_atom (w : List ℕ) : moment (atom w) = momentWord w := by simp [moment, atom]

theorem moment_one (x : W) : eval 1 (moment x) = C (mass x) := by
  apply on_atoms (P := fun x => eval 1 (moment x) = C (mass x))
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro r x hx
    rw [map_smul, map_smul, eval_smul, hx, smul_eq_mul]
    simp [Algebra.smul_def]
  · intro w
    cases w with
    | nil => simp [momentWord, massWord]
    | cons a w =>
      rw [mass_atom, moment_atom, momentWord]
      simp

theorem moment_push (a : ℕ) (x : W) :
    derivative (moment (push a x)) = C ((1-X : K)^a) * moment x := by
  apply on_atoms (P := fun x => derivative (moment (push a x)) = C ((1-X : K)^a) * moment x)
  · simp
  · intro x y hx hy; simp [hx, hy, mul_add]
  · intro r x hx
    rw [map_smul, map_smul, derivative_smul, map_smul, hx, mul_smul_comm]
  · intro w
    rw [push_atom, moment_atom, moment_atom, momentWord]
    simp [anti_deriv]

theorem mix_prop (u v : List ℕ) (P : W → Prop) (ha : ∀ x y, P x → P y → P (x + y))
    (hw : ∀ w : List ℕ, w.length = u.length + v.length → P (atom w)) :
    P (mix u v) := by
  cases u with
  | nil => rw [mix]; exact hw _ (by simp)
  | cons a u =>
    cases v with
    | nil => rw [mix]; exact hw _ (by simp)
    | cons b v =>
      rw [mix]
      apply ha
      · apply mix_prop u (b::v) (fun x => P (push a x))
        · intro x y hx hy; rw [map_add]; exact ha _ _ hx hy
        · intro w h; rw [push_atom]; apply hw; simp only [List.length_cons] at *; omega
      · apply mix_prop (a::u) v (fun x => P (push b x))
        · intro x y hx hy; rw [map_add]; exact ha _ _ hx hy
        · intro w h; rw [push_atom]; apply hw; simp only [List.length_cons] at *; omega
termination_by u.length + v.length
decreasing_by all_goals subst_vars; simp

theorem mass_push_mix (a : ℕ) (u v : List ℕ) :
    mass (push a (mix u v)) = mass (mix u v) / (u.length + v.length + 1 : ℚ) := by
  apply mix_prop u v (fun x => mass (push a x) = mass x / (u.length + v.length + 1 : ℚ))
  · intro x y hx hy; rw [map_add, map_add, map_add, hx, hy, add_div]
  · intro w hw
    rw [push_atom, mass_atom, mass_atom]
    simp [massWord, Nat.factorial_succ, hw, div_eq_mul_inv]

theorem mass_mix (u v : List ℕ) : mass (mix u v) = massWord u * massWord v := by
  cases u with
  | nil => simp [mix, massWord]
  | cons a u =>
    cases v with
    | nil => simp [mix, massWord]
    | cons b v =>
      rw [mix, map_add, mass_push_mix, mass_push_mix, mass_mix u (b::v), mass_mix (a::u) v]
      simp only [massWord, List.length_cons, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      rw [show (u.length : ℚ) + (v.length+1) + 1 = u.length+1 + v.length + 1 by ring]
      have hu : (u.length.factorial : ℚ) ≠ 0 := by positivity
      have hv : (v.length.factorial : ℚ) ≠ 0 := by positivity
      field_simp
      ring
termination_by u.length + v.length
decreasing_by all_goals simp

theorem moment_mix (u v : List ℕ) : moment (mix u v) = momentWord u * momentWord v := by
  apply poly_ext
  · cases u with
    | nil => rw [mix, moment_atom, momentWord, one_mul]
    | cons a u =>
      cases v with
      | nil => rw [mix, moment_atom, show momentWord [] = 1 by rfl, mul_one]
      | cons b v =>
        rw [mix, map_add, map_add, moment_push, moment_push, moment_mix u (b::v),
          moment_mix (a::u) v, derivative_mul]
        have h (a : ℕ) (w : List ℕ) :
            derivative (momentWord (a::w)) = C ((1-X : K)^a) * momentWord w := by
          simpa using moment_push a (atom w)
        rw [h, h]
        ring
  · rw [moment_one, mass_mix, map_mul, eval_mul]
    simp only [← moment_atom, moment_one, mass_atom]
termination_by u.length + v.length
decreasing_by all_goals simp

theorem moment_sh (x y : W) : moment (sh x y) = moment x * moment y := by
  apply on_atoms (P := fun x => moment (sh x y) = moment x * moment y)
  · simp
  · intro x z hx hz; simp [hx, hz, add_mul]
  · intro r x hx; simp [hx]
  · intro u
    apply on_atoms (P := fun y => moment (sh (atom u) y) = moment (atom u) * moment y)
    · simp
    · intro x z hx hz; simp [hx, hz, mul_add]
    · intro r x hx; simp [hx]
    · intro v; rw [sh_atom, moment_mix, moment_atom, moment_atom]

noncomputable def shift (s : ℕ) : W →ₗ[ℚ] W :=
  Finsupp.linearCombination ℚ (fun w => match w with
    | [] => atom []
    | a :: t => atom ((s+a)::t))

@[simp] theorem shift_nil (s : ℕ) : shift s (atom []) = atom [] := by simp [shift, atom]

@[simp] theorem shift_cons (s a : ℕ) (w : List ℕ) :
    shift s (atom (a::w)) = atom ((s+a)::w) := by simp [shift, atom]

theorem moment_shift (s : ℕ) (x : W) :
    moment (shift s x) = C (C (mass x)) + C ((1-X : K)^s) * (moment x - C (C (mass x))) := by
  apply on_atoms (P := fun x => moment (shift s x) =
    C (C (mass x)) + C ((1-X : K)^s) * (moment x - C (C (mass x))))
  · simp
  · intro x y hx hy; rw [map_add, map_add, hx, hy]; simp only [map_add]; ring
  · intro r x hx
    rw [map_smul, map_smul, hx, mass.map_smul, moment.map_smul]
    simp only [smul_eq_mul, map_mul, Algebra.smul_def]
    simp
    ring
  · intro w
    cases w with
    | nil => simp [momentWord, massWord]
    | cons a w =>
      rw [shift_cons]
      apply poly_ext
      · have h (b : ℕ) : derivative (moment (atom (b :: w))) =
            C ((1-X : K)^b) * moment (atom w) := by
          rw [← push_atom, moment_push]
        rw [h, map_add, derivative_C, zero_add, derivative_C_mul, map_sub, h, derivative_C,
          sub_zero, pow_add, map_mul, mul_assoc]
      · rw [moment_one, eval_add, eval_mul, eval_sub, moment_one, eval_C, eval_C,
           sub_self, mul_zero, add_zero, mass_atom, mass_atom]
        rfl

theorem moment_plant (s : ℕ) (x : W) (h : eval 1 (moment x) = 1) :
    moment (shift s x) = plant s (moment x) := by
  rw [moment_one] at h
  rw [moment_shift, h, map_one]
  rfl

theorem moment_single_zero : moment (atom [0]) = X := by
  apply poly_ext
  · rw [← push_atom, moment_push]
    simp [momentWord]
  · rw [moment_one]; simp [massWord]

noncomputable def many : {n : ℕ} → (Fin n → W) → W
  | 0, _ => atom []
  | n+1, f => sh (f 0) (many (fun i : Fin n => f i.succ))

theorem moment_many {n : ℕ} (f : Fin n → W) :
    moment (many f) = ∏ i, moment (f i) := by
  induction n with
  | zero => simp [many, momentWord]
  | succ n ih => rw [many, moment_sh, ih, Fin.prod_univ_succ]

noncomputable def full : Branch → W
  | .leaf s => shift (s+1) (atom [0])
  | .node s _ c => shift (s+1) (many (fun i => full (c i)))

theorem moment_full (t : Branch) : moment (full t) = t.poly := by
  induction t with
  | leaf s =>
    rw [full, moment_plant, moment_single_zero, Branch.poly]
    rw [moment_single_zero, eval_X]
  | node s n c ih =>
    have he : moment (many (fun i => full (c i))) = ∏ i, (c i).poly := by
      rw [moment_many]
      exact Finset.prod_congr rfl (fun i _ => ih i)
    rw [full, moment_plant, he, Branch.poly]
    rw [he]
    change evalRingHom (1 : K) (∏ i, (c i).poly) = 1
    rw [map_prod]
    exact Finset.prod_eq_one (fun i _ => (c i).eval_one)

theorem full_complete {t u : Branch} (he : full t = full u) : t.Same u :=
  Branch.same_of_poly _ _ (by rw [← moment_full, ← moment_full, he])

end EvansWord


/-! ## Permutation sums, prefixes and orderings of disjoint sets -/

namespace EvansWord

variable {α : Type} [DecidableEq α]

noncomputable def histN (S : Finset α) (f : Finset α → ℕ) : ℕ → W
  | 0 => atom []
  | k+1 => ∑ x ∈ S, push (f {x} - f ∅) (histN (S.erase x) (fun T => f (insert x T)) k)

noncomputable def hist (S : Finset α) (f : Finset α → ℕ) : W := histN S f S.card

@[simp] theorem hist_empty (f : Finset α → ℕ) : hist ∅ f = atom [] := by
  simp [hist, histN]

theorem hist_step {S : Finset α} (h : S.Nonempty) (f : Finset α → ℕ) :
    hist S f = ∑ x ∈ S, push (f {x} - f ∅) (hist (S.erase x) (fun T => f (insert x T))) := by
  unfold hist
  conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr h), histN]
  exact Finset.sum_congr rfl fun x hx => by rw [Finset.card_erase_of_mem hx]

theorem hist_congr {S : Finset α} {f g : Finset α → ℕ} {k : ℕ}
    (h : ∀ T ⊆ S, f T = g T + k) : hist S f = hist S g := by
  induction S using Finset.strongInductionOn generalizing f g with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · simp [he]
    rw [hist_step hne, hist_step hne g]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [h _ (Finset.singleton_subset_iff.mpr hx), h _ (Finset.empty_subset S),
        Nat.add_sub_add_right]
    congr 1
    exact ih _ (Finset.erase_ssubset hx) (fun T ht =>
      h _ (Finset.insert_subset hx (ht.trans (Finset.erase_subset x S))))

theorem hist_nil {S : Finset α} (h : S.Nonempty) (f : Finset α → ℕ) : hist S f [] = 0 := by
  rw [hist_step h]
  simp [Finsupp.finsetSum_apply]

theorem strip_hist (S : Finset α) (f : Finset α → ℕ) (a : ℕ) :
    strip a (hist S f) = ∑ x ∈ S, if f {x} - f ∅ = a then
      hist (S.erase x) (fun T => f (insert x T)) else 0 := by
  rcases S.eq_empty_or_nonempty with he|hne
  · simp [he]
  rw [hist_step hne, map_sum]
  simp only [strip_push]

theorem hist_union {S T : Finset α} (hd : Disjoint S T) {f g h : Finset α → ℕ}
    (he : ∀ A ⊆ S, ∀ B ⊆ T, f (A ∪ B) = g A + h B) :
    hist (S ∪ T) f = sh (hist S g) (hist T h) := by
  suffices H : ∀ n : ℕ, ∀ (S T : Finset α) (f g h : Finset α → ℕ), S.card + T.card = n →
      Disjoint S T → (∀ A ⊆ S, ∀ B ⊆ T, f (A ∪ B) = g A + h B) →
      hist (S ∪ T) f = sh (hist S g) (hist T h) from H _ _ _ _ _ _ rfl hd he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S T f g h hn hd he
    have h0 := he _ (Finset.empty_subset _) _ (Finset.empty_subset _)
    simp only [Finset.empty_union] at h0
    ext w
    cases w with
    | nil =>
      rw [sh_empty]
      rcases S.eq_empty_or_nonempty with rfl|hs
      · rcases T.eq_empty_or_nonempty with rfl|ht <;> simp [atom, *, hist_nil]
      · rw [hist_nil (hs.mono Finset.subset_union_left), hist_nil hs, zero_mul]
    | cons a w =>
      rw [← strip_eval, ← strip_eval a (sh _ _)]
      suffices strip a (hist (S ∪ T) f) = strip a (sh (hist S g) (hist T h)) by rw [this]
      rw [strip_sh, strip_hist, Finset.sum_union hd, strip_hist, strip_hist, map_sum,
          LinearMap.sum_apply, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hh := he _ (Finset.singleton_subset_iff.mpr hx) _ (Finset.empty_subset T)
        simp only [Finset.union_empty] at hh
        rw [hh, h0, Nat.add_sub_add_right]
        split
        · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hd hx)]
          refine ih ((S.erase x).card + T.card) (by have := Finset.card_erase_lt_of_mem hx; omega) _ _ _ _ _ rfl
            (Disjoint.mono_left (Finset.erase_subset _ _) hd) ?_
          intro A ha B hb
          rw [← Finset.insert_union]
          exact he _ (Finset.insert_subset hx (ha.trans (Finset.erase_subset _ _))) _ hb
        · simp
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hh := he _ (Finset.empty_subset S) _ (Finset.singleton_subset_iff.mpr hx)
        simp only [Finset.empty_union] at hh
        rw [hh, h0, Nat.add_sub_add_left]
        split
        · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hd hx)]
          refine ih (S.card + (T.erase x).card) (by have := Finset.card_erase_lt_of_mem hx; omega) _ _ _ _ _ rfl
            (Disjoint.mono_right (Finset.erase_subset _ _) hd) ?_
          intro A ha B hb
          rw [← Finset.union_insert]
          exact he _ ha _ (Finset.insert_subset hx (hb.trans (Finset.erase_subset _ _)))
        · simp

end EvansWord

namespace EvansWord
variable {α : Type} [DecidableEq α]

theorem shift_push (s a : ℕ) (x : W) : shift s (push a x) = push (s+a) x := by
  apply on_atoms (P := fun x => shift s (push a x) = push (s+a) x)
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro r x hx; simp [hx]
  · simp

theorem hist_shift {S : Finset α} {f g : Finset α → ℕ} {s : ℕ}
    (hf : f ∅ = 0) (hg : g ∅ = 0) (he : ∀ T ⊆ S, T.Nonempty → f T = g T + s) :
    hist S f = shift s (hist S g) := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  rw [hist_step hne, hist_step hne g, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [shift_push, he _ (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x),
    hf, hg, Nat.sub_zero, Nat.sub_zero, Nat.add_comm]
  congr 1
  exact hist_congr (k := s) (fun T ht =>
    he _ (Finset.insert_subset hx (ht.trans (Finset.erase_subset x S))) (Finset.insert_nonempty ..))

noncomputable def orders (S : Finset α) := S.toList.permutations.toFinset

def gains (f : Finset α → ℕ) : List α → List ℕ
  | [] => []
  | x::l => (f {x} - f ∅) :: gains (fun T => f (insert x T)) l

theorem mem_orders {S : Finset α} {l : List α} :
    l ∈ orders S ↔ l.Nodup ∧ l.toFinset = S := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.symm.nodup S.nodup_toList, Finset.ext fun a => by
      rw [List.mem_toFinset, h.mem_iff, Finset.mem_toList]⟩
  · rintro ⟨hd,rfl⟩
    rw [List.perm_ext_iff_of_nodup hd (Finset.nodup_toList _)]
    simp

theorem cons_orders {S : Finset α} {x : α} {l : List α} :
    x::l ∈ orders S ↔ x ∈ S ∧ l ∈ orders (S.erase x) := by
  rw [mem_orders, List.nodup_cons, List.toFinset_cons, mem_orders]
  constructor
  · rintro ⟨⟨hn,hd⟩,rfl⟩
    exact ⟨Finset.mem_insert_self .., hd, (Finset.erase_insert (by simpa using hn)).symm⟩
  · rintro ⟨hx,hd,he⟩
    exact ⟨⟨by rw [← List.mem_toFinset,he]; simp,hd⟩, he ▸ Finset.insert_erase hx⟩

theorem hist_orders (S : Finset α) (f : Finset α → ℕ) :
    hist S f = ∑ l ∈ orders S, atom (gains f l) := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [orders,gains]
    rw [hist_step hs]
    trans ∑ x ∈ S, ∑ l ∈ orders (S.erase x), atom (gains f (x::l))
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [ih _ (Finset.erase_ssubset hx),map_sum]
      simp only [push_atom,gains]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => p.1::p.2)
      (fun p hp => cons_orders.mpr (Finset.mem_sigma.mp hp)) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨x,l⟩ _ ⟨y,m⟩ _ h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      rfl
    · intro l hl
      cases l with
      | nil => exact (hs.ne_empty (mem_orders.mp hl).2.symm).elim
      | cons x l => exact ⟨⟨x,l⟩, Finset.mem_sigma.mpr (cons_orders.mp hl),rfl⟩

theorem gains_append (f : Finset α → ℕ) (l r : List α) :
    gains f (l ++ r) = gains f l ++ gains (fun T => f (l.toFinset ∪ T)) r := by
  induction l generalizing f with
  | nil => simp [gains]
  | cons x l ih =>
    simp only [List.cons_append, gains, ih, List.toFinset_cons, Finset.insert_union]
end EvansWord

namespace EvansWord
variable {α : Type} [DecidableEq α] {S : Finset α} {k : ℕ}

theorem orders_length {l : List α} (h : l ∈ orders S) : l.length = S.card := by
  obtain ⟨hd,rfl⟩ := mem_orders.mp h
  exact (List.toFinset_card_of_nodup hd).symm

theorem orders_cat {l r : List α} {T : Finset α} :
    l ++ r ∈ orders S ∧ l.toFinset = T ↔ T ⊆ S ∧ l ∈ orders T ∧ r ∈ orders (S \ T) := by
  simp only [mem_orders,List.nodup_append,List.toFinset_append]
  constructor
  · rintro ⟨⟨⟨hl,hr,hd⟩,rfl⟩,rfl⟩
    refine ⟨Finset.subset_union_left, ⟨hl,rfl⟩, hr, ?_⟩
    ext a
    simp only [Finset.mem_sdiff,Finset.mem_union,List.mem_toFinset]
    exact ⟨fun h => ⟨Or.inr h, fun hh => hd a hh a h rfl⟩, fun h => h.1.resolve_left h.2⟩
  · rintro ⟨hs,⟨hl,rfl⟩,hr,he⟩
    refine ⟨⟨⟨hl,hr,?_⟩,by rw [he,Finset.union_sdiff_of_subset hs]⟩,rfl⟩
    rintro a ha _ hb rfl
    rw [← List.mem_toFinset,he] at hb
    exact (Finset.mem_sdiff.mp hb).2 (List.mem_toFinset.mpr ha)

theorem orders_split {M : Type} [AddCommMonoid M] (h : k ≤ S.card) (F : List α → M) :
    ∑ l ∈ orders S, F l = ∑ T ∈ S.powersetCard k, ∑ l ∈ orders T,
      ∑ r ∈ orders (S \ T), F (l ++ r) := by
  symm
  simp_rw [← Finset.sum_product']
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => p.2.1 ++ p.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨T,l,r⟩ hp
    obtain ⟨hT,hp⟩ := Finset.mem_sigma.mp hp
    exact (orders_cat.mpr ⟨(Finset.mem_powersetCard.mp hT).1,Finset.mem_product.mp hp⟩).1
  · rintro ⟨T,l,r⟩ hp ⟨U,v,w⟩ hq (he : l ++ r = v ++ w)
    simp only [Finset.mem_sigma,Finset.mem_powersetCard, Finset.mem_product] at hp hq
    have hl := (orders_length hp.2.1).trans hp.1.2
    have hv := (orders_length hq.2.1).trans hq.1.2
    obtain ⟨rfl,rfl⟩ := List.append_inj he (hl.trans hv.symm)
    obtain rfl := (mem_orders.mp hp.2.1).2.symm.trans (mem_orders.mp hq.2.1).2
    rfl
  · intro l hl
    have hd := (orders_cat (S := S) (T := (l.take k).toFinset) (l := l.take k)
      (r := l.drop k)).mp ⟨by rw [List.take_append_drop]; exact hl,rfl⟩
    refine ⟨⟨(l.take k).toFinset,l.take k,l.drop k⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hd.1,?_⟩,Finset.mem_product.mpr hd.2⟩, List.take_append_drop ..⟩
    rw [← orders_length hd.2.1,List.length_take,orders_length hl,min_eq_left h]

noncomputable def cat : W →ₗ[ℚ] W →ₗ[ℚ] W :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.linearCombination ℚ (fun w => atom (v ++ w)))

@[simp] theorem cat_atom (v w : List ℕ) : cat (atom v) (atom w) = atom (v ++ w) := by
  simp [cat,atom]

theorem hist_split (h : k ≤ S.card) (f : Finset α → ℕ) :
    hist S f = ∑ T ∈ S.powersetCard k,
      cat (hist T f) (hist (S \ T) (fun A => f (T ∪ A))) := by
  rw [hist_orders,orders_split h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hist_orders,hist_orders,map_sum cat,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [map_sum]
  simp only [cat_atom,gains_append,(mem_orders.mp hl).2]

end EvansWord


/-! ## Lie operators on words and the stem-length functional -/

namespace EvansWord

abbrev Op := W →ₗ[ℚ] W

def Rule (D : Op) : Prop := ∀ x y, D (sh x y) = sh (D x) y + sh x (D y)

def Reads (n : ℕ) (D : Op) : Prop :=
  (∀ v : List ℕ, v.length < n → D (atom v) = 0) ∧
  ∀ v w : List ℕ, v.length = n → D (atom (v ++ w)) = D (atom v) [] • atom w

def Pure (n : ℕ) (x : W) : Prop := ∀ v, x v ≠ 0 → v.length = n

theorem on_pure {n : ℕ} {P : W → Prop} (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (r : ℚ) w, P w → P (r • w)) (hw : ∀ w : List ℕ, w.length = n → P (atom w))
    {x : W} (hx : Pure n x) : P x := by
  have he : x = ∑ w ∈ x.support, x w • atom w := by
    ext v
    by_cases hv : x v = 0 <;> simp [atom,Finsupp.finsetSum_apply,Finsupp.single_apply,hv]
  have h : ∀ s ⊆ x.support, P (∑ w ∈ s, x w • atom w) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert w s hn ih =>
      intro h
      rw [Finset.sum_insert hn]
      exact ha _ _ (hs _ _ (hw _ (hx w (Finsupp.mem_support_iff.mp
        (h (Finset.mem_insert_self ..)))))) (ih (Finset.subset_insert .. |>.trans h))
  exact he.symm ▸ h _ Finset.Subset.rfl

theorem pure_atom (w : List ℕ) : Pure w.length (atom w) := by
  intro v hv
  by_contra hn
  have h : w ≠ v := fun he => hn (congrArg List.length he.symm)
  exact hv (by simp [atom,h])

theorem pure_hist {α : Type} [DecidableEq α] (S : Finset α) (f : Finset α → ℕ) :
    Pure S.card (hist S f) := by
  intro w hw
  rw [hist_orders,Finsupp.finsetSum_apply] at hw
  obtain ⟨l,hl,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [pure_atom _ _ he,← orders_length hl]
  clear he hw hl
  induction l generalizing f with
  | nil => rfl
  | cons x l ih => simp only [gains,List.length_cons,ih]

theorem Reads.short {D : Op} {n k : ℕ} (hd : Reads n D) {x : W} (hx : Pure k x) (hk : k < n) :
    D x = 0 := by
  apply on_pure (P := fun x => D x = 0) _ _ _ _ hx
  · simp
  · intro x y h g; simp [h,g]
  · intro r x h; simp [h]
  · intro w hw
    exact hd.1 w (hw ▸ hk)

theorem Reads.apply_cat {D : Op} {n : ℕ} (hd : Reads n D) {x : W} (hx : Pure n x) (y : W) :
    D (cat x y) = D x [] • y := by
  refine on_pure (P := fun x => D (cat x y) = D x [] • y) ?_ ?_ ?_ ?_ hx
  · simp
  · intro x z h g; simp [h,g,add_smul]
  · intro r x h; simp [h,mul_smul]
  · intro v hv
    refine on_atoms (P := fun y => D (cat (atom v) y) = D (atom v) [] • y) ?_ ?_ ?_ ?_ y
    · simp
    · intro x z h g; simp [h,g,smul_add]
    · intro r x h; simp [h,smul_comm r]
    · intro w; rw [cat_atom,hd.2 v w hv]

theorem Rule.comp_sub {D E : Op} (hD : Rule D) (hE : Rule E) :
    Rule (E.comp D - D.comp E) := by
  intro x y
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,hD _ _,hE _ _,map_add,map_sub,
    LinearMap.sub_apply]
  abel

theorem Reads.comp {D E : Op} {n m : ℕ} (hD : Reads n D) (hE : Reads m E) :
    Reads (n+m) (E.comp D) := by
  constructor
  · intro v hv
    rw [LinearMap.comp_apply]
    by_cases hl : v.length < n
    · rw [hD.1 _ hl,map_zero]
    have h := hD.2 (v.take n) (v.drop n) (by simp [min_eq_left (le_of_not_gt hl)])
    rw [List.take_append_drop] at h
    rw [h,map_smul,hE.1 _ (by rw [List.length_drop]; omega),smul_zero]
  · intro v w hv
    let a := v.take n
    let b := v.drop n
    have ha : a.length = n := by simp [a,hv]
    have hb : b.length = m := by simp [b,hv]
    have he : v = a ++ b := (List.take_append_drop ..).symm
    rw [he,List.append_assoc,LinearMap.comp_apply,LinearMap.comp_apply,
      hD.2 _ _ ha,hD.2 _ _ ha,map_smul,map_smul,hE.2 _ _ hb]
    simp [mul_smul]

theorem Reads.sub {D E : Op} {n : ℕ} (hD : Reads n D) (hE : Reads n E) :
    Reads n (D-E) := by
  constructor
  · intro v hv; simp [hD.1 _ hv,hE.1 _ hv]
  · intro v w hv; simp [hD.2 v w hv,hE.2 v w hv,sub_smul]

structure Test (n : ℕ) where
  op : Op
  rule : Rule op
  reads : Reads n op

noncomputable def bracket {n m : ℕ} (D : Test n) (E : Test m) : Test (n+m) :=
  ⟨E.op.comp D.op - D.op.comp E.op, D.rule.comp_sub E.rule,
    (D.reads.comp E.reads).sub (by rw [Nat.add_comm]; exact E.reads.comp D.reads)⟩

noncomputable def testLetter (f : ℕ → ℚ) : Op :=
  Finsupp.linearCombination ℚ fun w => match w with
    | [] => 0
    | a::l => f a • atom l

@[simp] theorem testLetter_nil (f : ℕ → ℚ) : testLetter f (atom []) = 0 := by
  simp [testLetter,atom]

@[simp] theorem testLetter_cons (f : ℕ → ℚ) (a : ℕ) (l : List ℕ) :
    testLetter f (atom (a::l)) = f a • atom l := by
  simp [testLetter,atom]

@[simp] theorem testLetter_push (f : ℕ → ℚ) (a : ℕ) (x : W) :
    testLetter f (push a x) = f a • x := by
  refine on_atoms (P := fun x => testLetter f (push a x) = f a • x) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp [hx,hy,smul_add]
  · intro r x hx; simp [hx,smul_comm r]
  · simp

noncomputable def letter (f : ℕ → ℚ) : Test 1 := by
  refine ⟨testLetter f,?_,?_⟩
  · intro x y
    refine on_atoms (P := fun x => testLetter f (sh x y) =
      sh (testLetter f x) y + sh x (testLetter f y)) ?_ ?_ ?_ ?_ x
    · simp
    · intro x y hx hy; simp [hx,hy]; abel
    · intro r x hx; simp [hx,smul_add]
    · intro v
      refine on_atoms (P := fun y => testLetter f (sh (atom v) y) =
        sh (testLetter f (atom v)) y + sh (atom v) (testLetter f y)) ?_ ?_ ?_ ?_ y
      · simp
      · intro x y hx hy; simp [hx,hy]; abel
      · intro r x hx; simp [hx,smul_add]
      · intro w
        cases v with
        | nil => rw [sh_nil, testLetter_nil, sh_nil]; simp
        | cons a v =>
          cases w with
          | nil => rw [sh_comm (atom _),sh_nil,testLetter_nil,sh_comm (testLetter _ _),sh_nil]; simp
          | cons b w => rw [sh_atom,mix]; simp
  · constructor
    · intro v hv
      cases v <;> simp_all
    · intro v w hv
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hv
      rw [List.singleton_append,testLetter_cons,testLetter_cons]
      simp [atom]

noncomputable def identityGain : Test 1 := letter fun a => a
noncomputable def oneLetter : Test 1 := letter fun _ => 1

noncomputable def stemTest : (n : ℕ) → Test (n+1)
  | 0 => identityGain
  | k+1 => bracket (stemTest k) oneLetter

noncomputable def score {n : ℕ} (D : Test n) : W →ₗ[ℚ] ℚ :=
  (Finsupp.lapply []).comp D.op

theorem score_sh {k l n : ℕ} (D : Test n) {x y : W} (hx : Pure k x) (hy : Pure l y)
    (hk : k < n) (hl : l < n) : score D (sh x y) = 0 := by
  change D.op (sh x y) [] = 0
  rw [D.rule,D.reads.short hx hk,D.reads.short hy hl]
  simp

noncomputable def terminal {n : ℕ} (D : Test n) : Op :=
  Finsupp.linearCombination ℚ fun w =>
    score D (atom (w.drop (w.length - n))) • atom (w.take (w.length - n))

theorem terminal_cat {n : ℕ} (D : Test n) {y : W} (hy : Pure n y) (x : W) :
    terminal D (cat x y) = score D y • x := by
  refine on_pure (P := fun y => terminal D (cat x y) = score D y • x) ?_ ?_ ?_ ?_ hy
  · simp
  · intro y z hy hz; simp [hy,hz,add_smul]
  · intro r y hy; simp [hy,mul_smul]
  · intro w hw
    refine on_atoms (P := fun x => terminal D (cat x (atom w)) = score D (atom w) • x)
      ?_ ?_ ?_ ?_ x
    · simp
    · intro y z hy hz; simp [hy,hz,smul_add]
    · intro r y hy; simp [hy,smul_comm r]
    · intro v
      rw [cat_atom]
      simp [terminal,atom,hw]

end EvansWord

namespace EvansWord
variable {α : Type} [DecidableEq α]

theorem bracket_eval {n : ℕ} (D : Test (n+1)) (b : ℕ → ℚ) (a z : ℕ) (w : List ℕ)
    (hw : w.length = n) :
    score (bracket D (letter b)) (atom (a::(w ++ [z]))) =
      score D (atom (a::w)) * b z - b a * score D (atom (w ++ [z])) := by
  change (testLetter b (D.op (atom ((a::w) ++ [z]))) -
      D.op (testLetter b (atom (a::(w ++ [z]))))) [] = _
  rw [D.reads.2 _ _ (by simp [hw]),map_smul,testLetter_cons,testLetter_cons,map_smul]
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [show atom [] [] = 1 by simp [atom],mul_one]
  rfl

theorem stemTest_cons (n s a : ℕ) (w : List ℕ) (hw : w.length = n) :
    score (stemTest n) (atom ((s+a)::w)) = score (stemTest n) (atom (a::w)) + s := by
  induction n generalizing w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hw
    change testLetter (fun t => t) (atom [s+a]) [] = testLetter (fun t => t) (atom [a]) [] + s
    rw [testLetter_cons,testLetter_cons]
    simp [atom,add_comm]
  | succ n ih =>
    have h : w ≠ [] := by rintro rfl; simp at hw
    obtain ⟨v,z,rfl⟩ : ∃ v z, w = v ++ [z] := by
      cases hr : w.reverse with
      | nil => simp [h] at hr
      | cons z v => exact ⟨v.reverse,z,by simpa using congrArg List.reverse hr⟩
    have hv : v.length = n := by simpa using hw
    rw [stemTest,oneLetter,bracket_eval _ _ _ _ _ hv,bracket_eval _ _ _ _ _ hv,ih _ hv]
    ring

theorem stem_shift {n : ℕ} (s : ℕ) {x : W} (hx : Pure (n+1) x) :
    score (stemTest n) (shift s x) = score (stemTest n) x +
      s * ((n+1).factorial : ℚ) * mass x := by
  refine on_pure (P := fun x => score (stemTest n) (shift s x) = score (stemTest n) x +
      s * ((n+1).factorial : ℚ) * mass x) ?_ ?_ ?_ ?_ hx
  · simp
  · intro x y h g; simp [h,g]; ring
  · intro r x h; simp [h]; ring
  · intro v hv
    cases v with
    | nil => simp at hv
    | cons a w =>
      rw [shift_cons,stemTest_cons _ _ _ w (by simpa using hv),mass_atom,massWord,hv,mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (n+1)),mul_one]

theorem mass_push {n : ℕ} {x : W} (hx : Pure n x) (a : ℕ) :
    mass (push a x) = mass x / (n+1 : ℚ) := by
  refine on_pure (P := fun x => mass (push a x) = mass x / (n+1 : ℚ)) ?_ ?_ ?_ ?_ hx
  · simp
  · intro x y h g; simp [h,g,add_div]
  · intro r x h; simp [h,mul_div_assoc]
  · intro v hv
    simp [massWord,hv,Nat.factorial_succ,div_eq_mul_inv]

@[simp] theorem mass_hist (S : Finset α) (f : Finset α → ℕ) :
    mass (hist S f) = 1 := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [massWord]
    rw [hist_step hs,map_sum]
    trans ∑ _ ∈ S, (1 : ℚ) / S.card
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [mass_push (pure_hist _ _),ih _ (Finset.erase_ssubset hx),← Nat.cast_add_one,
        Finset.card_erase_of_mem hx,Nat.sub_add_cancel (Finset.card_pos.mpr hs)]
    · simp [Finset.card_ne_zero.mpr hs]

theorem terminal_hist {k n : ℕ} (D : Test n) {S : Finset α} (h : k+n = S.card)
    (f : Finset α → ℕ) :
    terminal D (hist S f) = ∑ T ∈ S.powersetCard k,
      score D (hist (S \ T) (fun A => f (T ∪ A))) • hist T f := by
  rw [hist_split (k := k) (by omega),map_sum]
  refine Finset.sum_congr rfl fun T ht => terminal_cat _ ?_ _
  have hp := pure_hist (S \ T) (fun A => f (T ∪ A))
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
  rwa [Finset.card_sdiff_of_subset hs,hc,← h,Nat.add_sub_cancel_left] at hp

end EvansWord

namespace EvansWord
open EvansTree

theorem Pure.zero (n : ℕ) : Pure n 0 := by simp [Pure]

theorem Pure.add {n : ℕ} {x y : W} (h : Pure n x) (k : Pure n y) : Pure n (x+y) := by
  intro w hw
  by_cases he : x w ≠ 0
  · exact h _ he
  exact k w (by simpa [not_ne_iff.mp he] using hw)

theorem Pure.scale {n : ℕ} {x : W} (h : Pure n x) (r : ℚ) : Pure n (r • x) := by
  intro w hw
  exact h _ (fun he => hw (by simp [he]))

theorem Pure.pref {n : ℕ} {x : W} (h : Pure n x) (a : ℕ) : Pure (n+1) (push a x) := by
  refine on_pure (P := fun x => Pure (n+1) (push a x)) ?_ ?_ ?_ ?_ h
  · rw [map_zero]; exact Pure.zero _
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro r y hy; rw [map_smul]; exact hy.scale r
  · intro v hv; rw [push_atom,← hv]; exact pure_atom _

theorem Pure.shifted {n : ℕ} {x : W} (h : Pure n x) (s : ℕ) : Pure n (shift s x) := by
  refine on_pure (P := fun x => Pure n (shift s x)) ?_ ?_ ?_ ?_ h
  · rw [map_zero]; exact Pure.zero _
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro r y hy; rw [map_smul]; exact hy.scale r
  · intro v hv
    cases v <;> simp only [shift_nil,shift_cons,← hv] <;> exact pure_atom _

theorem pure_mix (u v : List ℕ) : Pure (u.length + v.length) (mix u v) := by
  cases u with
  | nil => rw [mix,List.length_nil,zero_add]; exact pure_atom _
  | cons a u =>
    cases v with
    | nil => rw [mix,List.length_nil,add_zero]; exact pure_atom _
    | cons b v =>
      rw [mix]
      apply Pure.add
      · rw [List.length_cons,Nat.succ_add]
        exact (pure_mix u (b::v)).pref a
      · rw [List.length_cons (a := b)]
        exact (pure_mix (a::u) v).pref b
termination_by u.length + v.length
decreasing_by all_goals simp

theorem Pure.shuffle {m n : ℕ} {x y : W} (h : Pure m x) (k : Pure n y) :
    Pure (m+n) (sh x y) := by
  refine on_pure (P := fun x => Pure (m+n) (sh x y)) ?_ ?_ ?_ ?_ h
  · simp [Pure]
  · intro x y hx hy; rw [map_add,LinearMap.add_apply]; exact hx.add hy
  · intro r y hy; rw [map_smul,LinearMap.smul_apply]; exact hy.scale r
  · intro v hv
    refine on_pure (P := fun y => Pure (m+n) (sh (atom v) y)) ?_ ?_ ?_ ?_ k
    · simp [Pure]
    · intro x y hx hy; rw [map_add]; exact hx.add hy
    · intro r y hy; rw [map_smul]; exact hy.scale r
    · intro w hw; rw [sh_atom,← hv,← hw]; exact pure_mix v w

theorem pure_many {n : ℕ} {f : Fin n → W} {s : Fin n → ℕ} (h : ∀ i, Pure (s i) (f i)) :
    Pure (∑ i, s i) (many f) := by
  induction n with
  | zero => simpa [many] using pure_atom []
  | succ n ih =>
    rw [many,Fin.sum_univ_succ]
    exact (h 0).shuffle (ih (fun i => h i.succ))

theorem pure_full (t : Branch) : Pure t.size (full t) := by
  induction t with
  | leaf s => rw [full]; exact (pure_atom [0]).shifted _
  | node s n c ih => rw [full]; exact (pure_many ih).shifted _

theorem mass_full (t : Branch) : mass (full t) = 1 := by
  have h := moment_one (full t)
  rw [moment_full, Branch.eval_one] at h
  exact Polynomial.C_injective (h.symm.trans (map_one _).symm)

theorem mass_many_full {n : ℕ} (c : Fin n → Branch) :
    mass (many fun i => full (c i)) = 1 := by
  have h := moment_one (many fun i => full (c i))
  rw [moment_many] at h
  simp only [moment_full] at h
  have he : Polynomial.eval (1 : K) (∏ i, (c i).poly) = 1 := by
    change Polynomial.evalRingHom (1 : K) (∏ i, (c i).poly) = 1
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ => (c i).eval_one
  rw [he] at h
  exact Polynomial.C_injective (h.symm.trans (map_one _).symm)

theorem stem_full (t : Branch) (k : ℕ) (hk : t.size = k+1) :
    score (stemTest k) (full t) = t.stem * ((k+1).factorial : ℚ) := by
  cases t with
  | leaf s =>
    simp [Branch.size] at hk
    subst k
    rw [full,shift_cons,stemTest,identityGain]
    change testLetter (fun t => t) (atom [s+1+0]) [] = _
    rw [testLetter_cons]
    simp [atom,Branch.stem]
  | node s n c =>
    rw [Branch.size] at hk
    have hp := pure_many (fun i => pure_full (c i))
    rw [hk] at hp
    rw [full,stem_shift _ hp,mass_many_full,mul_one,Branch.stem]
    rw [many]
    have htail : 0 < ∑ i : Fin (n+1), (c i.succ).size :=
      Finset.sum_pos (fun i _ => (c i.succ).size_pos) Finset.univ_nonempty
    rw [Fin.sum_univ_succ] at hk
    have := (c 0).size_pos
    rw [score_sh _ (pure_full _) (pure_many fun i => pure_full (c i.succ)) (by omega) (by omega),
      zero_add]

end EvansWord

namespace EvansWord

noncomputable def twisted (D : Op) : W → List ℕ → W
  | L, [] => sh L (D (atom []))
  | L, a::v => sh L (D (atom (a::v))) - twisted D (push a L) v

noncomputable def twist (D : Op) (L : W) : Op :=
  Finsupp.linearCombination ℚ (twisted D L)

@[simp] theorem twist_atom (D : Op) (L : W) (v : List ℕ) :
    twist D L (atom v) = twisted D L v := by simp [twist,atom]

theorem twist_push (D : Op) (L : W) (a : ℕ) (x : W) :
    twist D L (push a x) = sh L (D (push a x)) - twist D (push a L) x := by
  refine on_atoms (P := fun x => twist D L (push a x) =
    sh L (D (push a x)) - twist D (push a L) x) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp [hx,hy]; abel
  · intro r x hx; simp [hx,smul_sub]
  · intro w; rw [push_atom,twist_atom,twist_atom,twisted]

theorem twisted_add (D : Op) (x y : W) (v : List ℕ) :
    twisted D (x+y) v = twisted D x v + twisted D y v := by
  induction v generalizing x y with
  | nil => simp [twisted]
  | cons a v ih => simp [twisted,ih]; abel

theorem twisted_zero (D : Op) (v : List ℕ) : twisted D 0 v = 0 := by
  simpa using (add_left_cancel (a := twisted D 0 v) (b := twisted D 0 v) (c := 0)
    (by simpa using (twisted_add D 0 0 v).symm))

theorem strip_twisted (D : Op) (a : ℕ) (L : W) (v : List ℕ) :
    strip a (twisted D L v) = sh (strip a L) (D (atom v)) +
      twisted ((strip a).comp D - D.comp (strip a)) L v := by
  induction v generalizing L with
  | nil => simp [twisted,strip_sh]
  | cons b v ih =>
    rw [twisted,map_sub,strip_sh,ih]
    simp only [twisted]
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,strip_push,strip_atom]
    split <;> simp <;> abel

theorem strip_twist (D : Op) (a : ℕ) (x : W) :
    strip a (twist D (atom []) x) =
      twist ((strip a).comp D - D.comp (strip a)) (atom []) x := by
  refine on_atoms (P := fun x => strip a (twist D (atom []) x) =
    twist ((strip a).comp D - D.comp (strip a)) (atom []) x) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]
  · intro w; rw [twist_atom,twist_atom,strip_twisted,strip_atom_nil,map_zero,LinearMap.zero_apply,zero_add]

theorem twisted_nil (D : Op) (L : W) (v : List ℕ) :
    twisted D L v [] = L [] * D (atom v) [] := by
  induction v generalizing L with
  | nil => simp [twisted,sh_empty]
  | cons a v ih => rw [twisted,Finsupp.sub_apply,sh_empty,ih,push_nil,zero_mul,sub_zero]

theorem twist_nil (D : Op) (x : W) : twist D (atom []) x [] = D x [] := by
  refine on_atoms (P := fun x => twist D (atom []) x [] = D x []) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]
  · intro w; rw [twist_atom,twisted_nil,show atom [] [] = 1 by simp [atom],one_mul]

theorem Reads.shift_len {D : Op} {n d : ℕ} (h : Reads n D) (v : List ℕ)
    (hv : v.length = n+d) : Pure d (D (atom v)) := by
  have he := h.2 (v.take n) (v.drop n) (by simp [hv])
  rw [List.take_append_drop] at he
  rw [he]
  have h' := pure_atom (v.drop n)
  rw [List.length_drop,hv,Nat.add_sub_cancel_left] at h'
  exact h'.scale _

theorem Reads.twisted_short {D : Op} {n : ℕ} (h : Reads n D) (L : W) (v : List ℕ)
    (hv : v.length < n) : twisted D L v = 0 := by
  induction v generalizing L with
  | nil => simp [twisted,h.1 _ hv]
  | cons a v ih =>
    rw [twisted,h.1 _ hv,ih _ (by simp at hv; omega)]
    simp

theorem Reads.twisted_pure {D : Op} {n d k : ℕ} (h : Reads n D) {L : W} (hl : Pure k L)
    (v : List ℕ) (hv : v.length = n+d) : Pure (k+d) (twisted D L v) := by
  induction v generalizing d k L with
  | nil => rw [twisted]; exact hl.shuffle (h.shift_len _ hv)
  | cons a v ih =>
    rw [twisted,sub_eq_add_neg,← neg_one_smul ℚ]
    apply (hl.shuffle (h.shift_len _ hv)).add
    apply Pure.scale
    simp only [List.length_cons] at hv
    cases d with
    | zero => rw [h.twisted_short _ _ (by omega)]; exact Pure.zero _
    | succ d => rw [show k+(d+1) = k+1+d by omega]; exact ih (hl.pref a) (by omega)

theorem Reads.twist_pure {D : Op} {n d : ℕ} (h : Reads n D) {x : W} (hx : Pure (n+d) x) :
    Pure d (twist D (atom []) x) := by
  refine on_pure (P := fun x => Pure d (twist D (atom []) x)) ?_ ?_ ?_ ?_ hx
  · rw [map_zero]; exact Pure.zero _
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro r x hx; rw [map_smul]; exact hx.scale _
  · intro v hv; rw [twist_atom]
    simpa using h.twisted_pure (pure_atom []) v hv

noncomputable def exactLetter (a : ℕ) : Test 1 := by
  refine ⟨strip a, strip_sh a, ?_,?_⟩
  · intro v hv
    cases v <;> simp_all
  · intro v w hv
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hv
    rw [List.singleton_append,strip_atom,strip_atom]
    split <;> simp [atom]

def SameTest (n : ℕ) (x y : W) := ∀ D : Test n, score D x = score D y

theorem SameTest.twist_eq {n d : ℕ} {x y : W} (h : SameTest (n+d) x y)
    (hx : Pure (n+d) x) (hy : Pure (n+d) y) (D : Test n) :
    twist D.op (atom []) x = twist D.op (atom []) y := by
  induction d generalizing n with
  | zero =>
    ext w
    cases w with
    | nil => rw [twist_nil,twist_nil]; exact h D
    | cons a v =>
      have e (z : W) (hz : Pure 0 z) : z (a::v) = 0 :=
        Classical.byContradiction fun hn => by have := hz _ hn; simp at this
      rw [e _ (D.reads.twist_pure hx),e _ (D.reads.twist_pure hy)]
  | succ d ih =>
    ext w
    cases w with
    | nil =>
      have e (z : W) (hz : Pure (d+1) z) : z [] = 0 :=
        Classical.byContradiction fun hn => by have := hz _ hn; simp at this
      rw [e _ (D.reads.twist_pure hx),e _ (D.reads.twist_pure hy)]
    | cons a v =>
      rw [← strip_eval,← strip_eval a (twist _ _ y),strip_twist,strip_twist]
      rw [show n+(d+1) = n+1+d by omega] at h hx hy
      exact DFunLike.congr_fun (ih h hx hy (bracket D (exactLetter a))) v

end EvansWord


/-! ## Reading the contributions of nested edges -/

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α]

def after (f : Finset α → ℕ) (x : α) (T : Finset α) := f (insert x T)

theorem after_swap (f : Finset α → ℕ) (x y : α) :
    after (after f x) y = after (after f y) x := by
  funext T
  simp only [after,Finset.insert_comm x y]

noncomputable def selectN (R : Set α) (S : Finset α) (f : Finset α → ℕ) : ℕ → W
  | 0 => hist S f
  | n+1 => ∑ x ∈ S, if x ∈ R then selectN R (S.erase x) (after f x) n else 0

theorem one_hist (S : Finset α) (f : Finset α → ℕ) :
    oneLetter.op (hist S f) = ∑ x ∈ S, hist (S.erase x) (after f x) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · change testLetter (fun _ => 1) _ = _
    simp
  rw [hist_step hs,map_sum]
  exact Finset.sum_congr rfl fun x _ => by
    change testLetter (fun _ => 1) _ = _
    rw [testLetter_push,one_smul]; rfl

theorem one_select (R : Set α) (S : Finset α) (f : Finset α → ℕ) (n : ℕ) :
    oneLetter.op (selectN R S f n) = selectN R S f (n+1) +
      ∑ x ∈ S, if x ∈ R then 0 else selectN R (S.erase x) (after f x) n := by
  induction n generalizing S f with
  | zero =>
    simp only [selectN,one_hist,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by split <;> simp
  | succ n ih =>
    let F (x y : α) := if x ∈ R then
      (if y ∈ R then 0 else selectN R ((S.erase x).erase y) (after (after f x) y) n) else 0
    have he (x : α) (hx : x ∈ S) :
        oneLetter.op (if x ∈ R then selectN R (S.erase x) (after f x) n else 0) =
        (if x ∈ R then selectN R (S.erase x) (after f x) (n+1) else 0) + ∑ y ∈ S, F x y := by
      by_cases hm : x ∈ R
      · rw [if_pos hm, if_pos hm, ih,← Finset.add_sum_erase _ (F x) hx]
        simp [F,hm]
      · simp [F,hm]
    rw [selectN,map_sum,Finset.sum_congr rfl he,Finset.sum_add_distrib,← selectN,Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hm : y ∈ R
    · simp [F,hm]
    · rw [if_neg hm,selectN,← Finset.add_sum_erase _ (fun x => F x y) hy]
      simp only [F,hm,ite_false,zero_add]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.erase_right_comm,after_swap f x y]

abbrev Family (α : Type) := Finset (Set α × ℕ)

noncomputable def cost (E : Family α) (T : Finset α) : ℕ :=
  ∑ p ∈ E, if (p.1 ∩ (T : Set α)).Nonempty then p.2 else 0

noncomputable def leftOver (E : Family α) (x : α) : Family α :=
  E.filter (fun p => x ∉ p.1)

omit [DecidableEq α] in
@[simp] theorem cost_empty (E : Family α) : cost E ∅ = 0 := by simp [cost]

omit [DecidableEq α] in
theorem cost_single (E : Family α) (x : α) :
    cost E {x} = ∑ p ∈ E, if x ∈ p.1 then p.2 else 0 := by
  simp [cost]

theorem cost_after (E : Family α) (x : α) (A : Finset α) :
    after (cost E) x A = cost (leftOver E x) A + cost E {x} := by
  rw [after,cost_single,cost,cost,leftOver,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.coe_insert]
  by_cases hx : x ∈ p.1
  · have hn : (p.1 ∩ insert x (↑A : Set α)).Nonempty := ⟨x,hx,Set.mem_insert ..⟩
    simp [hn,hx]
  · have he : p.1 ∩ insert x (↑A : Set α) = p.1 ∩ (↑A : Set α) := by
      ext y; simp; grind
    simp [hx,he]

theorem select_congr (R : Set α) (S : Finset α) {f g : Finset α → ℕ} {k : ℕ}
    (h : ∀ T ⊆ S, f T = g T + k) (n : ℕ) :
    selectN R S f n = selectN R S g n := by
  induction n generalizing S f g with
  | zero => exact hist_congr h
  | succ n ih =>
    rw [selectN,selectN]
    refine Finset.sum_congr rfl fun x hx => ?_
    split
    · exact ih _ (fun T ht => h _ (Finset.insert_subset hx (ht.trans (Finset.erase_subset _ _))))
    · rfl

theorem stem_select (E : Family α) (S : Finset α) (n : ℕ) :
    (stemTest n).op (hist S (cost E)) =
      ∑ p ∈ E, (p.2 : ℚ) • selectN p.1 S (cost E) (n+1) := by
  induction n generalizing E S with
  | zero =>
    change testLetter (fun a => ↑a) _ = _
    simp only [selectN,Finset.smul_sum]
    rw [Finset.sum_comm]
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp
    rw [hist_step hs,map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [testLetter_push,cost_empty,Nat.sub_zero,cost_single,Nat.cast_sum,Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => by by_cases hx : x ∈ p.1 <;> simp [hx] <;> rfl
  | succ n ih =>
    have hm (x : α) : (stemTest n).op (hist (S.erase x) (after (cost E) x)) =
        ∑ p ∈ E, (p.2 : ℚ) • (if x ∈ p.1 then 0 else
          selectN p.1 (S.erase x) (after (cost E) x) (n+1)) := by
      have he := fun (T : Finset α) (_ : T ⊆ S.erase x) => cost_after E x T
      rw [hist_congr he,ih]
      conv_lhs => unfold leftOver; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [select_congr _ _ he]
      by_cases hx : x ∈ p.1 <;> simp [hx,leftOver]
    change oneLetter.op ((stemTest n).op (hist S (cost E))) -
      (stemTest n).op (oneLetter.op (hist S (cost E))) = _
    rw [ih,one_hist,map_sum,map_sum]
    simp_rw [hm]
    rw [Finset.sum_comm (s := S)]
    simp_rw [map_smul,one_select,smul_add,Finset.smul_sum,Finset.sum_add_distrib]
    abel

theorem select_zero_of_small (R : Set α) (S : Finset α) (f : Finset α → ℕ) (n : ℕ)
    (h : (S.filter (fun x => x ∈ R)).card < n) : selectN R S f n = 0 := by
  induction n generalizing S f with
  | zero => omega
  | succ n ih =>
    rw [selectN]
    refine Finset.sum_eq_zero fun x hx => ?_
    split
    · rename_i hr
      apply ih
      rw [Finset.filter_erase]
      have := Finset.card_erase_lt_of_mem (show x ∈ S.filter (fun a => a ∈ R) from Finset.mem_filter.mpr ⟨hx,hr⟩)
      omega
    · rfl

end EvansWord

namespace EvansWord
variable {α : Type} [DecidableEq α]

theorem twist_hist (D : Op) (L : W) (S : Finset α) (f : Finset α → ℕ) :
    twist D L (hist S f) = sh L (D (hist S f)) -
      ∑ x ∈ S, twist D (push (f {x} - f ∅) L) (hist (S.erase x) (after f x)) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [twisted]
  rw [hist_step hs,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => twist_push _ _ _ _

theorem twisted_op_zero (L : W) (v : List ℕ) : twisted 0 L v = 0 := by
  induction v generalizing L <;> simp_all [twisted]

theorem twist_id (x : W) : twist LinearMap.id (atom []) x = x [] • atom [] := by
  ext w
  cases w with
  | nil => rw [twist_nil]; simp [atom]
  | cons a w =>
    rw [← strip_eval,strip_twist]
    have he : (strip a).comp LinearMap.id - LinearMap.id.comp (strip a) = 0 := by simp
    rw [he]
    have hz : twist 0 (atom []) = 0 := by
      ext y v
      simp [twist,twisted_op_zero]
    rw [hz]
    simp [atom]

noncomputable def kernelN (L : W) (S : Finset α) (f g : Finset α → ℕ) : ℕ → W
  | 0 => sh L (hist S g)
  | n+1 => sh L (hist S g) -
    ∑ x ∈ S, kernelN (push (f {x} - f ∅) L) (S.erase x) (after f x) (after g x) n

noncomputable def kernel (L : W) (S : Finset α) (f g : Finset α → ℕ) : W :=
  kernelN L S f g S.card

theorem kernel_step (L : W) (S : Finset α) (f g : Finset α → ℕ) :
    kernel L S f g = sh L (hist S g) -
      ∑ x ∈ S, kernel (push (f {x} - f ∅) L) (S.erase x) (after f x) (after g x) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [kernel,kernelN]
  unfold kernel
  conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr hs),kernelN]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [Finset.card_erase_of_mem hx]

theorem kernel_congr (L : W) {S : Finset α} {f g f' g' : Finset α → ℕ} {m n : ℕ}
    (hf : ∀ T ⊆ S, f T = f' T + m) (hg : ∀ T ⊆ S, g T = g' T + n) :
    kernel L S f g = kernel L S f' g' := by
  induction S using Finset.strongInductionOn generalizing f g f' g' L with
  | _ S ih =>
    rw [kernel_step,kernel_step L S f',hist_congr hg]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hf _ (Finset.singleton_subset_iff.mpr hx),hf _ (Finset.empty_subset _),Nat.add_sub_add_right]
    exact ih _ (Finset.erase_ssubset hx) _
      (fun T ht => hf _ (Finset.insert_subset hx (ht.trans (Finset.erase_subset _ _))))
      (fun T ht => hg _ (Finset.insert_subset hx (ht.trans (Finset.erase_subset _ _))))

theorem kernel_as_twist (L : W) (S : Finset α) (f : Finset α → ℕ) :
    kernel L S f f = twist LinearMap.id L (hist S f) := by
  induction S using Finset.strongInductionOn generalizing L f with
  | _ S ih =>
    rw [kernel_step,twist_hist,LinearMap.id_apply]
    congr 1
    exact Finset.sum_congr rfl fun x hx => ih _ (Finset.erase_ssubset hx) _ _

theorem kernel_first {S : Finset α} (hs : S.Nonempty) {f g : Finset α → ℕ} {s : ℕ}
    (hf : f ∅ = 0) (hg : g ∅ = 0) (he : ∀ T ⊆ S, T.Nonempty → f T = g T + s) :
    kernel (atom []) S f g = hist S g - shift s (hist S g) := by
  have ht : kernel (atom []) S f f = 0 := by
    rw [kernel_as_twist,twist_id,hist_nil hs,zero_smul]
  rw [kernel_step,sh_nil,sub_eq_zero] at ht
  rw [kernel_step,sh_nil,← hist_shift hf hg he,ht]
  congr 1
  exact Finset.sum_congr rfl fun x hx => (kernel_congr (n := s) (m := 0) _
    (fun _ _ => rfl)
    (fun T ht => he _ (Finset.insert_subset hx (ht.trans (Finset.erase_subset _ _)))
      (Finset.insert_nonempty ..))).symm

end EvansWord

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {S T : Finset α} {R : Set α} {f g q : Finset α → ℕ}

theorem select_union (hd : Disjoint S T) (hs : ∀ x ∈ S, x ∉ R) (ht : ∀ x ∈ T, x ∈ R)
    (he : ∀ A ⊆ S, ∀ B ⊆ T, f (A ∪ B) = g A + q B) (n : ℕ) :
    selectN R (S ∪ T) f n = sh (hist S g) (selectN R T q n) := by
  induction n generalizing T f q with
  | zero => exact hist_union hd he
  | succ n ih =>
    rw [selectN,selectN,Finset.sum_union hd,Finset.sum_eq_zero
      (s := S) (fun x hx => if_neg (hs x hx)),zero_add,map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_pos (ht x hx),if_pos (ht x hx),Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hd hx)]
    refine ih (Disjoint.mono_right (Finset.erase_subset ..) hd)
      (fun y hy => ht y (Finset.mem_of_mem_erase hy)) ?_
    intro A ha B hb
    rw [after,after,← Finset.union_insert]
    exact he _ ha _ (Finset.insert_subset hx (hb.trans (Finset.erase_subset ..)))

theorem select_union_pos (hd : Disjoint S T) (hs : ∀ x ∈ S, x ∉ R) (ht : ∀ x ∈ T, x ∈ R)
    (he : ∀ A ⊆ S, ∀ B ⊆ T, B.Nonempty → f (A ∪ B) = g A + q B) (n : ℕ) :
    selectN R (S ∪ T) f (n+1) = sh (hist S g) (selectN R T q (n+1)) := by
  rw [selectN,selectN,Finset.sum_union hd,Finset.sum_eq_zero
    (s := S) (fun x hx => if_neg (hs x hx)),zero_add,map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [if_pos (ht x hx),if_pos (ht x hx),Finset.erase_union_distrib,
    Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hd hx)]
  refine select_union (Disjoint.mono_right (Finset.erase_subset ..) hd)
    hs (fun y hy => ht y (Finset.mem_of_mem_erase hy)) ?_ n
  intro A ha B hb
  rw [after,after,← Finset.union_insert]
  exact he _ ha _ (Finset.insert_subset hx (hb.trans (Finset.erase_subset ..))) (Finset.insert_nonempty ..)

def Nested (E : Family α) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, (p.1 ∩ q.1).Nonempty → p.1 ⊆ q.1 ∨ q.1 ⊆ p.1

noncomputable def off (E : Family α) (R : Set α) : Family α :=
  E.filter fun p => Disjoint p.1 R

omit [DecidableEq α] in
theorem Nested.sub {E F : Family α} (h : Nested E) (hs : F ⊆ E) : Nested F :=
  fun p hp q hq => h p (hs hp) q (hs hq)

theorem Nested.cost_add {E : Family α} (h : Nested E) {p : Set α × ℕ} (hp : p ∈ E)
    (hS : ∀ x ∈ S, x ∉ p.1) (hT : ∀ x ∈ T, x ∈ p.1) (hN : T.Nonempty) :
    cost E (S ∪ T) = cost (off E p.1) S + cost E T := by
  unfold cost off
  rw [Finset.sum_filter,← Finset.sum_add_distrib,Finset.coe_union]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Set.inter_union_distrib_left,Set.union_nonempty]
  by_cases hd : Disjoint q.1 p.1
  · have hh : ¬(q.1 ∩ (T : Set α)).Nonempty := fun ⟨x,hx,ht⟩ =>
      Set.disjoint_left.mp hd hx (hT x ht)
    simp [hd,hh]
  · rw [if_neg hd,zero_add]
    rcases h q hq p hp (Set.not_disjoint_iff_nonempty_inter.mp hd) with he|he
    · have hh : ¬(q.1 ∩ (S : Set α)).Nonempty := fun ⟨x,hx,ht⟩ => hS x ht (he hx)
      simp [hh]
    · obtain ⟨x,hx⟩ := hN
      have hh : (q.1 ∩ (T : Set α)).Nonempty := ⟨x,he (hT x hx),hx⟩
      simp [hh]

noncomputable def inside (S : Finset α) (R : Set α) := S.filter fun x => x ∈ R
noncomputable def outside (S : Finset α) (R : Set α) := S.filter fun x => x ∉ R

theorem Nested.select_split {E : Family α} (h : Nested E) {p : Set α × ℕ} (hp : p ∈ E)
    (S : Finset α) (n : ℕ) :
    selectN p.1 S (cost E) (n+1) =
      sh (hist (outside S p.1) (cost (off E p.1))) (selectN p.1 (inside S p.1) (cost E) (n+1)) := by
  have hd : Disjoint (outside S p.1) (inside S p.1) := by
    exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have he : outside S p.1 ∪ inside S p.1 = S := by ext; simp [outside,inside]; tauto
  conv_lhs => rw [← he]
  refine select_union_pos hd (fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun _ hx => (Finset.mem_filter.mp hx).2) ?_ _
  exact fun _ ha _ hb => h.cost_add hp (fun _ hx => (Finset.mem_filter.mp (ha hx)).2)
    (fun _ hx => (Finset.mem_filter.mp (hb hx)).2)
end EvansWord

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {E : Family α} {p : Set α × ℕ}

theorem Nested.inside_select (h : Nested E) (hp : p ∈ E) {x : α} (hx : x ∉ p.1)
    (S : Finset α) (n : ℕ) :
    selectN p.1 (inside (S.erase x) p.1) (cost (leftOver E x)) (n+1) =
      selectN p.1 (inside S p.1) (cost E) (n+1) := by
  have hS : inside (S.erase x) p.1 = inside S p.1 := by
    ext y
    simp [inside]
    grind
  rw [hS,← select_congr p.1 _ (fun T _ => cost_after E x T),selectN,selectN]
  refine Finset.sum_congr rfl fun y hy => ?_
  split
  · refine select_congr _ _ (k := cost (off E p.1) {x}) ?_ _
    intro T ht
    have he := h.cost_add (S := {x}) (T := insert y T) hp (by simpa)
      (by
        intro z hz
        exact (Finset.mem_filter.mp (Finset.insert_subset hy (ht.trans (Finset.erase_subset ..)) hz)).2)
      (Finset.insert_nonempty ..)
    rwa [Finset.singleton_union,add_comm] at he
  · rfl

noncomputable def layer (L : W) (S : Finset α) (E : Family α) (p : Set α × ℕ) (n : ℕ) : W :=
  sh (kernel L (outside S p.1) (cost E) (cost (off E p.1)))
     (selectN p.1 (inside S p.1) (cost E) (n+1))

theorem Nested.layer_step (h : Nested E) (hp : p ∈ E) (S : Finset α) (n : ℕ) (L : W) :
    layer L S E p n = sh L (selectN p.1 S (cost E) (n+1)) -
      ∑ x ∈ S, if x ∉ p.1 then
        layer (push (cost E {x}) L) (S.erase x) (leftOver E x) p n else 0 := by
  rw [h.select_split hp,← sh_assoc,layer,kernel_step,map_sub,LinearMap.sub_apply,
    map_sum,LinearMap.sum_apply]
  congr 1
  unfold outside
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  split
  · rename_i hn
    have ho : outside (S.erase x) p.1 = (outside S p.1).erase x := by
      rw [outside,outside,Finset.filter_erase]
    have he : off (leftOver E x) p.1 = leftOver (off E p.1) x := by
      ext q; simp [off,leftOver,and_comm,and_left_comm]
    rw [layer,h.inside_select hp hn,ho,he,cost_empty,Nat.sub_zero]
    exact congrArg (fun y => sh y _) (kernel_congr _ (fun T _ => cost_after E x T)
        (fun T _ => cost_after (off E p.1) x T))
  · rfl

theorem Nested.twist_layers (h : Nested E) (S : Finset α) (n : ℕ) (L : W) :
    twist (stemTest n).op L (hist S (cost E)) =
      ∑ p ∈ E, (p.2 : ℚ) • layer L S E p n := by
  induction S using Finset.strongInductionOn generalizing L E with
  | _ S ih =>
    have he (x : α) (hx : x ∈ S) :
        twist (stemTest n).op (push (cost E {x} - cost E ∅) L)
          (hist (S.erase x) (after (cost E) x)) =
        ∑ p ∈ E, (p.2 : ℚ) • (if x ∉ p.1 then
          layer (push (cost E {x}) L) (S.erase x) (leftOver E x) p n else 0) := by
      rw [hist_congr (fun T _ => cost_after E x T),cost_empty,Nat.sub_zero,
         ih _ (Finset.erase_ssubset hx) (E := leftOver E x) (h.sub (Finset.filter_subset _ _))]
      conv_lhs => lhs; rw [leftOver]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ => by split <;> simp
    rw [twist_hist,stem_select,map_sum,Finset.sum_congr rfl he,Finset.sum_comm (s := S),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [h.layer_step hp,map_smul,smul_sub,Finset.smul_sum]

end EvansWord


/-! ## Moving the marked point through a chain of heavy sides -/

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {S : Finset α} {R : Set α}
    {f g : Finset α → ℕ} {E P : Family α} {p q : Set α × ℕ}

theorem select_local (h : ∀ A : Finset α, ¬(↑A : Set α) ⊆ R → f A = g A)
    (S : Finset α) (n : ℕ) :
    selectN Set.univ S f (n+1) - selectN Set.univ S g (n+1) =
      selectN R S f (n+1) - selectN R S g (n+1) := by
  induction n generalizing S f g with
  | zero =>
    rw [selectN,selectN,selectN,selectN,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Set.mem_univ,if_true]
    by_cases hr : x ∈ R
    · rw [if_pos hr,if_pos hr]
      rfl
    · rw [if_neg hr,if_neg hr,sub_self,sub_eq_zero]
      exact select_congr _ _ (k := 0) (fun T _ => h _ (fun ht =>
        hr (ht (Finset.mem_insert_self ..)))) _
  | succ n ih =>
    rw [selectN,selectN,selectN,selectN,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Set.mem_univ,if_true]
    by_cases hr : x ∈ R
    · rw [if_pos hr,if_pos hr]
      exact ih (fun A ha => h _ (fun ht => ha (fun _ hx => ht (Finset.mem_insert_of_mem hx)))) _
    · rw [if_neg hr,if_neg hr,sub_self,sub_eq_zero]
      exact select_congr _ _ (k := 0) (fun T _ => h _ (fun ht =>
        hr (ht (Finset.mem_insert_self ..)))) _

theorem select_pos_congr (R : Set α) {k : ℕ}
    (h : ∀ T ⊆ S, T.Nonempty → f T = g T + k) (n : ℕ) :
    selectN R S f (n+1) = selectN R S g (n+1) := by
  rw [selectN,selectN]
  refine Finset.sum_congr rfl fun x hx => ?_
  split
  · exact select_congr _ _ (k := k) (fun T ht => h _
      (Finset.insert_subset hx (ht.trans (Finset.erase_subset ..))) (Finset.insert_nonempty ..)) _
  · rfl

noncomputable def activeTerm (P : Family α) (T : Finset α) (q : Set α × ℕ) : ℕ :=
  if (q.1 ∩ (T : Set α)).Nonempty ∧ (q ∉ P ∨ ¬(↑T : Set α) ⊆ q.1) then q.2 else 0

noncomputable def active (E P : Family α) (T : Finset α) : ℕ := ∑ q ∈ E, activeTerm P T q

noncomputable def lateral (E : Family α) (p : Set α × ℕ) (A : Finset α) : ℕ :=
  ∑ q ∈ E, if p.1 ⊂ q.1 then (if ¬(↑A : Set α) ⊆ q.1 then q.2 else 0)
    else if Disjoint q.1 p.1 ∧ (q.1 ∩ (↑A : Set α)).Nonempty then q.2 else 0

def Simple (E : Family α) : Prop := ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q

def Upper (E P : Family α) : Prop := P ⊆ E ∧ ∀ q ∈ P, ∀ p ∈ E, q.1 ⊆ p.1 → p ∈ P

def Ready (E P : Family α) (p : Set α × ℕ) : Prop :=
  p ∈ E ∧ ∀ q ∈ E, (p.1 ⊂ q.1 → q ∈ P) ∧ (q.1 ⊆ p.1 → q ∉ P)

omit [DecidableEq α] in
@[simp] theorem active_empty (E : Family α) : active E ∅ = cost E := by
  funext A
  simp [active,activeTerm,cost]

omit [DecidableEq α] in
@[simp] theorem lateral_empty (E : Family α) (p : Set α × ℕ) : lateral E p ∅ = 0 := by
  simp [lateral]

omit [DecidableEq α] in
theorem active_local (E P : Family α) (p : Set α × ℕ)
    (A : Finset α) (h : ¬(↑A : Set α) ⊆ p.1) :
    active E (insert p P) A = active E P A := by
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases he : q = p
  · subst q; simp [activeTerm,h]
  · simp [activeTerm,he]

omit [DecidableEq α] in
theorem Nested.active_inside (h : Nested E) (hr : Ready E P p) (A : Finset α)
    (ha : (↑A : Set α) ⊆ p.1) (hne : A.Nonempty) :
    cost E A = active E P A + ∑ q ∈ E, if p.1 ⊂ q.1 then q.2 else 0 := by
  rw [cost,active,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases ht : p.1 ⊂ q.1
  · obtain ⟨x,hx⟩ := hne
    have hi : (q.1 ∩ (A : Set α)).Nonempty := ⟨x,ht.1 (ha hx),hx⟩
    simp [ht,activeTerm,hi,(hr.2 _ hq).1 ht,ha.trans ht.1]
  · rw [if_neg ht,add_zero]
    by_cases hi : (q.1 ∩ (A : Set α)).Nonempty
    · obtain ⟨x,hx,hy⟩ := hi
      have hq' := h q hq p hr.1 ⟨x,hx,ha hy⟩
      have hs : q.1 ⊆ p.1 := hq'.elim id (fun h => by by_contra hn; exact ht ⟨h,hn⟩)
      simp [activeTerm,(hr.2 _ hq).2 hs]
    · simp [activeTerm,hi]

theorem Nested.active_union (h : Nested E) (hr : Ready E P p) {A B : Finset α}
    (ha : ∀ x ∈ A, x ∉ p.1) (hb : (↑B : Set α) ⊆ p.1) (hn : B.Nonempty) :
    active E P (A ∪ B) = lateral E p A + active E P B := by
  rw [active,active,lateral,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [activeTerm,activeTerm,Finset.coe_union,Set.inter_union_distrib_left,Set.union_nonempty,
    Set.union_subset_iff]
  by_cases hu : p.1 ⊂ q.1
  · obtain ⟨x,hx⟩ := hn
    have hi : (q.1 ∩ (B : Set α)).Nonempty := ⟨x,hu.1 (hb hx),hx⟩
    simp [hu,hi,hb.trans hu.1,(hr.2 q hq).1 hu]
  rw [if_neg hu]
  by_cases hd : Disjoint q.1 p.1
  · have hi : ¬(q.1 ∩ (B : Set α)).Nonempty :=
      fun ⟨x,hx,hy⟩ => Set.disjoint_left.mp hd hx (hb hy)
    have hs : ¬(↑B : Set α) ⊆ q.1 := by
      obtain ⟨x,hx⟩ := hn
      exact fun hs => Set.disjoint_left.mp hd (hs hx) (hb hx)
    simp [hd,hi,hs]
  have hq' := h q hq p hr.1 (Set.not_disjoint_iff_nonempty_inter.mp hd)
  have hs : q.1 ⊆ p.1 := hq'.elim id (fun h => by by_contra hn; exact hu ⟨h,hn⟩)
  have hi : ¬(q.1 ∩ (A : Set α)).Nonempty := fun ⟨x,hx,hy⟩ => ha x hy (hs hx)
  simp [hd,hi,(hr.2 q hq).2 hs]

omit [DecidableEq α] in
theorem Ready.active_toggle (hr : Ready E P p) {B : Finset α}
    (hb : (↑B : Set α) ⊆ p.1) (hn : B.Nonempty) :
    active E P B = active E (insert p P) B + p.2 := by
  have ht : ∑ q ∈ E, (if q = p then p.2 else 0) = p.2 := by simp [hr.1]
  conv_rhs => rhs; rw [← ht]
  rw [active,active,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases he : q = p
  · subst q
    obtain ⟨x,hx⟩ := hn
    have hi : (p.1 ∩ (B : Set α)).Nonempty := ⟨x,hb hx,hx⟩
    simp [activeTerm,hb,hi,(hr.2 p hr.1).2 (Set.Subset.rfl)]
  · simp [he,activeTerm]

noncomputable def raised (s : ℕ) (f : Finset α → ℕ) (A : Finset α) :=
  if A.Nonempty then f A + s else 0

theorem Nested.active_union' (h : Nested E) (hr : Ready E P p) {A B : Finset α}
    (ha : ∀ x ∈ A, x ∉ p.1) (hb : (↑B : Set α) ⊆ p.1) (hn : B.Nonempty) :
    active E (insert p P) (A ∪ B) =
      raised p.2 (lateral E p) A + active E (insert p P) B := by
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp [raised]
  obtain ⟨x,hx⟩ := hne
  have hh : ¬(↑(A ∪ B) : Set α) ⊆ p.1 := fun hs =>
    ha x hx (hs (Finset.mem_union_left _ hx))
  rw [active_local _ _ _ _ hh,h.active_union hr ha hb hn,hr.active_toggle hb hn,
    raised,if_pos (show A.Nonempty from ⟨x,hx⟩)]
  omega

theorem select_split_pos (R : Set α) (S : Finset α)
    (he : ∀ A B : Finset α, (∀ x ∈ A, x ∉ R) → (↑B : Set α) ⊆ R → B.Nonempty →
      f (A ∪ B) = g A + f B) (n : ℕ) :
    selectN R S f (n+1) =
      sh (hist (outside S R) g) (selectN R (inside S R) f (n+1)) := by
  have hd : Disjoint (outside S R) (inside S R) := by
    exact Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hu : outside S R ∪ inside S R = S := by ext; simp [outside,inside]; tauto
  conv_lhs => rw [← hu]
  refine select_union_pos hd (fun _ hx => (Finset.mem_filter.mp hx).2)
    (fun _ hx => (Finset.mem_filter.mp hx).2) ?_ _
  exact fun A ha B hb => he A B (fun _ hx => (Finset.mem_filter.mp (ha hx)).2)
    (fun _ hx => (Finset.mem_filter.mp (hb hx)).2)

noncomputable def moveLayer (E : Family α) (p : Set α × ℕ) (S : Finset α) (n : ℕ) :=
  let L := hist (outside S p.1) (lateral E p)
  sh (shift p.2 L - L) (selectN p.1 (inside S p.1) (cost E) (n+1))

theorem Nested.active_step (h : Nested E) (hr : Ready E P p) (S : Finset α) (n : ℕ) :
    selectN Set.univ S (active E (insert p P)) (n+1) -
      selectN Set.univ S (active E P) (n+1) = moveLayer E p S n := by
  have hi : ∀ T ⊆ inside S p.1, (↑T : Set α) ⊆ p.1 :=
    fun T ht _ hx => (Finset.mem_filter.mp (ht hx)).2
  have hs := select_pos_congr p.1 (fun T ht => h.active_inside hr T (hi T ht)) n
  have hs' := select_pos_congr p.1 (fun T ht => hr.active_toggle (hi T ht)) n
  have hu : hist (outside S p.1) (raised p.2 (lateral E p)) =
      shift p.2 (hist (outside S p.1) (lateral E p)) :=
    hist_shift (by simp [raised]) (lateral_empty ..) (fun T _ hn => if_pos hn)
  rw [select_local (active_local E P p),select_split_pos p.1 S
    (fun _ _ => h.active_union' hr),select_split_pos p.1 S (fun _ _ => h.active_union hr),
    hu,moveLayer,hs,hs',map_sub,LinearMap.sub_apply]

omit [DecidableEq α] in
theorem Upper.pop (h : Upper E P) (hs : Simple E) (hp : P.Nonempty) :
    ∃ p ∈ P, Upper E (P.erase p) ∧ Ready E (P.erase p) p := by
  obtain ⟨p,hm,hmin⟩ := Set.Finite.exists_minimalFor Prod.fst (P : Set (Set α × ℕ))
    P.finite_toSet hp
  have hpe := h.1 hm
  have he (q : Set α × ℕ) (hq : q ∈ P) (hle : q.1 ⊆ p.1) : q = p :=
    hs q (h.1 hq) p hpe (Set.Subset.antisymm hle (hmin hq hle))
  refine ⟨p,hm,⟨(Finset.erase_subset ..).trans h.1,?_⟩,hpe,?_⟩
  · intro q hq r hr hqr
    obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨fun h => hne (he q hq (h ▸ hqr)),h.2 q hq r hr hqr⟩
  · intro q hq
    exact ⟨fun hlt => Finset.mem_erase.mpr
      ⟨fun hh => hlt.2 (hh ▸ Set.Subset.rfl),h.2 p hm q hq hlt.1⟩,
      fun hle hin => (Finset.mem_erase.mp hin).1 (he q (Finset.mem_of_mem_erase hin) hle)⟩

theorem Nested.move_total (h : Nested E) (hs : Simple E) (S : Finset α) (n : ℕ) :
    selectN Set.univ S (active E E) (n+1) =
      selectN Set.univ S (cost E) (n+1) + ∑ p ∈ E, moveLayer E p S n := by
  suffices he : ∀ P, Upper E P → selectN Set.univ S (active E P) (n+1) =
      selectN Set.univ S (cost E) (n+1) + ∑ p ∈ P, moveLayer E p S n from
    he E ⟨Finset.Subset.rfl, fun _ _ _ hp _ => hp⟩
  intro P
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro hp
    rcases P.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨p,hp,hu,hr⟩ := hp.pop hs hne
    have ht := h.active_step hr S n
    rw [Finset.insert_erase hp,ih _ (Finset.erase_ssubset hp) hu] at ht
    rw [← Finset.add_sum_erase _ _ hp]
    rw [sub_eq_iff_eq_add.mp ht]
    abel

end EvansWord

namespace EvansWord
open scoped Classical

variable {α : Type} [DecidableEq α] {S : Finset α} {E : Family α} {p : Set α × ℕ} {s : ℕ}

noncomputable def tails (n : ℕ) (x : W) := oneLetter.op^[n] x

theorem select_all {R : Set α} (hs : (↑S : Set α) ⊆ R)
    (f : Finset α → ℕ) (n : ℕ) : selectN R S f n = tails n (hist S f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := one_select R S f n
    rw [Finset.sum_eq_zero (fun x hx => if_pos (hs hx)),add_zero,ih] at he
    exact he.symm.trans (Function.iterate_succ_apply' ..).symm

theorem select_univ (S : Finset α) (f : Finset α → ℕ) (n : ℕ) :
    selectN Set.univ S f n = tails n (hist S f) := select_all (Set.subset_univ _) f n

noncomputable def sideSuffix (E : Family α) (p : Set α × ℕ) (S : Finset α) (n : ℕ) : W :=
  tails (n+1) (hist (inside S p.1) (cost E))

noncomputable def rootCorrection (E : Family α) (p : Set α × ℕ) (S : Finset α) : W :=
  let L := hist (outside S p.1) (lateral E p)
  shift p.2 L - L

noncomputable def localSignal (s : ℕ) (E : Family α) (p : Set α × ℕ) (S : Finset α) : W :=
  (p.2 : ℚ) • kernel (atom []) (outside S p.1) (cost E) (cost (off E p.1)) -
    (s : ℚ) • rootCorrection E p S

theorem sideSuffix_eq (E : Family α) (p : Set α × ℕ) (S : Finset α) (n : ℕ) :
    sideSuffix E p S n = selectN p.1 (inside S p.1) (cost E) (n+1) :=
  (select_all (fun _ hx => (Finset.mem_filter.mp hx).2) _ _).symm

theorem suffix_zero (E : Family α) (p : Set α × ℕ) (S : Finset α) (n : ℕ)
    (h : (inside S p.1).card < n+1) : sideSuffix E p S n = 0 := by
  rw [sideSuffix_eq,select_zero_of_small]
  exact lt_of_le_of_lt (Finset.card_filter_le ..) h

theorem localSignal_root (E : Family α) (S : Finset α) (s n : ℕ) :
    sh (localSignal s E ((↑S : Set α),s) S)
      (sideSuffix E ((↑S : Set α),s) S n) =
      (s : ℚ) • tails (n+1) (hist S (cost E)) := by
  have ho : outside S ↑S = ∅ := by ext; simp [outside]
  have hi : inside S ↑S = S := by ext; simp [inside]
  simp [localSignal,sideSuffix,rootCorrection,ho,hi,kernel,kernelN,mix,sh_nil]

theorem Nested.suffix_total (h : Nested E) (hs : Simple E) (S : Finset α) (n : ℕ) :
    tails (n+1) (hist S (active E E)) = tails (n+1) (hist S (cost E)) +
      ∑ p ∈ E, sh (rootCorrection E p S) (sideSuffix E p S n) := by
  rw [← select_univ,← select_univ,h.move_total hs]
  simp only [moveLayer,rootCorrection,sideSuffix_eq]

theorem Nested.signal_total (h : Nested E) (hs : Simple E) (S : Finset α) (n : ℕ)
    (s : ℕ) (hp : ((↑S : Set α),s) ∈ E) :
    twist (stemTest n).op (atom []) (hist S (cost E)) -
      (s : ℚ) • tails (n+1) (hist S (active E E)) =
      ∑ p ∈ E.erase ((↑S : Set α),s), sh (localSignal s E p S) (sideSuffix E p S n) := by
  have ha : twist (stemTest n).op (atom []) (hist S (cost E)) -
      (s : ℚ) • (∑ p ∈ E, sh (rootCorrection E p S) (sideSuffix E p S n)) =
      ∑ p ∈ E, sh (localSignal s E p S) (sideSuffix E p S n) := by
    rw [h.twist_layers,Finset.smul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [layer,localSignal,sideSuffix_eq,map_sub,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply]
  conv at ha => rhs; rw [← Finset.add_sum_erase _ _ hp,localSignal_root]
  rw [h.suffix_total hs,smul_add]
  rw [add_comm ((s : ℚ) • tails _ _),← sub_sub,ha,add_sub_cancel_left]

end EvansWord

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {S : Finset α} {E : Family α} {p : Set α × ℕ} {s : ℕ}

structure Rooted (E : Family α) (S : Finset α) (s : ℕ) : Prop where
  nested : Nested E
  simple : Simple E
  root : ((↑S : Set α),s) ∈ E
  below : ∀ p ∈ E, p.1 ⊆ (↑S : Set α)
  ne : ∀ p ∈ E, p.1.Nonempty
  pos : ∀ p ∈ E, 0 < p.2

def Top (E : Family α) (S : Finset α) (s : ℕ) (p : Set α × ℕ) :=
  p ∈ E ∧ p.1 ⊂ (↑S : Set α) ∧ ∀ q ∈ E, p.1 ⊂ q.1 → q = (↑S,s)

noncomputable def others (E : Family α) (S : Finset α) (p : Set α × ℕ) :=
  hist (outside S p.1) (cost (off E p.1))

noncomputable def firstSignal (s a : ℕ) (G : W) : W :=
  ((a : ℚ) + s) • G - (a : ℚ) • shift s G - (s : ℚ) • shift a G

omit [DecidableEq α] in
theorem Top.out_nonempty (hp : Top E S s p) : (outside S p.1).Nonempty := by
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp hp.2.1.2
  exact ⟨x,Finset.mem_filter.mpr ⟨hx,hn⟩⟩

omit [DecidableEq α] in
theorem Rooted.top_lateral (h : Rooted E S s) (hp : Top E S s p)
    (T : Finset α) (ht : T ⊆ outside S p.1) :
    lateral E p T = cost (off E p.1) T := by
  rw [lateral,cost,off,Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  split
  · rename_i hq'
    obtain rfl := hp.2.2 q hq hq'
    have he : (↑T : Set α) ⊆ (↑S : Set α) := ht.trans (Finset.filter_subset ..)
    obtain ⟨x,hx⟩ := h.ne p hp.1
    have hd : ¬ Disjoint (↑S : Set α) p.1 :=
      Set.not_disjoint_iff_nonempty_inter.mpr ⟨x,hp.2.1.1 hx,hx⟩
    simp [he,hd]
  · by_cases hd : Disjoint q.1 p.1 <;> simp [hd]

omit [DecidableEq α] in
theorem Rooted.top_cost (h : Rooted E S s) (hp : Top E S s p) (T : Finset α)
    (ht : T ⊆ outside S p.1) (hn : T.Nonempty) :
    cost E T = cost (off E p.1) T + s := by
  have he : (↑T : Set α) ⊆ (↑S : Set α) := ht.trans (Finset.filter_subset ..)
  have hw : ∑ q ∈ E, (if q = (↑S,s) then s else 0) = s := by simp [h.root]
  conv_rhs => rhs; rw [← hw]
  rw [cost,cost,off,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hr : q = (↑S,s)
  · subst q
    obtain ⟨x,hx⟩ := hn
    have hi : ((↑S : Set α) ∩ (↑T : Set α)).Nonempty := ⟨x,he hx,hx⟩
    obtain ⟨y,hy⟩ := h.ne p hp.1
    have hd : ¬ Disjoint (↑S : Set α) p.1 :=
      Set.not_disjoint_iff_nonempty_inter.mpr ⟨y,hp.2.1.1 hy,hy⟩
    simp [hi,hd]
  rw [if_neg hr,add_zero]
  by_cases hd : Disjoint q.1 p.1
  · rw [if_pos hd]
  rw [if_neg hd,if_neg]
  rintro ⟨x,hx,hT⟩
  have he : ¬ q.1 ⊆ p.1 := fun hsub => (Finset.mem_filter.mp (ht hT)).2 (hsub hx)
  have hh := (h.nested q hq p hp.1 (Set.not_disjoint_iff_nonempty_inter.mp hd)).resolve_left he
  exact hr (hp.2.2 q hq ⟨hh,he⟩)

theorem Rooted.first_signal (h : Rooted E S s) (hp : Top E S s p) :
    localSignal s E p S = firstSignal s p.2 (others E S p) := by
  have he := hist_congr (g := cost (off E p.1)) (k := 0) (h.top_lateral hp)
  rw [localSignal,rootCorrection,he,kernel_first hp.out_nonempty (cost_empty _) (cost_empty _)
    (h.top_cost hp)]
  rw [firstSignal,others,add_smul,smul_sub,smul_sub]
  abel

theorem tails_full (S : Finset α) (f : Finset α → ℕ) :
    tails S.card (hist S f) = (S.card.factorial : ℚ) • atom [] := by
  rw [← select_univ]
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [selectN]
    conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr hs),selectN]
    trans ∑ _ ∈ S, ((S.card-1).factorial : ℚ) • atom []
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_pos (Set.mem_univ _),← Finset.card_erase_of_mem hx,ih _ (Finset.erase_ssubset hx)]
    rw [Finset.sum_const,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,← Nat.cast_mul]
    have he : S.card * (S.card-1).factorial = S.card.factorial := by
      simpa [Nat.sub_add_cancel (Finset.card_pos.mpr hs)] using
        (Nat.factorial_succ (S.card-1)).symm
    rw [he]

theorem sideSuffix_full (E : Family α) (p : Set α × ℕ) (S : Finset α) (n : ℕ)
    (he : (inside S p.1).card = n+1) :
    sideSuffix E p S n = ((n+1).factorial : ℚ) • atom [] := by
  rw [sideSuffix,← he,tails_full]

noncomputable def proper (E : Family α) (S : Finset α) (s : ℕ) : Family α := E.erase (↑S,s)

omit [DecidableEq α] in
theorem Rooted.proper_ssubset (h : Rooted E S s) (hp : p ∈ proper E S s) :
    p.1 ⊂ (↑S : Set α) := by
  obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
  exact Set.ssubset_iff_subset_ne.mpr ⟨h.below _ hp,fun he => hn (h.simple _ hp _ h.root he)⟩

omit [DecidableEq α] in
theorem Rooted.inside_eq (h : Rooted E S s) (hp : p ∈ E) :
    (↑(inside S p.1) : Set α) = p.1 := by
  ext x
  simp only [Finset.mem_coe,inside,Finset.mem_filter]
  exact and_iff_right_of_imp (fun hx => h.below _ hp hx)

omit [DecidableEq α] in
theorem Rooted.inside_card (h : Rooted E S s) (hp : p ∈ E) :
    (inside S p.1).card = p.1.ncard := by rw [← Set.ncard_coe_finset,h.inside_eq hp]

omit [DecidableEq α] in
theorem Rooted.max_is_top (h : Rooted E S s) {k : ℕ}
    (hk : ∀ q ∈ proper E S s, q.1.ncard ≤ k)
    (hp : p ∈ proper E S s) (he : p.1.ncard = k) : Top E S s p := by
  refine ⟨Finset.mem_of_mem_erase hp,h.proper_ssubset hp,?_⟩
  intro q hq hlt
  by_contra hn
  have hh := hk q (Finset.mem_erase.mpr ⟨hn,hq⟩)
  have ht := Set.ncard_lt_ncard hlt (S.finite_toSet.subset (h.below _ hq))
  omega

theorem Rooted.first_total (h : Rooted E S s) (n : ℕ)
    (hk : ∀ q ∈ proper E S s, q.1.ncard ≤ n+1) :
    twist (stemTest n).op (atom []) (hist S (cost E)) -
      (s : ℚ) • tails (n+1) (hist S (active E E)) =
      ((n+1).factorial : ℚ) • ∑ p ∈ (proper E S s).filter (fun q => q.1.ncard = n+1),
        firstSignal s p.2 (others E S p) := by
  rw [h.nested.signal_total h.simple S n s h.root,Finset.sum_filter,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hh := h.inside_card (Finset.mem_of_mem_erase hp)
  by_cases he : p.1.ncard = n+1
  · rw [if_pos he,sideSuffix_full _ _ _ _ (hh.trans he),
      h.first_signal (h.max_is_top hk hp he),map_smul,sh_comm _ (atom []),sh_nil]
  · rw [if_neg he,suffix_zero _ _ _ _ (by rw [hh]; exact lt_of_le_of_ne (hk p hp) he)]
    simp

end EvansWord


/-! ## Total gain, leading terms and decoding two costs at once -/

namespace EvansWord

def Floor (n : ℕ) (x : W) : Prop := ∀ v, x v ≠ 0 → n ≤ v.sum
def Weight (n : ℕ) (x : W) : Prop := ∀ v, x v ≠ 0 → v.sum = n

variable {x y : W} {m n : ℕ}

theorem Weight.lower (h : Weight n x) : Floor n x := fun v hv => (h v hv).ge

theorem Floor.weaken (h : Floor n x) (hle : m ≤ n) : Floor m x :=
  fun _ hv => hle.trans (h _ hv)

theorem Floor.zero (n : ℕ) : Floor n 0 := by simp [Floor]

theorem Floor.add (h : Floor n x) (k : Floor n y) : Floor n (x+y) := by
  intro w hw
  by_cases he : x w = 0
  · exact k _ (by simpa [he] using hw)
  exact h _ he

theorem Floor.sub (h : Floor n x) (k : Floor n y) : Floor n (x-y) := by
  intro w hw
  by_cases he : x w = 0
  · exact k _ (by simpa [he] using hw)
  exact h _ he

theorem Floor.smul (h : Floor n x) (r : ℚ) : Floor n (r • x) :=
  fun v hv => h _ (fun he => hv (by simp [he]))

theorem Floor.sum {ι : Type} {s : Finset ι} {f : ι → W} (h : ∀ i ∈ s, Floor n (f i)) :
    Floor n (∑ i ∈ s, f i) := by
  intro v hv
  rw [Finsupp.finsetSum_apply] at hv
  obtain ⟨i,hi,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  exact h i hi _ he

theorem Floor.pref (h : Floor n x) (a : ℕ) : Floor (a+n) (push a x) := by
  intro v hv
  cases v with
  | nil => simp at hv
  | cons b v =>
    rw [← strip_eval,strip_push] at hv
    split at hv
    · subst b; rw [List.sum_cons]; exact Nat.add_le_add_left (h _ hv) _
    · simp at hv

theorem weight_atom (v : List ℕ) : Weight v.sum (atom v) := by
  intro w hw
  by_contra hn
  have h : v ≠ w := fun he => hn (congrArg List.sum he.symm)
  exact hw (by simp [atom,h])

theorem on_supported {P : W → Prop} (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (r : ℚ) w, P w → P (r • w)) (hw : ∀ v, x v ≠ 0 → P (atom v)) : P x := by
  have he : x = ∑ w ∈ x.support, x w • atom w := by
    ext v
    by_cases hv : x v = 0 <;> simp [atom,Finsupp.finsetSum_apply,Finsupp.single_apply,hv]
  have h : ∀ s ⊆ x.support, P (∑ w ∈ s, x w • atom w) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert w s hn ih =>
      intro h
      rw [Finset.sum_insert hn]
      exact ha _ _ (hs _ _ (hw _ (Finsupp.mem_support_iff.mp
        (h (Finset.mem_insert_self ..))))) (ih (Finset.subset_insert .. |>.trans h))
  exact he.symm ▸ h _ Finset.Subset.rfl

theorem Floor.shifted (h : Floor n x) (he : x [] = 0) (s : ℕ) :
    Floor (s+n) (shift s x) := by
  refine on_supported (P := fun x => Floor (s+n) (shift s x)) ?_ ?_ ?_ ?_
  · rw [map_zero]; exact Floor.zero _
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro r x hx; rw [map_smul]; exact hx.smul _
  · intro v hv
    cases v with
    | nil => exact (hv he).elim
    | cons a v =>
      rw [shift_cons]
      apply (weight_atom _).lower.weaken
      simpa [add_assoc] using Nat.add_le_add_left (h _ hv) s

theorem floor_mix (u v : List ℕ) : Floor (u.sum+v.sum) (mix u v) := by
  cases u with
  | nil => rw [mix,List.sum_nil,zero_add]; exact (weight_atom _).lower
  | cons a u =>
    cases v with
    | nil => rw [mix,List.sum_nil,add_zero]; exact (weight_atom _).lower
    | cons b v =>
      rw [mix]
      apply Floor.add
      · simpa [add_assoc] using (floor_mix u (b::v)).pref a
      · simpa [add_assoc,add_left_comm,add_comm] using (floor_mix (a::u) v).pref b
termination_by u.length + v.length
decreasing_by all_goals simp

theorem Floor.shuffle (h : Floor m x) (k : Floor n y) : Floor (m+n) (sh x y) := by
  refine on_supported (P := fun x => Floor (m+n) (sh x y)) ?_ ?_ ?_ ?_
  · simp [Floor]
  · intro x y hx hy; rw [map_add,LinearMap.add_apply]; exact hx.add hy
  · intro r x hx; rw [map_smul,LinearMap.smul_apply]; exact hx.smul r
  · intro v hv
    refine on_supported (P := fun y => Floor (m+n) (sh (atom v) y)) ?_ ?_ ?_ ?_
    · simp [Floor]
    · intro x y hx hy; rw [map_add]; exact hx.add hy
    · intro r y hy; rw [map_smul]; exact hy.smul r
    · intro w hw
      rw [sh_atom]
      exact (floor_mix v w).weaken (Nat.add_le_add (h _ hv) (k _ hw))

variable {α : Type} [DecidableEq α]

theorem gains_sum {f : Finset α → ℕ} (h : Monotone f) (l : List α) :
    (gains f l).sum = f l.toFinset - f ∅ := by
  induction l generalizing f with
  | nil => simp [gains]
  | cons x l ih =>
    rw [gains,List.sum_cons,ih (fun _ _ ht => h (Finset.insert_subset_insert x ht)),
      List.toFinset_cons, show insert x (∅ : Finset α) = {x} by rfl]
    have := h (Finset.empty_subset {x})
    have := h (show ({x} : Finset α) ⊆ insert x l.toFinset from
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
    omega

theorem weight_hist {f : Finset α → ℕ} (h : Monotone f) (S : Finset α) :
    Weight (f S - f ∅) (hist S f) := by
  intro w hw
  rw [hist_orders,Finsupp.finsetSum_apply] at hw
  obtain ⟨v,hv,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [weight_atom _ _ he,gains_sum h,(mem_orders.mp hv).2]

end EvansWord

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {S : Finset α} {E : Family α} {p : Set α × ℕ}
    {s : ℕ} {f g : Finset α → ℕ}

def Dominates (f g : Finset α → ℕ) : Prop :=
  ∀ A B, A ⊆ B → g B - g A ≤ f B - f A

theorem floor_kernel {m : ℕ} {L : W} (hl : Floor m L) (S : Finset α)
    (hd : Dominates f g) (hg : Monotone g) : Floor (m+(g S - g ∅)) (kernel L S f g) := by
  induction S using Finset.strongInductionOn generalizing m L f g with
  | _ S ih =>
    rw [kernel_step]
    apply (hl.shuffle (weight_hist hg _).lower).sub
    refine Floor.sum fun x hx => ?_
    have hx' : Dominates (after f x) (after g x) :=
      fun _ _ ht => hd _ _ (Finset.insert_subset_insert x ht)
    have hm : Monotone (after g x) := fun _ _ ht => hg (Finset.insert_subset_insert x ht)
    apply (ih _ (Finset.erase_ssubset hx) (hl.pref _) hx' hm).weaken
    simp only [after,Finset.insert_erase hx,show insert x (∅ : Finset α) = {x} by rfl]
    have := hd ∅ {x} (Finset.empty_subset _)
    omega

theorem floor_kernel_rest (S : Finset α) (hd : Dominates f g) (hg : Monotone g)
    (hf : f ∅ = 0) (h : ∀ x ∈ S, g {x} < f {x}) :
    Floor (g S + 1) (kernel (atom []) S f g - hist S g) := by
  rw [kernel_step,sh_nil,sub_right_comm,sub_self]
  apply (Floor.zero _).sub
  refine Floor.sum fun x hx => ?_
  have hx' : Dominates (after f x) (after g x) :=
    fun _ _ ht => hd _ _ (Finset.insert_subset_insert x ht)
  have hm : Monotone (after g x) := fun _ _ ht => hg (Finset.insert_subset_insert x ht)
  apply (floor_kernel ((weight_atom []).lower.pref _) _ hx' hm).weaken
  simp only [after,Finset.insert_erase hx,show insert x (∅ : Finset α) = {x} by rfl,
    List.sum_nil,hf]
  have := h x hx
  omega

omit [DecidableEq α] in
theorem cost_mono (E : Family α) : Monotone (cost E) := by
  intro A B hab
  refine Finset.sum_le_sum fun p _ => ?_
  split
  · next h =>
    obtain ⟨x,hx,ha⟩ := h
    rw [if_pos (show (p.1 ∩ (B : Set α)).Nonempty from ⟨x,hx,hab ha⟩)]
  · exact Nat.zero_le _

omit [DecidableEq α] in
theorem cost_dom {F : Family α} (h : F ⊆ E) : Dominates (cost E) (cost F) := by
  have he (A : Finset α) : cost E A = cost (E \ F) A + cost F A := by
    unfold cost; rw [Finset.sum_sdiff h]
  intro A B hab
  rw [he B,he A]
  have := cost_mono (E \ F) hab
  omega

omit [DecidableEq α] in
theorem lateral_mono (E : Family α) (p : Set α × ℕ) : Monotone (lateral E p) := by
  intro A B hab
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases he : p.1 ⊂ q.1
  · rw [if_pos he,if_pos he]
    split
    · next h =>
      rw [if_pos (show ¬(↑B : Set α) ⊆ q.1 from fun hs => h (fun _ hx => hs (hab hx)))]
    · exact Nat.zero_le _
  rw [if_neg he,if_neg he]
  split
  · next h =>
    obtain ⟨hd,x,hx,ha⟩ := h
    rw [if_pos (show Disjoint q.1 p.1 ∧ (q.1 ∩ (B : Set α)).Nonempty from
      ⟨hd,x,hx,hab ha⟩)]
  · exact Nat.zero_le _

noncomputable def baseline (E : Family α) (p : Set α × ℕ) (S : Finset α) :=
  cost (off E p.1) (outside S p.1)

omit [DecidableEq α] in
theorem Rooted.cost_gap (h : Rooted E S s) (hp : p ∈ E) (x : α) (hx : x ∈ outside S p.1) :
    cost (off E p.1) {x} < cost E {x} := by
  rw [cost_single,cost_single,off,Finset.sum_filter]
  apply Finset.sum_lt_sum
  · intro q _; split <;> simp
  · obtain ⟨y,hy⟩ := h.ne _ hp
    have hd : ¬ Disjoint (↑S : Set α) p.1 :=
      Set.not_disjoint_iff_nonempty_inter.mpr ⟨y,h.below _ hp hy,hy⟩
    refine ⟨(↑S,s),h.root,?_⟩
    have hx' : x ∈ (↑S : Set α) := (Finset.mem_filter.mp hx).1
    simpa [hd,hx'] using h.pos _ h.root

omit [DecidableEq α] in
theorem Rooted.lateral_gap (h : Rooted E S s) (hp : p ∈ proper E S s)
    (hn : ¬Top E S s p) : baseline E p S < lateral E p (outside S p.1) := by
  have hn' : ¬∀ q ∈ E, p.1 ⊂ q.1 → q = (↑S,s) :=
    fun he => hn ⟨Finset.mem_of_mem_erase hp,h.proper_ssubset hp,he⟩
  push Not at hn'
  obtain ⟨q,hq,hs,hn⟩ := hn'
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (h.proper_ssubset (Finset.mem_erase.mpr ⟨hn,hq⟩)).2
  have hh : ¬(↑(outside S p.1) : Set α) ⊆ q.1 :=
    fun he => hx' (he (Finset.mem_filter.mpr ⟨hx,fun hy => hx' (hs.1 hy)⟩))
  have hd (z : Set α × ℕ) (he : p.1 ⊂ z.1) : ¬ Disjoint z.1 p.1 := by
    obtain ⟨y,hy⟩ := h.ne _ (Finset.mem_of_mem_erase hp)
    exact Set.not_disjoint_iff_nonempty_inter.mpr ⟨y,he.1 hy,hy⟩
  rw [baseline,cost,off,Finset.sum_filter,lateral]
  apply Finset.sum_lt_sum
  · intro z _
    by_cases ht : p.1 ⊂ z.1
    · simp [hd _ ht]
    · by_cases hz : Disjoint z.1 p.1 <;> simp [ht,hz]
  · exact ⟨q,hq,by simpa [hd _ hs,hs,hh] using h.pos q hq⟩

structure Leading (k : ℕ) (t : ℚ) (v z : W) : Prop where
  weight : Weight k v
  norm : mass v = 1
  pos : 0 < t
  rest : Floor (k+1) (z - t • v)

variable {k j : ℕ} {t u : ℚ} {v w z y : W}

theorem Leading.at_eq (h : Leading k t v z) {a : List ℕ} (ha : a.sum = k) :
    z a = (t • v) a := by
  by_contra hn
  have := h.rest a (by rw [Finsupp.sub_apply]; exact sub_ne_zero.mpr hn)
  omega

theorem Leading.lower (h : Leading k t v z) : Floor k z := by
  simpa using (h.rest.weaken (Nat.le_succ _)).add (h.weight.lower.smul t)

theorem Leading.witness (h : Leading k t v z) : ∃ a : List ℕ, z a ≠ 0 ∧ a.sum = k := by
  by_contra! hn
  have he : v = 0 := by
    ext a
    by_contra hv
    have hk := h.weight a hv
    exact hn a (by rw [h.at_eq hk,Finsupp.smul_apply]; exact smul_ne_zero h.pos.ne' hv) hk
  have := h.norm
  simp [he] at this

theorem Leading.ne (h : Leading k t v z) : z ≠ 0 := by
  obtain ⟨a,ha,_⟩ := h.witness
  exact fun he => ha (by rw [he]; rfl)

theorem Leading.unique (h : Leading k t v z) (g : Leading j u w z) :
    k = j ∧ t = u ∧ v = w := by
  obtain ⟨a,ha,he⟩ := h.witness
  obtain ⟨b,hb,hb'⟩ := g.witness
  have hk : k = j := le_antisymm (hb' ▸ h.lower b hb) (he ▸ g.lower a ha)
  clear hb'
  subst j
  have hs : t • v = u • w := by
    ext a
    by_cases hq : a.sum = k
    · exact (h.at_eq hq).symm.trans (g.at_eq hq)
    have hv : v a = 0 := Classical.byContradiction fun hn => hq (h.weight a hn)
    have hw : w a = 0 := Classical.byContradiction fun hn => hq (g.weight a hn)
    simp [hv,hw]
  have ht : t = u := by simpa [h.norm,g.norm] using congrArg mass hs
  subst u
  exact ⟨rfl,rfl,smul_right_injective _ h.pos.ne' hs⟩

theorem first_leading (s a : ℕ) (hs : 0 < s) (ha : 0 < a)
    (hw : Weight k v) (hm : mass v = 1) (hn : v [] = 0) :
    Leading k ((a : ℚ) + s) v (firstSignal s a v) := by
  refine ⟨hw,hm,by positivity,?_⟩
  have he := ((Floor.zero (k+1)).sub
    (((hw.lower.shifted hn s).weaken (show k+1 ≤ s+k by omega)).smul (a : ℚ))).sub
    (((hw.lower.shifted hn a).weaken (show k+1 ≤ a+k by omega)).smul (s : ℚ))
  rw [firstSignal,sub_right_comm,sub_right_comm ((↑a + ↑s : ℚ) • v),sub_self]
  exact he

theorem Rooted.signal_leading (h : Rooted E S s) (hp : p ∈ proper E S s) :
    Leading (baseline E p S) ((p.2 : ℚ) + if Top E S s p then (s : ℚ) else 0)
      (others E S p) (localSignal s E p S) := by
  have hp' : p ∈ E := Finset.mem_of_mem_erase hp
  have hw : Weight (baseline E p S) (others E S p) := by
    simpa [baseline,others] using weight_hist (cost_mono (off E p.1)) (outside S p.1)
  have hm : mass (others E S p) = 1 := mass_hist _ _
  have hne : (outside S p.1).Nonempty := by
    obtain ⟨x,hx,hn⟩ := Set.not_subset.mp (h.proper_ssubset hp).2
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,hn⟩⟩
  by_cases ht : Top E S s p
  · rw [if_pos ht,h.first_signal ht]
    exact first_leading _ _ (h.pos _ h.root) (h.pos _ hp') hw hm (hist_nil hne _)
  rw [if_neg ht,add_zero]
  refine ⟨hw,hm,by exact_mod_cast h.pos p hp',?_⟩
  have hg := h.lateral_gap hp ht
  have hl := (weight_hist (lateral_mono E p) (outside S p.1)).lower
  rw [lateral_empty,Nat.sub_zero] at hl
  have hc : Floor (baseline E p S + 1) (rootCorrection E p S) :=
    ((hl.shifted (hist_nil hne _) p.2).weaken (by omega)).sub (hl.weaken hg)
  have hf := floor_kernel_rest (outside S p.1)
    (cost_dom (show off E p.1 ⊆ E from Finset.filter_subset ..)) (cost_mono _)
    (cost_empty _) (h.cost_gap hp')
  rw [localSignal,sub_right_comm,others,← smul_sub]
  exact (hf.smul _).sub (hc.smul _)

end EvansWord

namespace EvansWord

noncomputable def relabel (b : ℕ → ℕ) : Op :=
  Finsupp.linearCombination ℚ fun w => atom (w.map b)
@[simp] theorem relabel_atom (b : ℕ → ℕ) (v : List ℕ) :
    relabel b (atom v) = atom (v.map b) := by simp [relabel,atom]

@[simp] theorem relabel_push (b : ℕ → ℕ) (a : ℕ) (x : W) :
    relabel b (push a x) = push (b a) (relabel b x) := by
  refine on_atoms (P := fun x => relabel b (push a x) = push (b a) (relabel b x)) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]
  · simp

noncomputable def readPairWord (c : ℕ) : W → List ℕ → W
  | L, [] => L
  | L, a::v => sh L (atom ((a%c)::v.map (· % c))) - readPairWord c (push (a/c) L) v

noncomputable def readPair (c : ℕ) (L : W) : Op :=
  Finsupp.linearCombination ℚ (readPairWord c L)

@[simp] theorem readPair_atom (c : ℕ) (L : W) (v : List ℕ) :
    readPair c L (atom v) = readPairWord c L v := by simp [readPair,atom]

theorem readPair_push (c : ℕ) (L : W) (a : ℕ) (x : W) :
    readPair c L (push a x) = sh L (relabel (· % c) (push a x)) -
      readPair c (push (a/c) L) x := by
  refine on_atoms (P := fun x => readPair c L (push a x) =
    sh L (relabel (· % c) (push a x)) - readPair c (push (a/c) L) x) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp only [map_add,hx,hy]; abel
  · intro r x hx; simp only [map_smul,hx,smul_sub]
  · intro w; rw [push_atom,readPair_atom,readPair_atom,relabel_atom,readPairWord,List.map_cons]

variable {α : Type} [DecidableEq α] {S : Finset α} {f g : Finset α → ℕ} {c : ℕ}

theorem map_hist (b : ℕ → ℕ) (h : ∀ A ⊆ S, ∀ x ∈ S,
    b (f (insert x A) - f A) = g (insert x A) - g A) :
    relabel b (hist S f) = hist S g := by
  induction S using Finset.strongInductionOn generalizing f g with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp
    rw [hist_step hs,hist_step hs g,map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [relabel_push]
    have he : b (f {x} - f ∅) = g {x} - g ∅ := h _ (Finset.empty_subset _) _ hx
    rw [he]
    congr 1
    refine ih _ (Finset.erase_ssubset hx) ?_
    intro A ha y hy
    rw [Finset.insert_comm x y]
    exact h _ (Finset.insert_subset hx (ha.trans (Finset.erase_subset ..))) _
      (Finset.mem_of_mem_erase hy)

theorem scale_hist (c : ℕ) (S : Finset α) (f : Finset α → ℕ) :
    hist S (fun A => c * f A) = relabel (c * ·) (hist S f) := by
  symm
  exact map_hist _ fun _ _ _ _ => Nat.mul_sub .. 

def blend (c : ℕ) (f g : Finset α → ℕ) (A : Finset α) := c * f A + g A

theorem blend_gains (hf : Monotone f) (hg : Monotone g) (hc : g S < c)
    {A B : Finset α} (ha : A ⊆ B) (hb : B ⊆ S) :
    (blend c f g B - blend c f g A) % c = g B - g A ∧
    (blend c f g B - blend c f g A) / c = f B - f A := by
  have he : blend c f g B - blend c f g A = g B - g A + c * (f B - f A) := by
    rw [blend,blend,Nat.mul_sub]
    have := Nat.mul_le_mul_left c (hf ha)
    have := hg ha
    omega
  have hh : g B - g A < c := by have := hg hb; omega
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hh,zero_add]
  exact ⟨rfl,rfl⟩

theorem read_kernel (hf : Monotone f) (hg : Monotone g) (hc : g S < c) (L : W) :
    readPair c L (hist S (blend c f g)) = kernel L S f g := by
  induction S using Finset.strongInductionOn generalizing L f g with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [kernel,kernelN,readPairWord,sh_comm _ (atom []),sh_nil]
    have he : relabel (· % c) (hist S (blend c f g)) = hist S g :=
      map_hist _ fun _ ha _ hx => (blend_gains hf hg hc (Finset.subset_insert ..)
        (Finset.insert_subset hx ha)).1
    rw [kernel_step,← he,hist_step hs,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [readPair_push,(blend_gains hf hg hc (Finset.empty_subset {x})
      (Finset.singleton_subset_iff.mpr hx)).2]
    congr 1
    exact ih _ (Finset.erase_ssubset hx)
      (f := after f x) (g := after g x)
      (fun _ _ ht => hf (Finset.insert_subset_insert _ ht))
      (fun _ _ ht => hg (Finset.insert_subset_insert _ ht))
      (by rwa [after,Finset.insert_erase hx]) _

end EvansWord

namespace EvansWord
noncomputable def half : W →ₗ[ℚ] W →ₗ[ℚ] W :=
  Finsupp.linearCombination ℚ fun v => Finsupp.linearCombination ℚ fun w =>
    match v with
    | [] => 0
    | a::l => push a (sh (atom l) (atom w))

@[simp] theorem half_push (a : ℕ) (x y : W) : half (push a x) y = push a (sh x y) := by
  refine on_atoms (P := fun x => half (push a x) y = push a (sh x y)) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]
  · intro v
    refine on_atoms (P := fun y => half (push a (atom v)) y = push a (sh (atom v) y))
      ?_ ?_ ?_ ?_ y
    · simp
    · intro x y hx hy; simp only [map_add,hx,hy]
    · intro r x hx; simp only [map_smul,hx]
    · intro w; rw [push_atom]; simp [half,atom]

structure Code where
  c : ℕ
  a : ℕ
  b : ℕ

namespace Code
def first (e : Code) (x : ℕ) := e.a * (x/e.c) + e.b * (x%e.c)
def last (e : Code) (x : ℕ) := (e.a+e.b) * (x%e.c)
def rest (e : Code) (d x : ℕ) := d + x%e.c - x/e.c
noncomputable def word (e : Code) (y : W) : ℕ → List ℕ → W
  | d, [] => shift (e.a*d) y
  | d, x::v => push (e.first x) (word e y (e.rest d x) v) +
      half (shift (e.a*d) y) (relabel e.last (atom (x::v)))

noncomputable def cross (e : Code) (d : ℕ) (y : W) : Op :=
  Finsupp.linearCombination ℚ (e.word y d)

theorem cross_atom (e : Code) (d : ℕ) (y : W) (v : List ℕ) :
    e.cross d y (atom v) = e.word y d v := by simp [cross,atom]

theorem cross_push (e : Code) (d : ℕ) (x : ℕ) (y z : W) :
    e.cross d y (push x z) = push (e.first x) (e.cross (e.rest d x) y z) +
      half (shift (e.a*d) y) (relabel e.last (push x z)) := by
  refine on_atoms (P := fun z => e.cross d y (push x z) =
    push (e.first x) (e.cross (e.rest d x) y z) +
    half (shift (e.a*d) y) (relabel e.last (push x z))) ?_ ?_ ?_ ?_ z
  · simp
  · intro x y hx hy; simp only [map_add,hx,hy]; abel
  · intro r x hx; simp only [map_smul,hx,smul_add]
  · intro w; rw [push_atom,cross_atom,cross_atom,word]

variable {α : Type} [DecidableEq α] {S T : Finset α} {f g h : Finset α → ℕ}
theorem cross_step (e : Code) (d : ℕ) (y : W) (hs : S.Nonempty) (f : Finset α → ℕ) :
    e.cross d y (hist S f) =
      (∑ x ∈ S, push (e.first (f {x} - f ∅))
        (e.cross (e.rest d (f {x} - f ∅)) y (hist (S.erase x) (after f x)))) +
      half (shift (e.a*d) y) (relabel e.last (hist S f)) := by
  rw [hist_step hs,map_sum,map_sum,map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => e.cross_push ..

def pay (e : Code) (f g : Finset α → ℕ) (A : Finset α) := e.a * f A + e.b * g A

theorem hist_last (e : Code) (hf : Monotone f) (hg : Monotone g) (hc : g S < e.c) :
    relabel e.last (hist S (blend e.c f g)) = hist S (fun A => (e.a+e.b)*g A) := by
  refine map_hist _ (fun A ha x hx => ?_)
  rw [last,(blend_gains hf hg hc (Finset.subset_insert ..) (Finset.insert_subset hx ha)).1,
    Nat.mul_sub]

theorem pay_gain (e : Code) (hf : Monotone f) (hg : Monotone g) (hc : g S < e.c)
    {x : α} (hx : x ∈ S) :
    e.first (blend e.c f g {x} - blend e.c f g ∅) = e.pay f g {x} - e.pay f g ∅ := by
  obtain ⟨hu,hv⟩ := blend_gains hf hg hc (Finset.empty_subset {x}) (Finset.singleton_subset_iff.mpr hx)
  rw [first,hu,hv,pay,pay,Nat.mul_sub,Nat.mul_sub]
  have := Nat.mul_le_mul_left e.a (hf (Finset.empty_subset {x}))
  have := Nat.mul_le_mul_left e.b (hg (Finset.empty_subset {x}))
  omega

theorem rest_gain (e : Code) (hf : Monotone f) (hg : Monotone g) (hc : g S < e.c)
    {x : α} (hx : x ∈ S) {D : ℕ} (h0 : f ∅ ≤ D + g ∅) :
    e.rest (D + g ∅ - f ∅) (blend e.c f g {x} - blend e.c f g ∅) =
      D + g {x} - f {x} := by
  obtain ⟨hu,hv⟩ := blend_gains hf hg hc (Finset.empty_subset {x}) (Finset.singleton_subset_iff.mpr hx)
  rw [rest,hu,hv]
  have := hf (Finset.empty_subset {x})
  have := hg (Finset.empty_subset {x})
  omega

theorem pay_eq (e : Code) (f g : Finset α → ℕ) {D : ℕ} (he : f ∅ ≤ D + g ∅) :
    e.a * D + (e.a+e.b)*g ∅ = e.a*(D + g ∅ - f ∅) + e.pay f g ∅ := by
  rw [pay,add_mul,Nat.mul_sub,mul_add]
  have := Nat.mul_le_mul_left e.a he
  rw [mul_add] at this
  omega

theorem cross_hist (e : Code) (hd : Disjoint S T) (ht : T.Nonempty)
    (hf : Monotone f) (hg : Monotone g) (hc : g S < e.c) (hh : h ∅ = 0)
    {D : ℕ} (hb : ∀ A ⊆ S, f A ≤ D + g A) {F : Finset α → ℕ}
    (h0 : ∀ A ⊆ S, F A = e.pay f g A)
    (h1 : ∀ A ⊆ S, ∀ B ⊆ T, B.Nonempty → F (A ∪ B) = e.a*D + (e.a+e.b)*g A + h B) :
    hist (S ∪ T) F =
      e.cross (D + g ∅ - f ∅) (hist T h) (hist S (blend e.c f g)) := by
  induction S using Finset.strongInductionOn generalizing F f g with
  | _ S ih =>
    have hb0 := hb _ (Finset.empty_subset S)
    have h00 := h0 _ (Finset.empty_subset S)
    have hw := e.pay_eq f g hb0
    rcases S.eq_empty_or_nonempty with rfl|hs
    · rw [Finset.empty_union,hist_empty,cross_atom,word]
      have hr : hist T (raised (e.a*(D+g ∅-f ∅)) h) =
          shift (e.a*(D+g ∅-f ∅)) (hist T h) :=
        hist_shift (by simp [raised]) hh (fun B _ hm => if_pos hm)
      rw [← hr]
      refine hist_congr (k := e.pay f g ∅) (fun A ha => ?_)
      rcases A.eq_empty_or_nonempty with rfl|hne
      · simp [raised,h00]
      have he := h1 ∅ (Finset.empty_subset _) A ha hne
      rw [Finset.empty_union] at he
      rw [he,hw,raised,if_pos hne]
      omega
    rw [hist_step (hs.mono Finset.subset_union_left),Finset.sum_union hd,e.cross_step _ _ hs,
      e.hist_last hf hg hc]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [e.pay_gain hf hg hc hx,h0 _ (Finset.singleton_subset_iff.mpr hx),h00,
        e.rest_gain hf hg hc hx hb0,Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hd hx)]
      congr 1
      refine ih _ (Finset.erase_ssubset hx) (f := after f x) (g := after g x)
        (Disjoint.mono_left (Finset.erase_subset ..) hd)
        (fun _ _ hh => hf (Finset.insert_subset_insert x hh))
        (fun _ _ hh => hg (Finset.insert_subset_insert x hh))
        (by rwa [after,Finset.insert_erase hx]) ?_ ?_ ?_
      · intro A ha
        exact hb _ (Finset.insert_subset hx (ha.trans (Finset.erase_subset ..)))
      · intro A ha
        exact h0 _ (Finset.insert_subset hx (ha.trans (Finset.erase_subset ..)))
      · intro A ha B hB hn
        rw [← Finset.insert_union]
        exact h1 _ (Finset.insert_subset hx (ha.trans (Finset.erase_subset ..))) B hB hn
    · rw [hist_step ht h,map_sum,map_sum half,LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun x hx => ?_
      have he := h1 _ (Finset.empty_subset S) _ (Finset.singleton_subset_iff.mpr hx)
        (Finset.singleton_nonempty x)
      rw [Finset.empty_union] at he
      rw [shift_push,half_push,he,hw,h00,hh,Nat.sub_zero,
        show e.a*(D+g ∅-f ∅)+e.pay f g ∅ + h {x} - e.pay f g ∅ =
            e.a*(D+g ∅-f ∅)+h {x} by omega,Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (Finset.disjoint_right.mp hd hx),sh_comm]
      congr 1
      let q : Finset α → ℕ := fun A => (e.a+e.b)*g A
      have hq : hist S (fun A => e.a*D + q A) = hist S q :=
        hist_congr (k := e.a*D) (fun A _ => Nat.add_comm ..)
      rw [← hq]
      refine hist_union (Disjoint.mono_right (Finset.erase_subset ..) hd) ?_
      intro A ha B hB
      rw [← Finset.union_insert]
      exact h1 A ha _ (Finset.insert_subset hx (hB.trans (Finset.erase_subset ..)))
        (Finset.insert_nonempty ..)
end Code
end EvansWord


/-! ## Recovering the continuation after a known side forest -/

namespace EvansWord

theorem tails_add (n : ℕ) (x y : W) :
    tails n (x + y) = tails n x + tails n y := by
  unfold tails
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem tails_sub (n : ℕ) (x y : W) :
    tails n (x - y) = tails n x - tails n y := by
  unfold tails
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

theorem tails_vanish {k n : ℕ} {x : W} (h : tails k x = 0) (hle : k ≤ n) :
    tails n x = 0 := by
  unfold tails at *
  rw [← Nat.sub_add_cancel hle,Function.iterate_add_apply,h]
  exact Function.iterate_fixed (map_zero oneLetter.op) _

theorem one_iter_add (n : ℕ) (x y : W) :
    (oneLetter.op)^[n] (x + y) = (oneLetter.op)^[n] x + (oneLetter.op)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem one_iter_sh_top (k l : ℕ) (x y : W)
    (hx : oneLetter.op ((oneLetter.op)^[k] x) = 0)
    (hy : oneLetter.op ((oneLetter.op)^[l] y) = 0) :
    (oneLetter.op)^[k+l] (sh x y) =
      ((Nat.choose (k+l) k : ℕ) : ℚ) • sh ((oneLetter.op)^[k] x) ((oneLetter.op)^[l] y) := by
  induction k generalizing x l y with
  | zero =>
    induction l generalizing y with
    | zero => simp
    | succ l ih =>
      rw [Nat.zero_add, Function.iterate_succ_apply, oneLetter.rule, show oneLetter.op x = 0 from hx]
      rw [Function.iterate_succ_apply] at hy
      simpa [Function.iterate_succ_apply] using ih (oneLetter.op y) hy
  | succ k ih =>
    induction l generalizing y with
    | zero =>
      rw [Nat.add_zero, Function.iterate_succ_apply, oneLetter.rule, show oneLetter.op y = 0 from hy]
      rw [Function.iterate_succ_apply] at hx
      simpa [Function.iterate_succ_apply] using ih 0 (oneLetter.op x) y hx hy
    | succ l il =>
      rw [show k+1+(l+1)=k+1+l+1 by omega, Function.iterate_succ_apply,
        oneLetter.rule, one_iter_add]
      rw [Function.iterate_succ_apply] at hx hy
      have h1 := ih (l+1) (oneLetter.op x) y hx (by rw [Function.iterate_succ_apply]; exact hy)
      have h2 := il (oneLetter.op y) hy
      rw [show k+(l+1)=k+1+l by omega] at h1
      rw [h1, h2, Nat.choose_succ_succ, Nat.cast_add, add_smul,
        Function.iterate_succ_apply (oneLetter.op) k, Function.iterate_succ_apply (oneLetter.op) l]


theorem tails_cancel {x y z : W} {r k n : ℕ}
    (hx : tails r x ≠ 0) (hx' : oneLetter.op (tails r x) = 0)
    (hy : tails n y = tails n z) (h : tails (r+k) (sh x y) = tails (r+k) (sh x z)) :
    tails k y = tails k z := by
  let w := y - z
  have he : tails (r+k) (sh x w) = 0 := by rw [show w = y-z by rfl,map_sub,tails_sub,h,sub_self]
  have hf : tails n w = 0 := by rw [show w = y-z by rfl,tails_sub,hy,sub_self]
  by_contra hn
  have hw : tails k w ≠ 0 := by rw [show w = y-z by rfl,tails_sub]; exact sub_ne_zero.mpr hn
  have hk : k ≤ n := by
    by_contra! h
    exact hw (tails_vanish hf h.le)
  let A := (Finset.range (n+1)).filter (fun i => tails i w ≠ 0)
  have hm : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hw⟩
  let m := A.max' ⟨k,hm⟩
  have hm' : m ∈ A := Finset.max'_mem .. 
  have hm0 := (Finset.mem_filter.mp hm').2
  have hle : k ≤ m := Finset.le_max' A k hm
  have hm1 : oneLetter.op (tails m w) = 0 := by
    change oneLetter.op (oneLetter.op^[m] w) = _
    rw [← Function.iterate_succ_apply' oneLetter.op m w]
    by_contra hn
    have hu : m+1 ≤ n := by
      by_contra! hl
      exact hn (tails_vanish hf hl.le)
    have hv : m+1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩
    exact Nat.not_succ_le_self m (Finset.le_max' A (m+1) hv)
  have hc : (Nat.choose (r+m) r : ℚ) ≠ 0 :=
    by exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_right r m)))
  apply smul_ne_zero hc (sh_ne_zero hx hm0)
  unfold tails
  rw [← one_iter_sh_top r m x w hx' hm1]
  exact tails_vanish he (by omega)

variable {α : Type} [DecidableEq α] {S : Finset α} {f g : Finset α → ℕ}

theorem tails_local {k : ℕ} (h : ∀ A ⊆ S, k ≤ A.card → f A = g A) (hk : k ≤ S.card) :
    tails k (hist S f) = tails k (hist S g) := by
  induction k generalizing S f g with
  | zero => exact hist_congr (k := 0) (fun T ht => h T ht (Nat.zero_le _))
  | succ k ih =>
    have hs : S.Nonempty := Finset.card_pos.mp (by omega)
    unfold tails
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply _ _ (hist S g),
        one_hist,one_hist]
    have he (b : α → W) : oneLetter.op^[k] (∑ x ∈ S, b x) = ∑ x ∈ S, oneLetter.op^[k] (b x) := by
      clear ih hk h
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply',ih,map_sum]
    rw [he,he]
    refine Finset.sum_congr rfl fun x hx => ?_
    refine ih (fun A ha hc => h _ (Finset.insert_subset hx (ha.trans (Finset.erase_subset ..))) ?_)
      (by rw [Finset.card_erase_of_mem hx]; omega)
    rw [Finset.card_insert_of_notMem (fun hm => Finset.notMem_erase x S (ha hm))]
    omega

end EvansWord

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {E : Family α} {S A B : Finset α}
    {s : ℕ} {p q : Set α × ℕ}
noncomputable def below (E : Family α) (p : Set α × ℕ) :=
  E.filter fun u => u.1 ⊂ p.1
noncomputable def distance (E : Family α) (p : Set α × ℕ) :=
  ∑ u ∈ E, if p.1 ⊆ u.1 then u.2 else 0
def Next (E : Family α) (p q : Set α × ℕ) :=
  p ∈ E ∧ q ∈ E ∧ q.1 ⊂ p.1 ∧ ∀ u ∈ E, q.1 ⊂ u.1 → p.1 ⊆ u.1
noncomputable def between (S : Finset α) (p q : Set α × ℕ) :=
  outside (inside S p.1) q.1
noncomputable def blocks (E : Family α) (p q : Set α × ℕ) :=
  off (EvansWord.below E p) q.1
noncomputable def segment (E : Family α) (S : Finset α) (p q : Set α × ℕ) :=
  hist (between S p q) (cost (blocks E p q))
noncomputable def continuation (E : Family α) (S : Finset α) (p : Set α × ℕ) :=
  hist (inside S p.1) (cost (EvansWord.below E p))
noncomputable def pairHist (c : ℕ) (E : Family α) (S : Finset α) (p : Set α × ℕ) :=
  hist (outside S p.1) (blend c (cost E) (cost (off E p.1)))

omit [DecidableEq α] in
theorem Next.distance_eq (hn : Next E p q) (hs : Simple E) :
    distance E q = distance E p + q.2 := by
  have he : ∑ u ∈ E, (if u=q then q.2 else 0) = q.2 := by simp [hn.2.1]
  conv_rhs => rhs; rw [← he]
  rw [distance,distance,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  by_cases hh : u = q
  · subst u; simp [hn.2.2.1.2]
  rw [if_neg hh,add_zero]
  have hi : q.1 ⊆ u.1 ↔ p.1 ⊆ u.1 :=
    ⟨fun h => hn.2.2.2 u hu (Set.ssubset_iff_subset_ne.mpr
      ⟨h,fun he => hh (hs _ hu _ hn.2.1 he.symm)⟩),fun h => hn.2.2.1.1.trans h⟩
  simp only [hi]

omit [DecidableEq α] in
theorem Nested.cost_inner (h : Nested E) (hp : p ∈ E) (hb : (↑B : Set α) ⊆ p.1)
    (hne : B.Nonempty) : cost E B = distance E p + cost (below E p) B := by
  rw [distance,below,cost,cost,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  by_cases hs : p.1 ⊆ u.1
  · obtain ⟨x,hx⟩ := hne
    have hi : (u.1 ∩ (B : Set α)).Nonempty := ⟨x,hs (hb hx),hx⟩
    have hh : ¬u.1 ⊂ p.1 := fun hh => hh.2 hs
    simp [hi,hh,hs]
  rw [if_neg hs,zero_add]
  by_cases hi : (u.1 ∩ (B : Set α)).Nonempty
  · obtain ⟨x,hx,hb'⟩ := hi
    have ht : u.1 ⊂ p.1 := ⟨(h u hu p hp ⟨x,hx,hb hb'⟩).resolve_right hs,hs⟩
    rw [if_pos ht]
  · simp [hi]

omit [DecidableEq α] in
theorem Nested.cost_path (h : Nested E) (hp : p ∈ E) (ha : ∀ x ∈ A, x ∉ p.1) :
    cost E A ≤ distance E p + cost (off E p.1) A := by
  rw [distance,off,cost,cost,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  by_cases hd : Disjoint u.1 p.1
  · rw [if_pos hd]; exact Nat.le_add_left ..
  rw [if_neg hd,add_zero]
  rcases h u hu p hp (Set.not_disjoint_iff_nonempty_inter.mp hd) with hl|hr
  · have hi : ¬(u.1 ∩ (A : Set α)).Nonempty := fun ⟨x,hx,hy⟩ => ha x hy (hl hx)
    simp [hi]
  · rw [if_pos hr]; split <;> simp

theorem Next.outside_union (hn : Next E p q) (S : Finset α) :
    outside S q.1 = outside S p.1 ∪ between S p q := by
  ext x
  simp only [between,inside,outside,Finset.mem_filter,Finset.mem_union]
  have := @hn.2.2.1.1 x
  tauto

omit [DecidableEq α] in
theorem between_disjoint (S : Finset α) (p q : Set α × ℕ) :
    Disjoint (outside S p.1) (between S p q) := by
  exact Finset.disjoint_left.mpr fun x hx hy =>
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2

omit [DecidableEq α] in
theorem Next.between_ne (hn : Next E p q) (h : Rooted E S s) :
    (between S p q).Nonempty := by
  obtain ⟨x,hx,hn'⟩ := Set.not_subset.mp hn.2.2.1.2
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h.below p hn.1 hx,hx⟩,hn'⟩⟩

omit [DecidableEq α] in
theorem between_mem (hb : B ⊆ between S p q) {x : α} (hx : x ∈ B) :
    x ∈ p.1 ∧ x ∉ q.1 := by
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp (hb hx)
  exact ⟨(Finset.mem_filter.mp hi).2,he⟩

omit [DecidableEq α] in
theorem Next.cost_blocks (hn : Next E p q) (h : Nested E) (hb : B ⊆ between S p q) :
    cost (below E p) B = cost (blocks E p q) B := by
  rw [blocks,cost,cost,off,Finset.sum_filter]
  refine Finset.sum_congr rfl fun u hu => ?_
  by_cases hd : Disjoint u.1 q.1
  · rw [if_pos hd]
  obtain ⟨hu,hs⟩ := Finset.mem_filter.mp hu
  have hi : ¬(u.1 ∩ (B : Set α)).Nonempty := by
    rintro ⟨x,hx,hy⟩
    have he : ¬ u.1 ⊆ q.1 := fun ht => (between_mem hb hy).2 (ht hx)
    exact hs.2 (hn.2.2.2 _ hu
      ⟨(h _ hu _ hn.2.1 (Set.not_disjoint_iff_nonempty_inter.mp hd)).resolve_left he,he⟩)
  simp [hi]

end EvansWord

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {E : Family α} {S A B : Finset α}
    {s : ℕ} {p q : Set α × ℕ}

theorem Next.off_split (hn : Next E p q) (h : Rooted E S s)
    (ha : A ⊆ outside S p.1) (hb : B ⊆ between S p q) :
    cost (off E q.1) (A ∪ B) = cost (off E p.1) A + cost (blocks E p q) B := by
  unfold cost blocks off below
  rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib,Finset.coe_union]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Set.inter_union_distrib_left,Set.union_nonempty]
  by_cases hd : Disjoint u.1 p.1
  · have hd' := Disjoint.mono_right hn.2.2.1.1 hd
    have hi : ¬ (u.1 ∩ (B : Set α)).Nonempty :=
      fun ⟨x,hx,hy⟩ => Set.disjoint_left.mp hd hx (between_mem hb hy).1
    simp [hd,hd',hi]
  rw [if_neg hd,zero_add]
  by_cases he : Disjoint u.1 q.1
  · have hn' : ¬p.1 ⊆ u.1 := by
      obtain ⟨x,hx⟩ := h.ne q hn.2.1
      exact fun hs => Set.disjoint_left.mp he (hs (hn.2.2.1.1 hx)) hx
    have hh : u.1 ⊂ p.1 :=
      ⟨(h.nested _ hu _ hn.1 (Set.not_disjoint_iff_nonempty_inter.mp hd)).resolve_right hn', hn'⟩
    have hi : ¬ (u.1 ∩ (A : Set α)).Nonempty :=
      fun ⟨x,hx,hy⟩ => (Finset.mem_filter.mp (ha hy)).2 (hh.1 hx)
    simp [hi,he,hh]
  · simp [he]

noncomputable def rear (E : Family α) (p : Set α × ℕ) (A : Finset α) :=
  ∑ u ∈ E, if p.1 ⊂ u.1 ∧ ¬(↑A : Set α) ⊆ u.1 then u.2 else 0

omit [DecidableEq α] in
theorem Rooted.lateral_parts (h : Rooted E S s) (hp : p ∈ E) (A : Finset α) :
    lateral E p A = cost (off E p.1) A + rear E p A := by
  rw [lateral,cost,off,rear,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hi : p.1 ⊂ u.1
  · have hn : ¬ Disjoint u.1 p.1 := by
      obtain ⟨x,hx⟩ := h.ne p hp
      exact Set.not_disjoint_iff_nonempty_inter.mpr ⟨x,hi.1 hx,hx⟩
    simp [hn,hi]
  · by_cases hd : Disjoint u.1 p.1 <;> simp [hi,hd]

theorem Next.rear_split (hn : Next E p q) (h : Rooted E S s)
    (ha : A ⊆ outside S p.1) (hb : B ⊆ between S p q) :
    rear E q (A ∪ B) = rear E p A + if A.Nonempty then p.2 else 0 := by
  have he : ∑ u ∈ E, (if u = p then (if A.Nonempty then p.2 else 0) else 0) =
      (if A.Nonempty then p.2 else 0) := by simp [hn.1]
  conv_rhs => rhs; rw [← he]
  rw [rear,rear,← Finset.sum_add_distrib,Finset.coe_union]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Set.union_subset_iff]
  have hb' : (↑B : Set α) ⊆ p.1 := fun _ hx => (between_mem hb hx).1
  by_cases hh : u = p
  · subst u
    have hi : ¬(↑A : Set α) ⊆ p.1 ↔ A.Nonempty := by
      constructor
      · intro hh
        obtain ⟨x,hx,_⟩ := Set.not_subset.mp hh
        exact ⟨x,hx⟩
      · rintro ⟨x,hx⟩ ht
        exact (Finset.mem_filter.mp (ha hx)).2 (ht hx)
    simp [hn.2.2.1,hb',hi]
  have hu' : q.1 ⊂ u.1 ↔ p.1 ⊂ u.1 :=
    ⟨fun hi => Set.ssubset_iff_subset_ne.mpr
      ⟨hn.2.2.2 u hu hi,fun he => hh (h.simple _ hu _ hn.1 he.symm)⟩,
      fun hi => hn.2.2.1.trans hi⟩
  by_cases hi : p.1 ⊂ u.1
  · simp [hu',hi,hb'.trans hi.1,hh]
  · simp [hu',hi,hh]

theorem Next.others_eq (hn : Next E p q) (h : Rooted E S s) :
    others E S q = sh (others E S p) (segment E S p q) := by
  rw [others,hn.outside_union]
  exact hist_union (between_disjoint ..) (fun _ ha _ hb => hn.off_split h ha hb)

noncomputable def back (E : Family α) (S : Finset α) (p : Set α × ℕ) :=
  hist (outside S p.1) (lateral E p)

theorem Next.back_eq (hn : Next E p q) (h : Rooted E S s) :
    back E S q = sh (shift p.2 (back E S p)) (segment E S p q) := by
  have hr : hist (outside S p.1) (raised p.2 (lateral E p)) =
      shift p.2 (back E S p) :=
    hist_shift (by simp [raised]) (lateral_empty ..) (fun T _ hm => if_pos hm)
  rw [back,hn.outside_union,← hr]
  refine hist_union (between_disjoint ..) ?_
  intro A ha B hb
  rw [h.lateral_parts hn.2.1,hn.off_split h ha hb,hn.rear_split h ha hb]
  rcases A.eq_empty_or_nonempty with rfl|hm
  · simp [raised,rear]
  · rw [if_pos hm,raised,if_pos hm,h.lateral_parts hn.1]
    omega

theorem Next.pair_eq (hn : Next E p q) (h : Rooted E S s) {c : ℕ}
    (hc : baseline E p S < c) :
    pairHist c E S q = (Code.mk c c 1).cross (distance E p)
      (relabel ((c+1) * ·) (segment E S p q)) (pairHist c E S p) := by
  rw [pairHist,hn.outside_union,segment,← scale_hist,pairHist]
  have hb : ∀ A ⊆ outside S p.1, cost E A ≤ distance E p + cost (off E p.1) A :=
    fun _ ha => h.nested.cost_path hn.1 (fun x hx => (Finset.mem_filter.mp (ha hx)).2)
  refine (Code.cross_hist (Code.mk c c 1) (between_disjoint ..) (hn.between_ne h)
    (cost_mono E) (cost_mono (off E p.1)) hc
    (h := fun A => (c+1)*cost (blocks E p q) A) (by simp) hb (F := blend c (cost E) (cost (off E q.1)))
    ?_ ?_).trans ?_
  · intro A ha
    have he := hn.off_split h ha (Finset.empty_subset _)
    simp at he
    simp [blend,Code.pay,he]
  · intro A ha B hB hh
    have hA : ∀ x ∈ A, x ∉ p.1 := fun x hx => (Finset.mem_filter.mp (ha hx)).2
    have hi : (↑B : Set α) ⊆ p.1 := fun _ hx => (between_mem hB hx).1
    rw [blend,hn.off_split h ha hB,h.nested.cost_add hn.1 hA (fun _ hx => hi hx) hh,
      h.nested.cost_inner hn.1 hi hh,hn.cost_blocks h.nested hB]
    dsimp
    ring
  · simp

theorem partition (S : Finset α) (R : Set α) : outside S R ∪ inside S R = S := by
  ext; simp [outside,inside]; tauto

omit [DecidableEq α] in
theorem disj_in_out (S : Finset α) (R : Set α) : Disjoint (outside S R) (inside S R) :=
  Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

theorem Nested.inner_union (h : Nested E) (hp : p ∈ E) (ha : A ⊆ outside S p.1)
    (hb : B ⊆ inside S p.1) (hn : B.Nonempty) :
    cost E (A ∪ B) = distance E p + cost (off E p.1) A + cost (below E p) B := by
  have hi : (↑B : Set α) ⊆ p.1 := fun _ hx => (Finset.mem_filter.mp (hb hx)).2
  rw [h.cost_add hp (fun _ hx => (Finset.mem_filter.mp (ha hx)).2) (fun _ hx => hi hx) hn,
    h.cost_inner hp hi hn]
  omega

theorem Rooted.from_pair (h : Rooted E S s) (hp : p ∈ E) {c : ℕ} (hc : baseline E p S < c) :
    hist S (cost E) = (Code.mk c 1 0).cross (distance E p) (continuation E S p)
      (pairHist c E S p) := by
  have hi : (inside S p.1).Nonempty := Finset.coe_nonempty.mp (by rw [h.inside_eq hp]; exact h.ne _ hp)
  have hb : ∀ A ⊆ outside S p.1, cost E A ≤ distance E p + cost (off E p.1) A :=
    fun _ ha => h.nested.cost_path hp (fun _ hx => (Finset.mem_filter.mp (ha hx)).2)
  have he := Code.cross_hist (Code.mk c 1 0) (disj_in_out ..) hi
    (cost_mono E) (cost_mono (off E p.1)) hc (cost_empty (EvansWord.below E p))
    hb (F := cost E) (by simp [Code.pay]) (fun A ha B hB hn => by
      simpa using h.nested.inner_union hp ha hB hn)
  simpa [partition,continuation,pairHist] using he

end EvansWord

namespace EvansWord
open scoped Classical
variable {α β : Type} [DecidableEq α] [DecidableEq β]
    {E : Family α} {S : Finset α} {p q : Set α × ℕ}
    {F : Family β} {T : Finset β} {u v : Set β × ℕ} {s c : ℕ}

theorem nested_suffix_eq {n : ℕ} (h : Nested E) (hp : p ∈ E) (S : Finset α) :
    sideSuffix E p S n = tails (n+1) (continuation E S p) := by
  rw [sideSuffix_eq,select_pos_congr p.1 (S := inside S p.1) (g := cost (below E p)) (k := distance E p)
    (fun B hb hn => (h.cost_inner hp (fun _ hx => (Finset.mem_filter.mp (hb hx)).2) hn).trans
      (Nat.add_comm ..)),select_all (S := inside S p.1) (fun _ hx => (Finset.mem_filter.mp hx).2)]
  rfl

theorem Rooted.tails_factor (h : Rooted E S s) (hp : p ∈ E) {k : ℕ}
    (hk : (outside S p.1).card < k) (hle : k ≤ S.card) :
    tails k (hist S (cost E)) = tails k (sh (others E S p) (continuation E S p)) := by
  let f (A : Finset α) := cost (off E p.1) A + cost (EvansWord.below E p) A
  have he : hist S f = sh (others E S p) (continuation E S p) := by
    conv_lhs => rw [← partition S p.1]
    refine hist_union (disj_in_out ..) ?_
    intro A ha B hb
    unfold f
    congr 1
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hi : ¬(u.1 ∩ (B : Set α)).Nonempty := fun ⟨x,hx,hy⟩ =>
        Set.disjoint_left.mp (Finset.mem_filter.mp hu).2 hx (Finset.mem_filter.mp (hb hy)).2
      simp [Finset.coe_union,Set.inter_union_distrib_left,Set.union_nonempty,hi]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have hi : ¬(u.1 ∩ (A : Set α)).Nonempty := fun ⟨x,hx,hy⟩ =>
        (Finset.mem_filter.mp (ha hy)).2 ((Finset.mem_filter.mp hu).2.1 hx)
      simp [Finset.coe_union,Set.inter_union_distrib_left,Set.union_nonempty,hi]
  have hg : hist S (fun A => distance E p + f A) = hist S f :=
    hist_congr (k := distance E p) (fun _ _ => Nat.add_comm ..)
  rw [← he,← hg]
  refine tails_local ?_ hle
  intro A ha hA
  have hm : (inside A p.1).Nonempty := by
    by_contra hn
    have hh : A ⊆ outside S p.1 := fun x hx => Finset.mem_filter.mpr ⟨ha hx,fun ht =>
      hn ⟨x,Finset.mem_filter.mpr ⟨hx,ht⟩⟩⟩
    have := Finset.card_le_card hh
    omega
  rw [← partition A p.1,h.nested.inner_union hp (S := A) Finset.Subset.rfl Finset.Subset.rfl hm]
  unfold f
  have h1 : cost (off E p.1) (outside A p.1 ∪ inside A p.1) =
      cost (off E p.1) (outside A p.1) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hi : ¬(u.1 ∩ (↑(inside A p.1) : Set α)).Nonempty := fun ⟨x,hx,hy⟩ =>
      Set.disjoint_left.mp (Finset.mem_filter.mp hu).2 hx (Finset.mem_filter.mp hy).2
    simp [Finset.coe_union,Set.inter_union_distrib_left,Set.union_nonempty,hi]
  have h2 : cost (EvansWord.below E p) (outside A p.1 ∪ inside A p.1) =
      cost (EvansWord.below E p) (inside A p.1) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hi : ¬(u.1 ∩ (↑(outside A p.1) : Set α)).Nonempty := fun ⟨x,hx,hy⟩ =>
      (Finset.mem_filter.mp hy).2 ((Finset.mem_filter.mp hu).2.1 hx)
    simp [Finset.coe_union,Set.inter_union_distrib_left,Set.union_nonempty,hi]
  rw [h1,h2,add_assoc]

omit [DecidableEq α] in
theorem Rooted.out_card (h : Rooted E S s) (hp : p ∈ E) :
    (outside S p.1).card + p.1.ncard = S.card := by
  classical
  rw [← h.inside_card hp,← Finset.card_union_of_disjoint (disj_in_out ..),partition]

theorem tails_hist_ne (S : Finset α) (f : Finset α → ℕ) :
    tails S.card (hist S f) ≠ 0 := by
  rw [tails_full]
  exact smul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (by simp [atom])

theorem tails_hist_end (S : Finset α) (f : Finset α → ℕ) :
    oneLetter.op (tails S.card (hist S f)) = 0 := by
  rw [tails_full,map_smul]
  change _ • testLetter (fun _ => 1) (atom []) = _
  rw [testLetter_nil,smul_zero]

theorem suffix_transfer (h : Rooted E S s) (g : Rooted F T s)
    (hp : p ∈ E) (hu : u ∈ F) (hst : S.card = T.card) (he : p.1.ncard = u.1.ncard)
    (hx : others E S p = others F T u) {n : ℕ} (hn : n+1 ≤ p.1.ncard)
    (ht : tails ((outside S p.1).card+(n+1)) (hist S (cost E)) =
      tails ((outside S p.1).card+(n+1)) (hist T (cost F))) :
    sideSuffix E p S n = sideSuffix F u T n := by
  have h1 := h.out_card hp
  have h2 := g.out_card hu
  rw [h.tails_factor hp (by omega) (by omega),
      g.tails_factor hu (by omega) (by omega),← hx] at ht
  rw [nested_suffix_eq h.nested hp,nested_suffix_eq g.nested hu]
  refine tails_cancel (n := p.1.ncard) (tails_hist_ne _ _) (tails_hist_end _ _) ?_ ht
  unfold continuation
  have h3 := tails_full (inside S p.1) (cost (below E p))
  have h4 := tails_full (inside T u.1) (cost (below F u))
  rw [h.inside_card hp] at h3
  rw [g.inside_card hu,← he] at h4
  exact h3.trans h4.symm

structure Match (c : ℕ) (E : Family α) (S : Finset α) (p : Set α × ℕ)
    (F : Family β) (T : Finset β) (u : Set β × ℕ) : Prop where
  size : p.1.ncard = u.1.ncard
  stem : p.2 = u.2
  path : distance E p = distance F u
  joint : pairHist c E S p = pairHist c F T u
  side : others E S p = others F T u
  rear : back E S p = back F T u

theorem Match.extend (m : Match c E S p F T u) (h : Rooted E S s) (g : Rooted F T s)
    (hc : baseline E p S < c) (hc' : baseline F u T < c)
    (hn : Next E p q) (hn' : Next F u v)
    (hs : q.1.ncard = v.1.ncard) (ha : q.2 = v.2) (he : others E S q = others F T v) :
    Match c E S q F T v := by
  have hb : segment E S p q = segment F T u v := by
    rw [hn.others_eq h,hn'.others_eq g,← m.side] at he
    refine sh_cancel ?_ he
    intro hz
    have hm : mass (others E S p) = 1 := mass_hist _ _
    simp [hz] at hm
  refine ⟨hs,ha,?_,?_,he,?_⟩
  · rw [hn.distance_eq h.simple,hn'.distance_eq g.simple,m.path,ha]
  · rw [hn.pair_eq h hc,hn'.pair_eq g hc',m.path,m.joint,hb]
  · rw [hn.back_eq h,hn'.back_eq g,m.stem,m.rear,hb]

theorem Match.signal (m : Match c E S p F T u)
    (hc : baseline E p S < c) (hc' : baseline F u T < c) (s : ℕ) :
    localSignal s E p S = localSignal s F u T := by
  have he := congrArg (readPair c (atom [])) m.joint
  unfold pairHist at he
  rw [read_kernel (cost_mono _) (cost_mono _) hc,read_kernel (cost_mono _) (cost_mono _) hc'] at he
  have hb := m.rear
  unfold back at hb
  rw [localSignal,localSignal,rootCorrection,rootCorrection,hb,m.stem,he]

omit [DecidableEq α] in
theorem Rooted.distance_root (h : Rooted E S s) : distance E (↑S,s) = s := by
  rw [distance,Finset.sum_eq_single_of_mem _ h.root]
  · simp
  · intro u hu hn
    exact if_neg (fun he => hn (h.simple _ hu _ h.root (Set.Subset.antisymm (h.below _ hu) he)))

theorem match_start (h : Rooted E S s) (g : Rooted F T s) (hst : S.card = T.card) (c : ℕ) :
    Match c E S (↑S,s) F T (↑T,s) := by
  have hs : outside S ↑S = ∅ := by ext; simp [outside]
  have ht : outside T ↑T = ∅ := by ext; simp [outside]
  refine ⟨by simpa using hst,rfl,by rw [h.distance_root,g.distance_root],?_,?_,?_⟩ <;>
    simp [pairHist,others,back,hs,ht]

theorem Match.finish (m : Match c E S p F T u) (h : Rooted E S s) (g : Rooted F T s)
    (hp : p ∈ E) (hu : u ∈ F) (hc : baseline E p S < c) (hc' : baseline F u T < c)
    (he : continuation E S p = continuation F T u) :
    hist S (cost E) = hist T (cost F) := by
  rw [h.from_pair hp hc,g.from_pair hu hc',m.path,m.joint,he]

end EvansWord

namespace EvansWord
open scoped Classical
variable {α β : Type} [DecidableEq α] [DecidableEq β]
    {E : Family α} {S : Finset α} {p q : Set α × ℕ}
    {F : Family β} {T : Finset β} {u v : Set β × ℕ} {s c k : ℕ}

structure Trial (c s : ℕ) (E : Family α) (S : Finset α) (F : Family β) (T : Finset β) : Prop where
  h : Rooted E S s
  g : Rooted F T s
  size : S.card = T.card
  base : ∀ p ∈ E, baseline E p S < c
  base' : ∀ u ∈ F, baseline F u T < c
  obs : hist S (active E E) = hist T (active F F)
  tests : SameTest S.card (hist S (cost E)) (hist T (cost F))

structure Align (c s : ℕ) (E : Family α) (S : Finset α) (F : Family β) (T : Finset β) (k : ℕ) : Prop where
  trial : Trial c s E S F T
  front : ∀ p ∈ E, k ≤ p.1.ncard → ∃ u ∈ F, Match c E S p F T u
  reverse : ∀ u ∈ F, k ≤ u.1.ncard → ∃ p ∈ E, Match c E S p F T u
  tail : tails k (hist S (cost E)) = tails k (hist T (cost F))

def Ordered (E : Family α) (k : ℕ) :=
  ∀ p ∈ E, ∀ q ∈ E, k ≤ p.1.ncard → k ≤ q.1.ncard → p.1 ⊆ q.1 ∨ q.1 ⊆ p.1

omit [DecidableEq α] in
theorem Rooted.ordered (h : Rooted E S s) (hk : S.card < 2*k) : Ordered E k := by
  intro p hp q hq hkp hkq
  apply h.nested p hp q hq
  by_contra hn
  have hd : Disjoint p.1 q.1 := not_not.mp (mt Set.not_disjoint_iff_nonempty_inter.mp hn)
  have hm := Set.ncard_le_ncard (Set.union_subset (h.below p hp) (h.below q hq)) S.finite_toSet
  rw [Set.ncard_union_eq hd (S.finite_toSet.subset (h.below p hp))
    (S.finite_toSet.subset (h.below q hq)),Set.ncard_coe_finset] at hm
  omega

omit [DecidableEq α] in
theorem Ordered.eq (ho : Ordered E k) (h : Rooted E S s) (hp : p ∈ E) (hq : q ∈ E)
    (hk : k ≤ p.1.ncard) (he : p.1.ncard = q.1.ncard) : p = q := by
  apply h.simple _ hp _ hq
  rcases ho p hp q hq hk (by omega) with hh|hh
  · exact Set.eq_of_subset_of_ncard_le hh he.ge (S.finite_toSet.subset (h.below _ hq))
  · exact (Set.eq_of_subset_of_ncard_le hh he.le (S.finite_toSet.subset (h.below _ hp))).symm

omit [DecidableEq α] in
theorem Rooted.proper_size (h : Rooted E S s) (hp : p ∈ E) :
    p ∈ proper E S s ↔ p.1.ncard < S.card := by
  constructor
  · intro hq
    simpa using Set.ncard_lt_ncard (h.proper_ssubset hq) S.finite_toSet
  · intro hq
    exact Finset.mem_erase.mpr ⟨by rintro rfl; simp at hq,hp⟩

theorem Trial.start (h : Trial c s E S F T) : Align c s E S F T S.card := by
  refine ⟨h,?_,?_,?_⟩
  · intro p hp hk
    have hn := mt (h.h.proper_size hp).mp (not_lt.mpr hk)
    have he : p = (↑S,s) := Classical.byContradiction fun hh => hn (Finset.mem_erase.mpr ⟨hh,hp⟩)
    subst p
    exact ⟨_,h.g.root,match_start h.h h.g h.size _⟩
  · intro u hu hk
    rw [h.size] at hk
    have hn := mt (h.g.proper_size hu).mp (not_lt.mpr hk)
    have he : u = (↑T,s) := Classical.byContradiction fun hh => hn (Finset.mem_erase.mpr ⟨hh,hu⟩)
    subst u
    exact ⟨_,h.h.root,match_start h.h h.g h.size _⟩
  · rw [tails_full,h.size,tails_full]

noncomputable def above (E : Family α) (S : Finset α) (s k : ℕ) :=
  (proper E S s).filter fun p => k ≤ p.1.ncard

noncomputable def level (E : Family α) (S : Finset α) (s k : ℕ) :=
  (proper E S s).filter fun p => p.1.ncard = k

omit [DecidableEq α] in
theorem mem_above (h : Rooted E S s) :
    p ∈ above E S s k ↔ p ∈ E ∧ p.1.ncard < S.card ∧ k ≤ p.1.ncard := by
  rw [above,Finset.mem_filter]
  exact ⟨fun ⟨hp,hk⟩ => ⟨Finset.mem_of_mem_erase hp,
    (h.proper_size (Finset.mem_of_mem_erase hp)).mp hp,hk⟩,
    fun ⟨hp,hn,hk⟩ => ⟨(h.proper_size hp).mpr hn,hk⟩⟩

theorem Align.sum (a : Align c s E S F T k) (ho : Ordered E k) (ho' : Ordered F k)
    (f : Set α × ℕ → W) (g : Set β × ℕ → W)
    (he : ∀ p ∈ above E S s k, ∀ u ∈ above F T s k, Match c E S p F T u → f p = g u) :
    ∑ p ∈ above E S s k, f p = ∑ u ∈ above F T s k, g u := by
  have h := a.trial
  have hf : ∀ p ∈ above E S s k, ∃ u ∈ above F T s k, Match c E S p F T u := by
    intro p hp
    obtain ⟨hp,hp',hk⟩ := (mem_above h.h).mp hp
    obtain ⟨u,hu,m⟩ := a.front p hp hk
    exact ⟨u,(mem_above h.g).mpr ⟨hu,by rw [← m.size,← h.size]; exact hp',m.size ▸ hk⟩,m⟩
  choose b hb hm using hf
  refine Finset.sum_bij b hb ?_ ?_ (fun p hp => he _ hp _ (hb p hp) (hm p hp))
  · intro p hp q hq hq'
    obtain ⟨hp',_,hk⟩ := (mem_above h.h).mp hp
    exact ho.eq h.h hp' ((mem_above h.h).mp hq).1 hk
      (by rw [(hm p hp).size,(hm q hq).size,hq'])
  · intro u hu
    obtain ⟨hu,hu',hk⟩ := (mem_above h.g).mp hu
    obtain ⟨p,hp,m⟩ := a.reverse u hu hk
    have hp' := (mem_above h.h).mpr ⟨hp,by rw [m.size,h.size]; exact hu',m.size.symm ▸ hk⟩
    exact ⟨p,hp',(ho'.eq h.g hu ((mem_above h.g).mp (hb p hp')).1 hk
      (m.size.symm.trans (hm p hp').size)).symm⟩

noncomputable def layers (E : Family α) (S : Finset α) (s n : ℕ) (f : Set α × ℕ → W) :=
  ∑ p ∈ proper E S s, sh (f p) (sideSuffix E p S n)

theorem Rooted.layers_eq (h : Rooted E S s) (n : ℕ) (f : Set α × ℕ → W) :
    layers E S s n f =
      (∑ p ∈ above E S s (n+2), sh (f p) (sideSuffix E p S n)) +
      ((n+1).factorial : ℚ) • ∑ p ∈ level E S s (n+1), f p := by
  rw [layers,above,level,Finset.smul_sum,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have he := h.inside_card (Finset.mem_of_mem_erase hp)
  by_cases hh : p.1.ncard = n+1
  · rw [if_neg (by omega : ¬n+2 ≤ p.1.ncard),if_pos hh,zero_add,
      sideSuffix_full _ _ _ _ (he.trans hh),map_smul,sh_comm _ (atom []),sh_nil]
  rw [if_neg hh,add_zero]
  split
  · rfl
  · rw [suffix_zero _ _ _ _ (by omega),map_zero]

theorem Rooted.tails_eq (h : Rooted E S s) (n : ℕ) :
    tails (n+1) (hist S (active E E)) = tails (n+1) (hist S (cost E)) +
      layers E S s n (fun p => rootCorrection E p S) := by
  rw [h.nested.suffix_total h.simple,← Finset.add_sum_erase _ _ h.root]
  have he : outside S ↑S = ∅ := by ext; simp [outside]
  have hz : rootCorrection E (↑S,s) S = 0 := by simp [rootCorrection,he]
  rw [hz,map_zero,LinearMap.zero_apply,zero_add]
  rfl

theorem Trial.twist_eq (t : Trial c s E S F T) (n : ℕ) (hn : n+1 ≤ S.card) :
    layers E S s n (fun p => localSignal s E p S) =
      layers F T s n (fun p => localSignal s F p T) := by
  have hm : n+1+(S.card-(n+1)) = S.card := by omega
  have ht := t.tests
  rw [← hm] at ht
  have hs := ht.twist_eq (by rw [hm]; exact pure_hist _ _)
    (by rw [hm,t.size]; exact pure_hist _ _) (stemTest n)
  unfold layers proper
  rw [← t.h.nested.signal_total t.h.simple _ _ _ t.h.root,
      ← t.g.nested.signal_total t.g.simple _ _ _ t.g.root,t.obs,hs]

theorem Align.transfer (a : Align c s E S F T (k+1)) (hk : k < S.card)
    (hp : p ∈ above E S s k) (hu : u ∈ above F T s k) (m : Match c E S p F T u)
    {n : ℕ} (he : k = n+1) : sideSuffix E p S n = sideSuffix F u T n := by
  have t := a.trial
  obtain ⟨hp,hs,hk'⟩ := (mem_above t.h).mp hp
  have hd := t.h.out_card hp
  refine suffix_transfer t.h t.g hp ((mem_above t.g).mp hu).1 t.size m.size m.side (by omega) ?_
  rw [← sub_eq_zero,← tails_sub]
  apply tails_vanish (k := k+1) _ (by omega)
  rw [tails_sub,a.tail,sub_self]

theorem Align.signal_eq {n : ℕ} (a : Align c s E S F T (n+2)) (hk : n+1 < S.card)
    (ho : Ordered E (n+2)) (ho' : Ordered F (n+2)) :
    ∑ p ∈ level E S s (n+1), localSignal s E p S =
      ∑ u ∈ level F T s (n+1), localSignal s F u T := by
  have t := a.trial
  have ht := t.twist_eq n hk.le
  rw [t.h.layers_eq,t.g.layers_eq] at ht
  have hs := a.sum ho ho'
    (fun p => sh (localSignal s E p S) (sideSuffix E p S n))
    (fun u => sh (localSignal s F u T) (sideSuffix F u T n)) (by
      intro p hp u hu m
      obtain ⟨hp',h1,h2⟩ := (mem_above t.h).mp hp
      obtain ⟨hu',h3,h4⟩ := (mem_above t.g).mp hu
      rw [m.signal (t.base _ hp') (t.base' _ hu') s,
        a.transfer hk ((mem_above t.h).mpr ⟨hp',h1,by omega⟩)
          ((mem_above t.g).mpr ⟨hu',h3,by omega⟩) m rfl])
  rw [hs] at ht
  exact smul_right_injective _ (by exact_mod_cast Nat.factorial_ne_zero (n+1) :
    ((n+1).factorial : ℚ) ≠ 0) (add_left_cancel ht)

end EvansWord

namespace EvansWord
open scoped Classical
variable {α β : Type} [DecidableEq α] [DecidableEq β]
    {E : Family α} {S : Finset α} {p q : Set α × ℕ}
    {F : Family β} {T : Finset β} {u v : Set β × ℕ} {s c k : ℕ}

omit [DecidableEq α] in
theorem Rooted.card_le (h : Rooted E S s) (hp : p ∈ E) : p.1.ncard ≤ S.card := by
  simpa using Set.ncard_le_ncard (h.below _ hp) S.finite_toSet

omit [DecidableEq α] in
theorem Ordered.incl (ho : Ordered E k) (h : Rooted E S s)
    (hp : p ∈ E) (hq : q ∈ E) (hk : k ≤ p.1.ncard) (he : p.1.ncard ≤ q.1.ncard) :
    p.1 ⊆ q.1 := by
  rcases ho p hp q hq hk (hk.trans he) with hs|hs
  · exact hs
  · rw [Set.eq_of_subset_of_ncard_le hs he (S.finite_toSet.subset (h.below _ hp))]

omit [DecidableEq α] in
theorem Ordered.parent (ho : Ordered E k) (h : Rooted E S s)
    (hp : p ∈ E) (hq : q ∈ E) (hk : q.1.ncard = k) (he : k < p.1.ncard)
    (hm : ∀ r ∈ E, k < r.1.ncard → p.1.ncard ≤ r.1.ncard) :
    Next E p q := by
  refine ⟨hp,hq,⟨ho.incl h hq hp hk.ge (hk.trans_lt he).le,?_⟩,?_⟩
  · intro hs
    exact (not_le_of_gt (hk.trans_lt he)) (Set.ncard_le_ncard hs
      (S.finite_toSet.subset (h.below _ hq)))
  · intro r hr hs
    exact ho.incl h hp hr he.le (hm r hr (hk.symm.trans_lt
      (Set.ncard_lt_ncard hs (S.finite_toSet.subset (h.below _ hr)))))

omit [DecidableEq α] in
theorem Next.top_iff (hn : Next E p q) (h : Rooted E S s) :
    Top E S s q ↔ p.1.ncard = S.card := by
  constructor
  · intro ht; rw [ht.2.2 p hn.1 hn.2.2.1]; simp
  · intro he
    have hp : p = (↑S,s) := by
      by_contra hh
      exact (ne_of_lt ((h.proper_size hn.1).mp (Finset.mem_erase.mpr ⟨hh,hn.1⟩))) he
    subst p
    refine ⟨hn.2.1,hn.2.2.1,fun r hr hh =>
      h.simple _ hr _ h.root (Set.Subset.antisymm (h.below _ hr) (hn.2.2.2 r hr hh))⟩

omit [DecidableEq α] in
theorem Ordered.mono (h : Ordered E k) {j : ℕ} (hj : k ≤ j) : Ordered E j :=
  fun p hp q hq h1 h2 => h p hp q hq (hj.trans h1) (hj.trans h2)

theorem Align.parent (a : Align c s E S F T (k+1)) (h : Ordered E k) (g : Ordered F k)
    (hk : k < S.card) (hq : q ∈ E) (hv : v ∈ F) (h1 : q.1.ncard = k) (h2 : v.1.ncard = k) :
    ∃ p u, Next E p q ∧ Next F u v ∧ Match c E S p F T u := by
  have t := a.trial
  let Z := E.filter fun p => k < p.1.ncard
  have hz : (↑S,s) ∈ Z := Finset.mem_filter.mpr ⟨t.h.root,by simpa⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image Z (fun p => p.1.ncard) ⟨_,hz⟩
  obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨u,hu,m⟩ := a.front p hp hn
  refine ⟨p,u,h.parent t.h hp hq h1 hn (fun r hr hh => hm r (Finset.mem_filter.mpr ⟨hr,hh⟩)),
    g.parent t.g hu hv h2 (hn.trans_eq m.size) ?_,m⟩
  intro r hr hh
  obtain ⟨p',hp',m'⟩ := a.reverse r hr hh
  rw [← m.size,← m'.size]
  exact hm p' (Finset.mem_filter.mpr ⟨hp',hh.trans_eq m'.size.symm⟩)

omit [DecidableEq α] in
theorem mem_level (h : Rooted E S s) (hk : k < S.card) :
    q ∈ level E S s k ↔ q ∈ E ∧ q.1.ncard = k := by
  rw [level,Finset.mem_filter]
  exact ⟨fun ⟨hh,he⟩ => ⟨Finset.mem_of_mem_erase hh,he⟩,fun ⟨hq,he⟩ =>
    ⟨(h.proper_size hq).mpr (he.trans_lt hk),he⟩⟩

omit [DecidableEq α] in
theorem level_single (ho : Ordered E k) (h : Rooted E S s) (hk : k < S.card)
    (hq : q ∈ level E S s k) : level E S s k = {q} := by
  obtain ⟨hq',he⟩ := (mem_level h hk).mp hq
  ext p
  rw [Finset.mem_singleton]
  exact ⟨fun hp => by
    obtain ⟨hp',he'⟩ := (mem_level h hk).mp hp
    exact ho.eq h hp' hq' he'.ge (he'.trans he.symm),fun he => he.symm ▸ hq⟩

theorem Align.at_level (a : Align c s E S F T (k+1)) (h : Ordered E k) (g : Ordered F k)
    (hk : k < S.card) (hq : q ∈ level E S s k) (hv : v ∈ level F T s k)
    (he : localSignal s E q S = localSignal s F v T) :
    Match c E S q F T v := by
  have t := a.trial
  obtain ⟨hq',h1⟩ := (mem_level t.h hk).mp hq
  obtain ⟨hv',h2⟩ := (mem_level t.g (hk.trans_eq t.size)).mp hv
  obtain ⟨p,u,hn,hn',m⟩ := a.parent h g hk hq' hv' h1 h2
  have htop := (hn.top_iff t.h).trans ((show p.1.ncard = S.card ↔ u.1.ncard = T.card by
    rw [m.size,t.size]).trans (hn'.top_iff t.g).symm)
  have hl := t.h.signal_leading (Finset.mem_filter.mp hq).1
  rw [he] at hl
  obtain ⟨_,ha,hb⟩ := hl.unique (t.g.signal_leading (Finset.mem_filter.mp hv).1)
  rw [if_congr htop rfl rfl] at ha
  exact m.extend t.h t.g (t.base p hn.1) (t.base' u hn'.1) hn hn'
    (h1.trans h2.symm) (by exact_mod_cast (add_right_cancel ha)) hb

theorem Match.correction (m : Match c E S p F T u) :
    rootCorrection E p S = rootCorrection F u T := by
  have hb := m.rear
  unfold back at hb
  rw [rootCorrection,rootCorrection,m.stem,hb]

theorem Align.level_pair {n : ℕ} (a : Align c s E S F T (n+2))
    (h : Ordered E (n+1)) (g : Ordered F (n+1)) (hk : n+1 < S.card) :
    (level E S s (n+1) = ∅ ∧ level F T s (n+1) = ∅) ∨
    ∃ q v, level E S s (n+1) = {q} ∧ level F T s (n+1) = {v} ∧ Match c E S q F T v := by
  have t := a.trial
  have he := a.signal_eq hk (h.mono (Nat.le_succ _)) (g.mono (Nat.le_succ _))
  rcases (level E S s (n+1)).eq_empty_or_nonempty with hq|⟨q,hq⟩ <;>
    rcases (level F T s (n+1)).eq_empty_or_nonempty with hv|⟨v,hv⟩
  · exact Or.inl ⟨hq,hv⟩
  · rw [hq,Finset.sum_empty,level_single g t.g (hk.trans_eq t.size) hv,Finset.sum_singleton] at he
    exact ((t.g.signal_leading (Finset.mem_filter.mp hv).1).ne he.symm).elim
  · rw [hv,Finset.sum_empty,level_single h t.h hk hq,Finset.sum_singleton] at he
    exact ((t.h.signal_leading (Finset.mem_filter.mp hq).1).ne he).elim
  · have h1 := level_single h t.h hk hq
    have h2 := level_single g t.g (hk.trans_eq t.size) hv
    rw [h1,h2,Finset.sum_singleton,Finset.sum_singleton] at he
    exact Or.inr ⟨q,v,h1,h2,a.at_level h g hk hq hv he⟩

theorem Align.step {n : ℕ} (a : Align c s E S F T (n+2))
    (h : Ordered E (n+1)) (g : Ordered F (n+1)) (hk : n+1 < S.card) :
    Align c s E S F T (n+1) := by
  have t := a.trial
  have he := a.level_pair h g hk
  refine ⟨t,?_,?_,?_⟩
  · intro p hp hm
    rcases hm.eq_or_lt with hh|hh
    · have hl := (mem_level t.h hk).mpr ⟨hp,hh.symm⟩
      rcases he with ⟨h0,_⟩|⟨q,v,hq,hv,m⟩
      · simp [h0] at hl
      · rw [hq,Finset.mem_singleton] at hl
        subst p
        exact ⟨v,((mem_level t.g (hk.trans_eq t.size)).mp
          (by rw [hv]; exact Finset.mem_singleton_self v)).1,m⟩
    · exact a.front p hp hh
  · intro u hu hm
    rcases hm.eq_or_lt with hh|hh
    · have hl := (mem_level t.g (hk.trans_eq t.size)).mpr ⟨hu,hh.symm⟩
      rcases he with ⟨_,h0⟩|⟨q,v,hq,hv,m⟩
      · simp [h0] at hl
      · rw [hv,Finset.mem_singleton] at hl
        subst u
        exact ⟨q,((mem_level t.h hk).mp
          (by rw [hq]; exact Finset.mem_singleton_self q)).1,m⟩
    · exact a.reverse u hu hh
  · have hs := a.sum (h.mono (Nat.le_succ _)) (g.mono (Nat.le_succ _))
      (fun p => sh (rootCorrection E p S) (sideSuffix E p S n))
      (fun u => sh (rootCorrection F u T) (sideSuffix F u T n)) (by
        intro p hp u hu m
        obtain ⟨hp',h1,h2⟩ := (mem_above t.h).mp hp
        obtain ⟨hu',h3,h4⟩ := (mem_above t.g).mp hu
        rw [m.correction,a.transfer hk ((mem_above t.h).mpr ⟨hp',h1,by omega⟩)
          ((mem_above t.g).mpr ⟨hu',h3,by omega⟩) m rfl])
    have hl : ∑ p ∈ level E S s (n+1), rootCorrection E p S =
        ∑ u ∈ level F T s (n+1), rootCorrection F u T := by
      rcases he with ⟨h0,h1⟩|⟨q,v,hq,hv,m⟩
      · simp [h0,h1]
      · rw [hq,hv,Finset.sum_singleton,Finset.sum_singleton,m.correction]
    have hu := congrArg (tails (n+1)) t.obs
    rw [t.h.tails_eq,t.g.tails_eq,t.h.layers_eq,t.g.layers_eq,hs,hl] at hu
    exact add_right_cancel hu

theorem Trial.align (t : Trial c s E S F T) (hk : 0 < k) (hk' : k ≤ S.card)
    (h : Ordered E k) (g : Ordered F k) : Align c s E S F T k := by
  induction hk' using Nat.decreasingInduction with
  | self => exact t.start
  | of_succ k hk' ih =>
    cases k with
    | zero => omega
    | succ n => exact (ih (by omega) (h.mono (by omega)) (g.mono (by omega))).step h g hk'

end EvansWord


/-! ## From finite graphs to weighted cuts and back -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open SimpleGraph
variable {V : Type} {G : SimpleGraph V}

/-- The chosen vertices meet more than one component after edge deletion. -/
def Crosses (G : SimpleGraph V) (A : Set V) (e : Sym2 V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ¬ (G.deleteEdges {e}).Reachable x y

theorem smallestSubtree_edge_iff (G : SimpleGraph V) (A : Set V) (e : Sym2 V) :
    e ∈ (smallestSubtree G A).edgeSet ↔ e ∈ G.edgeSet ∧ Crosses G A e := by
  classical
  unfold smallestSubtree
  rw [Subgraph.edgeSet_sInf]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hall, he⟩
    refine ⟨he, ?_⟩
    obtain ⟨v, w⟩ := e
    by_contra hn
    unfold Crosses at hn
    push Not at hn
    let D := G.deleteEdges {s(v,w)}
    let x := if h : A.Nonempty then h.choose else v
    let C := D.connectedComponentMk x
    let H := C.toSubgraph
    let J : G.Subgraph := ⟨H.verts, H.Adj, fun h => deleteEdges_le _ (H.adj_sub h),
      H.edge_vert, H.symm⟩
    have hs : A ⊆ J.verts := by
      intro y hy
      change y ∈ C.supp
      rw [ConnectedComponent.mem_supp_iff]
      have hx : x ∈ A := by
        have h : A.Nonempty := ⟨y,hy⟩
        simpa only [x, dif_pos h] using h.choose_spec
      exact ConnectedComponent.sound (hn y hy x hx)
    have hj : s(v,w) ∈ H.edgeSet := hall J ⟨hs, ⟨C.connected_toSubgraph.coe⟩⟩
    have hd := H.edgeSet_subset hj
    change s(v,w) ∈ (G.deleteEdges {s(v,w)}).edgeSet at hd
    rw [edgeSet_deleteEdges] at hd
    exact hd.2 rfl
  · rintro ⟨he, x, hx, y, hy, hn⟩
    refine ⟨?_, he⟩
    rintro H ⟨hs,hc⟩
    by_contra hne
    have hle : H.spanningCoe ≤ G.deleteEdges {e} := by
      intro u v huv
      refine deleteEdges_adj.mpr ⟨H.adj_sub huv, ?_⟩
      intro h
      exact hne ((show s(u,v) = e from h) ▸ (show s(u,v) ∈ H.edgeSet from huv))
    exact hn (((hc.coe.preconnected ⟨x,hs hx⟩ ⟨y,hs hy⟩).map
      H.coeEmbeddingSpanningCoe.toHom).mono hle)

theorem spanLength_eq_cut_sum [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (ℓ : Sym2 V → ℝ) (A : Set V) [DecidablePred (Crosses G A)] :
    spanLength G ℓ A = ∑ e ∈ G.edgeFinset with Crosses G A e, ℓ e := by
  classical
  rw [spanLength, finsum_mem_eq_finite_toFinset_sum ℓ (Set.toFinite _)]
  congr 1
  ext e
  simp only [Set.Finite.mem_toFinset, smallestSubtree_edge_iff, Finset.mem_filter, mem_edgeFinset]

/-- The component at the head of an oriented edge after deleting the edge. -/
def Side (G : SimpleGraph V) (u v : V) : Set V :=
  {x | (G.deleteEdges {s(u,v)}).Reachable v x}

theorem side_head (G : SimpleGraph V) (u v : V) : v ∈ Side G u v :=
  Reachable.rfl

theorem side_disjoint (ht : G.IsTree) {u v x : V} (h : G.Adj u v)
    (hx : x ∈ Side G u v) (hy : x ∈ Side G v u) : False := by
  have hb : G.IsBridge s(u,v) := isAcyclic_iff_forall_isBridge.mp ht.isAcyclic h
  rw [isBridge_iff] at hb
  unfold Side at hy
  rw [Sym2.eq_swap] at hy
  exact hb (Reachable.trans hy (Reachable.symm hx))

theorem side_or (ht : G.IsTree) (u v x : V) : x ∈ Side G u v ∨ x ∈ Side G v u := by
  obtain ⟨p⟩ := ht.connected x v
  suffices ∀ y z : V, G.Walk y z → z = v → y ∈ Side G u v ∨ y ∈ Side G v u from this x v p rfl
  intro y z q
  induction q with
  | nil => rintro rfl; exact Or.inl (side_head ..)
  | @cons a b c h q ih =>
    intro hz
    by_cases hab : s(a,b) = s(u,v)
    · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inr (side_head ..)
      · exact Or.inl (side_head ..)
    · rcases ih hz with h1 | h2
      · exact Or.inl (Reachable.trans h1 (deleteEdges_adj.mpr ⟨h, hab⟩).reachable.symm)
      · have hab' : s(a,b) ≠ s(v,u) := by rwa [Sym2.eq_swap (a := v) (b := u)]
        exact Or.inr (Reachable.trans h2 (deleteEdges_adj.mpr ⟨h, hab'⟩).reachable.symm)

theorem crosses_iff_sides (ht : G.IsTree) (A : Set V) {u v : V} (h : G.Adj u v) :
    Crosses G A s(u,v) ↔ (A ∩ Side G u v).Nonempty ∧ (A ∩ Side G v u).Nonempty := by
  constructor
  · rintro ⟨x,hx,y,hy,hxy⟩
    rcases side_or ht u v x with h₁ | h₁ <;> rcases side_or ht u v y with h₂ | h₂
    · exact (hxy (Reachable.trans (Reachable.symm h₁) h₂)).elim
    · exact ⟨⟨x,hx,h₁⟩,⟨y,hy,h₂⟩⟩
    · exact ⟨⟨y,hy,h₂⟩,⟨x,hx,h₁⟩⟩
    · rw [Sym2.eq_swap] at hxy
      exact (hxy (Reachable.trans (Reachable.symm h₁) h₂)).elim
  · rintro ⟨⟨x,hx,h₁⟩,⟨y,hy,h₂⟩⟩
    exact ⟨x,hx,y,hy,fun hr => side_disjoint ht h (Reachable.trans h₁ hr) h₂⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {u v x y z : V}

theorem side_neighbor (ht : G.IsTree) (h : x ≠ y) :
    ∃ v, G.Adj x v ∧ y ∈ Side G x v := by
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath x y
  cases p with
  | nil => exact (h rfl).elim
  | cons h q =>
    refine ⟨_,h,reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun he => ?_⟩⟩
    exact ((Walk.cons_isPath_iff h q).mp hp).2 (Walk.mem_support_of_mem_edges he (by simp))

theorem side_tail_not_mem (ht : G.IsTree) (h : G.Adj u v) : u ∉ Side G u v :=
  fun hx => side_disjoint ht h hx (side_head ..)

theorem side_subset_of_head_mem (hx : x ∉ Side G u v) (hv : v ∈ Side G x y) :
    Side G u v ⊆ Side G x y := by
  let D := G.deleteEdges {s(u,v)}
  suffices ∀ a b, D.Walk a b → a ∈ Side G u v → a ∈ Side G x y → b ∈ Side G x y by
    intro z hz
    obtain ⟨p⟩ := (show D.Reachable v z from hz)
    exact this v z p (side_head ..) hv
  intro a b p
  induction p with
  | nil => exact fun _ h => h
  | @cons a b c hab p ih =>
    intro ha ha'
    have hb : b ∈ Side G u v := Reachable.trans ha hab.reachable
    have hne : s(a,b) ≠ s(x,y) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl,_⟩ | ⟨_,rfl⟩
      · exact hx ha
      · exact hx hb
    exact ih hb (Reachable.trans ha'
      (deleteEdges_adj.mpr ⟨deleteEdges_le _ hab,hne⟩).reachable)

theorem side_subset_neighbor (ht : G.IsTree) (hx : x ∉ Side G u v) :
    ∃ y, G.Adj x y ∧ Side G u v ⊆ Side G x y := by
  obtain ⟨y,hy,hv⟩ := side_neighbor ht (show x ≠ v by rintro rfl; exact hx (side_head ..))
  exact ⟨y,hy,side_subset_of_head_mem hx hv⟩

theorem side_nested (ht : G.IsTree) (huv : G.Adj u v) (hvx : G.Adj v x) (hne : u ≠ x) :
    Side G v x ⊂ Side G u v := by
  have hdiff : s(u,v) ≠ s(v,x) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨he,_⟩ | ⟨he,_⟩
    · exact huv.ne he
    · exact hne he
  have hu : u ∈ Side G x v :=
    (deleteEdges_adj.mpr ⟨huv.symm, by
      change s(v,u) ≠ s(x,v)
      rw [Sym2.eq_swap, show s(x,v) = s(v,x) from Sym2.eq_swap]
      exact hdiff⟩).reachable
  have hx : x ∈ Side G u v :=
    (deleteEdges_adj.mpr ⟨hvx, by exact fun he => hdiff (Eq.symm he)⟩).reachable
  exact ⟨side_subset_of_head_mem (fun h => side_disjoint ht hvx h hu) hx,
    fun h => side_tail_not_mem ht hvx (h (side_head ..))⟩

theorem side_branch_unique (ht : G.IsTree) (huv : G.Adj u v) (hux : G.Adj u x)
    (h₁ : z ∈ Side G u v) (h₂ : z ∈ Side G u x) : v = x := by
  by_contra hne
  exact side_disjoint ht huv h₁ ((side_nested ht huv.symm hux hne).1 h₂)

theorem side_has_leaf [Fintype V] [DecidableRel G.Adj] (ht : G.IsTree) (huv : G.Adj u v) :
    ∃ l : Leaf G, (l : V) ∈ Side G u v := by
  suffices ∀ n : ℕ, ∀ a b, G.Adj a b → (Side G a b).ncard ≤ n →
      ∃ l : Leaf G, (l : V) ∈ Side G a b from this _ u v huv le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab hn
    by_cases hdeg : G.degree b = 1
    · exact ⟨⟨b,hdeg⟩,side_head ..⟩
    · have hex : ∃ c, G.Adj b c ∧ a ≠ c := by
        by_contra! he
        exact hdeg (degree_eq_one_iff_existsUnique_adj.mpr ⟨a,hab.symm,fun c hc => (he c hc).symm⟩)
      obtain ⟨c,hc,hac⟩ := hex
      have hs := side_nested ht hab hc hac
      obtain ⟨l,hl⟩ := ih _ (lt_of_lt_of_le (Set.ncard_lt_ncard hs) hn) b c hc le_rfl
      exact ⟨l,hs.1 hl⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open SimpleGraph
variable {V : Type} {G : SimpleGraph V} {u v x y z a b c : V}

def Majority (S : Set V) (a b c : V) : Prop :=
  a ∈ S ∧ b ∈ S ∨ a ∈ S ∧ c ∈ S ∨ b ∈ S ∧ c ∈ S

theorem Majority.mono {S T : Set V} (h : Majority S a b c) (hs : S ⊆ T) :
    Majority T a b c := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
  · exact Or.inl ⟨hs ha,hs hb⟩
  · exact Or.inr (Or.inl ⟨hs ha,hs hc⟩)
  · exact Or.inr (Or.inr ⟨hs hb,hs hc⟩)

theorem side_rev_iff (ht : G.IsTree) (h : G.Adj u v) (a : V) :
    a ∈ Side G v u ↔ a ∉ Side G u v :=
  ⟨fun hv hu => side_disjoint ht h hu hv, fun hn => (side_or ht u v a).resolve_left hn⟩

theorem majority_rev_iff (ht : G.IsTree) (h : G.Adj u v) (a b c : V) :
    Majority (Side G v u) a b c ↔ ¬ Majority (Side G u v) a b c := by
  simp only [Majority, side_rev_iff ht h]
  tauto

/-- A median is on the majority side of every edge. -/
def IsMedian (G : SimpleGraph V) (a b c m : V) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → (m ∈ Side G u v ↔ Majority (Side G u v) a b c)

theorem median_of_local (ht : G.IsTree) (hlocal : ∀ y, G.Adj x y → ¬ Majority (Side G x y) a b c) :
    IsMedian G a b c x := by
  have aux : ∀ u v, Majority (Side G u v) a b c → x ∈ Side G u v := by
    intro u v h
    by_contra hn
    obtain ⟨y,hy,hs⟩ := side_subset_neighbor ht hn
    exact hlocal y hy (h.mono hs)
  intro u v h
  refine ⟨?_, aux u v⟩
  intro hx
  by_contra hn
  exact side_disjoint ht h hx (aux _ _ ((majority_rev_iff ht h a b c).mpr hn))

theorem median_exists [Finite V] (ht : G.IsTree) (a b c : V) :
    ∃ m, IsMedian G a b c m := by
  classical
  let P := fun n : ℕ => ∃ u v, G.Adj u v ∧ Majority (Side G u v) a b c ∧ (Side G u v).ncard = n
  by_cases he : ∃ n, P n
  · obtain ⟨u,v,h,hmaj,hcard⟩ := Nat.find_spec he
    refine ⟨v,median_of_local ht ?_⟩
    intro x hx hmx
    by_cases hux : u = x
    · subst x
      exact (majority_rev_iff ht h a b c).mp hmx hmaj
    · have hlt := (Set.ncard_lt_ncard (side_nested ht h hx hux)).trans_eq hcard
      exact (Nat.find_min he hlt) ⟨v,x,hx,hmx,rfl⟩
  · exact ⟨a,median_of_local ht (fun y hy hm => he ⟨_,a,y,hy,hm,rfl⟩)⟩

variable [Fintype V] [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}

theorem vertex_as_leaf_median (hG : IsReducedTree G ℓ) (m : V) :
    ∃ a b c : Leaf G, IsMedian G a b c m := by
  by_cases hleaf : G.degree m = 1
  · let l : Leaf G := ⟨m,hleaf⟩
    refine ⟨l,l,l,?_⟩
    intro u v _
    simp [Majority,l]
  have hle : Fintype.card (Leaf G) ≤ Fintype.card V := Fintype.card_subtype_le _
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (hG.2.1.trans hle)
  have h3 : 2 < (G.neighborFinset m).card := by
    rw [card_neighborFinset_eq_degree]
    have := hG.1.connected.preconnected.degree_pos_of_nontrivial m
    have := hG.2.2.1 m
    omega
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp h3
  rw [mem_neighborFinset] at hx hy hz
  obtain ⟨a,ha⟩ := side_has_leaf hG.1 hx
  obtain ⟨b,hb⟩ := side_has_leaf hG.1 hy
  obtain ⟨c,hc⟩ := side_has_leaf hG.1 hz
  refine ⟨a,b,c,median_of_local hG.1 ?_⟩
  intro w hw h
  rcases h with ⟨ha',hb'⟩ | ⟨ha',hc'⟩ | ⟨hb',hc'⟩
  · exact hxy ((side_branch_unique hG.1 hx hw ha ha').trans (side_branch_unique hG.1 hw hy hb' hb))
  · exact hxz ((side_branch_unique hG.1 hx hw ha ha').trans (side_branch_unique hG.1 hw hz hc' hc))
  · exact hyz ((side_branch_unique hG.1 hy hw hb hb').trans (side_branch_unique hG.1 hw hz hc' hc))

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem only_edge_separating_adjacent (ht : G.IsTree) {u v x y : V}
    (h : G.Adj u v) (hxy : G.Adj x y)
    (hu : u ∉ Side G x y) (hv : v ∈ Side G x y) : u = x ∧ v = y := by
  have he : s(u,v) = s(x,y) := by
    by_contra hn
    exact hu (Reachable.trans hv (deleteEdges_adj.mpr ⟨h,hn⟩).reachable.symm)
  rcases Sym2.eq_iff.mp he with ha | ⟨rfl,rfl⟩
  · exact ha
  · exact (side_tail_not_mem ht hxy hv).elim

theorem eq_of_same_sides (ht : G.IsTree) {x y : V}
    (h : ∀ ⦃u v⦄, G.Adj u v → (x ∈ Side G u v ↔ y ∈ Side G u v)) : x = y := by
  by_contra hn
  obtain ⟨v,hv,hy⟩ := side_neighbor ht hn
  exact side_tail_not_mem ht hv ((h hv).mpr hy)

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
  {ℓ : Sym2 V → ℝ} {r : Sym2 W → ℝ}

def leafSide (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Set (Leaf G) :=
  {l | (l : V) ∈ Side G x y}

theorem leafSide_injective (hG : IsReducedTree G ℓ) {u v x y : V}
    (h : G.Adj u v) (hxy : G.Adj x y) (hs : leafSide G u v = leafSide G x y) :
    u = x ∧ v = y := by
  have hmem : ∀ a : Leaf G, (a : V) ∈ Side G u v ↔ (a : V) ∈ Side G x y :=
    fun a => show a ∈ leafSide G u v ↔ a ∈ leafSide G x y by rw [hs]
  have hfull : ∀ m, m ∈ Side G u v ↔ m ∈ Side G x y := by
    intro m
    obtain ⟨a,b,c,hm⟩ := vertex_as_leaf_median hG m
    rw [hm h, hm hxy]
    simp only [Majority, hmem]
  exact only_edge_separating_adjacent hG.1 h hxy
    (fun hu => side_tail_not_mem hG.1 h ((hfull _).mpr hu)) ((hfull _).mp (side_head ..))

/-- A relabelling carries the chosen directed edge to the same set of leaves. -/
def SameSide (f : Leaf G ≃ Leaf H) (u v : V) (x y : W) : Prop :=
  ∀ l : Leaf G, (l : V) ∈ Side G u v ↔ (f l : W) ∈ Side H x y

variable {f : Leaf G ≃ Leaf H} {u v : V} {x y : W}

theorem SameSide.symm (h : SameSide f u v x y) : SameSide f.symm x y u v := by
  intro l
  simpa only [Equiv.apply_symm_apply] using (h (f.symm l)).symm

theorem SameSide.reverse (ht : G.IsTree) (ht' : H.IsTree)
    (hu : G.Adj u v) (hx : H.Adj x y) (h : SameSide f u v x y) : SameSide f v u y x := by
  intro l
  rw [side_rev_iff ht hu, side_rev_iff ht' hx, h l]

theorem SameSide.unique (hH : IsReducedTree H r) {w z : W}
    (hx : H.Adj x y) (hw : H.Adj w z) (h : SameSide f u v x y)
    (h' : SameSide f u v w z) : x = w ∧ y = z := by
  apply leafSide_injective hH hx hw
  ext l
  exact (h.symm l).trans (h'.symm l).symm

/-- Preservation of all matched sides at a chosen vertex. -/
def VertexMatch (f : Leaf G ≃ Leaf H) (m : V) (n : W) : Prop :=
  ∀ ⦃u v x y⦄, G.Adj u v → H.Adj x y → SameSide f u v x y →
    (m ∈ Side G u v ↔ n ∈ Side H x y)

theorem vertexMatch_exists (hG : IsReducedTree G ℓ) (ht : H.IsTree)
    (f : Leaf G ≃ Leaf H) (m : V) : ∃ n, VertexMatch f m n := by
  obtain ⟨a,b,c,hm⟩ := vertex_as_leaf_median hG m
  obtain ⟨n,hn⟩ := median_exists ht (f a) (f b) (f c)
  refine ⟨n,?_⟩
  intro u v x y h h' hs
  rw [hm h, hn h']
  simp only [Majority, hs a, hs b, hs c]

theorem VertexMatch.symm {m : V} {n : W} (h : VertexMatch f m n) : VertexMatch f.symm n m := by
  intro x y u v hx hu hs
  exact (h hu hx hs.symm).symm

def CarriesSides (f : Leaf G ≃ Leaf H) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → ∃ x y, H.Adj x y ∧ SameSide f u v x y

theorem vertexMatch_injective (ht : G.IsTree) (hf : CarriesSides f)
    {m n : V} {p : W} (h : VertexMatch f m p) (h' : VertexMatch f n p) : m = n := by
  apply eq_of_same_sides ht
  intro u v hu
  obtain ⟨x,y,hx,hs⟩ := hf hu
  exact (h hu hx hs).trans (h' hu hx hs).symm

theorem vertexMatch_tail (ht : G.IsTree) (hH : IsReducedTree H r) (hf : CarriesSides f.symm)
    {p q : W} (hu : G.Adj u v) (hx : H.Adj x y) (hs : SameSide f u v x y)
    (hm : VertexMatch f u p) (hn : VertexMatch f v q) : p = x := by
  have hp : p ∉ Side H x y := fun h => side_tail_not_mem ht hu ((hm hu hx hs).mpr h)
  have hq : q ∈ Side H x y := (hn hu hx hs).mp (side_head ..)
  obtain ⟨w,hw,hwq⟩ := side_neighbor hH.1 (show p ≠ q by rintro rfl; exact hp hq)
  obtain ⟨a,b,ha,hs'⟩ := hf hw
  have hu' : u ∉ Side G a b := fun h => side_tail_not_mem hH.1 hw ((hm ha hw hs'.symm).mp h)
  have hv' : v ∈ Side G a b := (hn ha hw hs'.symm).mpr hwq
  obtain ⟨rfl,rfl⟩ := only_edge_separating_adjacent ht hu ha hu' hv'
  exact (SameSide.unique hH hw hx hs'.symm hs).1

theorem vertexMatch_endpoints (ht : G.IsTree) (hH : IsReducedTree H r) (hf : CarriesSides f.symm)
    {p q : W} (hu : G.Adj u v) (hx : H.Adj x y) (hs : SameSide f u v x y)
    (hm : VertexMatch f u p) (hn : VertexMatch f v q) : p = x ∧ q = y :=
  ⟨vertexMatch_tail ht hH hf hu hx hs hm hn,
    vertexMatch_tail ht hH hf hu.symm hx.symm (hs.reverse ht hH.1 hu hx) hn hm⟩

/-- A leaf bijection matching the oriented cuts of both trees extends to an isomorphism. -/
theorem iso_of_carriesSides (hG : IsReducedTree G ℓ) (hH : IsReducedTree H r)
    (h : CarriesSides f) (h' : CarriesSides f.symm) :
    ∃ φ : G ≃g H, (∀ m, VertexMatch f m (φ m)) ∧ ∀ l : Leaf G, φ l = (f l : W) := by
  choose g hg using vertexMatch_exists hG hH.1 f
  choose g' hg' using vertexMatch_exists hH hG.1 f.symm
  let e : V ≃ W := {
    toFun := g
    invFun := g'
    left_inv := fun m => vertexMatch_injective hG.1 h (hg' (g m)).symm (hg m)
    right_inv := fun n => vertexMatch_injective hH.1 h' (hg (g' n)).symm (hg' n)
  }
  have he : ∀ u v, H.Adj (g u) (g v) ↔ G.Adj u v := by
    intro u v
    constructor
    · intro hx
      obtain ⟨a,b,ha,hs⟩ := h' hx
      obtain ⟨hu,hv⟩ := vertexMatch_endpoints (f := f.symm) hH.1 hG h hx ha hs (hg u).symm (hg v).symm
      rwa [hu,hv]
    · intro hu
      obtain ⟨x,y,hx,hs⟩ := h hu
      obtain ⟨hx',hy'⟩ := vertexMatch_endpoints hG.1 hH h' hu hx hs (hg u) (hg v)
      rwa [hx',hy']
  let φ : G ≃g H := { toEquiv := e, map_rel_iff' := fun {u v} => he u v }
  refine ⟨φ,hg,?_⟩
  intro l
  apply vertexMatch_injective hH.1 h' (hg l).symm
  intro x y u v _ _ hs
  simpa only [Equiv.symm_apply_apply] using hs (f l)

/-- Sufficient weighted split data. Only one direction needs the length condition. -/
theorem iso_of_weighted_cuts (hG : IsReducedTree G ℓ) (hH : IsReducedTree H r)
    (f : Leaf G ≃ Leaf H)
    (h : ∀ ⦃u v⦄, G.Adj u v → ∃ x y, H.Adj x y ∧ SameSide f u v x y ∧ r s(x,y) = ℓ s(u,v))
    (h' : CarriesSides f.symm) :
    ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet, r (Sym2.map φ e) = ℓ e := by
  have hf : CarriesSides f := by
    intro u v hu
    obtain ⟨x,y,hx,hs,-⟩ := h hu
    exact ⟨x,y,hx,hs⟩
  obtain ⟨φ,hφ,-⟩ := iso_of_carriesSides hG hH hf h'
  refine ⟨φ,?_⟩
  rintro ⟨u,v⟩ he
  have hu := (G.mem_edgeSet).mp he
  obtain ⟨x,y,hx,hs,heq⟩ := h hu
  obtain ⟨hx',hy'⟩ := vertexMatch_endpoints hG.1 hH h' hu hx hs (hφ u) (hφ v)
  change r s(φ u,φ v) = ℓ s(u,v)
  rwa [hx',hy']

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open SimpleGraph

variable {V W α : Type} {G : SimpleGraph V} {H : SimpleGraph W} {u v x y : V}

theorem side_laminar (ht : G.IsTree) (h : G.Adj u v) (k : G.Adj x y)
    {a b : V} (ha : a ∉ Side G u v) (ha' : a ∉ Side G x y)
    (hb : b ∈ Side G u v) (hb' : b ∈ Side G x y) :
    Side G u v ⊆ Side G x y ∨ Side G x y ⊆ Side G u v := by
  by_cases hx : x ∈ Side G u v
  · by_cases hy : y ∈ Side G u v
    · have hx' := (side_rev_iff ht h x).not.mpr (not_not.mpr hx)
      have hy' := (side_rev_iff ht h y).not.mpr (not_not.mpr hy)
      rcases side_or ht x y u with hu | hu
      · exact (ha' (side_subset_of_head_mem hx' hu ((side_rev_iff ht h a).mpr ha))).elim
      · right
        intro z hz
        by_contra hn
        exact side_disjoint ht k hz (side_subset_of_head_mem hy' hu ((side_rev_iff ht h z).mpr hn))
    · obtain ⟨rfl,rfl⟩ := only_edge_separating_adjacent ht k.symm h hy hx
      exact (ha' ((side_rev_iff ht k.symm a).mpr ha)).elim
  · by_cases hy : y ∈ Side G u v
    · obtain ⟨rfl,rfl⟩ := only_edge_separating_adjacent ht k h hx hy
      exact Or.inl Set.Subset.rfl
    · rcases side_or ht x y v with hv | hv
      · exact Or.inl (side_subset_of_head_mem hx hv)
      · exact (side_disjoint ht k hb' (side_subset_of_head_mem hy hv hb)).elim

variable [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
  {ℓ : Sym2 V → ℝ} {r : Sym2 W → ℝ}

def labelledSide (f : α ≃ Leaf G) (u v : V) : Set α :=
  {i | (f i : V) ∈ Side G u v}

/-- Orient edges away from an anchor leaf and keep the labels on the far side. -/
def cutFamily (f : α ≃ Leaf G) (o : α) (w : Sym2 V → ℕ) : Set (Set α × ℕ) :=
  {p | ∃ u v, G.Adj u v ∧ o ∉ labelledSide f u v ∧ p = (labelledSide f u v, w s(u,v))}

theorem labelledSide_rev (ht : G.IsTree) (f : α ≃ Leaf G) (h : G.Adj u v) :
    labelledSide f v u = (labelledSide f u v)ᶜ := by
  ext i
  exact side_rev_iff ht h _

theorem labelledSide_inj (hG : IsReducedTree G ℓ) (f : α ≃ Leaf G)
    (h : G.Adj u v) (k : G.Adj x y) (he : labelledSide f u v = labelledSide f x y) :
    u = x ∧ v = y := by
  apply leafSide_injective hG h k
  ext l
  obtain ⟨i,rfl⟩ := f.surjective l
  change i ∈ labelledSide f u v ↔ i ∈ labelledSide f x y
  rw [he]

theorem cutFamily_laminar (ht : G.IsTree) (f : α ≃ Leaf G) (o : α) (w : Sym2 V → ℕ)
    {p q : Set α × ℕ} (hp : p ∈ cutFamily f o w) (hq : q ∈ cutFamily f o w)
    (hm : (p.1 ∩ q.1).Nonempty) : p.1 ⊆ q.1 ∨ q.1 ⊆ p.1 := by
  obtain ⟨u,v,h,ha,rfl⟩ := hp
  obtain ⟨x,y,k,ha',rfl⟩ := hq
  obtain ⟨i,hb,hb'⟩ := hm
  rcases side_laminar ht h k (a := f o) (b := f i) ha ha' hb hb' with h₁ | h₂
  · exact Or.inl (fun _ hi => h₁ hi)
  · exact Or.inr (fun _ hi => h₂ hi)

theorem cutFamily_functional (hG : IsReducedTree G ℓ) (f : α ≃ Leaf G) (o : α) (w : Sym2 V → ℕ)
    {p q : Set α × ℕ} (hp : p ∈ cutFamily f o w) (hq : q ∈ cutFamily f o w)
    (he : p.1 = q.1) : p = q := by
  obtain ⟨u,v,h,ha,rfl⟩ := hp
  obtain ⟨x,y,k,ha',rfl⟩ := hq
  obtain ⟨rfl,rfl⟩ := labelledSide_inj hG f h k he
  rfl

theorem match_of_cutFamily_subset (ht : G.IsTree) (ht' : H.IsTree)
    {f : α ≃ Leaf G} {g : α ≃ Leaf H} {o : α} {w : Sym2 V → ℕ} {w' : Sym2 W → ℕ}
    (he : cutFamily f o w ⊆ cutFamily g o w') (h : G.Adj u v) :
    ∃ x y, H.Adj x y ∧ SameSide (f.symm.trans g) u v x y ∧ w' s(x,y) = w s(u,v) := by
  have aux : ∀ a b, G.Adj a b → o ∉ labelledSide f a b →
      ∃ x y, H.Adj x y ∧ SameSide (f.symm.trans g) a b x y ∧ w' s(x,y) = w s(a,b) := by
    intro a b hab ho
    obtain ⟨x,y,hxy,-,hp⟩ := he (show (labelledSide f a b, w s(a,b)) ∈ cutFamily f o w
      from ⟨a,b,hab,ho,rfl⟩)
    obtain ⟨hs,hw⟩ := Prod.mk.inj hp
    refine ⟨x,y,hxy,?_,hw.symm⟩
    intro l
    obtain ⟨i,rfl⟩ := f.surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    change i ∈ labelledSide f a b ↔ i ∈ labelledSide g x y
    rw [hs]
  by_cases ho : o ∈ labelledSide f u v
  · obtain ⟨x,y,hxy,hs,hw⟩ := aux v u h.symm (by rw [labelledSide_rev ht f h]; exact not_not.mpr ho)
    refine ⟨y,x,hxy.symm,hs.reverse ht ht' h.symm hxy,?_⟩
    rw [Sym2.eq_swap, hw, Sym2.eq_swap]
  · exact aux u v h ho

theorem iso_of_cutFamily_eq (hG : IsReducedTree G ℓ) (hH : IsReducedTree H r)
    {f : α ≃ Leaf G} {g : α ≃ Leaf H} {o : α} {w : Sym2 V → ℕ} {w' : Sym2 W → ℕ}
    (hw : ∀ e ∈ G.edgeSet, ℓ e = ↑(w e)) (hw' : ∀ e ∈ H.edgeSet, r e = ↑(w' e))
    (he : cutFamily f o w = cutFamily g o w') :
    ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet, r (Sym2.map φ e) = ℓ e := by
  apply iso_of_weighted_cuts hG hH (f.symm.trans g)
  · intro u v h
    obtain ⟨x,y,k,hs,heq⟩ := match_of_cutFamily_subset hG.1 hH.1 he.subset h
    exact ⟨x,y,k,hs,by rw [hw' _ k,hw _ h,heq]⟩
  · intro x y k
    obtain ⟨u,v,h,hs,-⟩ := match_of_cutFamily_subset hH.1 hG.1 he.symm.subset k
    exact ⟨u,v,h,hs⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open SimpleGraph

variable {V α : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}

def HitsBoth (A S : Set α) : Prop := (A ∩ S).Nonempty ∧ (A ∩ Sᶜ).Nonempty

noncomputable def cutSpan (C : Set (Set α × ℕ)) (A : Set α) : ℕ :=
  ∑ᶠ p ∈ {p ∈ C | HitsBoth A p.1}, p.2

theorem cutFamily_finite (f : α ≃ Leaf G) (o : α) (w : Sym2 V → ℕ) :
    (cutFamily f o w).Finite := by
  apply (Set.finite_range (fun xy : V × V => (labelledSide f xy.1 xy.2,w s(xy.1,xy.2)))).subset
  rintro p ⟨u,v,_,_,rfl⟩
  exact ⟨(u,v),rfl⟩

theorem crosses_iff_hitsBoth (ht : G.IsTree) (f : α ≃ Leaf G) (A : Set α) {u v : V}
    (h : G.Adj u v) :
    Crosses G ((fun i => (f i : V)) '' A) s(u,v) ↔ HitsBoth A (labelledSide f u v) := by
  have aux (x y : V) : (((fun i => (f i : V)) '' A) ∩ Side G x y).Nonempty ↔
      (A ∩ labelledSide f x y).Nonempty := by
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,hx⟩
      exact ⟨i,hi,hx⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨f i,⟨i,hi,rfl⟩,hx⟩
  rw [crosses_iff_sides ht _ h, aux, aux, labelledSide_rev ht f h]
  rfl

theorem spanLength_eq_cutSpan (hG : IsReducedTree G ℓ)
    (f : α ≃ Leaf G) (o : α) (w : Sym2 V → ℕ) (hw : ∀ e ∈ G.edgeSet, ℓ e = ↑(w e)) (A : Set α) :
    spanLength G ℓ ((fun i => (f i : V)) '' A) = ↑(cutSpan (cutFamily f o w) A) := by
  classical
  let B := (fun i => (f i : V)) '' A
  let C := {p ∈ cutFamily f o w | HitsBoth A p.1}
  have hc : C.Finite := (cutFamily_finite f o w).subset (fun _ h => h.1)
  let F := hc.toFinset
  have aux : ∀ p ∈ F, ∃ u v, G.Adj u v ∧ o ∉ labelledSide f u v ∧
      p = (labelledSide f u v, w s(u,v)) := fun p hp => (hc.mem_toFinset.mp hp).1
  choose u v hu ho hp using aux
  have hor : ∀ e ∈ G.edgeSet, ∃ x y, G.Adj x y ∧ o ∉ labelledSide f x y ∧ s(x,y) = e := by
    rintro ⟨a,b⟩ he
    have h := G.mem_edgeSet.mp he
    by_cases ha : o ∈ labelledSide f a b
    · exact ⟨b,a,h.symm,by rw [labelledSide_rev hG.1 f h]; exact not_not.mpr ha,Sym2.eq_swap⟩
    · exact ⟨a,b,h,ha,rfl⟩
  rw [spanLength_eq_cut_sum, cutSpan, finsum_mem_eq_finite_toFinset_sum _ hc, Nat.cast_sum]
  symm
  refine Finset.sum_bij (fun p h => s(u p h,v p h)) ?_ ?_ ?_ ?_
  · intro p h
    have hh := (hc.mem_toFinset.mp h).2
    have eq : p.1 = labelledSide f (u p h) (v p h) := congrArg Prod.fst (hp p h)
    rw [eq] at hh
    exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (hu p h),
      (crosses_iff_hitsBoth hG.1 f A (hu p h)).mpr hh⟩
  · intro p h q k he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact (hp p h).trans (by rw [h₁,h₂]; exact (hp q k).symm)
    · have hh := ho p h
      rw [h₁,h₂,labelledSide_rev hG.1 f (hu q k)] at hh
      exact (hh (ho q k)).elim
  · intro e he
    obtain ⟨he,hcross⟩ := Finset.mem_filter.mp he
    obtain ⟨x,y,hxy,hnot,rfl⟩ := hor e (mem_edgeFinset.mp he)
    let q := (labelledSide f x y,w s(x,y))
    have hq : q ∈ F := hc.mem_toFinset.mpr ⟨⟨x,y,hxy,hnot,rfl⟩,
      (crosses_iff_hitsBoth hG.1 f A hxy).mp hcross⟩
    obtain ⟨h₁,h₂⟩ := labelledSide_inj hG f hxy (hu q hq) (congrArg Prod.fst (hp q hq))
    exact ⟨q,hq,by rw [← h₁,← h₂]⟩
  · intro p h
    have eq : p.2 = w s(u p h,v p h) := congrArg Prod.snd (hp p h)
    rw [hw _ (hu p h),eq]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Matching the given PMF to the distribution of cuts -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open scoped ENNReal
section Observation

variable {V V' : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℓ : Sym2 V → ℝ} [Fintype V'] [DecidableEq V'] {G' : SimpleGraph V'} [DecidableRel G'.Adj]
    {ℓ' : Sym2 V' → ℝ}

theorem leaf_count_of_lengthLaw (hG : IsReducedTree G ℓ) (hG' : IsReducedTree G' ℓ')
    (h : lengthLaw G ℓ = lengthLaw G' ℓ') :
    Fintype.card (Leaf G) = Fintype.card (Leaf G') := by
  let σ := (Fintype.equivFin (Leaf G)).symm
  have : Nonempty (Fin (Fintype.card (Leaf G)) ≃ Leaf G) := ⟨σ⟩
  have hs : record G ℓ σ ∈ (lengthLaw G ℓ).support := by
    unfold lengthLaw
    rw [PMF.support_map]
    exact ⟨σ, PMF.mem_support_uniformOfFintype _, rfl⟩
  rw [h] at hs
  unfold lengthLaw at hs
  rw [PMF.support_map] at hs
  obtain ⟨τ, -, ht⟩ := hs
  have he := congrArg List.length ht
  simp [record] at he
  have h1 := hG.2.1
  have h2 := hG'.2.1
  omega

noncomputable def records (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) :
    Multiset (List ℝ) :=
  Finset.univ.val.map (record G ℓ)

theorem lengthLaw_count (w : List ℝ) :
    lengthLaw G ℓ w = ((records G ℓ).count w : ℝ≥0∞) *
      ((Fintype.card (Leaf G)).factorial : ℝ≥0∞)⁻¹ := by
  classical
  unfold lengthLaw records
  rw [PMF.map_apply, tsum_fintype, Multiset.count_map]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_equiv (Fintype.equivFin (Leaf G)).symm,
    Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem records_eq_of_lengthLaw (hG : IsReducedTree G ℓ) (hG' : IsReducedTree G' ℓ')
    (h : lengthLaw G ℓ = lengthLaw G' ℓ') : records G ℓ = records G' ℓ' := by
  apply Multiset.ext.mpr
  intro w
  have he := congrArg (fun p : PMF (List ℝ) => p w) h
  rw [lengthLaw_count, lengthLaw_count, leaf_count_of_lengthLaw hG hG' h,
      ENNReal.mul_left_inj (by simp) (by simp [Nat.factorial_ne_zero])] at he
  exact_mod_cast he

theorem sum_record_test_eq {A : Type*} [AddCommMonoid A] (f : List ℝ → A)
    (hG : IsReducedTree G ℓ) (hG' : IsReducedTree G' ℓ')
    (h : lengthLaw G ℓ = lengthLaw G' ℓ') :
    ∑ σ, f (record G ℓ σ) = ∑ τ, f (record G' ℓ' τ) := by
  have he := congrArg (fun s : Multiset (List ℝ) => (s.map f).sum)
    (records_eq_of_lengthLaw hG hG' h)
  simpa only [records, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum] using he

end Observation
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open SimpleGraph

variable {n : ℕ} {V W : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
    [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj] {r : Sym2 W → ℝ}

noncomputable def cutRecord (C : Set (Set (Fin n) × ℕ)) (σ : Equiv.Perm (Fin n)) : List ℕ :=
  (List.range' 2 (n - 1)).map fun k => cutSpan C (σ '' {i | (i : ℕ) < k})

noncomputable def cutRecords (C : Set (Set (Fin n) × ℕ)) : Multiset (List ℕ) :=
  Finset.univ.val.map (cutRecord C)

theorem cutRecords_eq_records (hG : IsReducedTree G ℓ) (f : Fin n ≃ Leaf G)
    (o : Fin n) (w : Sym2 V → ℕ) (hw : ∀ e ∈ G.edgeSet, ℓ e = ↑(w e)) :
    cutRecords (cutFamily f o w) = (records G ℓ).map (List.map (fun x => ⌊x⌋₊)) := by
  have he : n = Fintype.card (Leaf G) := by simpa using Fintype.card_congr f
  subst n
  let I := Fin (Fintype.card (Leaf G))
  let τ : Equiv.Perm I ≃ (I ≃ Leaf G) := Equiv.equivCongr (Equiv.refl I) f
  have hmap : cutRecord (cutFamily f o w) =
      (List.map (fun x => ⌊x⌋₊) ∘ record G ℓ) ∘ τ.toEmbedding := by
    funext σ
    simp only [Function.comp_apply,cutRecord,record,List.map_map]
    apply List.map_congr_left
    intro k _
    have heq := spanLength_eq_cutSpan hG f o w hw (σ '' {i | (i : ℕ) < k})
    rw [Set.image_image] at heq
    change _ = ⌊spanLength G ℓ ((fun i => (f (σ i) : V)) '' {i | (i : ℕ) < k})⌋₊
    rw [heq,Nat.floor_natCast]
  unfold cutRecords records
  rw [hmap,← Multiset.map_map, ← Finset.map_val, Finset.map_univ_equiv,Multiset.map_map]

theorem cutRecords_eq_of_lengthLaw (hG : IsReducedTree G ℓ) (hH : IsReducedTree H r)
    (f : Fin n ≃ Leaf G) (g : Fin n ≃ Leaf H) (o p : Fin n)
    (w : Sym2 V → ℕ) (w' : Sym2 W → ℕ) (hw : ∀ e ∈ G.edgeSet, ℓ e = ↑(w e))
    (hw' : ∀ e ∈ H.edgeSet, r e = ↑(w' e)) (h : lengthLaw G ℓ = lengthLaw H r) :
    cutRecords (cutFamily f o w) = cutRecords (cutFamily g p w') := by
  rw [cutRecords_eq_records hG f o w hw,cutRecords_eq_records hH g p w' hw',
    records_eq_of_lengthLaw hG hH h]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open SimpleGraph

variable {α V W : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℓ : Sym2 V → ℝ}
    [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {r : Sym2 W → ℝ}

structure ValidCuts (o : α) (C : Set (Set α × ℕ)) : Prop where
  finite : C.Finite
  away : ∀ p ∈ C, o ∉ p.1
  nonempty : ∀ p ∈ C, p.1.Nonempty
  positive : ∀ p ∈ C, 0 < p.2
  functional : ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q
  laminar : ∀ p ∈ C, ∀ q ∈ C, (p.1 ∩ q.1).Nonempty → p.1 ⊆ q.1 ∨ q.1 ⊆ p.1
  singletons : ∀ i, i ≠ o → ∃ t, ({i}, t) ∈ C
  root : ∃ t, (({o} : Set α)ᶜ,t) ∈ C

theorem labelledSide_leaf (ht : G.IsTree) (f : α ≃ Leaf G) (i : α) :
    ∃ u, G.Adj u (f i) ∧ labelledSide f u (f i) = {i} := by
  obtain ⟨u,hu,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (f i).2
  refine ⟨u, hu.symm, ?_⟩
  ext j
  change (f j : V) ∈ Side G u (f i) ↔ j = i
  constructor
  · intro hj
    by_contra hn
    have hne : (f i : V) ≠ (f j : V) := fun h => hn (f.injective (Subtype.ext h.symm))
    obtain ⟨z,hz,hj'⟩ := side_neighbor ht hne
    rw [huniq z hz] at hj'
    exact side_disjoint ht hu hj' hj
  · rintro rfl
    exact side_head ..

theorem cutFamily_valid (hG : IsReducedTree G ℓ) (f : α ≃ Leaf G) (o : α)
    (w : Sym2 V → ℕ) (hw : ∀ e ∈ G.edgeSet, ℓ e = ↑(w e)) :
    ValidCuts o (cutFamily f o w) := by
  refine ⟨cutFamily_finite ..,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨u,v,_,ho,rfl⟩
    exact ho
  · rintro _ ⟨u,v,h,_,rfl⟩
    obtain ⟨l,hl⟩ := side_has_leaf hG.1 h
    obtain ⟨i,rfl⟩ := f.surjective l
    exact ⟨i,hl⟩
  · rintro _ ⟨u,v,h,_,rfl⟩
    have hp := hG.2.2.2 s(u,v) h
    rw [hw _ h] at hp
    change 0 < w s(u,v)
    exact_mod_cast hp
  · exact fun _ hp _ hq => cutFamily_functional hG f o w hp hq
  · exact fun _ hp _ hq => cutFamily_laminar hG.1 f o w hp hq
  · intro i hi
    obtain ⟨u,h,he⟩ := labelledSide_leaf hG.1 f i
    exact ⟨w s(u,f i),u,f i,h,by rw [he]; exact Ne.symm hi,by rw [he]⟩
  · obtain ⟨u,h,he⟩ := labelledSide_leaf hG.1 f o
    refine ⟨w s(f o,u),f o,u,h.symm,?_,?_⟩
    · rw [labelledSide_rev hG.1 f h,he]
      simp
    · rw [labelledSide_rev hG.1 f h,he]

def AllCuts (C : Set (Set α × ℕ)) : Set (Set α × ℕ) :=
  {p | p ∈ C ∨ (p.1ᶜ,p.2) ∈ C}

theorem mem_allCuts_iff (ht : G.IsTree) (f : α ≃ Leaf G) (o : α) (w : Sym2 V → ℕ)
    (S : Set α) (t : ℕ) : (S,t) ∈ AllCuts (cutFamily f o w) ↔
      ∃ u v, G.Adj u v ∧ S = labelledSide f u v ∧ t = w s(u,v) := by
  change ((S,t) ∈ cutFamily f o w ∨ (Sᶜ,t) ∈ cutFamily f o w) ↔ _
  constructor
  · rintro (⟨u,v,h,_,he⟩ | ⟨u,v,h,_,he⟩)
    · exact ⟨u,v,h,Prod.mk.inj he⟩
    · obtain ⟨hs,hw⟩ := Prod.mk.inj he
      refine ⟨v,u,h.symm,?_,?_⟩
      · rw [labelledSide_rev ht f h,← hs,compl_compl]
      · rw [Sym2.eq_swap,hw]
  · rintro ⟨u,v,h,rfl,rfl⟩
    by_cases ho : o ∈ labelledSide f u v
    · right
      refine ⟨v,u,h.symm,?_,?_⟩
      · rw [labelledSide_rev ht f h]
        exact not_not.mpr ho
      · rw [labelledSide_rev ht f h, Sym2.eq_swap]
    · exact Or.inl ⟨u,v,h,ho,rfl⟩

def SameCuts (C D : Set (Set α × ℕ)) : Prop :=
  ∃ π : Equiv.Perm α, ∀ S t, (S,t) ∈ AllCuts C ↔ (π '' S,t) ∈ AllCuts D

theorem ValidCuts.mem_iff {o : α} {C : Set (Set α × ℕ)} (h : ValidCuts o C)
    (S : Set α) (t : ℕ) :
    (S,t) ∈ C ↔ o ∉ S ∧ (S,t) ∈ AllCuts C := by
  refine ⟨fun hp => ⟨h.away _ hp,Or.inl hp⟩,?_⟩
  rintro ⟨hn,hp|hp⟩
  · exact hp
  · exact (h.away _ hp hn).elim

theorem iso_of_sameCuts (hG : IsReducedTree G ℓ) (hH : IsReducedTree H r)
    {f : α ≃ Leaf G} {g : α ≃ Leaf H} {o p : α} {w : Sym2 V → ℕ} {w' : Sym2 W → ℕ}
    (hw : ∀ e ∈ G.edgeSet, ℓ e = ↑(w e)) (hw' : ∀ e ∈ H.edgeSet, r e = ↑(w' e))
    (he : SameCuts (cutFamily f o w) (cutFamily g p w')) :
    ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet, r (Sym2.map φ e) = ℓ e := by
  obtain ⟨π,hπ⟩ := he
  apply iso_of_cutFamily_eq (f := f) (g := π.trans g) (o := o) hG hH hw hw'
  apply Set.ext
  rintro ⟨S,t⟩
  rw [(cutFamily_valid hG f o w hw).mem_iff,
    (cutFamily_valid hH (π.trans g) o w' hw').mem_iff,hπ,mem_allCuts_iff hH.1,mem_allCuts_iff hH.1]
  have eq (u v : W) : (π '' S = labelledSide g u v) ↔ (S = labelledSide (π.trans g) u v) := by
    constructor
    · intro h
      rw [← Set.preimage_image_eq S π.injective,h]
      rfl
    · rintro rfl
      ext i
      obtain ⟨j,rfl⟩ := π.surjective i
      simp [labelledSide]
  simp only [eq]

/-- Purely combinatorial form of the outstanding reconstruction step. -/
def CutReconstruction : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (o p : Fin n) (C D : Set (Set (Fin n) × ℕ)),
    ValidCuts o C → ValidCuts p D → cutRecords C = cutRecords D → SameCuts C D

theorem iso_of_cutReconstruction [DecidableEq V] [DecidableEq W]
    (hrec : CutReconstruction) (hG : IsReducedTree G ℓ) (hH : IsReducedTree H r)
    (w : Sym2 V → ℕ) (w' : Sym2 W → ℕ)
    (hw : ∀ e ∈ G.edgeSet, ℓ e = ↑(w e)) (hw' : ∀ e ∈ H.edgeSet, r e = ↑(w' e))
    (h : lengthLaw G ℓ = lengthLaw H r) :
    ∃ φ : G ≃g H, ∀ e ∈ G.edgeSet, r (Sym2.map φ e) = ℓ e := by
  let n := Fintype.card (Leaf G)
  have hn : 2 ≤ n := hG.2.1
  let f := (Fintype.equivFin (Leaf G)).symm
  let g : Fin n ≃ Leaf H := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]; exact leaf_count_of_lengthLaw hG hH h)
  let o : Fin n := ⟨0,by omega⟩
  exact iso_of_sameCuts hG hH hw hw' (hrec hn o o _ _
    (cutFamily_valid hG f o w hw) (cutFamily_valid hH g o w' hw')
    (cutRecords_eq_of_lengthLaw hG hH f g o o w w' hw hw' h))

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
variable {α : Type} {o : α} {C : Set (Set α × ℕ)} {S T U : Set α} {s t u : ℕ}

def Compatible (S T : Set α) : Prop :=
  ∀ a b x y, a ∈ S → a ∈ T → b ∉ S → b ∉ T → x ∈ S → x ∉ T → y ∉ S → y ∈ T → False

theorem Compatible.left (h : Compatible Sᶜ T) : Compatible S T := by
  intro a b x y ha hb hc hd he hf hg hi
  exact h y x b a hg hi (not_not.mpr he) hf hc hd (not_not.mpr ha) hb

theorem Compatible.right (h : Compatible S Tᶜ) : Compatible S T := by
  intro a b x y ha hb hc hd he hf hg hi
  exact h x y a b he hf hg (not_not.mpr hi) ha (not_not.mpr hb) hc hd

theorem ValidCuts.compatible (h : ValidCuts o C) (hs : (S,s) ∈ C) (ht : (T,t) ∈ C) :
    Compatible S T := by
  intro a b x y ha hb _ _ he hf hg hi
  rcases h.laminar _ hs _ ht ⟨a,ha,hb⟩ with h1 | h2
  · exact hf (h1 he)
  · exact hg (h2 hi)

theorem ValidCuts.all_compatible (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (ht : (T,t) ∈ AllCuts C) : Compatible S T := by
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact h.compatible hs ht
  · exact (h.compatible hs ht).right
  · exact (h.compatible hs ht).left
  · exact (h.compatible hs ht).left.right

theorem ValidCuts.all_nonempty (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    S.Nonempty := by
  rcases hs with hs | hs
  · exact h.nonempty _ hs
  · exact ⟨o,not_not.mp (h.away _ hs)⟩

theorem AllCuts.compl (hs : (S,s) ∈ AllCuts C) : (Sᶜ,s) ∈ AllCuts C := by
  rcases hs with hs | hs
  · right
    change (Sᶜᶜ,s) ∈ C
    rwa [compl_compl]
  · exact Or.inl hs

theorem ValidCuts.all_positive (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) : 0 < s := by
  rcases hs with hs | hs <;> exact h.positive _ hs

theorem ValidCuts.all_functional (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (ht : (S,t) ∈ AllCuts C) : s = t := by
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact congrArg Prod.snd (h.functional _ hs _ ht rfl)
  · exact (h.away _ ht (h.away (S,s) hs)).elim
  · exact (h.away _ hs (h.away (S,t) ht)).elim
  · exact congrArg Prod.snd (h.functional _ hs _ ht rfl)

theorem ValidCuts.all_singleton (h : ValidCuts o C) (i : α) :
    ∃ s, ({i},s) ∈ AllCuts C := by
  by_cases hi : i = o
  · subst i
    obtain ⟨s,hs⟩ := h.root
    exact ⟨s,Or.inr hs⟩
  · obtain ⟨s,hs⟩ := h.singletons i hi
    exact ⟨s,Or.inl hs⟩

theorem ValidCuts.all_laminar_in (h : ValidCuts o C) (hu : (U,u) ∈ AllCuts C)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts C)
    (hSU : S ⊆ U) (hTU : T ⊆ U) (hm : (S ∩ T).Nonempty) : S ⊆ T ∨ T ⊆ S := by
  obtain ⟨a,ha,hb⟩ := hm
  obtain ⟨b,hb'⟩ := h.all_nonempty (AllCuts.compl hu)
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn.1
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hn.2
  exact h.all_compatible hs ht a b x y ha hb (fun h => hb' (hSU h))
    (fun h => hb' (hTU h)) hx hx' hy' hy

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Planted trees on the distal sides of cuts -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree

variable {α : Type} {o : α} {C D : Set (Set α × ℕ)} {S T U : Set α} {t s : ℕ}

def Child (D : Set (Set α × ℕ)) (S T : Set α) : Prop :=
  (∃ s, (T,s) ∈ D) ∧ T ⊂ S ∧ ∀ U, (∃ s, (U,s) ∈ D) → U ⊂ S → T ⊆ U → U ⊆ T

inductive Realizes (D : Set (Set α × ℕ)) : Set α → Branch → Prop where
  | leaf (a : α) (s : ℕ) (mem : ({a},s+1) ∈ D) : Realizes D {a} (.leaf s)
  | node (S : Set α) (s n : ℕ) (c : Fin (n+2) → Branch) (Y : Fin (n+2) → Set α)
      (mem : (S,s+1) ∈ D) (small : ∀ i, Y i ⊂ S)
      (disj : Pairwise (Function.onFun Disjoint Y)) (cover : (⋃ i, Y i) = S)
      (below : ∀ U t, (U,t) ∈ D → U ⊂ S → ∃ i, U ⊆ Y i)
      (children : ∀ i, Realizes D (Y i) (c i)) :
      Realizes D S (.node s n c)

theorem child_above [Finite α] (ht : (T,t) ∈ D) (h : T ⊂ S) :
    ∃ U, Child D S U ∧ T ⊆ U := by
  let A := {U : Set α | (∃ s, (U,s) ∈ D) ∧ U ⊂ S ∧ T ⊆ U}
  obtain ⟨U,hu,hm⟩ := Set.Finite.exists_maximalFor id A (Set.toFinite A)
    ⟨T,⟨t,ht⟩,h,Set.Subset.rfl⟩
  exact ⟨U,⟨hu.1,hu.2.1,fun V hv hv' hUV => hm ⟨hv,hv',hu.2.2.trans hUV⟩ hUV⟩,hu.2.2⟩

theorem child_disjoint (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (ht : Child (AllCuts C) S T) (hu : Child (AllCuts C) S U) (hne : T ≠ U) :
    Disjoint T U := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  obtain ⟨t,ht'⟩ := ht.1
  obtain ⟨u,hu'⟩ := hu.1
  rcases h.all_laminar_in hs ht' hu' ht.2.1.1 hu.2.1.1 ⟨a,ha,hb⟩ with htu | hut
  · exact hne (Set.Subset.antisymm htu (ht.2.2 U hu.1 hu.2.1 htu))
  · exact hne (Set.Subset.antisymm (hu.2.2 T ht.1 ht.2.1 hut) hut)

theorem child_at [Finite α] (h : ValidCuts o C) (hbig : ∀ a, S ≠ {a}) {a : α} (ha : a ∈ S) :
    ∃ T, Child (AllCuts C) S T ∧ a ∈ T := by
  obtain ⟨t,ht⟩ := h.all_singleton a
  have hs : ({a} : Set α) ⊂ S := Set.ssubset_iff_subset_ne.mpr
    ⟨Set.singleton_subset_iff.mpr ha,Ne.symm (hbig a)⟩
  obtain ⟨T,hT,ha⟩ := child_above ht hs
  exact ⟨T,hT,ha rfl⟩

theorem Realizes.stem {b : Branch} (h : Realizes D S b) : (S,b.stem) ∈ D := by
  cases h <;> assumption

theorem Realizes.size [Finite α] {b : Branch} (h : Realizes D S b) :
    b.size = S.ncard := by
  induction h with
  | leaf => simp [Branch.size]
  | node S s n c Y mem small disj cover below children ih =>
    rw [Branch.size, ← cover, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) disj,
      finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl (fun i _ => ih i)

theorem ValidCuts.realizes [Finite α] (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    ∃ b : Branch, Realizes (AllCuts C) S b := by
  classical
  suffices ∀ k : ℕ, ∀ S : Set α, S.ncard ≤ k → ∀ s, (S,s) ∈ AllCuts C →
      ∃ b : Branch, Realizes (AllCuts C) S b from this _ S le_rfl s hs
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA l hl
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h.all_positive hl).ne'
    by_cases hsing : ∃ a, A = {a}
    · obtain ⟨a,rfl⟩ := hsing
      exact ⟨.leaf l, .leaf a l hl⟩
    push Not at hsing
    let I := {T : Set α // Child (AllCuts C) A T}
    let : Fintype I := Fintype.ofFinite I
    have hlarge : 1 < Fintype.card I := by
      obtain ⟨a,ha⟩ := h.all_nonempty hl
      obtain ⟨T,hT,-⟩ := child_at h hsing ha
      obtain ⟨b,hb,hb'⟩ := Set.exists_of_ssubset hT.2.1
      obtain ⟨U,hU,hu⟩ := child_at h hsing hb
      apply Fintype.one_lt_card_iff_nontrivial.mpr
      refine ⟨⟨T,hT⟩,⟨U,hU⟩,fun he => hb' ?_⟩
      have heq : T = U := congrArg Subtype.val he
      rwa [heq]
    let n := Fintype.card I - 2
    let e : Fin (n+2) ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; unfold n; omega)
    let Y := fun i => (e i).val
    have hy (i) : Child (AllCuts C) A (Y i) := (e i).property
    have hb : ∀ i, ∃ b : Branch, Realizes (AllCuts C) (Y i) b := by
      intro i
      obtain ⟨t,ht⟩ := (hy i).1
      exact ih _ (lt_of_lt_of_le (Set.ncard_lt_ncard (hy i).2.1) hA) _ le_rfl t ht
    choose c hc using hb
    refine ⟨.node l n c,.node A l n c Y hl (fun i => (hy i).2.1) ?_ ?_ ?_ hc⟩
    · intro i j hij
      exact child_disjoint h hl (hy i) (hy j) (fun he => hij (e.injective (Subtype.ext he)))
    · apply Set.Subset.antisymm (Set.iUnion_subset fun i => (hy i).2.1.1)
      intro a ha
      obtain ⟨T,hT,ht⟩ := child_at h hsing ha
      apply Set.mem_iUnion.mpr
      exact ⟨e.symm ⟨T,hT⟩, by simpa only [Y,Equiv.apply_symm_apply] using ht⟩
    · intro T t ht hTA
      obtain ⟨U,hU,hTU⟩ := child_above ht hTA
      exact ⟨e.symm ⟨U,hU⟩, by simpa only [Y,Equiv.apply_symm_apply] using hTU⟩

theorem ValidCuts.realizes_exact [Finite α] (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    ∃ b : Branch, Realizes (AllCuts C) S b ∧ b.stem = s ∧ b.size = S.ncard := by
  obtain ⟨b,hb⟩ := h.realizes hs
  exact ⟨b,hb,h.all_functional hb.stem hs,hb.size⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree

variable {α β ι κ : Type} {o : α} {p : β} {C : Set (Set α × ℕ)} {D : Set (Set β × ℕ)}
    {S : Set α} {T : Set β}

structure PartMap (C : Set (Set α × ℕ)) (D : Set (Set β × ℕ))
    (S : Set α) (T : Set β) (f : α → β) (g : β → α) : Prop where
  maps : Set.MapsTo f S T
  inv : Set.LeftInvOn g f S
  cuts : ∀ U t, (U,t) ∈ C → U ⊆ S → (f '' U,t) ∈ D

def PartIso (C : Set (Set α × ℕ)) (D : Set (Set β × ℕ)) (S : Set α) (T : Set β) : Prop :=
  ∃ (f : α → β) (g : β → α), PartMap C D S T f g ∧ PartMap D C T S g f

theorem PartMap.surj {f : α → β} {g : β → α} (h : PartMap C D S T f g)
    (k : PartMap D C T S g f) : f '' S = T := by
  exact Set.Subset.antisymm h.maps.image_subset (fun y hy => ⟨g y,k.maps hy,k.inv hy⟩)

theorem glue_maps (X : ι → Set α) (hd : Pairwise (Function.onFun Disjoint X))
    (f : ι → α → β) (b : β) : ∃ F : α → β, ∀ i, Set.EqOn F (f i) (X i) := by
  classical
  refine ⟨fun x => if h : ∃ i, x ∈ X i then f h.choose x else b, ?_⟩
  intro i x hx
  have h : ∃ i, x ∈ X i := ⟨i,hx⟩
  have he : h.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) h.choose_spec hx
  simp only [dif_pos h,he]

theorem combine_partMap (h : ValidCuts o C)
    {s : ℕ} (hs : (S,s) ∈ AllCuts C) (ht : (T,s) ∈ D)
    (X : ι → Set α) (Y : κ → Set β) (e : ι ≃ κ)
    (cx : (⋃ i, X i) = S) (cy : (⋃ j, Y j) = T)
    (below : ∀ U t, (U,t) ∈ AllCuts C → U ⊂ S → ∃ i, U ⊆ X i)
    {f : ι → α → β} {g : ι → β → α}
    (hf : ∀ i, PartMap (AllCuts C) D (X i) (Y (e i)) (f i) (g i))
    (hg : ∀ i, PartMap D (AllCuts C) (Y (e i)) (X i) (g i) (f i))
    {F : α → β} {G : β → α} (hF : ∀ i, Set.EqOn F (f i) (X i))
    (hG : ∀ i, Set.EqOn G (g i) (Y (e i))) : PartMap (AllCuts C) D S T F G := by
  have hmap : Set.MapsTo F S T := by
    rw [← cx, ← cy]
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [hF i hi]
    exact Set.mem_iUnion.mpr ⟨e i,(hf i).maps hi⟩
  refine ⟨hmap,?_,?_⟩
  · intro x hx
    rw [← cx] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [hF i hi,hG i ((hf i).maps hi),(hf i).inv hi]
  · intro U t hu hus
    by_cases he : U = S
    · subst U
      have heq : F '' S = T := by
        apply Set.Subset.antisymm hmap.image_subset
        intro y hy
        rw [← cy] at hy
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
        obtain ⟨i,rfl⟩ := e.surjective j
        have hi := (hg i).maps hj
        refine ⟨g i y,by rw [← cx]; exact Set.mem_iUnion.mpr ⟨i,hi⟩,?_⟩
        rw [hF i hi,(hg i).inv hj]
      rwa [heq,h.all_functional hu hs]
    · obtain ⟨i,hi⟩ := below U t hu (Set.ssubset_iff_subset_ne.mpr ⟨hus,he⟩)
      rw [Set.EqOn.image_eq ((hF i).mono hi)]
      exact (hf i).cuts _ _ hu hi

theorem PartIso.node (h : ValidCuts o C) (k : ValidCuts p D)
    {s : ℕ} (hs : (S,s) ∈ AllCuts C) (ht : (T,s) ∈ AllCuts D)
    (X : ι → Set α) (Y : κ → Set β) (e : ι ≃ κ)
    (dx : Pairwise (Function.onFun Disjoint X)) (dy : Pairwise (Function.onFun Disjoint Y))
    (cx : (⋃ i, X i) = S) (cy : (⋃ j, Y j) = T)
    (bx : ∀ U t, (U,t) ∈ AllCuts C → U ⊂ S → ∃ i, U ⊆ X i)
    (by' : ∀ U t, (U,t) ∈ AllCuts D → U ⊂ T → ∃ i, U ⊆ Y i)
    (hiso : ∀ i, PartIso (AllCuts C) (AllCuts D) (X i) (Y (e i))) :
    PartIso (AllCuts C) (AllCuts D) S T := by
  unfold PartIso at hiso
  choose f g hf hg using hiso
  let g' := fun j => g (e.symm j)
  let f' := fun j => f (e.symm j)
  obtain ⟨F,hF⟩ := glue_maps X dx f p
  obtain ⟨G,hG⟩ := glue_maps Y dy g' o
  refine ⟨F,G,combine_partMap h hs ht X Y e cx cy bx hf hg hF ?_,?_⟩
  · intro i
    simpa only [g',Equiv.symm_apply_apply] using hG (e i)
  · apply combine_partMap k ht hs Y X e.symm cy cx by' (f := g') (g := f') _ _ hG
    · exact fun j => hF (e.symm j)
    · intro j
      simpa only [g',f',Equiv.apply_symm_apply] using hg (e.symm j)
    · intro j
      simpa only [g',f',Equiv.apply_symm_apply] using hf (e.symm j)

theorem singleton_partMap (h : ValidCuts o C) {x : α} {y : β} {s : ℕ}
    (hx : ({x},s) ∈ AllCuts C) (hy : ({y},s) ∈ D) :
    PartMap (AllCuts C) D {x} {y} (fun _ => y) (fun _ => x) := by
  refine ⟨fun _ _ => rfl,fun _ ha => Eq.symm ha,?_⟩
  intro U t hu hU
  have heq : U = {x} := by
    obtain ⟨z,hz⟩ := h.all_nonempty hu
    have hz' : z = x := hU hz
    subst z
    exact Set.Subset.antisymm hU (Set.singleton_subset_iff.mpr hz)
  subst U
  rw [Set.image_singleton,h.all_functional hu hx]
  exact hy

theorem partIso_of_same (h : ValidCuts o C) (k : ValidCuts p D)
    {a b : Branch} (hab : a.Same b)
    (ha : Realizes (AllCuts C) S a) (hb : Realizes (AllCuts D) T b) :
    PartIso (AllCuts C) (AllCuts D) S T := by
  induction hab generalizing S T with
  | leaf s =>
    cases ha with
    | leaf x _ hx =>
      cases hb with
      | leaf y _ hy =>
        exact ⟨fun _ => y,fun _ => x,singleton_partMap h hx hy,singleton_partMap k hy hx⟩
  | node e _ ih =>
    cases ha with
    | node S s n a X hs _ dx cx bx chx =>
      cases hb with
      | node T _ m b Y ht _ dy cy by' chy =>
        exact PartIso.node h k hs ht X Y e dx dy cx cy bx by' (fun i => ih i (chx i) (chy (e i)))

theorem partIso_of_poly (h : ValidCuts o C) (k : ValidCuts p D)
    {a b : Branch} (ha : Realizes (AllCuts C) S a) (hb : Realizes (AllCuts D) T b)
    (he : a.poly = b.poly) : PartIso (AllCuts C) (AllCuts D) S T :=
  partIso_of_same h k (Branch.same_of_poly a b he) ha hb

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord

variable {α : Type} [Finite α]

noncomputable def labels (S : Set α) : Finset α := (Set.toFinite S).toFinset

@[simp] theorem coe_labels (S : Set α) : (labels S : Set α) = S :=
  Set.Finite.coe_toFinset _

@[simp] theorem mem_labels {x : α} {S : Set α} : x ∈ labels S ↔ x ∈ S :=
  Set.Finite.mem_toFinset _

variable [DecidableEq α]

theorem labels_union (S T : Set α) : labels (S ∪ T) = labels S ∪ labels T := by
  ext
  simp

theorem hist_many {n : ℕ} (X : Fin n → Set α) (f : Fin n → Set α → ℕ)
    (hd : Pairwise (Function.onFun Disjoint X))
    (hloc : ∀ i A B, (∀ x ∈ X i, x ∈ A ↔ x ∈ B) → f i A = f i B) :
    hist (labels (⋃ i, X i)) (fun A => ∑ i, f i A) =
      many (fun i => hist (labels (X i)) (fun A => f i A)) := by
  induction n with
  | zero =>
    have h0 : labels (⋃ i, X i) = ∅ := by ext x; simp
    rw [h0,hist_empty,many]
  | succ n ih =>
    let Y := fun i : Fin n => X i.succ
    let g := fun i : Fin n => f i.succ
    have hY : Pairwise (Function.onFun Disjoint Y) :=
      fun _ _ hn => hd (fun he => hn (Fin.succ_injective _ he))
    have hu : (⋃ i, X i) = X 0 ∪ (⋃ i, Y i) := by
      ext x
      simp only [Set.mem_iUnion,Set.mem_union]
      constructor
      · rintro ⟨i,hi⟩
        cases i using Fin.cases with
        | zero => exact Or.inl hi
        | succ j => exact Or.inr ⟨j,hi⟩
      · rintro (hx|⟨i,hi⟩)
        · exact ⟨0,hx⟩
        · exact ⟨i.succ,hi⟩
    have hdis : Disjoint (X 0) (⋃ i, Y i) :=
      Set.disjoint_iUnion_right.mpr (fun i => hd (Fin.succ_ne_zero i).symm)
    have hdi : Disjoint (labels (X 0)) (labels (⋃ i, Y i)) := by
      rwa [← Finset.disjoint_coe,coe_labels,coe_labels]
    rw [hu,labels_union,many,← ih Y g hY (fun i => hloc i.succ)]
    apply hist_union hdi
    intro A ha B hb
    have ha' : (A : Set α) ⊆ X 0 := fun _ hx => mem_labels.mp (ha hx)
    have hb' : (B : Set α) ⊆ ⋃ i, Y i := fun _ hx => mem_labels.mp (hb hx)
    rw [Fin.sum_univ_succ,Finset.coe_union]
    congr 1
    · apply hloc
      intro x hx
      exact ⟨fun h => h.elim id (fun k => (Set.disjoint_left.mp hdis hx (hb' k)).elim),
        fun h => Or.inl h⟩
    · apply Finset.sum_congr rfl
      intro i _
      apply hloc i.succ
      intro x hx
      have hY' : x ∈ ⋃ i, Y i := Set.mem_iUnion.mpr ⟨i,hx⟩
      exact ⟨fun h => h.elim (fun k => (Set.disjoint_left.mp hdis (ha' k) hY').elim) id,
        fun h => Or.inr h⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree
variable {α ι : Type} {o : α} {C D : Set (Set α × ℕ)} {S A : Set α} {s : ℕ}

theorem ValidCuts.all_finite (h : ValidCuts o C) : (AllCuts C).Finite := by
  have hf := h.finite.union (h.finite.image (fun p => (p.1ᶜ,p.2)))
  apply hf.subset
  rintro ⟨S,s⟩ (hp | hp)
  · exact Or.inl hp
  · exact Or.inr ⟨(Sᶜ,s),hp,by simp⟩

open scoped Classical in
noncomputable def plantedTerm (S A : Set α) (p : Set α × ℕ) : ℕ :=
  if p.1 ⊆ S ∧ (p.1 ∩ A).Nonempty then p.2 else 0

noncomputable def plantedSpan (D : Set (Set α × ℕ)) (S A : Set α) : ℕ :=
  ∑ᶠ p ∈ D, plantedTerm S A p

theorem plantedSpan_eq_sum (hd : D.Finite) (S A : Set α) :
    plantedSpan D S A = ∑ p ∈ hd.toFinset, plantedTerm S A p :=
  finsum_mem_eq_finite_toFinset_sum _ hd

@[simp] theorem plantedSpan_empty (D : Set (Set α × ℕ)) (S : Set α) :
    plantedSpan D S ∅ = 0 := by
  simp [plantedSpan,plantedTerm]

theorem plantedSpan_congr (D : Set (Set α × ℕ)) (S A B : Set α)
    (h : ∀ x ∈ S, x ∈ A ↔ x ∈ B) : plantedSpan D S A = plantedSpan D S B := by
  have he : plantedTerm S A = plantedTerm S B := by
    funext p
    by_cases hp : p.1 ⊆ S
    · have hi : p.1 ∩ A = p.1 ∩ B := by
        ext x
        exact and_congr_right (fun hx => h x (hp hx))
      unfold plantedTerm
      split <;> split <;> grind
    · simp [plantedTerm,hp]
  rw [plantedSpan,plantedSpan,he]

theorem plantedTerm_partition [Fintype ι] (h : ValidCuts o C)
    (hs : (S,s) ∈ AllCuts C) (Y : ι → Set α)
    (small : ∀ i, Y i ⊂ S) (disj : Pairwise (Function.onFun Disjoint Y))
    (below : ∀ U t, (U,t) ∈ AllCuts C → U ⊂ S → ∃ i, U ⊆ Y i)
    (ha : A ⊆ S) (hna : A.Nonempty) (p : Set α × ℕ) (hp : p ∈ AllCuts C)
    [Decidable (p = (S,s))] :
    plantedTerm S A p = (∑ i, plantedTerm (Y i) A p) + if p = (S,s) then s else 0 := by
  classical
  by_cases he : p = (S,s)
  · subst p
    have hz : ∀ i, ¬S ⊆ Y i := fun i => (small i).2
    simp [plantedTerm,hz, Set.inter_eq_self_of_subset_right ha,hna]
  rw [if_neg he,add_zero]
  by_cases hS : p.1 ⊆ S
  · have hne : p.1 ≠ S := by
      intro heq
      apply he
      exact Prod.ext heq (h.all_functional hp (by rwa [heq]))
    obtain ⟨i,hi⟩ := below p.1 p.2 hp (Set.ssubset_iff_subset_ne.mpr ⟨hS,hne⟩)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [plantedTerm,hS,hi]
    · intro j _ hji
      obtain ⟨x,hx⟩ := h.all_nonempty (S := p.1) (s := p.2) hp
      have hn : ¬ p.1 ⊆ Y j := fun hj => Set.disjoint_left.mp (disj hji) (hj hx) (hi hx)
      simp [plantedTerm,hn]
  · have hn (i) : ¬ p.1 ⊆ Y i := fun hi => hS (hi.trans (small i).1)
    simp [plantedTerm,hS,hn]

theorem plantedSpan_partition [Fintype ι] (h : ValidCuts o C)
    (hs : (S,s) ∈ AllCuts C) (Y : ι → Set α)
    (small : ∀ i, Y i ⊂ S) (disj : Pairwise (Function.onFun Disjoint Y))
    (below : ∀ U t, (U,t) ∈ AllCuts C → U ⊂ S → ∃ i, U ⊆ Y i)
    (ha : A ⊆ S) (hna : A.Nonempty) :
    plantedSpan (AllCuts C) S A = (∑ i, plantedSpan (AllCuts C) (Y i) A) + s := by
  classical
  simp only [plantedSpan_eq_sum h.all_finite]
  rw [Finset.sum_comm (s := Finset.univ)]
  have hm : (S,s) ∈ h.all_finite.toFinset := h.all_finite.mem_toFinset.mpr hs
  calc
    _ = ∑ p ∈ h.all_finite.toFinset,
        ((∑ i, plantedTerm (Y i) A p) + if p = (S,s) then s else 0) := by
      exact Finset.sum_congr rfl (fun p hp => plantedTerm_partition h hs Y small disj below
        ha hna p (h.all_finite.mem_toFinset.mp hp))
    _ = _ := by rw [Finset.sum_add_distrib]; simp [hm]

variable [Finite α] [DecidableEq α]

theorem Realizes.hist_eq_full (h : ValidCuts o C)
    {b : Branch} (hb : Realizes (AllCuts C) S b) :
    hist (labels S) (fun A => plantedSpan (AllCuts C) S A) = full b := by
  induction hb with
  | leaf a s hs =>
    have hbelow : ∀ U t, (U,t) ∈ AllCuts C → U ⊂ {a} → ∃ _ : Empty, U ⊆ (∅ : Set α) := by
      intro U t hu hu'
      obtain ⟨z,hz⟩ := h.all_nonempty hu
      have he : z = a := hu'.1 hz
      subst z
      exact (hu'.2 (Set.singleton_subset_iff.mpr hz)).elim
    have he : plantedSpan (AllCuts C) {a} {a} = s + 1 := by
      simpa using plantedSpan_partition h hs (fun _ : Empty => (∅ : Set α))
        (fun i => i.elim) (fun i => i.elim) hbelow (Set.Subset.rfl) (Set.singleton_nonempty a)
    have he' : labels {a} = {a} := by ext; simp
    rw [he',hist_step (Finset.singleton_nonempty a),Finset.sum_singleton,full]
    simp [he,← push_atom,shift_push]
  | node S s n c Y hs small disj cover below children ih =>
    rw [full]
    let g := fun A : Finset α => ∑ i, plantedSpan (AllCuts C) (Y i) A
    have hg : hist (labels S) g = many (fun i => full (c i)) := by
      have hm := hist_many Y (fun i A => plantedSpan (AllCuts C) (Y i) A) disj
        (fun i => plantedSpan_congr (AllCuts C) (Y i))
      rw [cover] at hm
      simpa only [ih] using hm
    rw [← hg]
    apply hist_shift
    · simp
    · simp [g]
    · intro T ht hT
      exact plantedSpan_partition h hs Y small disj below
        (fun _ hx => mem_labels.mp (ht hx)) hT

theorem partIso_of_planted_hist {β : Type} [Finite β] [DecidableEq β]
    {p : β} {E : Set (Set β × ℕ)} {T : Set β} {t : ℕ}
    (h : ValidCuts o C) (k : ValidCuts p E)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts E)
    (he : hist (labels S) (fun A => plantedSpan (AllCuts C) S A) =
      hist (labels T) (fun A => plantedSpan (AllCuts E) T A)) :
    PartIso (AllCuts C) (AllCuts E) S T := by
  obtain ⟨a,ha⟩ := h.realizes hs
  obtain ⟨b,hb⟩ := k.realizes ht
  rw [ha.hist_eq_full h,hb.hist_eq_full k] at he
  exact partIso_of_same h k (full_complete he) ha hb

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord

variable {α : Type} {o p : α} {C D : Set (Set α × ℕ)} {S T U : Set α} {s t u : ℕ}

theorem Compatible.cases (h : Compatible S U) :
    U ⊆ S ∨ U ⊆ Sᶜ ∨ Uᶜ ⊆ S ∨ Uᶜ ⊆ Sᶜ := by
  by_contra! hs
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hs.1
  obtain ⟨a,ha,ha'⟩ := Set.not_subset.mp hs.2.1
  obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp hs.2.2.1
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hs.2.2.2
  exact h a b x y (not_not.mp ha') ha hb' hb (not_not.mp hx') hx hy' hy

theorem piecewise_left {f g f' g' : α → α} [∀ i, Decidable (i ∈ S)] [∀ i, Decidable (i ∈ T)]
    (h : PartMap C D S T f g) (h' : PartMap C D Sᶜ Tᶜ f' g') :
    Function.LeftInverse (T.piecewise g g') (S.piecewise f f') := by
  intro x
  by_cases hx : x ∈ S
  · rw [S.piecewise_eqOn f f' hx,T.piecewise_eqOn g g' (h.maps hx),h.inv hx]
  · rw [S.piecewise_eqOn_compl f f' hx,T.piecewise_eqOn_compl g g' (h'.maps hx),h'.inv hx]

theorem carry_join {f g f' g' : α → α} (h : ValidCuts o C)
    (hs : (S,s) ∈ AllCuts C) (π : Equiv.Perm α)
    (hf : PartMap (AllCuts C) (AllCuts D) S T f g)
    (hf' : PartMap (AllCuts C) (AllCuts D) Sᶜ Tᶜ f' g')
    (hπ : Set.EqOn π f S) (hπ' : Set.EqOn π f' Sᶜ)
    (hu : (U,u) ∈ AllCuts C) : (π '' U,u) ∈ AllCuts D := by
  have aux (A : Set α) (ha : (A,u) ∈ AllCuts C) (hsub : A ⊆ S ∨ A ⊆ Sᶜ) :
      (π '' A,u) ∈ AllCuts D := by
    rcases hsub with h1 | h2
    · rw [(hπ.mono h1).image_eq]
      exact hf.cuts _ _ ha h1
    · rw [(hπ'.mono h2).image_eq]
      exact hf'.cuts _ _ ha h2
  rcases (h.all_compatible hs hu).cases with h₁ | h₂ | h₃
  · exact aux U hu (Or.inl h₁)
  · exact aux U hu (Or.inr h₂)
  · have hc := AllCuts.compl (aux Uᶜ (AllCuts.compl hu) h₃)
    rwa [π.image_compl,compl_compl] at hc

theorem sameCuts_of_parts (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hx : PartIso (AllCuts C) (AllCuts D) S T)
    (hy : PartIso (AllCuts C) (AllCuts D) Sᶜ Tᶜ) : SameCuts C D := by
  classical
  obtain ⟨f,g,hf,hg⟩ := hx
  obtain ⟨f',g',hf',hg'⟩ := hy
  let π : Equiv.Perm α := ⟨S.piecewise f f',T.piecewise g g',
    piecewise_left hf hf',piecewise_left hg hg'⟩
  refine ⟨π,fun U u => ⟨carry_join h hs π hf hf' (S.piecewise_eqOn ..)
    (S.piecewise_eqOn_compl ..),?_⟩⟩
  intro hu
  have hc := carry_join k ht π.symm hg hg' (T.piecewise_eqOn ..) (T.piecewise_eqOn_compl ..) hu
  rwa [Equiv.symm_image_image] at hc

variable [Finite α] [DecidableEq α]

noncomputable def plantedHist (C : Set (Set α × ℕ)) (S : Set α) : W :=
  hist (labels S) (fun A => plantedSpan (AllCuts C) S A)

theorem sameCuts_of_planted (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hx : plantedHist C S = plantedHist D T)
    (hy : plantedHist C Sᶜ = plantedHist D Tᶜ) : SameCuts C D :=
  sameCuts_of_parts h k hs ht (partIso_of_planted_hist h k hs ht hx)
    (partIso_of_planted_hist h k (AllCuts.compl hs) (AllCuts.compl ht) hy)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
variable {α : Type} {C D : Set (Set α × ℕ)} {A B S T : Set α} {o : α}

theorem plantedSpan_union (hd : D.Finite) (h : Disjoint S T) (ha : A ⊆ S) (hb : B ⊆ T)
    (hcut : ∀ p ∈ D, p.1 ⊆ S ∪ T → p.1 ⊆ S ∨ p.1 ⊆ T) :
    plantedSpan D (S ∪ T) (A ∪ B) = plantedSpan D S A + plantedSpan D T B := by
  simp only [plantedSpan_eq_sum hd,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hm := hcut p (hd.mem_toFinset.mp hp)
  have hs : p.1 ⊆ S → ¬ (p.1 ∩ B).Nonempty := by
    rintro hs ⟨x,hx,hy⟩
    exact Set.disjoint_left.mp h (hs hx) (hb hy)
  have ht : p.1 ⊆ T → ¬ (p.1 ∩ A).Nonempty := by
    rintro ht ⟨x,hx,hy⟩
    exact Set.disjoint_left.mp h (ha hy) (ht hx)
  have hs' : p.1 ⊆ S → p.1 ⊆ S ∪ T := fun hs => hs.trans Set.subset_union_left
  have ht' : p.1 ⊆ T → p.1 ⊆ S ∪ T := fun ht => ht.trans Set.subset_union_right
  have hi : (p.1 ∩ (A ∪ B)).Nonempty ↔ (p.1 ∩ A).Nonempty ∨ (p.1 ∩ B).Nonempty := by
    rw [Set.inter_union_distrib_left,Set.union_nonempty]
  have he : (p.1 ⊆ S ∪ T ∧ (p.1 ∩ (A ∪ B)).Nonempty) ↔
      (p.1 ⊆ S ∧ (p.1 ∩ A).Nonempty) ∨ (p.1 ⊆ T ∧ (p.1 ∩ B).Nonempty) := by
    constructor
    · rintro ⟨hu,hiu⟩
      rcases hm hu with h1 | h2
      · exact Or.inl ⟨h1,(hi.mp hiu).resolve_right (hs h1)⟩
      · exact Or.inr ⟨h2,(hi.mp hiu).resolve_left (ht h2)⟩
    · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
      · exact ⟨hs' h1,hi.mpr (Or.inl h2)⟩
      · exact ⟨ht' h1,hi.mpr (Or.inr h2)⟩
  unfold plantedTerm
  by_cases h1 : p.1 ⊆ S ∧ (p.1 ∩ A).Nonempty
  · rw [if_pos (he.mpr (Or.inl h1)),if_pos h1,if_neg (fun h2 => hs h1.1 h2.2),add_zero]
  · rw [if_neg h1,zero_add]
    by_cases h2 : p.1 ⊆ T ∧ (p.1 ∩ B).Nonempty
    · rw [if_pos (he.mpr (Or.inr h2)),if_pos h2]
    · rw [if_neg (fun hp => h2 ((he.mp hp).resolve_left h1)),if_neg h2]

def reverseCut (p : Set α × ℕ) : Set α × ℕ := (p.1ᶜ,p.2)

theorem reverseCut_involutive : Function.Involutive (@reverseCut α) := by
  rintro ⟨S,s⟩
  simp [reverseCut]

theorem allCuts_union (C : Set (Set α × ℕ)) : AllCuts C = C ∪ reverseCut '' C := by
  ext p
  change p ∈ C ∨ reverseCut p ∈ C ↔ p ∈ C ∨ p ∈ reverseCut '' C
  refine or_congr_right  ⟨fun h => ⟨reverseCut p,h,reverseCut_involutive p⟩,?_⟩
  rintro ⟨q,hq,rfl⟩
  rwa [reverseCut_involutive]

theorem ValidCuts.reverse_disjoint (h : ValidCuts o C) : Disjoint C (reverseCut '' C) := by
  apply Set.disjoint_left.mpr
  rintro p hp ⟨q,hq,rfl⟩
  exact h.away _ hp (h.away q hq)

theorem ValidCuts.sum_allCuts (h : ValidCuts o C) (f : Set α × ℕ → ℕ) :
    ∑ᶠ p ∈ AllCuts C, f p = ∑ᶠ p ∈ C, (f p + f (reverseCut p)) := by
  rw [allCuts_union, finsum_mem_union h.reverse_disjoint h.finite (h.finite.image _),
    finsum_mem_image reverseCut_involutive.injective.injOn,finsum_mem_add_distrib h.finite]

theorem ValidCuts.sum_allCuts_finset (h : ValidCuts o C) (f : Set α × ℕ → ℕ) :
    ∑ᶠ p ∈ AllCuts C, f p = ∑ p ∈ h.finite.toFinset, (f p + f (reverseCut p)) := by
  rw [h.sum_allCuts, finsum_mem_eq_finite_toFinset_sum _ h.finite]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Restriction and compression after removing leaves -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths

variable {α β : Type} {C : Set (Set α × ℕ)} {o : α} {f : β → α} {b : β}
    {S : Set β} {s : ℕ}

open scoped Classical in
noncomputable def traceWeight (C : Set (Set α × ℕ)) (f : β → α) (S : Set β) : ℕ :=
  ∑ᶠ p ∈ AllCuts C, if f ⁻¹' p.1 = S then p.2 else 0

/-- Induce a split family along an injection and suppress unbranched paths by summing lengths. -/
def compress (C : Set (Set α × ℕ)) (f : β → α) (b : β) : Set (Set β × ℕ) :=
  {p | p.1.Nonempty ∧ b ∉ p.1 ∧ p.2 = traceWeight C f p.1 ∧
    ∃ q ∈ AllCuts C, f ⁻¹' q.1 = p.1}

theorem traceWeight_sum (h : ValidCuts o C) (f : β → α) (S : Set β)
    [DecidablePred (fun p : Set α × ℕ => f ⁻¹' p.1 = S)] :
    traceWeight C f S = ∑ p ∈ h.all_finite.toFinset, if f ⁻¹' p.1 = S then p.2 else 0 := by
  unfold traceWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ h.all_finite]
  apply Finset.sum_congr rfl;intro p _;split_ifs <;> rfl

theorem traceWeight_compl (h : ValidCuts o C) (f : β → α) (S : Set β) :
    traceWeight C f Sᶜ = traceWeight C f S := by
  classical
  unfold traceWeight
  rw [h.sum_allCuts_finset,h.sum_allCuts_finset]
  apply Finset.sum_congr rfl
  intro p _
  have he : f ⁻¹' p.1 = Sᶜ ↔ f ⁻¹' p.1ᶜ = S := by
    change f ⁻¹' p.1 = Sᶜ ↔ (f ⁻¹' p.1)ᶜ = S
    constructor
    · intro hh;rw [hh,compl_compl]
    · intro hh;rw [← hh,compl_compl]
  have he' : f ⁻¹' p.1ᶜ = Sᶜ ↔ f ⁻¹' p.1 = S := by
    change (f ⁻¹' p.1)ᶜ = Sᶜ ↔ _
    exact compl_inj_iff
  simp only [reverseCut,he,he',add_comm]
  congr 1

theorem traceWeight_pos (h : ValidCuts o C) (f : β → α) {q : Set α × ℕ}
    (hq : q ∈ AllCuts C) : 0 < traceWeight C f (f ⁻¹' q.1) := by
  classical
  rw [traceWeight_sum h]
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨q,h.all_finite.mem_toFinset.mpr hq,by rw [if_pos rfl]; exact h.all_positive hq⟩

theorem compress_valid [Nontrivial β] (h : ValidCuts o C)
    (hf : Function.Injective f) (b : β) : ValidCuts b (compress C f b) := by
  classical
  have hsing (i : β) : ∃ q ∈ AllCuts C, f ⁻¹' q.1 = {i} := by
    obtain ⟨s,hs⟩ := h.all_singleton (f i)
    exact ⟨({f i},s),hs,by ext x;exact hf.eq_iff⟩
  constructor
  · apply (h.all_finite.image (fun q => (f ⁻¹' q.1,traceWeight C f (f ⁻¹' q.1)))).subset
    rintro ⟨S,s⟩ ⟨_,_,he,q,hq,hq'⟩
    exact ⟨q,hq,Prod.ext hq' (by change traceWeight C f (f ⁻¹' q.1) = _;rw [hq'];exact he.symm)⟩
  · exact fun _ hp => hp.2.1
  · exact fun _ hp => hp.1
  · rintro p ⟨_,_,he,q,hq,hq'⟩
    rw [he,← hq']
    exact traceWeight_pos h f hq
  · intro p hp q hq he
    exact Prod.ext he (by rw [hp.2.2.1,hq.2.2.1,he])
  · rintro p ⟨_,hp,_,q,hq,he⟩ r ⟨_,hr,_,w,hw,hf'⟩ ⟨a,ha,ha'⟩
    rw [← he] at hp ha
    rw [← hf'] at hr ha'
    by_contra! hn
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn.1
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hn.2
    rw [← he] at hx hy'
    rw [← hf'] at hy hx'
    exact h.all_compatible (S := q.1) (s := q.2) (T := w.1) (t := w.2) hq hw
      (f a) (f b) (f x) (f y) ha ha' hp hr hx hx' hy' hy
  · intro i hi
    exact ⟨traceWeight C f {i},Set.singleton_nonempty i,hi.symm,rfl,hsing i⟩
  · obtain ⟨i,hi⟩ := exists_ne b
    obtain ⟨q,hq,he⟩ := hsing b
    refine ⟨traceWeight C f ({b} : Set β)ᶜ,⟨i,hi⟩,not_not.mpr rfl,rfl,reverseCut q,
      AllCuts.compl (S := q.1) (s := q.2) hq,?_⟩
    exact congrArg Compl.compl he

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
variable {α β : Type} {C : Set (Set α × ℕ)} {o : α} {f : β → α} {b : β}
    {S : Set β} {s : ℕ}

theorem HitsBoth.compl_iff (A S : Set α) : HitsBoth A Sᶜ ↔ HitsBoth A S := by
  simp only [HitsBoth,compl_compl,and_comm]

theorem hitsBoth_preimage (A : Set β) (S : Set α) (f : β → α) :
    HitsBoth A (f ⁻¹' S) ↔ HitsBoth (f '' A) S := by
  have aux (T : Set α) : (A ∩ f ⁻¹' T).Nonempty ↔ (f '' A ∩ T).Nonempty := by
    constructor
    · rintro ⟨x,hx,hy⟩; exact ⟨f x,⟨x,hx,rfl⟩,hy⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,hy⟩;exact ⟨x,hx,hy⟩
  exact and_congr (aux S) (aux Sᶜ)

open scoped Classical in
noncomputable def traceSummand (f : β → α) (b : β) (A : Set β) (q : Set α × ℕ) : ℕ :=
  if b ∉ f ⁻¹' q.1 ∧ HitsBoth A (f ⁻¹' q.1) then q.2 else 0

open scoped Classical in
theorem cutSpan_sum (h : ValidCuts o C) (A : Set α) :
    cutSpan C A = ∑ q ∈ h.finite.toFinset, if HitsBoth A q.1 then q.2 else 0 := by
  have hf : {q ∈ C | HitsBoth A q.1}.Finite := h.finite.subset (fun _ h => h.1)
  have he : hf.toFinset = h.finite.toFinset.filter (fun p => HitsBoth A p.1) := by
    ext; simp
  rw [cutSpan, finsum_mem_eq_finite_toFinset_sum _ hf,he, Finset.sum_filter]

theorem cutSpan_compress [Nontrivial β] (h : ValidCuts o C) (hf : Function.Injective f)
    (b : β) (A : Set β) :
    cutSpan (compress C f b) A = cutSpan C (f '' A) := by
  classical
  have hD := compress_valid h hf b
  have hF : {p ∈ compress C f b | HitsBoth A p.1}.Finite := hD.finite.subset (fun _ hp => hp.1)
  let F := hF.toFinset
  have he (p) (hp : p ∈ F) : p.2 = ∑ q ∈ h.all_finite.toFinset,
      if f ⁻¹' q.1 = p.1 then q.2 else 0 :=
    (hF.mem_toFinset.mp hp).1.2.2.1.trans (traceWeight_sum h f p.1)
  have hq (q) (hq : q ∈ h.all_finite.toFinset) :
      (∑ p ∈ F, if f ⁻¹' q.1 = p.1 then q.2 else 0) = traceSummand f b A q := by
    unfold traceSummand
    split
    · rename_i hcond
      let p := (f ⁻¹' q.1,traceWeight C f (f ⁻¹' q.1))
      have hp : p ∈ F := by
        obtain ⟨x,_,hx⟩ := hcond.2.1
        exact hF.mem_toFinset.mpr ⟨⟨⟨x,hx⟩,hcond.1,rfl,q,h.all_finite.mem_toFinset.mp hq,rfl⟩,
          hcond.2⟩
      rw [Finset.sum_eq_single_of_mem p hp,if_pos rfl]
      intro r hr hne
      exact if_neg (fun hr' => hne (hD.functional r (hF.mem_toFinset.mp hr).1 p
        (hF.mem_toFinset.mp hp).1 hr'.symm))
    · rename_i hn
      apply Finset.sum_eq_zero
      intro p hp
      apply if_neg
      intro hp'
      have hm := hF.mem_toFinset.mp hp
      exact hn (hp' ▸ And.intro hm.1.2.1 hm.2)
  have he' : cutSpan (compress C f b) A = ∑ᶠ q ∈ AllCuts C, traceSummand f b A q := by
    rw [cutSpan, finsum_mem_eq_finite_toFinset_sum _ hF,Finset.sum_congr rfl he,Finset.sum_comm,
      finsum_mem_eq_finite_toFinset_sum _ h.all_finite]
    exact Finset.sum_congr rfl hq
  rw [he',h.sum_allCuts_finset,cutSpan_sum h]
  apply Finset.sum_congr rfl
  intro q _
  have hh := hitsBoth_preimage A q.1 f
  have hh' : HitsBoth A (f ⁻¹' q.1ᶜ) ↔ HitsBoth (f '' A) q.1 :=
    (HitsBoth.compl_iff A (f ⁻¹' q.1)).trans hh
  unfold traceSummand
  by_cases hhit : HitsBoth (f '' A) q.1
  · rw [if_pos hhit]
    by_cases hq : b ∈ f ⁻¹' q.1
    · have hno : b ∉ f ⁻¹' q.1ᶜ := not_not.mpr hq
      erw [if_neg (fun h => h.1 hq),if_pos (And.intro hno (hh'.mpr hhit)),zero_add]
      rfl
    · erw [if_pos (And.intro hq (hh.mpr hhit)),if_neg (fun h => h.1 hq),add_zero]
  · erw [if_neg hhit,if_neg (fun h => hhit (hh.mp h.2)),if_neg (fun h => hhit (hh'.mp h.2)),add_zero]


theorem traceWeight_pos_iff (h : ValidCuts o C) (f : β → α) (S : Set β) :
    0 < traceWeight C f S ↔ ∃ q ∈ AllCuts C, f ⁻¹' q.1 = S := by
  classical
  constructor
  · intro hp
    by_contra! hn
    rw [traceWeight_sum h] at hp
    exact hp.ne' (Finset.sum_eq_zero (fun q hq => if_neg (hn q (h.all_finite.mem_toFinset.mp hq))))
  · rintro ⟨q,hq,rfl⟩
    exact traceWeight_pos h f hq

theorem all_compress_iff [Nontrivial β] (h : ValidCuts o C) (hf : Function.Injective f)
    (b : β) (S : Set β) (s : ℕ) :
    (S,s) ∈ AllCuts (compress C f b) ↔
      S.Nonempty ∧ Sᶜ.Nonempty ∧ 0 < s ∧ s = traceWeight C f S := by
  have hk := compress_valid h hf b
  constructor
  · intro hs
    refine ⟨hk.all_nonempty hs,hk.all_nonempty (AllCuts.compl hs),hk.all_positive hs,?_⟩
    rcases hs with h₁ | h₂
    · exact h₁.2.2.1
    · exact Eq.trans h₂.2.2.1 (traceWeight_compl h f S)
  · rintro ⟨hS,hS',hp,rfl⟩
    by_cases hb : b ∈ S
    · right
      change (Sᶜ,traceWeight C f S) ∈ compress C f b
      refine ⟨hS',not_not.mpr hb,(traceWeight_compl h f S).symm,?_⟩
      rw [← traceWeight_pos_iff h,traceWeight_compl h]
      exact hp
    · left
      exact ⟨hS,hb,rfl,(traceWeight_pos_iff h f S).mp hp⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
variable {α β : Type} {C : Set (Set α × ℕ)} {o : α} {f : β → α}
    {S U : Set α} {s u : ℕ}

theorem ValidCuts.sum_reverse (h : ValidCuts o C) (F : Set α × ℕ → ℕ) :
    ∑ᶠ q ∈ AllCuts C, F (reverseCut q) = ∑ᶠ q ∈ AllCuts C, F q := by
  rw [h.sum_allCuts_finset, h.sum_allCuts_finset F]
  apply Finset.sum_congr rfl
  intro q _
  rw [reverseCut_involutive,add_comm]

theorem preimage_split (h : Compatible S U) (hf : Function.Injective f)
    (hr : Set.range f = S) {P : Set β} (hp : P.Nonempty) (hp' : Pᶜ.Nonempty) :
    f ⁻¹' U = P ↔ U = f '' P ∨ Uᶜ = f '' Pᶜ := by
  constructor
  · intro he
    have he' : f ⁻¹' Uᶜ = Pᶜ := congrArg Compl.compl he
    rw [← hr] at h
    rcases h.cases with h1 | h2 | h3 | h4
    · exact Or.inl (by rw [← he,Set.image_preimage_eq_of_subset h1])
    · obtain ⟨x,hx⟩ := hp
      rw [← he] at hx
      exact (h2 hx ⟨x,rfl⟩).elim
    · exact Or.inr (by rw [← he',Set.image_preimage_eq_of_subset h3])
    · obtain ⟨x,hx⟩ := hp'
      rw [← he'] at hx
      exact (h4 hx ⟨x,rfl⟩).elim
  · rintro (he | he)
    · rw [he,Set.preimage_image_eq P hf]
    · apply compl_injective
      change f ⁻¹' Uᶜ = _
      rw [he,Set.preimage_image_eq _ hf]

open scoped Classical in
noncomputable def exactTerm (A : Set α) (q : Set α × ℕ) : ℕ :=
  if q.1 = A then q.2 else 0

noncomputable def sideWeight (C : Set (Set α × ℕ)) (A : Set α) : ℕ :=
  ∑ᶠ q ∈ AllCuts C, exactTerm A q

theorem sideWeight_eq (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    sideWeight C S = s := by
  classical
  rw [sideWeight, finsum_mem_eq_finite_toFinset_sum _ h.all_finite,
    Finset.sum_eq_single_of_mem (S,s) (h.all_finite.mem_toFinset.mpr hs)]
  · simp [exactTerm]
  · rintro ⟨U,u⟩ hu hn
    have hne : U ≠ S := by
      rintro rfl
      exact hn (Prod.ext rfl (h.all_functional (h.all_finite.mem_toFinset.mp hu) hs))
    simp [exactTerm,hne]

theorem sideWeight_pos (h : ValidCuts o C) (S : Set α) :
    0 < sideWeight C S ↔ (S,sideWeight C S) ∈ AllCuts C := by
  classical
  constructor
  · intro hp
    by_cases he : ∃ t, (S,t) ∈ AllCuts C
    · obtain ⟨t,ht⟩ := he
      rwa [sideWeight_eq h ht]
    exfalso
    apply hp.ne'
    rw [sideWeight, finsum_mem_eq_finite_toFinset_sum _ h.all_finite]
    apply Finset.sum_eq_zero
    rintro ⟨U,u⟩ hu
    have hne : U ≠ S := by
      rintro rfl
      exact he ⟨u,h.all_finite.mem_toFinset.mp hu⟩
    simp [exactTerm,hne]
  · exact h.all_positive

theorem traceWeight_side (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (hf : Function.Injective f) (hr : Set.range f = S) {P : Set β}
    (hp : P.Nonempty) (hp' : Pᶜ.Nonempty) :
    traceWeight C f P = sideWeight C (f '' P) + sideWeight C (f '' Pᶜ) := by
  classical
  rw [traceWeight,sideWeight,sideWeight,← h.sum_reverse (exactTerm (f '' Pᶜ)),
    ← finsum_mem_add_distrib h.all_finite]
  apply finsum_mem_congr rfl
  rintro ⟨U,u⟩ hu
  have he := preimage_split (h.all_compatible hs hu) hf hr hp hp'
  have hn : U = f '' P → Uᶜ = f '' Pᶜ → False := by
    intro ha hb
    obtain ⟨x,hx⟩ := h.all_nonempty (AllCuts.compl hs)
    have hs' : x ∈ S := by
      rw [← hr]
      by_cases hx' : x ∈ U
      · rw [ha] at hx'
        exact Set.image_subset_range _ _ hx'
      · have hmem : x ∈ Uᶜ := hx'
        rw [hb] at hmem
        exact Set.image_subset_range _ _ hmem
    exact hx hs'
  unfold exactTerm
  change (if f ⁻¹' U = P then u else 0) =
    (if U = f '' P then u else 0) + (if Uᶜ = f '' Pᶜ then u else 0)
  by_cases ha : U = f '' P
  · rw [if_pos (he.mpr (Or.inl ha)),if_pos ha,if_neg (hn ha),add_zero]
  · rw [if_neg ha,zero_add]
    by_cases hb : Uᶜ = f '' Pᶜ
    · rw [if_pos (he.mpr (Or.inr hb)),if_pos hb]
    · rw [if_neg (fun h => hb ((he.mp h).resolve_left ha)),if_neg hb]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
variable {α β γ : Type} {C : Set (Set α × ℕ)} {D : Set (Set γ × ℕ)}
    {o : α} {p : γ} {f : β → α} {g : β → γ} {S : Set α} {T : Set γ}

theorem partMap_of_sideWeight [Nonempty β] (h : ValidCuts o C) (k : ValidCuts p D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T)
    (he : ∀ P : Set β, sideWeight C (f '' P) = sideWeight D (g '' P)) :
    PartMap (AllCuts C) (AllCuts D) S T (g ∘ Function.invFun f) (f ∘ Function.invFun g) := by
  subst S T
  constructor
  · exact fun x _ => ⟨Function.invFun f x,rfl⟩
  · rintro _ ⟨i,rfl⟩
    simp only [Function.comp_apply,Function.leftInverse_invFun hf i,Function.leftInverse_invFun hg i]
  · intro U u hu hsub
    have hx : (g ∘ Function.invFun f) '' U = g '' (f ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨i,rfl⟩ := hsub hx
        exact ⟨i,hx,by rw [Function.comp_apply,Function.leftInverse_invFun hf i]⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨f i,hi,by rw [Function.comp_apply,Function.leftInverse_invFun hf i]⟩
    have hw := he (f ⁻¹' U)
    rw [Set.image_preimage_eq_of_subset hsub,sideWeight_eq h hu] at hw
    rw [hx,hw]
    exact (sideWeight_pos k _).mp (hw ▸ h.all_positive hu)

theorem partIso_of_sideWeight [Nonempty β] (h : ValidCuts o C) (k : ValidCuts p D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T)
    (he : ∀ P : Set β, sideWeight C (f '' P) = sideWeight D (g '' P)) :
    PartIso (AllCuts C) (AllCuts D) S T :=
  ⟨_,_,partMap_of_sideWeight h k hf hg hr hr' he,
    partMap_of_sideWeight k h hg hf hr' hr (fun P => (he P).symm)⟩

theorem traceWeight_of_compress_iso [Nontrivial β]
    (h : ValidCuts o C) (k : ValidCuts p D) (hf : Function.Injective f) (hg : Function.Injective g)
    (b c : β)
    (he : ∀ P t, (P,t) ∈ AllCuts (compress C f b) ↔ (P,t) ∈ AllCuts (compress D g c))
    {P : Set β} (hp : P.Nonempty) (hp' : Pᶜ.Nonempty) : traceWeight C f P = traceWeight D g P := by
  have h' (t) := he P t
  simp only [all_compress_iff h hf,all_compress_iff k hg,hp,hp',true_and] at h'
  by_cases hx : 0 < traceWeight C f P
  · exact ((h' _).mp ⟨hx,rfl⟩).2
  · by_cases hy : 0 < traceWeight D g P
    · exact ((h' _).mpr ⟨hy,rfl⟩).2.symm
    · omega

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
variable {β : Type}

def LaminarWeight (w : Set β → ℕ) : Prop :=
  ∀ A B : Set β, 0 < w A → 0 < w B → (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A

open scoped Classical in
noncomputable def rootDepth (w : Set β → ℕ) (i : β) : ℕ :=
  ∑ᶠ A : Set β, if i ∈ A then w A else 0

theorem positive_diff_nested {w z : Set β → ℕ} (hw : LaminarWeight w) (hz : LaminarWeight z)
    (ht : ∀ A, w A + w Aᶜ = z A + z Aᶜ) {A B : Set β}
    (ha : z A < w A) (hb : z B < w B) (hna : A.Nonempty) (hnb : B.Nonempty) :
    A ⊆ B ∨ B ⊆ A := by
  by_cases hi : (A ∩ B).Nonempty
  · exact hw _ _ (Nat.zero_lt_of_lt ha) (Nat.zero_lt_of_lt hb) hi
  have he := ht A
  have he' := ht B
  have has : 0 < z Aᶜ := by omega
  have hbs : 0 < z Bᶜ := by omega
  have hne : (Aᶜ ∩ Bᶜ).Nonempty := by
    by_contra hn
    have heq : B = Aᶜ := by
      ext i
      exact ⟨fun h h' => hi ⟨i,h',h⟩,fun h => by
        by_contra hx
        exact hn ⟨i,h,hx⟩⟩
    rw [heq] at hb
    omega
  obtain ⟨a,ha'⟩ := hna
  obtain ⟨b,hb'⟩ := hnb
  rcases hz _ _ has hbs hne with h1 | h2
  · exact (h1 (show b ∉ A from fun h => hi ⟨b,h,hb'⟩) hb').elim
  · exact (h2 (show a ∉ B from fun h => hi ⟨a,ha',h⟩) ha').elim

theorem weight_le_of_depth [Finite β] {w z : Set β → ℕ} (hw : LaminarWeight w)
    (hz : LaminarWeight z) (h0 : w ∅ = z ∅)
    (ht : ∀ A, w A + w Aᶜ = z A + z Aᶜ) (hd : ∀ i, rootDepth w i = rootDepth z i) :
    ∀ A, w A ≤ z A := by
  classical
  let := Fintype.ofFinite β
  let F := {A : Set β | z A < w A}
  have hne : ∀ A ∈ F, A.Nonempty := by
    intro A ha
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    change z A < w A at ha
    rw [he,h0] at ha
    exact (lt_irrefl _ ha)
  intro A
  by_contra! hn
  obtain ⟨P,hp,hm⟩ := Set.Finite.exists_minimalFor id F (Set.toFinite F) ⟨A,hn⟩
  obtain ⟨i,hi⟩ := hne P hp
  have hall : ∀ U ∈ F, i ∈ U := by
    intro U hu
    rcases positive_diff_nested hw hz ht hp hu (hne P hp) (hne U hu) with h1 | h2
    · exact h1 hi
    · exact hm hu h2 hi
  have he := hd i
  simp only [rootDepth,finsum_eq_sum_of_fintype] at he
  apply he.symm.not_lt
  apply Finset.sum_lt_sum
  · intro U _
    by_cases hx : i ∈ U
    · rw [if_pos hx,if_pos hx]
      by_contra! hu
      have hu' : Uᶜ ∈ F := by
        change z Uᶜ < w Uᶜ
        have := ht U
        omega
      exact hall _ hu' hx
    · rw [if_neg hx,if_neg hx]
  · exact ⟨P,Finset.mem_univ _,by rw [if_pos hi,if_pos hi];exact hp⟩

theorem weight_eq_of_depth [Finite β] {w z : Set β → ℕ} (hw : LaminarWeight w)
    (hz : LaminarWeight z) (h0 : w ∅ = z ∅)
    (ht : ∀ A, w A + w Aᶜ = z A + z Aᶜ) (hd : ∀ i, rootDepth w i = rootDepth z i) :
    ∀ A, w A = z A :=
  fun A => le_antisymm (weight_le_of_depth hw hz h0 ht hd A)
    (weight_le_of_depth hz hw h0.symm (fun A => (ht A).symm) (fun i => (hd i).symm) A)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
variable {α β γ : Type} {C : Set (Set α × ℕ)} {D : Set (Set γ × ℕ)}
    {o : α} {p : γ} {f : β → α} {g : β → γ} {S : Set α} {T : Set γ} {s : ℕ}

noncomputable def pulledWeight (C : Set (Set α × ℕ)) (f : β → α) (P : Set β) : ℕ :=
  sideWeight C (f '' P)

theorem pulledWeight_laminar (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) (hf : Function.Injective f)
    (hr : Set.range f = S) : LaminarWeight (pulledWeight C f) := by
  subst S
  intro A B ha hb hm
  obtain ⟨x,hx,hy⟩ := hm
  have hi : ((f '' A) ∩ (f '' B)).Nonempty := ⟨f x,⟨x,hx,rfl⟩,⟨x,hy,rfl⟩⟩
  have hx' := h.all_laminar_in hs ((sideWeight_pos h (f '' A)).mp ha)
    ((sideWeight_pos h (f '' B)).mp hb) (Set.image_subset_range ..) (Set.image_subset_range ..) hi
  exact hx'.imp (Set.image_subset_image_iff hf).mp (Set.image_subset_image_iff hf).mp

theorem pulledWeight_empty (h : ValidCuts o C) (f : β → α) : pulledWeight C f ∅ = 0 := by
  rw [pulledWeight, Set.image_empty]
  by_contra! hn
  exact Set.not_nonempty_empty (h.all_nonempty ((sideWeight_pos h _).mp (Nat.pos_of_ne_zero hn)))

theorem rootDepth_eq_plantedSpan [Finite β] (h : ValidCuts o C)
    (hf : Function.Injective f) (hr : Set.range f = S) (i : β) :
    rootDepth (pulledWeight C f) i = plantedSpan (AllCuts C) S {f i} := by
  classical
  subst S
  let := Fintype.ofFinite β
  have he (P : Set β) :
      (if i ∈ P then pulledWeight C f P else 0) =
        ∑ q ∈ h.all_finite.toFinset, if i ∈ P then exactTerm (f '' P) q else 0 := by
    by_cases hi : i ∈ P
    · simp [hi,pulledWeight,sideWeight,finsum_mem_eq_finite_toFinset_sum _ h.all_finite]
    · simp [hi]
  rw [rootDepth,finsum_eq_sum_of_fintype,plantedSpan_eq_sum h.all_finite]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_eq_single_of_mem (f ⁻¹' q.1) (Finset.mem_univ _)]
  · by_cases hq : q.1 ⊆ Set.range f
    · have he' : (q.1 ∩ {f i}).Nonempty ↔ f i ∈ q.1 := by simp
      simp [plantedTerm,exactTerm,hq,Set.image_preimage_eq_of_subset hq,he']
    · have he' : q.1 ≠ f '' (f ⁻¹' q.1) := fun he => hq (he ▸ Set.image_subset_range ..)
      simp [plantedTerm,exactTerm,hq,he']
  · intro P _ hne
    have hn : q.1 ≠ f '' P := by
      intro he
      rw [he,Set.preimage_image_eq P hf] at hne
      exact hne rfl
    simp [exactTerm,hn]

theorem partIso_of_compression_depth [Finite β] [Nontrivial β]
    (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,s) ∈ AllCuts D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T)
    (b c : β)
    (he : ∀ P t, (P,t) ∈ AllCuts (compress C f b) ↔ (P,t) ∈ AllCuts (compress D g c))
    (hd : ∀ i, plantedSpan (AllCuts C) S {f i} = plantedSpan (AllCuts D) T {g i}) :
    PartIso (AllCuts C) (AllCuts D) S T := by
  apply partIso_of_sideWeight h k hf hg hr hr'
  refine weight_eq_of_depth (w := pulledWeight C f) (z := pulledWeight D g) (pulledWeight_laminar h hs hf hr) (pulledWeight_laminar k ht hg hr')
    ((pulledWeight_empty h f).trans (pulledWeight_empty k g).symm) ?_ ?_
  · have hwhole : pulledWeight C f Set.univ = pulledWeight D g Set.univ := by
      rw [pulledWeight,pulledWeight,Set.image_univ,Set.image_univ,hr,hr',
        sideWeight_eq h hs,sideWeight_eq k ht]
    intro P
    by_cases hp : P.Nonempty
    · by_cases hp' : Pᶜ.Nonempty
      · have heq := traceWeight_of_compress_iso h k hf hg b c he hp hp'
        rw [traceWeight_side h hs hf hr hp hp',traceWeight_side k ht hg hr' hp hp'] at heq
        exact heq
      · have heq := Set.not_nonempty_iff_eq_empty.mp hp'
        have he' : P = Set.univ := by rw [← compl_compl P,heq,Set.compl_empty]
        rw [heq,he',pulledWeight_empty h f,pulledWeight_empty k g,hwhole]
    · rw [Set.not_nonempty_iff_eq_empty.mp hp,Set.compl_empty,pulledWeight_empty h f,pulledWeight_empty k g,hwhole]
  · intro i
    rw [rootDepth_eq_plantedSpan h hf hr,rootDepth_eq_plantedSpan k hg hr', hd]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
variable {α β γ : Type} {C : Set (Set α × ℕ)} {D : Set (Set γ × ℕ)}
    {o : α} {p : γ} {f : β → α} {g : β → γ} {S : Set α} {T : Set γ} {s : ℕ}

theorem traceWeight_reindex (h : ValidCuts o C) (f : β → α)
    (e : Equiv.Perm β) (P : Set β) :
    traceWeight C (f ∘ e) P = traceWeight C f (e '' P) := by
  classical
  rw [traceWeight_sum h,traceWeight_sum h]
  apply Finset.sum_congr rfl
  intro q _
  have he : (f ∘ e) ⁻¹' q.1 = P ↔ f ⁻¹' q.1 = e '' P := by
    change e ⁻¹' (f ⁻¹' q.1) = P ↔ _
    constructor
    · intro hh
      rw [← hh,Set.image_preimage_eq _ e.surjective]
    · intro hh
      rw [hh,Set.preimage_image_eq _ e.injective]
  by_cases hx : (f ∘ e) ⁻¹' q.1 = P
  · rw [if_pos hx,if_pos (he.mp hx)]
  · rw [if_neg hx,if_neg (fun hy => hx (he.mpr hy))]

theorem compress_reindex [Nontrivial β] (h : ValidCuts o C) (hf : Function.Injective f)
    (b c : β) (e : Equiv.Perm β) (P : Set β) (t : ℕ) :
    (P,t) ∈ AllCuts (compress C (f ∘ e) b) ↔ (e '' P,t) ∈ AllCuts (compress C f c) := by
  rw [all_compress_iff h (hf.comp e.injective),all_compress_iff h hf,traceWeight_reindex h,
    ← e.image_compl,Set.image_nonempty,Set.image_nonempty]

theorem partIso_of_marked_compression [Finite β] [Nontrivial β]
    (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,s) ∈ AllCuts D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T)
    (b c : β) (e : Equiv.Perm β)
    (he : ∀ P t, (P,t) ∈ AllCuts (compress C f b) ↔ (e '' P,t) ∈ AllCuts (compress D g c))
    (hd : ∀ i, plantedSpan (AllCuts C) S {f i} = plantedSpan (AllCuts D) T {g (e i)}) :
    PartIso (AllCuts C) (AllCuts D) S T := by
  have heq : Set.range (g ∘ e) = T := by
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,hr']
  exact partIso_of_compression_depth h k hs ht hf (hg.comp e.injective) hr heq b c
    (fun P t => (he P t).trans (compress_reindex k hg c c e P t).symm) hd

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## The joint law as a sum of gain words -/

namespace EvansWord

def diffs : ℕ → List ℕ → List ℕ
  | _, [] => []
  | a, b::l => (b-a)::diffs b l

theorem gains_diffs {α : Type} [DecidableEq α] (f : Finset α → ℕ) (l : List α) :
    gains f l = diffs (f ∅) ((List.range' 1 l.length).map fun i => f (l.take i).toFinset) := by
  induction l generalizing f with
  | nil => simp [gains,diffs]
  | cons x l ih =>
    rw [gains,ih,List.length_cons,List.range'_succ,List.map_cons,diffs]
    simp only [List.take_succ_cons,List.take_zero,List.toFinset_cons,List.toFinset_nil]
    congr 2
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range',one_mul]
    rw [show 1 + 1 + i = (1 + i) + 1 by omega,List.take_succ_cons,List.toFinset_cons]

variable {n : ℕ}

theorem perm_hist (f : Finset (Fin n) → ℕ) :
    hist Finset.univ f = ∑ σ : Equiv.Perm (Fin n), atom (gains f (List.ofFn σ)) := by
  rw [hist_orders]
  symm
  refine Finset.sum_bij (fun σ _ => List.ofFn σ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    exact mem_orders.mpr ⟨List.nodup_ofFn.mpr σ.injective, Finset.ext fun a => by
      rw [List.mem_toFinset,List.mem_ofFn]; exact iff_of_true (σ.surjective a) (Finset.mem_univ a)⟩
  · intro σ _ τ _ he
    exact Equiv.ext (congrFun (List.ofFn_injective he))
  · intro l hl
    have h : l.length = n := by simpa using orders_length hl
    let g : Fin n → Fin n := fun i => l.get (Fin.cast h.symm i)
    have he : List.ofFn g = l := (List.ofFn_congr h l.get).symm.trans (List.ofFn_get l)
    have hb : Function.Bijective g := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨List.nodup_ofFn.mp (by rw [he]; exact (mem_orders.mp hl).1),rfl⟩
    exact ⟨Equiv.ofBijective g hb, Finset.mem_univ _, he⟩

open OMA.S_evans_lanoue_tree_from_random_subtree_lengths

theorem perm_take (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (↑((List.ofFn σ).take k).toFinset : Set (Fin n)) = σ '' {i | (i : ℕ) < k} := by
  ext i
  rw [Finset.mem_coe,List.mem_toFinset,List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [List.getElem_ofFn]
    exact ⟨⟨j,by simp at hj; omega⟩,(lt_min_iff.mp hj).1,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,lt_min_iff.mpr ⟨hj,by simp⟩,by simp⟩

theorem cutSpan_nil {α : Type} (C : Set (Set α × ℕ)) : cutSpan C ∅ = 0 := by
  simp [cutSpan,HitsBoth]

theorem cutSpan_single {α : Type} (C : Set (Set α × ℕ)) (x : α) : cutSpan C {x} = 0 := by
  have h (S : Set α) : ¬ HitsBoth {x} S := by
    rintro ⟨⟨_,rfl : _ = x,hs⟩,⟨_,rfl : _ = _,ht⟩⟩
    exact ht hs
  simp [cutSpan,h]

noncomputable def uword {α : Type} [DecidableEq α] (C : Set (Set α × ℕ)) (S : Finset α) : W :=
  hist S fun T => cutSpan C T

theorem uword_eq_records (hn : 1 ≤ n) (C : Set (Set (Fin n) × ℕ)) :
    uword C Finset.univ = ((cutRecords C).map (fun l => atom (0 :: diffs 0 l))).sum := by
  unfold uword cutRecords
  rw [perm_hist,Multiset.map_map]
  change _ = ∑ σ : Equiv.Perm (Fin n), atom (0 :: diffs 0 (cutRecord C σ))
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [gains_diffs,List.length_ofFn]
  have h : List.range' 1 n = 1::List.range' 2 (n-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn,List.range'_succ]
  rw [h,List.map_cons,diffs,Finset.coe_empty,cutSpan_nil]
  have hs : {i : Fin n | (i : ℕ) < 1} = {⟨0,hn⟩} := by
    ext i
    simp [Fin.ext_iff]
  simp only [perm_take, hs,Set.image_singleton,cutSpan_single, Nat.sub_zero,cutRecord]

end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem hist_map (e : β ↪ α) (S : Finset β) (f : Finset α → ℕ) :
    hist (S.map e) f = hist S (fun A => f (A.map e)) := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0 | hs
    · simp [h0]
    rw [hist_step (show (S.map e).Nonempty from hs.map),hist_step hs,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.map_singleton,Finset.map_empty,← Finset.map_erase,ih _ (Finset.erase_ssubset hi)]
    simp [Finset.map_insert]

variable {C : Set (Set α × ℕ)} {o : α} {f : β → α}

theorem uword_compress [Nontrivial β] (h : ValidCuts o C) (hf : Function.Injective f)
    (b : β) (S : Finset β) :
    uword (compress C f b) S = uword C (S.map ⟨f,hf⟩) := by
  rw [uword,uword,hist_map]
  exact hist_congr (k := 0) (fun A _ => by simp [cutSpan_compress h hf])

theorem uword_compress_range [Nontrivial β] [Fintype β] [Finite α]
    (h : ValidCuts o C) (hf : Function.Injective f) (b : β) {S : Set α} (hr : Set.range f = S) :
    uword (compress C f b) Finset.univ = uword C (labels S) := by
  rw [uword_compress h hf]
  congr 1
  ext x
  simp [← hr,Set.mem_range]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} {o : α} {C : Set (Set α × ℕ)} {S T R A : Set α}

noncomputable def spanTerm (S : Set α) (p : Set α × ℕ) : ℕ :=
  if HitsBoth S p.1 then p.2 else 0

theorem cutSpan_eq_sum (h : C.Finite) (S : Set α) :
    cutSpan C S = ∑ p ∈ h.toFinset, spanTerm S p := by
  have hc : {p ∈ C | HitsBoth S p.1}.Finite := h.subset fun _ hp => hp.1
  have he : hc.toFinset = h.toFinset.filter (fun p => HitsBoth S p.1) := by
    ext p
    simp
  rw [cutSpan,finsum_mem_eq_finite_toFinset_sum _ hc,he,Finset.sum_filter]
  rfl

theorem spanTerm_add (h : S.Nonempty) (A : Set α) (p : Set α × ℕ) :
    spanTerm (S ∪ A) p = spanTerm S p +
      (plantedTerm Sᶜ A p + plantedTerm Sᶜ A (p.1ᶜ,p.2)) := by
  have he (T : Set α) : T ⊆ Sᶜ ↔ ¬ (S ∩ T).Nonempty := by
    exact ⟨fun hs ⟨x,hx,ht⟩ => hs ht hx, fun hn x ht hx => hn ⟨x,hx,ht⟩⟩
  have hne : (S ∩ p.1).Nonempty ∨ (S ∩ p.1ᶜ).Nonempty := by
    obtain ⟨x,hx⟩ := h
    by_cases ht : x ∈ p.1
    · exact Or.inl ⟨x,hx,ht⟩
    · exact Or.inr ⟨x,hx,ht⟩
  simp only [spanTerm,HitsBoth,plantedTerm,he,Set.union_inter_distrib_right,Set.union_nonempty,
    Set.inter_comm A]
  split_ifs <;> grind

theorem ValidCuts.maximal_split [Finite α] (h : ValidCuts o C) (hr : R.Nonempty)
    (hs : Rᶜ.Nonempty) (hn : ∀ t, (R,t) ∉ AllCuts C) :
    ∃ S T, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ S ∪ T = R ∧
      ∀ U t, (U,t) ∈ AllCuts C → U ⊆ R → U ⊆ S ∨ U ⊆ T := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨s,hsing⟩ := h.all_singleton x
  obtain ⟨S,⟨⟨s,hcut⟩,hsub,hmax⟩,hx'⟩ := child_above hsing (Set.ssubset_iff_subset_ne.mpr
    ⟨Set.singleton_subset_iff.mpr hx,fun he => hn s (he ▸ hsing)⟩)
  refine ⟨S,R \ S, h.all_nonempty hcut,Set.sdiff_nonempty.mpr hsub.2,
    Set.disjoint_sdiff_right,Set.union_sdiff_cancel hsub.1,?_⟩
  intro U t hu hU
  by_cases h1 : U ⊆ S
  · exact Or.inl h1
  right
  intro a ha
  refine ⟨hU ha, fun has => ?_⟩
  obtain ⟨b,hb⟩ := hs
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp h1
  have h2 : ¬S ⊆ U := fun hSU => h1 (hmax U ⟨t,hu⟩
    (Set.ssubset_iff_subset_ne.mpr ⟨hU,fun he => hn t (he ▸ hu)⟩) hSU)
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp h2
  exact h.all_compatible hcut hu a b z y has ha (fun he => hb (hsub.1 he))
    (fun he => hb (hU he)) hz hz' hy' hy

theorem ValidCuts.span_add (h : ValidCuts o C) (hs : S.Nonempty) (A : Set α) :
    cutSpan C (S ∪ A) = plantedSpan (AllCuts C) Sᶜ A + cutSpan C S := by
  rw [cutSpan_eq_sum h.finite,cutSpan_eq_sum h.finite,add_comm,plantedSpan,
    h.sum_allCuts_finset,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => spanTerm_add hs A p

variable [Finite α] [DecidableEq α]

omit [DecidableEq α] in
@[simp] theorem labels_card (S : Set α) : (labels S).card = S.ncard := by
  rw [← Set.ncard_coe_finset,coe_labels]

theorem pure_plantedHist (C : Set (Set α × ℕ)) (S : Set α) :
    Pure S.ncard (plantedHist C S) := by
  unfold plantedHist
  simpa only [labels_card] using pure_hist (labels S) (fun A => plantedSpan (AllCuts C) S A)

theorem ValidCuts.planted_union (h : ValidCuts o C) (hd : Disjoint S T)
    (hc : ∀ U t, (U,t) ∈ AllCuts C → U ⊆ S ∪ T → U ⊆ S ∨ U ⊆ T) :
    plantedHist C (S ∪ T) = sh (plantedHist C S) (plantedHist C T) := by
  unfold plantedHist
  rw [labels_union]
  apply hist_union (by rwa [← Finset.disjoint_coe,coe_labels,coe_labels])
  intro A ha B hb
  rw [Finset.coe_union]
  exact plantedSpan_union h.all_finite hd
    (fun _ hx => mem_labels.mp (ha hx)) (fun _ hx => mem_labels.mp (hb hx))
    (fun p hp => hc p.1 p.2 hp)

theorem ValidCuts.kill (h : ValidCuts o C) (hr : R.Nonempty) (hs : Rᶜ.Nonempty)
    (hn : ∀ t, (R,t) ∉ AllCuts C) {n : ℕ} (hk : R.ncard = n) (D : Test n) :
    score D (plantedHist C R) = 0 := by
  obtain ⟨S,T,hS,hT,hd,rfl,hc⟩ := h.maximal_split hr hs hn
  rw [h.planted_union hd hc]
  rw [Set.ncard_union_eq hd] at hk
  have hs' := (Set.ncard_pos (Set.toFinite S)).mpr hS
  have ht' := (Set.ncard_pos (Set.toFinite T)).mpr hT
  exact score_sh _ (pure_plantedHist _ _) (pure_plantedHist _ _) (by omega) (by omega)

theorem ValidCuts.stem_score (h : ValidCuts o C) {s k : ℕ} (hr : (R,s) ∈ AllCuts C)
    (hk : R.ncard = k+1) :
    score (stemTest k) (plantedHist C R) = s * ((k+1).factorial : ℚ) := by
  obtain ⟨b,hb,rfl,hsize⟩ := h.realizes_exact hr
  rw [plantedHist,Realizes.hist_eq_full h hb]
  exact stem_full b k (hsize.trans hk)

section
variable [Fintype α]

theorem ValidCuts.suffix (h : ValidCuts o C) {T : Finset α} (ht : T.Nonempty) :
    hist (Finset.univ \ T) (fun A => cutSpan C ↑(T ∪ A)) = plantedHist C (↑T)ᶜ := by
  have he : labels (↑T)ᶜ = Finset.univ \ T := by ext; simp
  rw [plantedHist,he]
  refine hist_congr (k := cutSpan C ↑T) (fun A _ => ?_)
  rw [Finset.coe_union,h.span_add (Finset.coe_nonempty.mpr ht)]

theorem ValidCuts.terminal (h : ValidCuts o C) {k n : ℕ} (hk : 0 < k)
    (he : k+n = Fintype.card α) (D : Test n) :
    EvansWord.terminal D (uword C Finset.univ) =
      ∑ T ∈ (Finset.univ : Finset α).powersetCard k,
        score D (plantedHist C (↑T)ᶜ) • uword C T := by
  unfold uword
  rw [terminal_hist (k := k) _ (by rw [Finset.card_univ,he])]
  refine Finset.sum_congr rfl fun T ht => ?_
  rw [h.suffix (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp ht).2]; exact hk))]

end
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Terminal deletion of a single side by a Lie test -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {o : α} {C : Set (Set α × ℕ)}

omit [DecidableEq α] in
theorem compl_card_eq {k n : ℕ} (he : k+n = Fintype.card α) {S : Set α} (hs : S.ncard = k) :
    Sᶜ.ncard = n := by
  have h := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card,hs,← he] at h
  exact Nat.add_left_cancel h

noncomputable def slices (h : ValidCuts o C) (n : ℕ) : Finset (Set α × ℕ) :=
  h.all_finite.toFinset.filter fun p => p.1.ncard = n

omit [Fintype α] [DecidableEq α] in
@[simp] theorem mem_slices {h : ValidCuts o C} {p : Set α × ℕ} {n : ℕ} :
    p ∈ slices h n ↔ p ∈ AllCuts C ∧ p.1.ncard = n := by
  simp [slices]

theorem ValidCuts.extract (h : ValidCuts o C) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (he : k+n = Fintype.card α) (D : Test n) :
    EvansWord.terminal D (uword C Finset.univ) =
      ∑ p ∈ slices h n, score D (plantedHist C p.1) • uword C (labels p.1ᶜ) := by
  rw [h.terminal hk he]
  let X := (Finset.univ : Finset α).powersetCard k
  let P (T : Finset α) := ∃ s, ((↑T)ᶜ,s) ∈ AllCuts C
  let F (T : Finset α) := score D (plantedHist C (↑T)ᶜ) • uword C T
  trans ∑ T ∈ X.filter P, F T
  · symm
    refine Finset.sum_subset (Finset.filter_subset P X) (fun T ht hnt => ?_)
    have hs := (Finset.mem_powersetCard.mp ht).2
    have hm : (↑T : Set α).ncard = k := by rw [Set.ncard_coe_finset,hs]
    have hc := compl_card_eq he hm
    have hh : ∀ s, ((↑T)ᶜ,s) ∉ AllCuts C := fun s hs =>
      hnt (Finset.mem_filter.mpr ⟨ht,s,hs⟩)
    unfold F
    rw [h.kill ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
      (by rw [compl_compl]; exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))) hh hc,
      zero_smul]
  symm
  refine Finset.sum_bij (fun p _ => labels p.1ᶜ) ?_ ?_ ?_ ?_
  · rintro ⟨R,s⟩ hp
    obtain ⟨hr,hc⟩ := mem_slices.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,?_⟩,s,?_⟩
    · rw [labels_card]
      exact compl_card_eq (by omega) hc
    · simpa using hr
  · rintro ⟨R,s⟩ hp ⟨U,t⟩ hq he
    have hu : R = U := by
      have he' := congrArg (fun T : Finset α => (↑T : Set α)ᶜ) he
      simpa using he'
    subst U
    exact Prod.ext rfl (h.all_functional (mem_slices.mp hp).1 (mem_slices.mp hq).1)
  · intro T ht
    obtain ⟨ht,s,hs⟩ := Finset.mem_filter.mp ht
    refine ⟨((↑T)ᶜ,s),mem_slices.mpr ⟨hs,compl_card_eq he ?_⟩,?_⟩
    · rw [Set.ncard_coe_finset]
      exact (Finset.mem_powersetCard.mp ht).2
    · ext; simp
  · intro p _
    simp [F]

theorem ValidCuts.extract_stem (h : ValidCuts o C) {k n : ℕ} (hk : 0 < k)
    (he : k+(n+1) = Fintype.card α) :
    EvansWord.terminal (stemTest n) (uword C Finset.univ) =
      ∑ p ∈ slices h (n+1), (p.2 * ((n+1).factorial : ℚ)) • uword C (labels p.1ᶜ) := by
  rw [h.extract hk (Nat.succ_pos _) he]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hs,hn⟩ := mem_slices.mp hp
  rw [h.stem_score hs hn]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## The leaf centroid and maximal light sides -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open scoped Classical
variable {α : Type} {C : Set (Set α × ℕ)} {o : α} {S T : Set α} {s t m : ℕ}

def NoBalanced (C : Set (Set α × ℕ)) : Prop :=
  ∀ ⦃S s⦄, (S,s) ∈ AllCuts C → S.ncard ≠ Sᶜ.ncard

def LightSide (C : Set (Set α × ℕ)) (S : Set α) : Prop :=
  (∃ s, (S,s) ∈ AllCuts C) ∧ S.ncard < Sᶜ.ncard

noncomputable def arms (h : ValidCuts o C) : Finset (Set α × ℕ) :=
  h.all_finite.toFinset.filter (fun p => Maximal (LightSide C) p.1)

@[simp] theorem mem_arms {h : ValidCuts o C} {p : Set α × ℕ} :
    p ∈ arms h ↔ p ∈ AllCuts C ∧ Maximal (LightSide C) p.1 := by
  simp [arms]

theorem ValidCuts.unique_weight (h : ValidCuts o C) {p q : Set α × ℕ}
    (hp : p ∈ AllCuts C) (hq : q ∈ AllCuts C) (he : p.1 = q.1) : p = q := by
  obtain ⟨A,a⟩ := p
  obtain ⟨B,b⟩ := q
  change A = B at he
  subst B
  exact Prod.ext rfl (h.all_functional hp hq)

variable [Finite α]

theorem balance_unique (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (ht : (T,t) ∈ AllCuts C) (he : S.ncard = Sᶜ.ncard) (he' : T.ncard = Tᶜ.ncard) :
    (T,t) = (S,s) ∨ (T,t) = (Sᶜ,s) := by
  have hcard := Set.ncard_add_ncard_compl S
  have hcard' := Set.ncard_add_ncard_compl T
  rcases (h.all_compatible hs ht).cases with h1 | h2 | h3 | h4
  · exact Or.inl (h.unique_weight ht hs (Set.eq_of_subset_of_ncard_le h1 (by dsimp only;omega)))
  · exact Or.inr (h.unique_weight ht (AllCuts.compl hs) (Set.eq_of_subset_of_ncard_le h2 (by dsimp only;omega)))
  · have heq := Set.eq_of_subset_of_ncard_le h3 (by omega)
    exact Or.inr (h.unique_weight ht (AllCuts.compl hs) (by
      change T = Sᶜ;rw [← heq,compl_compl]))
  · exact Or.inl (h.unique_weight ht hs (compl_injective (Set.eq_of_subset_of_ncard_le h4 (by dsimp only;omega))))

theorem balance_slices [Fintype α] (h : ValidCuts o C) (hn : m+m = Fintype.card α)
    (hs : (S,s) ∈ slices h m) :
    slices h m = {(S,s),(Sᶜ,s)} := by
  obtain ⟨hS,hc⟩ := mem_slices.mp hs
  change S.ncard = m at hc
  have hc' := compl_card_eq hn hc
  ext ⟨T,t⟩
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    obtain ⟨hT,hd⟩ := mem_slices.mp ht
    change T.ncard = m at hd
    exact balance_unique h hS hT (hc.trans hc'.symm) (hd.trans (compl_card_eq hn hd).symm)
  · rintro (he | he)
    · rwa [he]
    · rw [he]
      exact mem_slices.mpr ⟨AllCuts.compl hS,hc'⟩

theorem light_laminar (h : ValidCuts o C) (hs : LightSide C S) (ht : LightSide C T)
    (hi : (S ∩ T).Nonempty) : S ⊆ T ∨ T ⊆ S := by
  obtain ⟨⟨s,hS⟩,hs⟩ := hs
  obtain ⟨⟨t,hT⟩,ht⟩ := ht
  rcases (h.all_compatible hS hT).cases with h1 | h2 | h3 | h4
  · exact Or.inr h1
  · obtain ⟨i,hx,hy⟩ := hi
    exact (h2 hy hx).elim
  · have := Set.ncard_le_ncard h3
    have := Set.ncard_add_ncard_compl T
    have := Set.ncard_add_ncard_compl S
    omega
  · exact Or.inl (Set.compl_subset_compl.mp h4)

theorem arm_disjoint (h : ValidCuts o C) {p q : Set α × ℕ}
    (hp : p ∈ arms h) (hq : q ∈ arms h) (hne : p ≠ q) : Disjoint p.1 q.1 := by
  obtain ⟨h1,hp⟩ := mem_arms.mp hp
  obtain ⟨h2,hq⟩ := mem_arms.mp hq
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hne
  apply h.unique_weight h1 h2
  rcases light_laminar h hp.1 hq.1 ⟨x,hx,hy⟩ with h3 | h3
  · exact Set.Subset.antisymm h3 (hp.2 hq.1 h3)
  · exact Set.Subset.antisymm (hq.2 hp.1 h3) h3

theorem arm_above (h : ValidCuts o C) (hs : LightSide C S) :
    ∃ p ∈ arms h, S ⊆ p.1 := by
  obtain ⟨T,hsub,ht⟩ := (Set.toFinite {A | LightSide C A}).exists_le_maximal (a := S) hs
  obtain ⟨t,ht'⟩ := ht.1.1
  exact ⟨(T,t),mem_arms.mpr ⟨ht',ht⟩,hsub⟩

theorem arm_cover (h : ValidCuts o C) (hn : NoBalanced C) (x : α) :
    ∃ p ∈ arms h, x ∈ p.1 := by
  obtain ⟨s,hs⟩ := h.all_singleton x
  have hpos : 0 < ({x} : Set α)ᶜ.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (h.all_nonempty (AllCuts.compl hs))
  have hne := hn hs
  rw [Set.ncard_singleton] at hne
  have hlt : ({x} : Set α).ncard < ({x} : Set α)ᶜ.ncard := by
    rw [Set.ncard_singleton]
    omega
  obtain ⟨p,hp,hx⟩ := arm_above h ⟨⟨s,hs⟩,hlt⟩
  exact ⟨p,hp,hx rfl⟩

noncomputable def armSet (h : ValidCuts o C) (i : ↥(arms h)) : Set α := i.val.1

theorem armSet_disjoint (h : ValidCuts o C) : Pairwise (Function.onFun Disjoint (armSet h)) :=
  fun i j hne => arm_disjoint h i.property j.property (fun he => hne (Subtype.ext he))

theorem armSet_cover (h : ValidCuts o C) (hn : NoBalanced C) :
    (⋃ i, armSet h i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨p,hp,hx⟩ := arm_cover h hn x
  exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hx⟩

omit [Finite α] in
theorem armSet_light (h : ValidCuts o C) (i : ↥(arms h)) : LightSide C (armSet h i) :=
  (mem_arms.mp i.property).2.1

theorem light_of_arm_subset (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (i : ↥(arms h)) (hsub : S ⊆ armSet h i) : LightSide C S :=
  ⟨⟨s,hs⟩,lt_of_le_of_lt (Set.ncard_le_ncard hsub) (lt_of_lt_of_le
    (armSet_light h i).2 (Set.ncard_le_ncard (Set.compl_subset_compl.mpr hsub)))⟩

theorem armSet_total [Fintype α] (h : ValidCuts o C) (hn : NoBalanced C) :
    ∑ i, (armSet h i).ncard = Fintype.card α := by
  have he := Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (armSet_disjoint h)
  rw [armSet_cover h hn,Set.ncard_univ,Nat.card_eq_fintype_card,finsum_eq_sum_of_fintype] at he
  exact he.symm

theorem arms_card_ge_three [Fintype α] (h : ValidCuts o C) (hn : NoBalanced C) :
    3 ≤ (arms h).card := by
  have hi : (Finset.univ : Finset ↥(arms h)).Nonempty := by
    obtain ⟨p,hp,-⟩ := arm_cover h hn o
    exact ⟨⟨p,hp⟩,Finset.mem_univ _⟩
  have hl : ∑ i, 2 * (armSet h i).ncard < ∑ _i : ↥(arms h), Fintype.card α := by
    apply Finset.sum_lt_sum_of_nonempty hi
    intro i _
    have hs := Set.ncard_add_ncard_compl (armSet h i)
    rw [Nat.card_eq_fintype_card] at hs
    have := (armSet_light h i).2
    omega
  rw [← Finset.mul_sum,armSet_total h hn, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul] at hl
  exact Nat.lt_of_mul_lt_mul_right hl

def LargestSmall [Fintype α] (h : ValidCuts o C) (m : ℕ) : Prop :=
  (slices h m).Nonempty ∧ 2*m ≤ Fintype.card α ∧
    ∀ k, (slices h k).Nonempty → 2*k ≤ Fintype.card α → k ≤ m

theorem largestSmall_exists [Fintype α] (h : ValidCuts o C) :
    ∃ m, LargestSmall h m := by
  let E := {k : ℕ | (slices h k).Nonempty ∧ 2*k ≤ Fintype.card α}
  obtain ⟨s,hs⟩ := h.all_singleton o
  have hc := Set.ncard_add_ncard_compl ({o} : Set α)
  rw [Nat.card_eq_fintype_card,Set.ncard_singleton] at hc
  have hp : 0 < ({o} : Set α)ᶜ.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (h.all_nonempty (AllCuts.compl hs))
  have hi : 1 ∈ E := ⟨⟨({o},s),mem_slices.mpr ⟨hs,Set.ncard_singleton o⟩⟩,by omega⟩
  have hf : E.Finite := (Set.finite_Iic (Fintype.card α)).subset (by
    intro k hk
    have : 2*k ≤ Fintype.card α := hk.2
    exact Set.mem_Iic.mpr (by omega))
  obtain ⟨m,hm,hmax⟩ := hf.exists_maximal ⟨1,hi⟩
  exact ⟨m,hm.1,hm.2,fun k hs hk => (le_total k m).elim id (hmax ⟨hs,hk⟩)⟩

theorem LargestSmall.noBalanced [Fintype α] {h : ValidCuts o C} (hm : LargestSmall h m)
    (hlt : 2*m < Fintype.card α) : NoBalanced C := by
  intro S s hs he
  have hc := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at hc
  have := hm.2.2 S.ncard ⟨(S,s),mem_slices.mpr ⟨hs,rfl⟩⟩ (by omega)
  omega

theorem LargestSmall.bound [Fintype α] {h : ValidCuts o C} (hm : LargestSmall h m)
    (hs : LightSide C S) : S.ncard ≤ m := by
  obtain ⟨⟨s,hS⟩,hs⟩ := hs
  have hc := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at hc
  exact hm.2.2 _ ⟨(S,s),mem_slices.mpr ⟨hS,rfl⟩⟩ (by omega)

theorem LargestSmall.slices_eq_arms [Fintype α] {h : ValidCuts o C} (hm : LargestSmall h m)
    (hlt : 2*m < Fintype.card α) :
    slices h m = (arms h).filter (fun p => p.1.ncard = m) := by
  ext p
  rw [mem_slices,Finset.mem_filter,mem_arms]
  refine ⟨?_,fun hp => ⟨hp.1.1,hp.2⟩⟩
  rintro ⟨hp,hc⟩
  have hx := Set.ncard_add_ncard_compl p.1
  rw [Nat.card_eq_fintype_card] at hx
  refine ⟨⟨hp,⟨⟨⟨p.2,hp⟩,by omega⟩,?_⟩⟩,hc⟩
  intro T ht hsub
  have hle := hm.bound ht
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega)).ge

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open scoped Classical
open EvansWord EvansTree
variable {α : Type} {C : Set (Set α × ℕ)} {o : α} {A : Set α}

noncomputable def centerSpan (h : ValidCuts o C) (A : Set α) : ℕ :=
  ∑ i, plantedSpan (AllCuts C) (armSet h i) A

noncomputable def lightTerm (A : Set α) (p : Set α × ℕ) : ℕ :=
  if p.1.ncard < p.1ᶜ.ncard ∧ (p.1 ∩ A).Nonempty then p.2 else 0

variable [Finite α]

theorem centerSpan_sum (h : ValidCuts o C) (A : Set α) :
    centerSpan h A = ∑ᶠ p ∈ AllCuts C, lightTerm A p := by
  unfold centerSpan
  simp only [plantedSpan_eq_sum h.all_finite]
  rw [Finset.sum_comm, finsum_mem_eq_finite_toFinset_sum _ h.all_finite]
  apply Finset.sum_congr rfl
  intro p hp
  have hs : (p.1,p.2) ∈ AllCuts C := h.all_finite.mem_toFinset.mp hp
  by_cases hlt : p.1.ncard < p.1ᶜ.ncard
  · obtain ⟨q,hq,hsub⟩ := arm_above h (S := p.1) ⟨⟨p.2,hs⟩,hlt⟩
    let i : ↥(arms h) := ⟨q,hq⟩
    have hi : p.1 ⊆ armSet h i := hsub
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [plantedTerm,lightTerm,hi,hlt]
    · intro j _ hji
      obtain ⟨x,hx⟩ := h.all_nonempty hs
      have hj : ¬ p.1 ⊆ armSet h j := fun he => Set.disjoint_left.mp
        (armSet_disjoint h hji) (he hx) (hi hx)
      simp [plantedTerm,hj]
  · have hn (i) : ¬ p.1 ⊆ armSet h i := fun he => hlt (light_of_arm_subset h hs i he).2
    simp [plantedTerm,lightTerm,hlt,hn]

theorem centerSpan_eq_cutSpan (h : ValidCuts o C) (hn : NoBalanced C)
    (ha : ∀ i, ¬ A ⊆ armSet h i) :
    centerSpan h A = cutSpan C A := by
  have hc {S : Set α} {s : ℕ} (hs : (S,s) ∈ AllCuts C) (hl : S.ncard < Sᶜ.ncard) :
      (A ∩ Sᶜ).Nonempty := by
    obtain ⟨q,hq,hsub⟩ := arm_above h ⟨⟨s,hs⟩,hl⟩
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (ha ⟨q,hq⟩)
    exact ⟨x,hx,fun he => hx' (hsub he)⟩
  rw [centerSpan_sum,h.sum_allCuts_finset,cutSpan_eq_sum h.finite]
  apply Finset.sum_congr rfl
  rintro ⟨S,s⟩ hp
  have hs : (S,s) ∈ AllCuts C := Or.inl (h.finite.mem_toFinset.mp hp)
  rcases lt_or_gt_of_ne (hn hs) with hlt | hgt
  · have hnot : ¬ Sᶜ.ncard < S.ncard := hlt.not_gt
    simp [lightTerm,reverseCut,spanTerm,HitsBoth,hlt,hnot,hc hs hlt,Set.inter_comm]
  · have hnot : ¬ S.ncard < Sᶜ.ncard := hgt.not_gt
    have hh : (A ∩ S).Nonempty := by
      simpa using hc (AllCuts.compl hs) (by simpa)
    simp [lightTerm,reverseCut,spanTerm,HitsBoth,hgt,hnot,hh,Set.inter_comm]

theorem LargestSmall.centerSpan_large [Fintype α] {h : ValidCuts o C} {m : ℕ}
    (hm : LargestSmall h m) (hlt : 2*m < Fintype.card α) (ha : m < A.ncard) :
    centerSpan h A = cutSpan C A := by
  apply centerSpan_eq_cutSpan h (hm.noBalanced hlt)
  exact fun i hi => ha.not_ge ((Set.ncard_le_ncard hi).trans (hm.bound (armSet_light h i)))

theorem centerSpan_single_arm (h : ValidCuts o C) (i : ↥(arms h)) (ha : A ⊆ armSet h i) :
    centerSpan h A = plantedSpan (AllCuts C) (armSet h i) A := by
  unfold centerSpan
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hji
  rw [← plantedSpan_empty (AllCuts C) (armSet h j)]
  apply plantedSpan_congr
  intro x hx
  exact iff_of_false (fun ha' => Set.disjoint_left.mp (armSet_disjoint h hji) hx (ha ha'))
    (Set.notMem_empty x)

theorem exists_arm_branches (h : ValidCuts o C) :
    ∃ b : ↥(arms h) → Branch, ∀ i, Realizes (AllCuts C) (armSet h i) (b i) := by
  have hex (i : ↥(arms h)) : ∃ b, Realizes (AllCuts C) (armSet h i) b :=
    h.realizes (s := i.val.2) (mem_arms.mp i.property).1
  exact Classical.axiomOfChoice hex

variable [DecidableEq α]

theorem center_hist (h : ValidCuts o C) (hn : NoBalanced C)
    {n : ℕ} (e : Fin n ≃ ↥(arms h)) :
    hist (labels (Set.univ : Set α)) (fun A => centerSpan h A) =
      many (fun i => plantedHist C (armSet h (e i))) := by
  let X := fun i => armSet h (e i)
  have hu : (⋃ i, X i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨p,hp,hx⟩ := arm_cover h hn x
    obtain ⟨j,hj⟩ := e.surjective ⟨p,hp⟩
    exact Set.mem_iUnion.mpr ⟨j,by unfold X;rw [hj];exact hx⟩
  have hd : Pairwise (Function.onFun Disjoint X) :=
    fun _ _ hn => armSet_disjoint h (fun he => hn (e.injective he))
  have hg := hist_many X (fun i => plantedSpan (AllCuts C) (X i)) hd
    (fun i => plantedSpan_congr (AllCuts C) (X i))
  rw [hu] at hg
  refine Eq.trans ?_ hg
  apply hist_congr (k := 0)
  intro A _
  rw [Nat.add_zero]
  exact (e.sum_comp (fun i => plantedSpan (AllCuts C) (armSet h i) A)).symm

theorem center_moment (h : ValidCuts o C) (hn : NoBalanced C)
    (b : ↥(arms h) → Branch) (hb : ∀ i, Realizes (AllCuts C) (armSet h i) (b i)) :
    moment (hist (labels (Set.univ : Set α)) (fun A => centerSpan h A)) = ∏ i, (b i).poly := by
  let e := (Fintype.equivFin ↥(arms h)).symm
  rw [center_hist h hn e,moment_many,← e.prod_comp (fun i => (b i).poly)]
  exact Finset.prod_congr rfl (fun i _ => by
    rw [plantedHist,(hb (e i)).hist_eq_full h,moment_full])

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open scoped Classical
open EvansTree EvansWord
variable {α : Type} [Finite α] {o p : α} {C D : Set (Set α × ℕ)}

theorem arms_leftInverse (h : ValidCuts o C) (k : ValidCuts p D) (hn : NoBalanced C)
    (e : ↥(arms h) ≃ ↥(arms k))
    {f g : ↥(arms h) → α → α}
    (hm : ∀ i, PartMap (AllCuts C) (AllCuts D) (armSet h i) (armSet k (e i)) (f i) (g i))
    {F G : α → α} (hF : ∀ i, Set.EqOn F (f i) (armSet h i))
    (hG : ∀ i, Set.EqOn G (g i) (armSet k (e i))) :
    Function.LeftInverse G F := by
  intro x
  obtain ⟨q,hq,hx⟩ := arm_cover h hn x
  let i : ↥(arms h) := ⟨q,hq⟩
  have hx' : x ∈ armSet h i := hx
  rw [hF i hx',hG i ((hm i).maps hx'), (hm i).inv hx']

theorem carry_arms (h : ValidCuts o C) (k : ValidCuts p D) (hn : NoBalanced C)
    (e : ↥(arms h) ≃ ↥(arms k))
    {f g : ↥(arms h) → α → α}
    (hm : ∀ i, PartMap (AllCuts C) (AllCuts D) (armSet h i) (armSet k (e i)) (f i) (g i))
    (π : Equiv.Perm α) (hπ : ∀ i, Set.EqOn π (f i) (armSet h i))
    {S : Set α} {s : ℕ} (hs : (S,s) ∈ AllCuts C) : (π '' S,s) ∈ AllCuts D := by
  have aux (U : Set α) (hu : (U,s) ∈ AllCuts C) (hl : U.ncard < Uᶜ.ncard) :
      (π '' U,s) ∈ AllCuts D := by
    obtain ⟨q,hq,hsub⟩ := arm_above h ⟨⟨s,hu⟩,hl⟩
    let i : ↥(arms h) := ⟨q,hq⟩
    rw [((hπ i).mono hsub).image_eq]
    exact (hm i).cuts _ _ hu hsub
  rcases lt_or_gt_of_ne (hn hs) with hl | hl
  · exact aux S hs hl
  · have hh := AllCuts.compl (aux Sᶜ (AllCuts.compl hs) (by simpa))
    rwa [π.image_compl,compl_compl] at hh

theorem sameCuts_of_arms (h : ValidCuts o C) (k : ValidCuts p D)
    (hn : NoBalanced C) (kn : NoBalanced D) (e : ↥(arms h) ≃ ↥(arms k))
    (hi : ∀ i, PartIso (AllCuts C) (AllCuts D) (armSet h i) (armSet k (e i))) :
    SameCuts C D := by
  unfold PartIso at hi
  choose f g hf hg using hi
  let g' := fun j => g (e.symm j)
  let f' := fun j => f (e.symm j)
  obtain ⟨F,hF⟩ := glue_maps _ (armSet_disjoint h) f p
  obtain ⟨G,hG⟩ := glue_maps _ (armSet_disjoint k) g' o
  have hG' (i) : Set.EqOn G (g i) (armSet k (e i)) := by
    simpa only [g',Equiv.symm_apply_apply] using hG (e i)
  have hg' (j) : PartMap (AllCuts D) (AllCuts C) (armSet k j)
      (armSet h (e.symm j)) (g' j) (f' j) := by
    simpa only [g',f',Equiv.apply_symm_apply] using hg (e.symm j)
  let π : Equiv.Perm α := ⟨F,G,arms_leftInverse h k hn e hf hF hG',
    arms_leftInverse k h kn e.symm hg' hG (fun j => hF (e.symm j))⟩
  refine ⟨π,fun S s => ⟨carry_arms h k hn e hf π hF,?_⟩⟩
  intro hs
  have hh := carry_arms k h kn e.symm hg' π.symm hG hs
  rwa [π.symm_image_image] at hh

variable [DecidableEq α]

noncomputable def centerPoly (h : ValidCuts o C) : B :=
  moment (hist (labels (Set.univ : Set α)) (fun A => centerSpan h A))

theorem sameCuts_of_centerPoly (h : ValidCuts o C) (k : ValidCuts p D)
    (hn : NoBalanced C) (kn : NoBalanced D) (he : centerPoly h = centerPoly k) :
    SameCuts C D := by
  obtain ⟨a,ha⟩ := exists_arm_branches h
  obtain ⟨b,hb⟩ := exists_arm_branches k
  rw [centerPoly,centerPoly,center_moment h hn a ha,center_moment k kn b hb] at he
  obtain ⟨e,hpoly⟩ := eq_prod_equiv a b he
  exact sameCuts_of_arms h k hn kn e (fun i => partIso_of_poly h k (ha i) (hb (e i)) (hpoly i))

theorem sameCuts_of_centerHist (h : ValidCuts o C) (k : ValidCuts p D)
    (hn : NoBalanced C) (kn : NoBalanced D)
    (he : hist (labels (Set.univ : Set α)) (fun A => centerSpan h A) =
      hist (labels (Set.univ : Set α)) (fun A => centerSpan k A)) :
    SameCuts C D := sameCuts_of_centerPoly h k hn kn (congrArg moment he)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
variable {α : Type} [DecidableEq α]

theorem scaled_hist_derivative (k : ℕ) (S : Finset α) (f : Finset α → ℕ) (hf : Monotone f) :
    C ((1-X : K)^(f ∅)) * derivative^[k+1] (moment (hist S f)) =
      ∑ x ∈ S, C ((1-X : K)^(f {x})) *
        derivative^[k] (moment (hist (S.erase x) (fun A => f (insert x A)))) := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [Function.iterate_succ_apply]
    simp [momentWord]
  rw [hist_step hs,map_sum,iterate_derivative_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Function.iterate_succ_apply,moment_push,iterate_derivative_C_mul,← mul_assoc,← map_mul,
    ← pow_add,Nat.add_sub_of_le (hf (Finset.empty_subset _))]

theorem hist_derivative_eq {S : Finset α} {f g : Finset α → ℕ} (hf : Monotone f)
    (hg : Monotone g) (k : ℕ) (he : ∀ A ⊆ S, k ≤ A.card → f A = g A) :
    C ((1-X : K)^(f ∅)) * derivative^[k] (moment (hist S f)) =
      C ((1-X : K)^(g ∅)) * derivative^[k] (moment (hist S g)) := by
  induction k generalizing S f g with
  | zero =>
    have hh := hist_congr (S := S) (f := f) (g := g) (k := 0)
      (fun A ha => by rw [he A ha (Nat.zero_le _),add_zero])
    rw [he _ (Finset.empty_subset S) (Nat.zero_le _),hh]
  | succ k ih =>
    rw [scaled_hist_derivative _ _ f hf, scaled_hist_derivative _ _ g hg]
    apply Finset.sum_congr rfl
    intro x hx
    have hf' : Monotone (fun A => f (insert x A)) :=
      fun _ _ h => hf (Finset.insert_subset_insert x h)
    have hg' : Monotone (fun A => g (insert x A)) :=
      fun _ _ h => hg (Finset.insert_subset_insert x h)
    apply ih hf' hg'
    intro A ha hA
    have hx' : x ∉ A := fun hy => Finset.notMem_erase _ _ (ha hy)
    exact he _ (Finset.insert_subset hx (ha.trans (Finset.erase_subset _ _)))
      (by rw [Finset.card_insert_of_notMem hx'];omega)

theorem degree_lt_of_iter_zero {p : B} {k : ℕ} (hk : 0 < k) (he : derivative^[k] p = 0) :
    p.natDegree < k := by
  induction k generalizing p with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply] at he
    by_cases hn : n = 0
    · subst n
      have hc := eq_C_of_derivative_eq_zero (show derivative p = 0 from he)
      rw [hc,natDegree_C]
      decide
    · have hh := ih (Nat.pos_of_ne_zero hn) he
      rw [natDegree_derivative] at hh
      omega

theorem moment_degree_of_agree {S : Finset α} {f g : Finset α → ℕ} (hf : Monotone f)
    (hg : Monotone g) (hf0 : f ∅ = 0) (hg0 : g ∅ = 0) (m : ℕ)
    (he : ∀ A ⊆ S, m < A.card → f A = g A) :
    (moment (hist S f) - moment (hist S g)).natDegree ≤ m := by
  have he' := hist_derivative_eq hf hg (m+1) he
  simp only [hf0,hg0,pow_zero,map_one,one_mul] at he'
  apply Nat.le_of_lt_succ
  apply degree_lt_of_iter_zero (Nat.succ_pos m)
  rw [iterate_derivative_sub,he',sub_self]

theorem poly_common_factor {p q a : B} {m : ℕ}
    (ha : a ≠ 0) (hev : eval 1 a = 1) (hdeg : m ≤ a.natDegree)
    (hp : a ∣ p) (hq : a ∣ q) (he : eval 1 p = eval 1 q)
    (hd : (p-q).natDegree ≤ m) : p = q := by
  obtain ⟨b,hb⟩ := dvd_sub hp hq
  by_cases hz : b = 0
  · rw [hz,mul_zero] at hb
    exact sub_eq_zero.mp hb
  rw [hb,natDegree_mul ha hz] at hd
  have hc := eq_C_of_natDegree_eq_zero (show b.natDegree = 0 by omega)
  have hv : eval 1 (p-q) = 0 := by rw [eval_sub,he,sub_self]
  rw [hb,eval_mul,hev,one_mul,hc,eval_C] at hv
  exact (hz (hc.trans (by rw [hv,map_zero]))).elim

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
variable {α : Type} {C D : Set (Set α × ℕ)} {o p : α}
  {S T : Set α} {m s t : ℕ}

theorem cutSpan_mono (hc : C.Finite) : Monotone (cutSpan C) := by
  intro A B h
  rw [cutSpan_eq_sum hc,cutSpan_eq_sum hc]
  apply Finset.sum_le_sum
  intro q _
  unfold spanTerm
  split
  · rename_i hh
    have hm : HitsBoth B q.1 :=
      ⟨hh.1.mono (Set.inter_subset_inter h Set.Subset.rfl),
       hh.2.mono (Set.inter_subset_inter h Set.Subset.rfl)⟩
    rw [if_pos hm]
  · exact Nat.zero_le _

theorem plantedSpan_mono (hc : C.Finite) (S : Set α) : Monotone (plantedSpan C S) := by
  intro A B h
  rw [plantedSpan_eq_sum hc,plantedSpan_eq_sum hc]
  apply Finset.sum_le_sum
  intro q _
  unfold plantedTerm
  split
  · rename_i hh
    have hm : q.1 ⊆ S ∧ (q.1 ∩ B).Nonempty :=
      ⟨hh.1,hh.2.mono (Set.inter_subset_inter Set.Subset.rfl h)⟩
    rw [if_pos hm]
  · exact Nat.zero_le _

theorem centerSpan_mono (h : ValidCuts o C) : Monotone (centerSpan h) := by
  intro A B hsub
  exact Finset.sum_le_sum fun i _ => plantedSpan_mono h.all_finite (armSet h i) hsub

variable [Fintype α] [DecidableEq α] {h : ValidCuts o C} {k : ValidCuts p D}

theorem centerPoly_eval_one (h : ValidCuts o C) (hn : NoBalanced C) :
    eval 1 (centerPoly h) = 1 := by
  obtain ⟨b,hb⟩ := exists_arm_branches h
  rw [centerPoly,center_moment h hn b hb]
  change evalRingHom (1 : K) (∏ i, (b i).poly) = 1
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ => (b i).eval_one

theorem LargestSmall.center_degree (hm : LargestSmall h m) (hl : 2*m < Fintype.card α) :
    (centerPoly h - moment (uword C Finset.univ)).natDegree ≤ m := by
  have he : labels (Set.univ : Set α) = Finset.univ := by ext; simp
  rw [centerPoly,he,uword]
  apply moment_degree_of_agree
  · exact fun _ _ hsub => centerSpan_mono h (Finset.coe_subset.mpr hsub)
  · exact fun _ _ hsub => cutSpan_mono h.finite (Finset.coe_subset.mpr hsub)
  · simp [centerSpan]
  · simp [cutSpan_nil]
  · intro A _ hA
    exact hm.centerSpan_large hl (by rwa [Set.ncard_coe_finset])

theorem centerPoly_difference (hm : LargestSmall h m) (km : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (he : uword C Finset.univ = uword D Finset.univ) :
    (centerPoly h - centerPoly k).natDegree ≤ m := by
  have hc := hm.center_degree hl
  have hd := km.center_degree hl
  rw [he] at hc
  simpa only [sub_sub_sub_cancel_right] using (natDegree_sub_le _ _).trans (max_le hc hd)

theorem sameCuts_of_common_factor (hm : LargestSmall h m) (km : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (he : uword C Finset.univ = uword D Finset.univ)
    (a : B) (ha : a ≠ 0) (hev : eval 1 a = 1) (hdeg : m ≤ a.natDegree)
    (hp : a ∣ centerPoly h) (hq : a ∣ centerPoly k) : SameCuts C D := by
  apply sameCuts_of_centerPoly h k (hm.noBalanced hl) (km.noBalanced hl)
  exact poly_common_factor ha hev hdeg hp hq
    ((centerPoly_eval_one h (hm.noBalanced hl)).trans (centerPoly_eval_one k (km.noBalanced hl)).symm)
    (centerPoly_difference hm km hl he)

theorem arm_factor (hn : NoBalanced C) (hs : (S,s) ∈ arms h) :
    ∃ b : Branch, Realizes (AllCuts C) S b ∧ b.poly ∣ centerPoly h := by
  obtain ⟨b,hb⟩ := exists_arm_branches h
  let i : ↥(arms h) := ⟨(S,s),hs⟩
  refine ⟨b i,hb i,?_⟩
  rw [centerPoly,center_moment h hn b hb]
  exact Finset.dvd_prod_of_mem (fun j => (b j).poly) (Finset.mem_univ i)

theorem sameCuts_of_common_arm (hm : LargestSmall h m) (km : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (he : uword C Finset.univ = uword D Finset.univ)
    (hs : (S,s) ∈ slices h m) (ht : (T,t) ∈ slices k m)
    (heq : moment (plantedHist C S) = moment (plantedHist D T)) : SameCuts C D := by
  have hc : S.ncard = m := (mem_slices.mp hs).2
  rw [hm.slices_eq_arms hl] at hs
  rw [km.slices_eq_arms hl] at ht
  obtain ⟨a,ha,hpa⟩ := arm_factor (h := h) (hm.noBalanced hl) (Finset.mem_filter.mp hs).1
  obtain ⟨b,hb,hpb⟩ := arm_factor (h := k) (km.noBalanced hl) (Finset.mem_filter.mp ht).1
  rw [plantedHist,plantedHist,ha.hist_eq_full h,hb.hist_eq_full k,moment_full,moment_full] at heq
  apply sameCuts_of_common_factor hm km hl he a.poly a.nonzero a.eval_one _ hpa
  · rwa [heq]
  · rw [a.degree_eq,ha.size,hc]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o p : α}
    {h : ValidCuts o C} {k : ValidCuts p D} {n m s t : ℕ} {S T : Set α}

omit [Fintype α] [DecidableEq α] in
theorem ValidCuts.slice_pos (h : ValidCuts o C) {q : Set α × ℕ} (hq : q ∈ slices h m) :
    0 < q.2 := h.all_positive (S := q.1) (s := q.2) (mem_slices.mp hq).1

theorem slice_weight_eq (h : ValidCuts o C) (k : ValidCuts p D)
    (he : uword C Finset.univ = uword D Finset.univ)
    (hm : 0 < m) (hl : m < Fintype.card α) :
    ∑ q ∈ slices h m, q.2 = ∑ q ∈ slices k m, q.2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hu := congrArg (fun x => mass (EvansWord.terminal (stemTest m) x)) he
  have hx : 0 < Fintype.card α - (m+1) := by omega
  have hy : Fintype.card α - (m+1) + (m+1) = Fintype.card α := by omega
  change mass (EvansWord.terminal (stemTest m) (uword C Finset.univ)) =
    mass (EvansWord.terminal (stemTest m) (uword D Finset.univ)) at hu
  rw [h.extract_stem hx hy,k.extract_stem hx hy] at hu
  simp only [map_sum,map_smul,smul_eq_mul,uword,mass_hist,mul_one,← Finset.sum_mul] at hu
  have hf : ((m+1).factorial : ℚ) ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hf hu

omit [Fintype α] [DecidableEq α] in
theorem slice_nonempty_weight (h : ValidCuts o C) (m : ℕ) :
    (slices h m).Nonempty ↔ 0 < ∑ q ∈ slices h m, q.2 := by
  constructor
  · exact Finset.sum_pos (fun _ hq => h.slice_pos hq)
  · intro hpos
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hpos
    exact (lt_irrefl _ hpos)

theorem slices_nonempty_iff (h : ValidCuts o C) (k : ValidCuts p D)
    (he : uword C Finset.univ = uword D Finset.univ) (m : ℕ) :
    (slices h m).Nonempty ↔ (slices k m).Nonempty := by
  have aux {C : Set (Set α × ℕ)} {o} {h : ValidCuts o C} (hm : (slices h m).Nonempty) :
      0 < m ∧ m < Fintype.card α := by
    obtain ⟨⟨S,s⟩,hp⟩ := hm
    obtain ⟨hs,he⟩ := mem_slices.mp hp
    have h1 := (Set.ncard_pos (Set.toFinite _)).mpr (h.all_nonempty hs)
    have h2 := (Set.ncard_pos (Set.toFinite _)).mpr (h.all_nonempty (AllCuts.compl hs))
    have hc := Set.ncard_add_ncard_compl S
    rw [Nat.card_eq_fintype_card] at hc
    change S.ncard = m at he
    omega
  by_cases hn : 0 < m ∧ m < Fintype.card α
  · rw [slice_nonempty_weight,slice_nonempty_weight,slice_weight_eq h k he hn.1 hn.2]
  · exact iff_of_false (fun hp => hn (aux hp)) (fun hp => hn (aux hp))

theorem LargestSmall.transfer (hm : LargestSmall h m) (k : ValidCuts p D)
    (he : uword C Finset.univ = uword D Finset.univ) : LargestSmall k m :=
  ⟨(slices_nonempty_iff h k he m).mp hm.1,hm.2.1,
    fun i hi => hm.2.2 i ((slices_nonempty_iff h k he i).mpr hi)⟩

theorem slice_observation (h : ValidCuts o C) (k : ValidCuts p D)
    (he : uword C Finset.univ = uword D Finset.univ)
    (hm : 0 < m) (hl : m < Fintype.card α) (L : Test m) :
    ∑ q ∈ slices h m, score L (plantedHist C q.1) • uword C (labels q.1ᶜ) =
    ∑ q ∈ slices k m, score L (plantedHist D q.1) • uword D (labels q.1ᶜ) := by
  have hx : 0 < Fintype.card α - m := by omega
  have hy : Fintype.card α - m + m = Fintype.card α := by omega
  rw [← h.extract hx hm hy, ← k.extract hx hm hy,he]

theorem balanced_observation (h : ValidCuts o C) (k : ValidCuts p D)
    (he : uword C Finset.univ = uword D Finset.univ)
    (hm : 0 < m) (hl : m+m = Fintype.card α)
    (hs : (S,s) ∈ slices h m) (ht : (T,t) ∈ slices k m) :
    s = t ∧ ∀ L : Test m,
    score L (plantedHist C S) • uword C (labels Sᶜ) +
      score L (plantedHist C Sᶜ) • uword C (labels S) =
    score L (plantedHist D T) • uword D (labels Tᶜ) +
      score L (plantedHist D Tᶜ) • uword D (labels T) := by
  have hx : m < Fintype.card α := by omega
  have hn {X : Set α} {z : ℕ} : (X,z) ∉ ({(Xᶜ,z)} : Finset (Set α × ℕ)) := by
    intro h
    have heq : X = Xᶜ := (Prod.mk.inj (Finset.mem_singleton.mp h)).1
    have hiff : o ∈ X ↔ o ∉ X := Set.ext_iff.mp heq o
    exact iff_not_self hiff
  constructor
  · have hw := slice_weight_eq h k he hm hx
    rw [balance_slices h hl hs,balance_slices k hl ht,
      Finset.sum_insert hn,Finset.sum_insert hn,Finset.sum_singleton,Finset.sum_singleton] at hw
    change s+s = t+t at hw
    omega
  · intro L
    have hx' := slice_observation h k he hm hx L
    rw [balance_slices h hl hs,balance_slices k hl ht,
      Finset.sum_insert hn,Finset.sum_insert hn,Finset.sum_singleton,Finset.sum_singleton] at hx'
    simpa only [compl_compl] using hx'

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
variable {α : Type} [DecidableEq α]

noncomputable def pointTerm (n a : ℕ) : B :=
  C ((1-X : K)^a) * (X - 1)^n

noncomputable def subsetPoly (S : Finset α) (f : Finset α → ℕ) : B :=
  ∑ A ∈ S.powerset, pointTerm A.card (f A)

omit [DecidableEq α] in
theorem subsetPoly_eval (S : Finset α) (f : Finset α → ℕ) :
    eval 1 (subsetPoly S f) = (1-X : K)^(f ∅) := by
  rw [subsetPoly,eval_finsetSum,Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr
    (Finset.empty_subset _))]
  · simp [pointTerm]
  · intro A _ ha
    have hn : A.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr ha)
    simp [pointTerm,zero_pow hn]

omit [DecidableEq α] in
theorem pointTerm_derivative (A : Finset α) (a : ℕ) :
    derivative (pointTerm A.card a) = ∑ _x ∈ A, pointTerm (A.card-1) a := by
  rw [pointTerm,derivative_C_mul,derivative_pow,Finset.sum_const,nsmul_eq_mul,pointTerm]
  simp only [derivative_sub,derivative_X,derivative_one,sub_zero,mul_one,map_natCast]
  ring

theorem subsetPoly_deriv (S : Finset α) (f : Finset α → ℕ) :
    derivative (subsetPoly S f) =
      ∑ x ∈ S, subsetPoly (S.erase x) (fun A => f (insert x A)) := by
  unfold subsetPoly
  rw [derivative_sum]
  simp_rw [pointTerm_derivative]
  have hrew : ∀ A ∈ S.powerset, (∑ _x ∈ A, pointTerm (A.card-1) (f A)) =
      ∑ x ∈ S, if x ∈ A then pointTerm (A.card-1) (f A) else 0 := by
    intro A ha
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr
      (Finset.mem_powerset.mp ha)]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_filter]
  symm
  have hne (A : Finset α) (hA : A ∈ (S.erase x).powerset) :
      x ∉ A := fun h => Finset.notMem_erase _ _ (Finset.mem_powerset.mp hA h)
  refine Finset.sum_bij (fun A _ => insert x A) ?_ ?_ ?_ ?_
  · intro A hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx
      ((Finset.mem_powerset.mp hA).trans (Finset.erase_subset _ _))),Finset.mem_insert_self ..⟩
  · intro A hA B hB he
    have he' := congrArg (fun T : Finset α => T.erase x) he
    simpa only [Finset.erase_insert (hne A hA),Finset.erase_insert (hne B hB)] using he'
  · intro T hT
    obtain ⟨ht,hx'⟩ := Finset.mem_filter.mp hT
    exact ⟨T.erase x,Finset.mem_powerset.mpr (Finset.erase_subset_erase _ (Finset.mem_powerset.mp ht)),
      Finset.insert_erase hx'⟩
  · intro A hA
    rw [Finset.card_insert_of_notMem (hne A hA),Nat.add_sub_cancel]

theorem scaled_hist_subsetPoly (S : Finset α) (f : Finset α → ℕ) (hf : Monotone f) :
    C ((1-X : K)^(f ∅)) * moment (hist S f) = subsetPoly S f := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    apply poly_ext
    · rw [derivative_C_mul,subsetPoly_deriv]
      have hh := scaled_hist_derivative 0 S f hf
      simp only [Nat.zero_add,Function.iterate_zero_apply,Function.iterate_one] at hh
      rw [hh]
      apply Finset.sum_congr rfl
      intro x hx
      exact ih _ (Finset.erase_ssubset hx) (fun A => f (insert x A))
        (fun _ _ h => hf (Finset.insert_subset_insert x h))
    · rw [eval_mul,eval_C,moment_one,mass_hist,map_one,mul_one,subsetPoly_eval]

theorem moment_hist_subsetPoly (S : Finset α) (f : Finset α → ℕ) (hf : Monotone f)
    (h0 : f ∅ = 0) : moment (hist S f) = subsetPoly S f := by
  simpa only [h0,pow_zero,map_one,one_mul] using scaled_hist_subsetPoly S f hf

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Comparison of rooted and unrooted polynomials -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}

noncomputable def unrootedPoly (C : Set (Set α × ℕ)) (S : Set α) : B :=
  moment (uword C (labels S))

noncomputable def plantedPoly (C : Set (Set α × ℕ)) (S : Set α) : B :=
  moment (plantedHist C S)

theorem unrootedPoly_eq (h : ValidCuts o C) (S : Set α) :
    unrootedPoly C S = subsetPoly (labels S) (fun A => cutSpan C A) := by
  rw [unrootedPoly,uword]
  exact moment_hist_subsetPoly _ _ (fun _ _ hs => cutSpan_mono h.finite (Finset.coe_subset.mpr hs))
    (by simp [cutSpan_nil])

theorem plantedPoly_eq (h : ValidCuts o C) (S : Set α) :
    plantedPoly C S = subsetPoly (labels S) (fun A => plantedSpan (AllCuts C) S A) := by
  rw [plantedPoly,plantedHist]
  exact moment_hist_subsetPoly _ _ (fun _ _ hs =>
    plantedSpan_mono h.all_finite S (Finset.coe_subset.mpr hs)) (by simp)

theorem centerPoly_eq (h : ValidCuts o C) :
    centerPoly h = subsetPoly (Finset.univ : Finset α) (fun A => centerSpan h A) := by
  have he : labels (Set.univ : Set α) = Finset.univ := by ext; simp
  rw [centerPoly,he]
  exact moment_hist_subsetPoly _ _ (fun _ _ hs => centerSpan_mono h (Finset.coe_subset.mpr hs))
    (by simp [centerSpan])

omit [DecidableEq α] in
theorem subsetPoly_univ (S : Set α) (f : Finset α → ℕ) :
    subsetPoly (labels S) f = ∑ A ∈ (Finset.univ : Finset α).powerset,
      if (A : Set α) ⊆ S then pointTerm A.card (f A) else 0 := by
  have he : (Finset.univ : Finset α).powerset.filter (fun A : Finset α => (A : Set α) ⊆ S) =
      (labels S).powerset := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    rw [← Finset.coe_subset,coe_labels]
  rw [← Finset.sum_filter,he,subsetPoly]

theorem center_correction (h : ValidCuts o C) (hn : NoBalanced C) :
    centerPoly h - unrootedPoly C Set.univ =
      ∑ i, (plantedPoly C (armSet h i) - unrootedPoly C (armSet h i)) := by
  have he : labels (Set.univ : Set α) = Finset.univ := by ext; simp
  simp only [centerPoly_eq,unrootedPoly_eq h,plantedPoly_eq h]
  rw [he]
  simp_rw [subsetPoly_univ]
  simp only [subsetPoly,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h0 : A = ∅
  · simp [h0,cutSpan_nil,centerSpan]
  by_cases hx : ∃ i, (A : Set α) ⊆ armSet h i
  · obtain ⟨i,hi⟩ := hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [if_pos hi,if_pos hi,centerSpan_single_arm h i hi]
    · intro j _ hji
      obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have hj : ¬ (A : Set α) ⊆ armSet h j := fun hh =>
        Set.disjoint_left.mp (armSet_disjoint h hji) (hh ha) (hi ha)
      rw [if_neg hj,if_neg hj,sub_self]
  · push Not at hx
    rw [centerSpan_eq_cutSpan h hn hx,sub_self]
    symm
    exact Finset.sum_eq_zero (fun i _ => by rw [if_neg (hx i),if_neg (hx i),sub_self])

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}

noncomputable def forestSet (h : ValidCuts o C) (I : Finset ↥(arms h)) : Set α :=
  ⋃ i ∈ I, armSet h i

omit [Fintype α] [DecidableEq α] in
theorem mem_forestSet (h : ValidCuts o C) (I : Finset ↥(arms h)) (x : α) :
    x ∈ forestSet h I ↔ ∃ i ∈ I, x ∈ armSet h i := by simp [forestSet]

omit [DecidableEq α] in
theorem forestSet_disjoint (h : ValidCuts o C) {I : Finset ↥(arms h)} {i : ↥(arms h)}
    (hi : i ∉ I) : Disjoint (armSet h i) (forestSet h I) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj,hj'⟩ := (mem_forestSet h I x).mp hy
  exact Set.disjoint_left.mp (armSet_disjoint h (show i ≠ j by rintro rfl; contradiction)) hx hj'

omit [DecidableEq α] in
theorem forestSet_insert (h : ValidCuts o C) (I : Finset ↥(arms h)) (i : ↥(arms h)) :
    forestSet h (insert i I) = armSet h i ∪ forestSet h I := by
  ext x
  simp [mem_forestSet]

omit [DecidableEq α] in
theorem centerSpan_insensitive (h : ValidCuts o C) {S A B : Set α} (i : ↥(arms h))
    (ha : A ⊆ armSet h i) (hb : B ⊆ S) (hd : Disjoint (armSet h i) S) :
    centerSpan h (A ∪ B) = plantedSpan (AllCuts C) (armSet h i) A + centerSpan h B := by
  rw [← centerSpan_single_arm h i ha]
  unfold centerSpan
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    have hu : ∀ x ∈ armSet h i, x ∈ A ∪ B ↔ x ∈ A := by
      intro x hx
      exact ⟨fun h => h.elim id (fun h' => (Set.disjoint_left.mp hd hx (hb h')).elim),Or.inl⟩
    have hz : ∀ x ∈ armSet h i, x ∈ B ↔ x ∈ (∅ : Set α) := fun x hx =>
      iff_of_false (fun h' => Set.disjoint_left.mp hd hx (hb h')) (Set.notMem_empty _)
    rw [plantedSpan_congr _ _ _ _ hu,plantedSpan_congr _ _ _ _ hz,plantedSpan_empty,add_zero]
  · have hd' := armSet_disjoint h hij
    have hu : ∀ x ∈ armSet h j, x ∈ A ∪ B ↔ x ∈ B := by
      intro x hx
      exact ⟨fun h => h.elim (fun h' => (Set.disjoint_left.mp hd' (ha h') hx).elim) id,Or.inr⟩
    have hz : ∀ x ∈ armSet h j, x ∈ A ↔ x ∈ (∅ : Set α) := fun x hx =>
      iff_of_false (fun h' => Set.disjoint_left.mp hd' (ha h') hx) (Set.notMem_empty _)
    rw [plantedSpan_congr _ _ _ _ hu,plantedSpan_congr _ _ _ _ hz,plantedSpan_empty,zero_add]

theorem forest_product (h : ValidCuts o C) (I : Finset ↥(arms h)) :
    moment (hist (labels (forestSet h I)) (fun A => centerSpan h A)) =
      ∏ i ∈ I, plantedPoly C (armSet h i) := by
  induction I using Finset.induction_on with
  | empty =>
    have he : labels (forestSet h ∅) = ∅ := by ext; simp [mem_forestSet]
    simp [he,momentWord]
  | @insert i I hi ih =>
    have hd := forestSet_disjoint h hi
    have hd' : Disjoint (labels (armSet h i)) (labels (forestSet h I)) := by
      rwa [← Finset.disjoint_coe,coe_labels,coe_labels]
    rw [forestSet_insert,labels_union,Finset.prod_insert hi,← ih,plantedPoly,plantedHist,← moment_sh]
    congr 1
    apply hist_union hd'
    intro A ha B hb
    rw [Finset.coe_union]
    exact centerSpan_insensitive h i (fun _ hx => mem_labels.mp (ha hx))
      (fun _ hx => mem_labels.mp (hb hx)) hd

theorem forest_correction (h : ValidCuts o C) (hn : NoBalanced C) (I : Finset ↥(arms h)) :
    (∏ i ∈ I, plantedPoly C (armSet h i)) - unrootedPoly C (forestSet h I) =
      ∑ i ∈ I, (plantedPoly C (armSet h i) - unrootedPoly C (armSet h i)) := by
  rw [← forest_product,moment_hist_subsetPoly _ _
    (fun _ _ hs => centerSpan_mono h (Finset.coe_subset.mpr hs)) (by simp [centerSpan])]
  simp only [unrootedPoly_eq h,plantedPoly_eq h,subsetPoly_univ]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := I)]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h0 : A = ∅
  · simp [h0,cutSpan_nil,centerSpan]
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  by_cases hx' : ∃ i ∈ I, (A : Set α) ⊆ armSet h i
  · obtain ⟨i,hi,ha⟩ := hx'
    have hh : (A : Set α) ⊆ forestSet h I :=
      fun x hx => (mem_forestSet h I x).mpr ⟨i,hi,ha hx⟩
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [if_pos ha,if_pos ha,if_pos hh,if_pos hh,centerSpan_single_arm h i ha]
    · intro j _ hji
      have hj : ¬ (A : Set α) ⊆ armSet h j := fun hh =>
        Set.disjoint_left.mp (armSet_disjoint h hji) (hh hx) (ha hx)
      rw [if_neg hj,if_neg hj,sub_self]
  · push Not at hx'
    rw [Finset.sum_eq_zero (fun i hi => by rw [if_neg (hx' i hi),if_neg (hx' i hi),sub_self])]
    by_cases hh : (A : Set α) ⊆ forestSet h I
    · have ha : ∀ i, ¬ (A : Set α) ⊆ armSet h i := by
        intro i hi
        by_cases hmem : i ∈ I
        · exact hx' i hmem hi
        · exact Set.disjoint_left.mp (forestSet_disjoint h hmem) (hi hx) (hh hx)
      rw [centerSpan_eq_cutSpan h hn ha,sub_self]
    · rw [if_neg hh,if_neg hh,sub_self]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} {C : Set (Set α × ℕ)} {o : α} {S : Set α} {s : ℕ}

noncomputable def sideFamily (h : ValidCuts o C) (A : Set α) : Family α :=
  h.all_finite.toFinset.filter (fun p => p.1 ⊆ A)

@[simp] theorem mem_sideFamily {h : ValidCuts o C} {p : Set α × ℕ} :
    p ∈ sideFamily h S ↔ p ∈ AllCuts C ∧ p.1 ⊆ S := by simp [sideFamily]

theorem sideFamily_cost (h : ValidCuts o C) (A : Set α) (T : Finset α) :
    cost (sideFamily h A) T = plantedSpan (AllCuts C) A T := by
  rw [cost,sideFamily,Finset.sum_filter,plantedSpan_eq_sum h.all_finite]
  apply Finset.sum_congr rfl
  intro p _
  unfold plantedTerm
  split_ifs <;> grind

theorem sideFamily_rooted [Finite α] (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    Rooted (sideFamily h S) (labels S) s := by
  constructor
  · rintro ⟨A,a⟩ ha ⟨B,b⟩ hb
    exact h.all_laminar_in hs (mem_sideFamily.mp ha).1 (mem_sideFamily.mp hb).1
      (mem_sideFamily.mp ha).2 (mem_sideFamily.mp hb).2
  · intro p hp q hq
    exact h.unique_weight (mem_sideFamily.mp hp).1 (mem_sideFamily.mp hq).1
  · simpa using (show (S,s) ∈ sideFamily h S from mem_sideFamily.mpr ⟨hs,Set.Subset.rfl⟩)
  · intro p hp
    rw [coe_labels]
    exact (mem_sideFamily.mp hp).2
  · rintro ⟨A,a⟩ ha
    exact h.all_nonempty (mem_sideFamily.mp ha).1
  · rintro ⟨A,a⟩ ha
    exact h.all_positive (mem_sideFamily.mp ha).1

theorem sideFamily_hist [Finite α] [DecidableEq α] (h : ValidCuts o C) (A : Set α) :
    hist (labels A) (cost (sideFamily h A)) = plantedHist C A := by
  rw [plantedHist,funext (sideFamily_cost h A)]

theorem ValidCuts.sum_sideFamily (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (F : Set α × ℕ → ℕ) (hz : ∀ U u, (U,u) ∈ AllCuts C → S ⊆ U ∨ S ⊆ Uᶜ → F (U,u) = 0) :
    ∑ᶠ p ∈ AllCuts C, F p = ∑ p ∈ sideFamily h S, (F p + F (reverseCut p)) := by
  let G := fun p : Set α × ℕ => if p.1 ⊆ S then F p else 0
  let H := fun p : Set α × ℕ => if p.1 ⊆ S then F (reverseCut p) else 0
  have hh : ∑ᶠ p ∈ AllCuts C, F p = ∑ᶠ p ∈ AllCuts C, (G p + H (reverseCut p)) := by
    apply finsum_mem_congr rfl
    rintro ⟨U,u⟩ hu
    dsimp only [G,H]
    rw [reverseCut_involutive]
    change F (U,u) = (if U ⊆ S then F (U,u) else 0) + if Uᶜ ⊆ S then F (U,u) else 0
    by_cases ha : U ⊆ S
    · have hn : ¬ Uᶜ ⊆ S := by
        obtain ⟨x,hx⟩ := h.all_nonempty (AllCuts.compl hs)
        exact fun hh => hx (by by_cases h : x ∈ U; exact ha h; exact hh h)
      rw [if_pos ha,if_neg hn,add_zero]
    by_cases hb : Uᶜ ⊆ S
    · rw [if_neg ha,if_pos hb,zero_add]
    · have hc : S ⊆ U ∨ S ⊆ Uᶜ := by
        rcases (h.all_compatible hs hu).cases with h1 | h2 | h3 | h4
        · exact (ha h1).elim
        · exact Or.inr (Set.subset_compl_comm.mp h2)
        · exact (hb h3).elim
        · exact Or.inl (Set.compl_subset_compl.mp h4)
      rw [if_neg ha,if_neg hb,add_zero,hz U u hu hc]
  rw [hh,finsum_mem_add_distrib h.all_finite,h.sum_reverse H,
    finsum_mem_eq_finite_toFinset_sum G h.all_finite,
    finsum_mem_eq_finite_toFinset_sum H h.all_finite,sideFamily,Finset.sum_add_distrib,
    Finset.sum_filter,Finset.sum_filter]

theorem sideFamily_active (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (T : Finset α) (ht : (T : Set α) ⊆ S) :
    active (sideFamily h S) (sideFamily h S) T = cutSpan C T := by
  have hz : ∀ U u, (U,u) ∈ AllCuts C → S ⊆ U ∨ S ⊆ Uᶜ → spanTerm T (U,u) = 0 := by
    rintro U u _ hsub
    have hn : ¬ HitsBoth (T : Set α) U := by
      rintro ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
      exact hsub.elim (fun he => hy' (he (ht hy))) (fun he => he (ht hx) hx')
    exact if_neg hn
  have hh := h.sum_sideFamily hs _ hz
  have hr (p : Set α × ℕ) : spanTerm T (reverseCut p) = spanTerm T p := by
    simp only [spanTerm,reverseCut,HitsBoth.compl_iff]
  rw [h.sum_allCuts_finset] at hh
  simp_rw [hr] at hh
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
  rw [cutSpan_eq_sum h.finite, show ∑ q ∈ h.finite.toFinset, spanTerm T q =
    ∑ q ∈ sideFamily h S, spanTerm T q by omega,active]
  apply Finset.sum_congr rfl
  intro q hq
  have hn : ¬(T : Set α) ⊆ q.1 ↔ ((T : Set α) ∩ q.1ᶜ).Nonempty := Set.not_subset
  simp only [activeTerm,spanTerm,HitsBoth,hq,not_true_eq_false,false_or,hn,Set.inter_comm q.1]
  congr 1

theorem sideFamily_active_hist [Finite α] [DecidableEq α] (h : ValidCuts o C)
    (hs : (S,s) ∈ AllCuts C) :
    hist (labels S) (active (sideFamily h S) (sideFamily h S)) = uword C (labels S) := by
  apply hist_congr (k := 0)
  intro T ht
  exact sideFamily_active h hs _ (fun _ hx => mem_labels.mp (ht hx))

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α β γ : Type} {C : Set (Set α × ℕ)} {D : Set (Set γ × ℕ)}
    {o : α} {p : γ} {h : ValidCuts o C} {k : ValidCuts p D}
    {S : Set α} {T : Set γ} {s t : ℕ} {f : β → α} {g : β → γ}
    [Fintype β]

theorem sum_traceWeight (h : ValidCuts o C) (f : β → α) (F : Set β → ℕ) :
    ∑ P : Set β, traceWeight C f P * F P =
      ∑ᶠ q ∈ AllCuts C, q.2 * F (f ⁻¹' q.1) := by
  simp_rw [traceWeight_sum h,Finset.sum_mul]
  rw [Finset.sum_comm,finsum_mem_eq_finite_toFinset_sum _ h.all_finite]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_eq_single_of_mem (f ⁻¹' q.1) (Finset.mem_univ _),if_pos rfl]
  exact fun P _ hn => by rw [if_neg hn.symm,zero_mul]

theorem sideFamily_signal (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (hr : Set.range f = S) (F : Set β → ℕ) (hz : F ∅ = 0) (hu : F Set.univ = 0) :
    ∑ P : Set β, traceWeight C f P * F P =
      ∑ q ∈ sideFamily h S, q.2 * (F (f ⁻¹' q.1) + F (f ⁻¹' q.1)ᶜ) := by
  rw [sum_traceWeight h,h.sum_sideFamily hs]
  · apply Finset.sum_congr rfl
    intro q _
    rw [mul_add]
    rfl
  · rintro U u _ (h1 | h2)
    · have he : f ⁻¹' U = Set.univ :=
        Set.eq_univ_of_forall (fun x => h1 (hr ▸ Set.mem_range_self x))
      change u * F (f ⁻¹' U) = 0
      rw [he,hu,mul_zero]
    · have he : f ⁻¹' U = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun x => h2 (hr ▸ Set.mem_range_self x))
      change u * F (f ⁻¹' U) = 0
      rw [he,hz,mul_zero]

theorem compressed_signal [Nontrivial β] (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T) (b c : β)
    (he : ∀ P t, (P,t) ∈ AllCuts (compress C f b) ↔ (P,t) ∈ AllCuts (compress D g c))
    (F : Set β → ℕ) (hz : F ∅ = 0) (hu : F Set.univ = 0) :
    ∑ q ∈ sideFamily h S, q.2 * (F (f ⁻¹' q.1) + F (f ⁻¹' q.1)ᶜ) =
      ∑ q ∈ sideFamily k T, q.2 * (F (g ⁻¹' q.1) + F (g ⁻¹' q.1)ᶜ) := by
  rw [← sideFamily_signal h hs hr F hz hu,← sideFamily_signal k ht hr' F hz hu]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hp : P.Nonempty
  · by_cases hp' : Pᶜ.Nonempty
    · rw [traceWeight_of_compress_iso h k hf hg b c he hp hp']
    · have heq := Set.not_nonempty_iff_eq_empty.mp hp'
      have he' : P = Set.univ := by rw [← compl_compl P,heq,Set.compl_empty]
      rw [he',hu,mul_zero,mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hp,hz,mul_zero,mul_zero]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open scoped Classical
variable {α : Type}

noncomputable def hit (L : Set α → Prop) (T : Finset α) (U : Set α) : ℕ :=
  if L U ∧ (U ∩ (T : Set α)).Nonempty then 1 else 0

noncomputable def orientedCost (E : Family α) (S : Finset α) (L : Set α → Prop)
    (T : Finset α) : ℕ :=
  ∑ q ∈ E, q.2 * (hit L T q.1 + hit L T ((S : Set α) \ q.1))

noncomputable def centralCost (E : Family α) (S : Finset α) : Finset α → ℕ :=
  orientedCost E S (fun U => 2 * U.ncard < S.card)

noncomputable def halfCost (E : Family α) (S : Finset α) (H : Set α) : Finset α → ℕ :=
  orientedCost E S (fun U => U ⊂ H)

theorem centralCost_eq {E : Family α} {S : Finset α} {s : ℕ} (h : Rooted E S s)
    {T : Finset α} (ht : T ⊆ S) :
    centralCost E S T = ∑ q ∈ E,
      if (2*q.1.ncard < S.card ∧ (q.1 ∩ (T : Set α)).Nonempty) ∨
        (S.card < 2*q.1.ncard ∧ (q.1ᶜ ∩ (T : Set α)).Nonempty) then q.2 else 0 := by
  apply Finset.sum_congr rfl
  intro q hq
  have hcard := Set.ncard_sdiff_add_ncard_of_subset (h.below q hq) S.finite_toSet
  rw [Set.ncard_coe_finset] at hcard
  have hinter : (((S : Set α) \ q.1) ∩ (T : Set α)) = q.1ᶜ ∩ (T : Set α) := by
    ext x
    exact ⟨fun hx => ⟨hx.1.2,hx.2⟩,fun hx => ⟨⟨ht hx.2,hx.1⟩,hx.2⟩⟩
  have hlt : 2*((S : Set α) \ q.1).ncard < S.card ↔ S.card < 2*q.1.ncard := by omega
  simp only [hit,hinter,hlt]
  split_ifs <;> simp <;> grind

variable [DecidableEq α]
noncomputable def centralHist (E : Family α) (S : Finset α) : W :=
  hist S (centralCost E S)

noncomputable def halfHist [Finite α] (E : Family α) (S : Finset α) (H : Set α) : W :=
  hist (OMA.S_evans_lanoue_tree_from_random_subtree_lengths.labels H) (halfCost E S H)

end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α β γ : Type} {C : Set (Set α × ℕ)} {D : Set (Set γ × ℕ)}
    {o : α} {p : γ} {h : ValidCuts o C} {k : ValidCuts p D}
    {S : Set α} {T : Set γ} {s t : ℕ} {f : β → α} {g : β → γ}
    [Fintype β] [Finite α] [Finite γ]

omit [Fintype β] [Finite α] in
theorem hit_image (hf : Function.Injective f) {L : Set α → Prop} {R : Set β → Prop}
    (he : ∀ U, L (f '' U) ↔ R U) (A : Finset β) (U : Set β) :
    hit L (A.map ⟨f,hf⟩) (f '' U) = hit R A U := by
  have hcoe : (A.map ⟨f,hf⟩ : Set α) = f '' (A : Set β) := Finset.coe_map .. 
  have hh : (f '' U ∩ (A.map ⟨f,hf⟩ : Set α)).Nonempty ↔ (U ∩ (A : Set β)).Nonempty := by
    rw [hcoe,← Set.image_inter hf,Set.image_nonempty]
  simp only [hit,he,hh]

omit [Fintype β] in
theorem orientedCost_map (h : ValidCuts o C) (hf : Function.Injective f)
    (hr : Set.range f = S) {L : Set α → Prop} {R : Set β → Prop}
    (he : ∀ U, L (f '' U) ↔ R U) (A : Finset β) :
    orientedCost (sideFamily h S) (labels S) L (A.map ⟨f,hf⟩) =
    ∑ q ∈ sideFamily h S, q.2 * (hit R A (f ⁻¹' q.1) + hit R A (f ⁻¹' q.1)ᶜ) := by
  apply Finset.sum_congr rfl
  intro q hq
  have hs : q.1 ⊆ Set.range f := hr.symm ▸ (mem_sideFamily.mp hq).2
  have ha := hit_image hf he A (f ⁻¹' q.1)
  have hb := hit_image hf he A (f ⁻¹' q.1)ᶜ
  rw [Set.image_preimage_eq_of_subset hs] at ha
  rw [Set.image_compl_eq_range_sdiff_image hf,Set.image_preimage_eq_of_subset hs,hr] at hb
  rw [coe_labels,ha,hb]

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nontrivial β]

omit [DecidableEq α] [DecidableEq β] [Nontrivial β] in
theorem labels_image (hf : Function.Injective f) (P : Set β) :
    labels (f '' P) = (labels P).map ⟨f,hf⟩ := by
  ext x
  simp [Set.mem_image]

theorem orientedHist_eq (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T) (b c : β)
    (he : ∀ P t, (P,t) ∈ AllCuts (compress C f b) ↔ (P,t) ∈ AllCuts (compress D g c))
    (P : Set β) {L : Set α → Prop} {M : Set γ → Prop} (R : Set β → Prop)
    (hL : ∀ U, L (f '' U) ↔ R U) (hM : ∀ U, M (g '' U) ↔ R U) (hu : ¬R Set.univ) :
    hist (labels (f '' P)) (orientedCost (sideFamily h S) (labels S) L) =
      hist (labels (g '' P)) (orientedCost (sideFamily k T) (labels T) M) := by
  rw [labels_image hf,labels_image hg,hist_map,hist_map]
  apply hist_congr (k := 0)
  intro A _
  rw [orientedCost_map h hf hr hL,orientedCost_map k hg hr' hM,add_zero]
  exact compressed_signal h k hs ht hf hg hr hr' b c he (hit R A)
    (by simp [hit]) (by simp [hit,hu])

theorem centralHist_eq (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T) (b c : β)
    (he : ∀ P t, (P,t) ∈ AllCuts (compress C f b) ↔ (P,t) ∈ AllCuts (compress D g c)) :
    centralHist (sideFamily h S) (labels S) = centralHist (sideFamily k T) (labels T) := by
  let L := fun U : Set α => 2*U.ncard < (labels S).card
  let M := fun U : Set γ => 2*U.ncard < (labels T).card
  let R := fun U : Set β => 2*U.ncard < Fintype.card β
  have hL (U : Set β) : L (f '' U) ↔ R U := by
    simp only [L,R,Set.ncard_image_of_injective _ hf,labels_card,← hr,
      Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card]
  have hM (U : Set β) : M (g '' U) ↔ R U := by
    simp only [M,R,Set.ncard_image_of_injective _ hg,labels_card,← hr',
      Set.ncard_range_of_injective hg,Nat.card_eq_fintype_card]
  have hu : ¬R Set.univ := by
    simp only [R,Set.ncard_univ,Nat.card_eq_fintype_card]
    omega
  have hh := orientedHist_eq h k hs ht hf hg hr hr' b c he Set.univ R hL hM hu
  rw [Set.image_univ,Set.image_univ,hr,hr'] at hh
  exact hh

theorem halfHist_eq (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T) (b c : β)
    (he : ∀ P t, (P,t) ∈ AllCuts (compress C f b) ↔ (P,t) ∈ AllCuts (compress D g c))
    (P : Set β) :
    halfHist (sideFamily h S) (labels S) (f '' P) =
      halfHist (sideFamily k T) (labels T) (g '' P) := by
  refine orientedHist_eq h k hs ht hf hg hr hr' b c he P (fun U => U ⊂ P) ?_ ?_ ?_
  · intro U
    change (f '' U ⊆ f '' P ∧ ¬ f '' P ⊆ f '' U) ↔ _
    rw [Set.image_subset_image_iff hf,Set.image_subset_image_iff hf]
    rfl
  · intro U
    change (g '' U ⊆ g '' P ∧ ¬ g '' P ⊆ g '' U) ↔ _
    rw [Set.image_subset_image_iff hg,Set.image_subset_image_iff hg]
    rfl
  · exact fun hn => hn.2 (Set.subset_univ _)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open scoped Classical
variable {α γ : Type}

def HalfEdge (E : Family α) (S : Finset α) (q : Set α × ℕ) : Prop :=
  q ∈ E ∧ 2 * q.1.ncard = S.card

def HasHalf (E : Family α) (S : Finset α) : Prop :=
  ∃ q, HalfEdge E S q

variable [Finite α] [Finite γ] [DecidableEq α] [DecidableEq γ]

structure SameCenter (E : Family α) (S : Finset α) (F : Family γ) (T : Finset γ) : Prop where
  central : centralHist E S = centralHist F T
  balanced : HasHalf E S ↔ HasHalf F T
  halves : ∀ q r, HalfEdge E S q → HalfEdge F T r →
    (halfHist E S q.1 = halfHist F T r.1 ∧
      halfHist E S ((S : Set α) \ q.1) = halfHist F T ((T : Set γ) \ r.1)) ∨
    (halfHist E S q.1 = halfHist F T ((T : Set γ) \ r.1) ∧
      halfHist E S ((S : Set α) \ q.1) = halfHist F T r.1)

end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α β γ : Type} {C : Set (Set α × ℕ)} {D : Set (Set γ × ℕ)}
    {o : α} {p : γ} {h : ValidCuts o C} {k : ValidCuts p D}
    {S : Set α} {T : Set γ} {s t : ℕ} {f : β → α} {g : β → γ}
    [Fintype β] [Finite α] [Finite γ] [Nontrivial β]

theorem half_trace (h : ValidCuts o C) (hf : Function.Injective f) (hr : Set.range f = S)
    (b : β) {q : Set α × ℕ} (hq : HalfEdge (sideFamily h S) (labels S) q) :
    (f ⁻¹' q.1, traceWeight C f (f ⁻¹' q.1)) ∈ AllCuts (compress C f b) ∧
    (f ⁻¹' q.1).ncard = (f ⁻¹' q.1)ᶜ.ncard := by
  have hsub : q.1 ⊆ Set.range f := hr.symm ▸ (mem_sideFamily.mp hq.1).2
  have he := hq.2
  rw [labels_card,← hr,Set.ncard_range_of_injective hf,Nat.card_eq_fintype_card] at he
  have hcard := Set.ncard_preimage_of_injective_subset_range hf hsub
  have htot := Set.ncard_add_ncard_compl (f ⁻¹' q.1)
  rw [Nat.card_eq_fintype_card] at htot
  have hp := Fintype.card_pos (α := β)
  refine ⟨(all_compress_iff h hf b _ _).mpr ⟨?_,?_,traceWeight_pos h f (mem_sideFamily.mp hq.1).1,rfl⟩,by omega⟩
  · exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  · exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)

theorem hasHalf_iff (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (hf : Function.Injective f) (hr : Set.range f = S) (b : β) :
    HasHalf (sideFamily h S) (labels S) ↔ ¬NoBalanced (compress C f b) := by
  constructor
  · rintro ⟨q,hq⟩ hn
    obtain ⟨hp,he⟩ := half_trace h hf hr b hq
    exact hn hp he
  · unfold NoBalanced
    push Not
    rintro ⟨P,u,hp,he⟩
    obtain ⟨hposP,hposP',hpos,rfl⟩ := (all_compress_iff h hf b P u).mp hp
    rw [traceWeight_side h hs hf hr hposP hposP'] at hpos
    have aux (A : Set β) (ha : A.ncard = Aᶜ.ncard) (hw : 0 < sideWeight C (f '' A)) :
        HasHalf (sideFamily h S) (labels S) := by
      refine ⟨(f '' A,_),mem_sideFamily.mpr ⟨(sideWeight_pos h _).mp hw,?_⟩,?_⟩
      · rw [← hr]
        exact Set.image_subset_range .. 
      · change 2*(f '' A).ncard = _
        rw [labels_card,← hr,Set.ncard_image_of_injective _ hf,Set.ncard_range_of_injective hf]
        have := Set.ncard_add_ncard_compl A
        omega
    rcases Nat.add_pos_iff_pos_or_pos.mp hpos with h1 | h2
    · exact aux P he h1
    · exact aux Pᶜ (by rw [compl_compl,he]) h2

theorem hasHalf_transfer (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T) (b c : β)
    (he : ∀ P t, (P,t) ∈ AllCuts (compress C f b) ↔ (P,t) ∈ AllCuts (compress D g c)) :
    HasHalf (sideFamily h S) (labels S) ↔ HasHalf (sideFamily k T) (labels T) := by
  rw [hasHalf_iff h hs hf hr b,hasHalf_iff k ht hg hr' c]
  unfold NoBalanced
  simp only [he]

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem sameCenter_of_transport (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T) (b c : β)
    (he : ∀ P t, (P,t) ∈ AllCuts (compress C f b) ↔ (P,t) ∈ AllCuts (compress D g c)) :
    SameCenter (sideFamily h S) (labels S) (sideFamily k T) (labels T) := by
  refine ⟨centralHist_eq h k hs ht hf hg hr hr' b c he,
    hasHalf_transfer h k hs ht hf hg hr hr' b c he,?_⟩
  intro q r hq hh
  obtain ⟨hq',hqbal⟩ := half_trace h hf hr b hq
  obtain ⟨hr'',hrbal⟩ := half_trace k hg hr' c hh
  have hu := balance_unique (compress_valid k hg c) ((he _ _).mp hq') hr'' hqbal hrbal
  have hfq : f '' (f ⁻¹' q.1) = q.1 :=
    Set.image_preimage_eq_of_subset (hr.symm ▸ (mem_sideFamily.mp hq.1).2)
  have hgr : g '' (g ⁻¹' r.1) = r.1 :=
    Set.image_preimage_eq_of_subset (hr'.symm ▸ (mem_sideFamily.mp hh.1).2)
  have he1 := halfHist_eq h k hs ht hf hg hr hr' b c he (f ⁻¹' q.1)
  have he2 := halfHist_eq h k hs ht hf hg hr hr' b c he (f ⁻¹' q.1)ᶜ
  rw [hfq] at he1
  rw [Set.image_compl_eq_range_sdiff_image hf,hfq,hr] at he2
  rw [coe_labels,coe_labels]
  rcases hu with hl | hl
  · have h12 : g ⁻¹' r.1 = f ⁻¹' q.1 := (Prod.mk.inj hl).1
    rw [← h12,hgr] at he1
    rw [← h12,Set.image_compl_eq_range_sdiff_image hg,hgr,hr'] at he2
    exact Or.inl ⟨he1,he2⟩
  · have h12 : g ⁻¹' r.1 = (f ⁻¹' q.1)ᶜ := (Prod.mk.inj hl).1
    have h21 : f ⁻¹' q.1 = (g ⁻¹' r.1)ᶜ := by rw [h12,compl_compl]
    rw [h21,Set.image_compl_eq_range_sdiff_image hg,hgr,hr'] at he1
    rw [← h12,hgr] at he2
    exact Or.inr ⟨he1,he2⟩

theorem sameCenter_of_compress (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = S) (hr' : Set.range g = T) (b c : β)
    (he : SameCuts (compress C f b) (compress D g c)) :
    SameCenter (sideFamily h S) (labels S) (sideFamily k T) (labels T) := by
  obtain ⟨e,he⟩ := he
  have hr'' : Set.range (g ∘ e) = T := by
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,hr']
  exact sameCenter_of_transport h k hs ht hf (hg.comp e.injective) hr hr'' b c
    (fun P t => (he P t).trans (compress_reindex k hg c c e P t).symm)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open scoped Classical
variable {α β : Type} [DecidableEq α] [DecidableEq β]
    {E : Family α} {S : Finset α} {p q : Set α × ℕ}
    {F : Family β} {T : Finset β} {u v : Set β × ℕ} {s c k : ℕ}

def Last (E : Family α) (S : Finset α) (p : Set α × ℕ) : Prop :=
  p ∈ E ∧ S.card ≤ 2*p.1.ncard ∧ ∀ u ∈ E, S.card ≤ 2*u.1.ncard → p.1 ⊆ u.1

noncomputable def lastCharge (S : Finset α) (p : Set α × ℕ) : ℕ :=
  if S.card < 2*p.1.ncard then p.2 else 0

omit [DecidableEq α] in
theorem Rooted.strict_size (h : Rooted E S s) (hq : q ∈ E) (hs : p.1 ⊂ q.1) :
    p.1.ncard < q.1.ncard := Set.ncard_lt_ncard hs (S.finite_toSet.subset (h.below _ hq))

omit [DecidableEq α] in
theorem Last.small (hl : Last E S p) (h : Rooted E S s) (hq : q ∈ E) :
    2*q.1.ncard < S.card ↔ ¬p.1 ⊆ q.1 := by
  refine ⟨fun hh he => ?_,fun hh => lt_of_not_ge (fun hn => hh (hl.2.2 _ hq hn))⟩
  have := Set.ncard_le_ncard he (S.finite_toSet.subset (h.below _ hq))
  have := hl.2.1
  omega

omit [DecidableEq α] in
theorem Last.big (hl : Last E S p) (h : Rooted E S s) (hq : q ∈ E) (hn : q ≠ p) :
    S.card < 2*q.1.ncard ↔ p.1 ⊂ q.1 := by
  constructor
  · intro he
    exact Set.ssubset_iff_subset_ne.mpr ⟨hl.2.2 q hq he.le,
      fun hh => hn (h.simple q hq p hl.1 hh.symm)⟩
  · intro he
    have := h.strict_size (p := p) hq he
    have := hl.2.1
    omega

theorem Last.split (hl : Last E S p) (h : Rooted E S s)
    {A B : Finset α} (ha : A ⊆ outside S p.1) (hb : B ⊆ inside S p.1) :
    centralCost E S (A ∪ B) =
      raised (lastCharge S p) (lateral E p) A + cost (below E p) B := by
  have he : A ∪ B ⊆ S := Finset.union_subset
    (ha.trans (Finset.filter_subset ..)) (hb.trans (Finset.filter_subset ..))
  have hB : (↑B : Set α) ⊆ p.1 := fun _ hx => (Finset.mem_filter.mp (hb hx)).2
  have hA : ∀ x ∈ A, x ∉ p.1 := fun _ hx => (Finset.mem_filter.mp (ha hx)).2
  have hr : raised (lastCharge S p) (lateral E p) A = lateral E p A +
      ∑ q ∈ E, if q = p ∧ A.Nonempty then lastCharge S p else 0 := by
    rcases A.eq_empty_or_nonempty with rfl|hn
    · simp [raised]
    · simp [raised,hn,hl.1]
  rw [centralCost_eq h he,hr,lateral,below,cost,Finset.sum_filter,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,Finset.coe_union]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Set.inter_union_distrib_left,Set.union_nonempty,Set.inter_union_distrib_left,Set.union_nonempty]
  by_cases hn : q = p
  · subst q
    have hi : ¬(p.1ᶜ ∩ (B : Set α)).Nonempty := fun ⟨x,hx,hy⟩ => hx (hB hy)
    have hj : (p.1ᶜ ∩ (A : Set α)).Nonempty ↔ A.Nonempty :=
      ⟨fun ⟨x,_,hx⟩ => ⟨x,hx⟩,fun ⟨x,hx⟩ => ⟨x,hA x hx,hx⟩⟩
    have hd : ¬ Disjoint p.1 p.1 := by
      obtain ⟨x,hx⟩ := h.ne p hl.1
      exact Set.not_disjoint_iff_nonempty_inter.mpr ⟨x,hx,hx⟩
    simp [hi,hj,lastCharge,not_lt.mpr hl.2.1]
    split_ifs <;> grind
  simp only [hl.small h hq,hl.big h hq hn,hn,false_and,ite_false,add_zero]
  by_cases hs : p.1 ⊂ q.1
  · have hi : ¬(q.1ᶜ ∩ (B : Set α)).Nonempty :=
      fun ⟨x,hx,hy⟩ => hx (hs.1 (hB hy))
    have hj : (q.1ᶜ ∩ (A : Set α)).Nonempty ↔ ¬(↑A : Set α) ⊆ q.1 :=
      ⟨fun ⟨x,hx,hy⟩ he => hx (he hy),fun he => by
        obtain ⟨x,hx,hy⟩ := Set.not_subset.mp he
        exact ⟨x,hy,hx⟩⟩
    have ht : ¬q.1 ⊂ p.1 := fun hh => hh.2 hs.1
    simp [hs,hi,hj,ht,hs.1]
  have hpq : ¬p.1 ⊆ q.1 := fun hh => hs (Set.ssubset_iff_subset_ne.mpr
    ⟨hh,fun he => hn (h.simple q hq p hl.1 he.symm)⟩)
  by_cases hd : Disjoint q.1 p.1
  · have hi : ¬(q.1 ∩ (B : Set α)).Nonempty := fun ⟨x,hx,hy⟩ =>
      Set.disjoint_left.mp hd hx (hB hy)
    simp [hs,hd,hi,hpq]
  have ht : q.1 ⊂ p.1 :=
    ⟨(h.nested q hq p hl.1 (Set.not_disjoint_iff_nonempty_inter.mp hd)).resolve_right hpq,hpq⟩
  have hi : ¬(q.1 ∩ (A : Set α)).Nonempty := fun ⟨x,hx,hy⟩ => hA x hy (ht.1 hx)
  simp [ht,hs,hi,hpq,hd]

theorem Last.history (hl : Last E S p) (h : Rooted E S s) :
    centralHist E S = sh (shift (lastCharge S p) (back E S p)) (continuation E S p) := by
  have he : hist (outside S p.1) (raised (lastCharge S p) (lateral E p)) =
      shift (lastCharge S p) (back E S p) :=
    hist_shift (by simp [raised]) (lateral_empty ..) (fun _ _ hn => if_pos hn)
  rw [← he,centralHist]
  conv_lhs => lhs; rw [← partition S p.1]
  exact hist_union (disj_in_out ..) (fun _ ha _ hb => hl.split h ha hb)

end EvansWord


/-! ## Relocating a mark with a known projection -/

namespace EvansWord
open scoped Classical
variable {α β : Type} [DecidableEq α] [DecidableEq β]
    {E : Family α} {S : Finset α} {p q : Set α × ℕ}
    {F : Family β} {T : Finset β} {u v : Set β × ℕ} {s c k : ℕ}

@[simp] theorem mass_shift (s : ℕ) (x : W) : mass (shift s x) = mass x := by
  refine on_atoms (P := fun x => mass (shift s x) = mass x) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]
  · intro v; cases v <;> simp [massWord]

def Large (E : Family α) (S : Finset α) (s : ℕ) :=
  ∃ p ∈ proper E S s, S.card < 2*p.1.ncard

omit [DecidableEq α] in
theorem Rooted.central_order (h : Rooted E S s) (hk : k = (S.card+1)/2)
    (hcase : ¬HasHalf E S ∨ Large E S s) : Ordered E k := by
  intro p hp q hq hk1 hk2
  apply h.nested _ hp _ hq
  by_contra hn
  have hd : Disjoint p.1 q.1 := not_not.mp (mt Set.not_disjoint_iff_nonempty_inter.mp hn)
  have hs := Set.union_subset (h.below p hp) (h.below q hq)
  have hm := Set.ncard_le_ncard hs S.finite_toSet
  have he := Set.ncard_union_eq hd (S.finite_toSet.subset (h.below p hp))
    (S.finite_toSet.subset (h.below q hq))
  rw [he,Set.ncard_coe_finset] at hm
  have hf : HalfEdge E S p := ⟨hp,by omega⟩
  have hu : p.1 ∪ q.1 = (↑S : Set α) :=
    Set.eq_of_subset_of_ncard_le hs (by rw [he,Set.ncard_coe_finset]; omega) S.finite_toSet
  obtain ⟨r,hr,hr'⟩ := hcase.resolve_left (fun hh => hh ⟨p,hf⟩)
  have hre : r ∈ E := Finset.mem_of_mem_erase hr
  have hu' (z : Set α × ℕ) (hz : z ∈ E) (hh : 2*z.1.ncard = S.card) : z.1 ⊆ r.1 := by
    have hi : (z.1 ∩ r.1).Nonempty := by
      by_contra hne
      have hd' : Disjoint z.1 r.1 := not_not.mp (mt Set.not_disjoint_iff_nonempty_inter.mp hne)
      have hu' := Set.ncard_le_ncard (Set.union_subset (h.below _ hz) (h.below _ hre)) S.finite_toSet
      rw [Set.ncard_union_eq hd' (S.finite_toSet.subset (h.below _ hz))
        (S.finite_toSet.subset (h.below _ hre)),Set.ncard_coe_finset] at hu'
      omega
    exact (h.nested _ hz _ hre hi).resolve_right (fun hs => by
      have := Set.ncard_le_ncard hs (S.finite_toSet.subset (h.below _ hz)); omega)
  exact (h.proper_ssubset hr).2 (by rw [← hu]; exact Set.union_subset (hu' p hp hf.2) (hu' q hq (by omega)))

omit [DecidableEq α] in
theorem Rooted.last_exists (h : Rooted E S s) (hk : k = (S.card+1)/2)
    (ho : Ordered E k) : ∃ p, Last E S p := by
  let Z := E.filter fun p => k ≤ p.1.ncard
  have hz : (↑S,s) ∈ Z := Finset.mem_filter.mpr ⟨h.root,by simp; omega⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image Z (fun p => p.1.ncard) ⟨_,hz⟩
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
  exact ⟨p,hp,by omega,fun u hu hs =>
    ho.incl h hp hu hp' (hm u (Finset.mem_filter.mpr ⟨hu,by omega⟩))⟩

omit [DecidableEq α] in
theorem Rooted.nonempty (h : Rooted E S s) : 0 < S.card :=
  Finset.card_pos.mpr (Finset.coe_nonempty.mp (h.ne _ h.root))

theorem Trial.central (t : Trial c s E S F T) (he : centralHist E S = centralHist F T)
    (h : Ordered E ((S.card+1)/2)) (g : Ordered F ((S.card+1)/2)) :
    hist S (cost E) = hist T (cost F) := by
  have hs := t.h.nonempty
  have a := t.align (k := (S.card+1)/2) (by omega) (by omega) h g
  obtain ⟨p,hp⟩ := t.h.last_exists rfl h
  obtain ⟨u,hu,m⟩ := a.front p hp.1 (by have := hp.2.1; omega)
  have hv : Last F T u := by
    refine ⟨hu,by rw [← m.size,← t.size]; exact hp.2.1,?_⟩
    intro v hv hv'
    rw [← t.size] at hv'
    obtain ⟨q,hq,mq⟩ := a.reverse v hv (by omega)
    have hh := hp.2.2 _ hq (by rw [mq.size]; exact hv')
    exact g.incl t.g hu hv (by rw [← m.size]; have := hp.2.1; omega)
      (by rw [← m.size,← mq.size]; exact Set.ncard_le_ncard hh (S.finite_toSet.subset (t.h.below _ hq)))
  have hd : lastCharge S p = lastCharge T u := by
    rw [lastCharge,lastCharge,t.size,m.size,m.stem]
  rw [hp.history t.h,hv.history t.g,hd,m.rear] at he
  apply m.finish t.h t.g hp.1 hu (t.base _ hp.1) (t.base' _ hu)
  refine sh_cancel ?_ he
  intro hz
  have hm := congrArg mass hz
  simp [back,mass_hist] at hm

theorem Trial.large_iff (t : Trial c s E S F T) : Large E S s ↔ Large F T s := by
  have hs := t.h.nonempty
  have ht := t.size
  have a := t.align (k := S.card/2+1) (by omega) (by omega)
    (t.h.ordered (by omega)) (t.g.ordered (by omega))
  constructor
  · rintro ⟨p,hp,hh⟩
    have hsize := (t.h.proper_size (Finset.mem_of_mem_erase hp)).mp hp
    obtain ⟨u,hu,m⟩ := a.front p (Finset.mem_of_mem_erase hp) (by omega)
    exact ⟨u,(t.g.proper_size hu).mpr (by rw [← m.size,← ht]; exact hsize),
      by rw [← m.size,← ht]; exact hh⟩
  · rintro ⟨u,hu,hh⟩
    have hsize := (t.g.proper_size (Finset.mem_of_mem_erase hu)).mp hu
    obtain ⟨p,hp,m⟩ := a.reverse u (Finset.mem_of_mem_erase hu) (by omega)
    exact ⟨p,(t.h.proper_size hp).mpr (by rw [m.size,ht]; exact hsize),
      by rw [m.size,ht]; exact hh⟩

theorem Trial.center_case [Finite α] [Finite β] (t : Trial c s E S F T)
    (he : SameCenter E S F T) (hcase : ¬HasHalf E S ∨ Large E S s) :
    hist S (cost E) = hist T (cost F) :=
  t.central he.central (t.h.central_order rfl hcase)
    (t.g.central_order (by rw [t.size]) (by rwa [← he.balanced,← t.large_iff]))

end EvansWord


/-! ## The residual reflection ambiguity on the central edge -/

namespace EvansWord
variable {x y : W} {k a b d e s : ℕ}

theorem shift_add (a b : ℕ) (x : W) : shift a (shift b x) = shift (a+b) x := by
  refine on_atoms (P := fun x => shift a (shift b x) = shift (a+b) x) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]
  · intro w; cases w <;> simp [add_assoc]

@[simp] theorem shift_zero (x : W) : shift 0 x = x := by
  refine on_atoms (P := fun x => shift 0 x = x) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]
  · intro w; cases w <;> simp

theorem shift_inj (s : ℕ) : Function.Injective (shift s) := by
  let f : Op := Finsupp.linearCombination ℚ fun w => match w with
    | [] => atom []
    | a::v => atom ((a-s)::v)
  have h (x : W) : f (shift s x) = x := by
    refine on_atoms (P := fun x => f (shift s x) = x) ?_ ?_ ?_ ?_ x
    · simp
    · intro x y hx hy; simp [hx,hy]
    · intro r x hx; simp [hx]
    · intro w; cases w <;> simp only [shift_nil,shift_cons] <;> simp [f,atom]
  exact Function.LeftInverse.injective h

theorem Weight.shifted (h : Weight k x) (hx : x [] = 0) (s : ℕ) : Weight (s+k) (shift s x) := by
  intro v hv
  by_contra hn
  apply hv
  refine on_supported (P := fun x => shift s x v = 0) ?_ ?_ ?_ ?_ (x := x)
  · simp
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]
  · intro w hw
    cases w with
    | nil => exact (hw hx).elim
    | cons a w =>
      have he : (s+a)::w ≠ v := fun hh => hn (by rw [← hh,← h _ hw]; simp [add_assoc])
      rw [shift_cons]; simp [atom,he]

structure UnitWord (x : W) : Prop where
  mass_one : mass x = 1
  nonempty : x [] = 0
  total : ∃ n, Weight n x

theorem UnitWord.shifted {x : W} (h : UnitWord x) (s : ℕ) : UnitWord (shift s x) := by
  obtain ⟨n,hn⟩ := h.total
  refine ⟨by rw [mass_shift,h.mass_one],?_,s+n,hn.shifted h.nonempty s⟩
  refine on_supported (P := fun x => shift s x [] = 0) ?_ ?_ ?_ ?_ (x := x)
  · simp
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]
  · intro w hw
    cases w with
    | nil => exact (hw h.nonempty).elim
    | cons a w => rw [shift_cons]; simp [atom]

noncomputable def orientSignal (s a b : ℕ) (x : W) :=
  firstSignal s b (shift a x)

theorem signal_gap (hs : 0 < s) (ha : a < d) (hb : 0 < b) (e : ℕ)
    (hx : UnitWord x) (h : Weight k x) :
    Leading (a+k) ((b : ℚ)+s) (shift a x)
      (orientSignal s a b x - orientSignal s d e x) := by
  have hm := hx.shifted a
  have he := first_leading s b hs hb (h.shifted hx.nonempty a) hm.mass_one hm.nonempty
  refine ⟨he.weight,he.norm,he.pos,?_⟩
  rw [sub_right_comm]
  apply he.rest.sub
  have ht := (h.shifted hx.nonempty d).lower
  have hw := (hx.shifted d).nonempty
  exact (((ht.weaken (by omega)).smul _).sub (((ht.shifted hw s).weaken (by omega)).smul _)).sub
    (((ht.shifted hw e).weaken (by omega)).smul _)

noncomputable def pairSignal (s a b : ℕ) (x y : W) :=
  orientSignal s a b x + orientSignal s b a y

noncomputable def pairBody (a b : ℕ) (x y : W) := sh (shift a x) (shift b y)

theorem signal_order (hs : 0 < s) (hx : UnitWord x) (hy : UnitWord y)
    (ht : a+b = d+e) (ha : a < d)
    (he : pairSignal s a b x y = pairSignal s d e x y) :
    pairBody a b x y = pairBody d e x y := by
  obtain ⟨i,hi⟩ := hx.total
  obtain ⟨j,hj⟩ := hy.total
  have h1 := signal_gap hs ha (by omega : 0 < b) e hx hi
  have h2 := signal_gap hs (by omega : e < b) (by omega : 0 < d) a hy hj
  have hd : orientSignal s a b x - orientSignal s d e x =
      orientSignal s e d y - orientSignal s b a y := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm (orientSignal s e d y)]
    exact he
  rw [hd] at h1
  obtain ⟨_,hh,hxy⟩ := h1.unique h2
  have hbd : b = d := by exact_mod_cast add_right_cancel hh
  have hae : a = e := by omega
  subst e
  subst d
  rw [shift_inj a hxy,pairBody,pairBody,sh_comm]

theorem signal_unique (hs : 0 < s) (hx : UnitWord x) (hy : UnitWord y)
    (ht : a+b = d+e) (he : pairSignal s a b x y = pairSignal s d e x y) :
    pairBody a b x y = pairBody d e x y := by
  rcases lt_trichotomy a d with ha|ha|ha
  · exact signal_order hs hx hy ht ha he
  · rw [ha,show b = e by omega]
  · exact (signal_order hs hx hy ht.symm ha he.symm).symm

end EvansWord

namespace EvansWord
open scoped Classical
open OMA.S_evans_lanoue_tree_from_random_subtree_lengths (labels labels_card mem_labels coe_labels labels_union)
variable {α : Type} [Finite α] [DecidableEq α] {E : Family α} {S A B : Finset α}
    {s : ℕ} {p q : Set α × ℕ} {X Y : Set α}

structure Interval (E : Family α) (S : Finset α) (s : ℕ) (X Y : Set α) : Prop where
  tree : Rooted E S s
  part : Disjoint X Y
  cover : X ∪ Y = ↑S
  count : X.ncard = Y.ncard
  cuts : ∀ q ∈ proper E S s, q.1 ⊆ X ∨ q.1 ⊆ Y

omit [DecidableEq α] in
theorem Interval.swap (h : Interval E S s X Y) : Interval E S s Y X :=
  ⟨h.tree,h.part.symm,(Set.union_comm ..).trans h.cover,h.count.symm,
    fun q hq => (h.cuts _ hq).symm⟩

omit [DecidableEq α] in
theorem Rooted.interval (h : Rooted E S s) (hl : ¬Large E S s) (hp : HalfEdge E S p) :
    Interval E S s p.1 ((↑S : Set α) \ p.1) := by
  have hs := h.below p hp.1
  have he := Set.ncard_sdiff_add_ncard_of_subset hs S.finite_toSet
  rw [Set.ncard_coe_finset] at he
  have hn := hp.2
  refine ⟨h,Set.disjoint_sdiff_right,Set.union_sdiff_cancel hs,by omega,?_⟩
  intro q hq
  have hm : 2*q.1.ncard ≤ S.card := le_of_not_gt (fun hh => hl ⟨q,hq,hh⟩)
  have hq' : q ∈ E := Finset.mem_of_mem_erase hq
  by_cases hh : q.1 ⊆ p.1
  · exact Or.inl hh
  right
  intro x hx
  refine ⟨h.below _ hq' hx,fun hy => ?_⟩
  have hi : p.1 ⊂ q.1 := ⟨(h.nested _ hp.1 _ hq' ⟨x,hy,hx⟩).resolve_right hh,hh⟩
  have := h.strict_size (p := p) (q := q) hq' hi
  omega

omit [DecidableEq α] in
theorem Interval.size (h : Interval E S s X Y) : 2*X.ncard = S.card := by
  have he := Set.ncard_union_eq h.part
  rw [h.cover,Set.ncard_coe_finset,← h.count] at he
  omega

omit [DecidableEq α] in
theorem Interval.live (h : Interval E S s X Y) : X.Nonempty :=
  (Set.ncard_pos (Set.toFinite _)).mp (by have := h.size; have := h.tree.nonempty; omega)

omit [DecidableEq α] in
theorem Interval.not_upper (h : Interval E S s X Y) : ¬(↑S : Set α) ⊆ X := by
  obtain ⟨y,hy⟩ := h.swap.live
  exact fun hs => Set.disjoint_left.mp h.part (hs (by rw [← h.cover]; exact Or.inr hy)) hy

noncomputable def bar (E : Family α) (X : Set α) :=
  ∑ q ∈ E, if q.1 = X then q.2 else 0

noncomputable def wing (E : Family α) (X : Set α) := E.filter fun p => p.1 ⊆ X

omit [DecidableEq α] in
theorem Interval.half_cost (h : Interval E S s X Y) (A : Finset α) :
    halfCost E S X A = cost (below E (X,0)) A := by
  rw [halfCost,orientedCost,cost,below,Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hz : hit (fun U => U ⊂ X) A ((↑S : Set α) \ q.1) = 0 := by
    by_cases he : q = (↑S,s)
    · subst q; simp [hit]
    have hh := h.cuts _ (Finset.mem_erase.mpr ⟨he,hq⟩)
    have hne : ¬ (↑S : Set α) \ q.1 ⊂ X := by
      intro hc
      apply hc.2
      intro x hx
      refine ⟨by rw [← h.cover]; exact Or.inl hx,fun hr => ?_⟩
      rcases hh with hq|hq
      · obtain ⟨y,hy⟩ := h.swap.live
        have hy' : y ∈ (↑S : Set α) \ q.1 :=
          ⟨by rw [← h.cover]; exact Or.inr hy,fun hb => Set.disjoint_left.mp h.part (hq hb) hy⟩
        exact Set.disjoint_left.mp h.part (hc.1 hy') hy
      · exact Set.disjoint_left.mp h.part hx (hq hr)
    simp [hit,hne]
  rw [hz,add_zero]
  simp only [hit]
  split_ifs <;> simp <;> grind

omit [DecidableEq α] in
theorem Interval.wing_cost (h : Interval E S s X Y) (A : Finset α)
    (ha : (↑A : Set α) ⊆ X) (hn : A.Nonempty) :
    cost (wing E X) A = halfCost E S X A + bar E X := by
  rw [h.half_cost,cost,wing,below,cost,bar,Finset.sum_filter,Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases he : q.1 = X
  · obtain ⟨x,hx⟩ := hn
    have hi : (X ∩ (A : Set α)).Nonempty := ⟨x,ha hx,hx⟩
    simp [he,hi]
  · simp [Set.ssubset_iff_subset_ne,he]

theorem Interval.half_hist (h : Interval E S s X Y) :
    halfHist E S X = hist (labels X) (cost (below E (X,0))) := by
  unfold halfHist
  rw [funext h.half_cost]

theorem Interval.wing_hist (h : Interval E S s X Y) :
    hist (labels X) (cost (wing E X)) = shift (bar E X) (halfHist E S X) := by
  refine hist_shift (cost_empty _) (by rw [h.half_cost,cost_empty]) ?_
  intro A ha
  exact h.wing_cost A (fun _ hx => mem_labels.mp (ha hx))

theorem Interval.unit (h : Interval E S s X Y) : UnitWord (halfHist E S X) := by
  rw [h.half_hist]
  have he : (labels X).Nonempty := Finset.coe_nonempty.mp (by rw [coe_labels]; exact h.live)
  exact ⟨mass_hist ..,hist_nil he _,_,weight_hist (cost_mono _) _⟩

omit [DecidableEq α] in
theorem Interval.cost_root (h : Interval E S s X Y) (ha : A.Nonempty) :
    cost E A = cost (proper E S s) A + s ∨ ¬(↑A : Set α) ⊆ ↑S := by
  by_cases hs : (↑A : Set α) ⊆ ↑S
  · obtain ⟨x,hx⟩ := ha
    have he : ((↑S : Set α) ∩ (A : Set α)).Nonempty := ⟨x,hs hx,hx⟩
    left
    rw [cost,← Finset.add_sum_erase _ _ h.tree.root,add_comm]
    simp [he,proper,cost]
  exact Or.inr hs

omit [DecidableEq α] in
theorem Interval.sub (h : Interval E S s X Y) : X ⊆ ↑S := by
  rw [← h.cover]
  exact Set.subset_union_left

theorem Interval.proper_wings (h : Interval E S s X Y) (ha : A ⊆ labels X)
    (hb : B ⊆ labels Y) :
    cost (proper E S s) (A ∪ B) = cost (wing E X) A + cost (wing E Y) B := by
  have ht : (↑A : Set α) ⊆ X := fun _ hx => mem_labels.mp (ha hx)
  have hu : (↑B : Set α) ⊆ Y := fun _ hx => mem_labels.mp (hb hx)
  have he (Z : Set α) (hz : ¬(↑S : Set α) ⊆ Z) :
      wing E Z = (proper E S s).filter fun p => p.1 ⊆ Z := by
    ext p
    simp only [wing,proper,Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun hh => ⟨⟨fun he => hz (by subst p; exact hh.2),hh.1⟩,hh.2⟩,fun hh => ⟨hh.1.2,hh.2⟩⟩
  rw [he X h.not_upper,he Y h.swap.not_upper,cost,cost,cost,Finset.coe_union,
    Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Set.inter_union_distrib_left,Set.union_nonempty]
  obtain ⟨x,hx⟩ := h.tree.ne _ (Finset.mem_of_mem_erase hq)
  rcases h.cuts _ hq with h1|h1
  · have hn : ¬q.1 ⊆ Y := fun hs => Set.disjoint_left.mp h.part (h1 hx) (hs hx)
    have hi : ¬ (q.1 ∩ (B : Set α)).Nonempty := fun ⟨_,hy,hz⟩ =>
      Set.disjoint_left.mp h.part (h1 hy) (hu hz)
    simp [hn,h1,hi]
  · have hn : ¬q.1 ⊆ X := fun hs => Set.disjoint_left.mp h.part (hs hx) (h1 hx)
    have hi : ¬ (q.1 ∩ (A : Set α)).Nonempty := fun ⟨_,hy,hz⟩ =>
      Set.disjoint_left.mp h.part (ht hz) (h1 hy)
    simp [hn,h1,hi]

theorem Interval.union (h : Interval E S s X Y) : labels X ∪ labels Y = S := by
  rw [← labels_union,h.cover]
  ext; simp

theorem Interval.body (h : Interval E S s X Y) :
    hist S (cost E) = shift s (pairBody (bar E X) (bar E Y) (halfHist E S X) (halfHist E S Y)) := by
  have he : hist S (cost E) = shift s (hist S (cost (proper E S s))) :=
    hist_shift (cost_empty _) (cost_empty _) fun A ha hn =>
      (h.cost_root hn).resolve_right (not_not.mpr ha)
  rw [he,pairBody,← h.wing_hist,← h.swap.wing_hist]
  congr 1
  conv_lhs => lhs; rw [← h.union]
  exact hist_union (by rw [← Finset.disjoint_coe,coe_labels,coe_labels]; exact h.part)
    (fun _ ha _ hb => h.proper_wings ha hb)

omit [DecidableEq α] in
theorem Rooted.active_total (h : Rooted E S s) :
    active E E S = cost (proper E S s) S := by
  rw [active,← Finset.add_sum_erase _ _ h.root]
  have he : activeTerm E S (↑S,s) = 0 := by simp [activeTerm,h.root]
  rw [he,zero_add]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hn := (h.proper_ssubset hq).2
  simp [activeTerm,hn]

theorem Interval.length (h : Interval E S s X Y) [DecidableEq α] :
    active E E S = halfCost E S X (labels X) + halfCost E S Y (labels Y) +
      (bar E X + bar E Y) := by
  rw [h.tree.active_total]
  have he := h.proper_wings (Finset.Subset.rfl (s := labels X)) (Finset.Subset.rfl (s := labels Y))
  rw [h.union,h.wing_cost _ (by simp) (Finset.coe_nonempty.mp (by rw [coe_labels]; exact h.live)),
    h.swap.wing_cost _ (by simp) (Finset.coe_nonempty.mp (by rw [coe_labels]; exact h.swap.live))] at he
  rw [he]; omega

end EvansWord

namespace EvansWord
open scoped Classical
open OMA.S_evans_lanoue_tree_from_random_subtree_lengths (labels labels_card mem_labels coe_labels labels_union)
variable {α β : Type} [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]
    {E : Family α} {S : Finset α} {p q : Set α × ℕ}
    {F : Family β} {T : Finset β} {s c k : ℕ} {X Y : Set α} {U V : Set β}

omit [DecidableEq α] in
theorem Interval.only_half (h : Interval E S s X Y) (hp : p ∈ proper E S s)
    (he : p.1.ncard = X.ncard) : p.1 = X ∨ p.1 = Y := by
  rcases h.cuts p hp with hx|hy
  · exact Or.inl (Set.eq_of_subset_of_ncard_le hx he.ge)
  · exact Or.inr (Set.eq_of_subset_of_ncard_le hy (he.trans h.count).ge)

omit [DecidableEq α] in
theorem Interval.bound (h : Interval E S s X Y) (p : Set α × ℕ) (hp : p ∈ proper E S s) :
    p.1.ncard ≤ X.ncard := by
  rcases h.cuts p hp with hx|hy
  · exact Set.ncard_le_ncard hx
  · rw [h.count]; exact Set.ncard_le_ncard hy

omit [DecidableEq α] in
theorem Interval.off_eq (h : Interval E S s X Y) : off E X = wing E Y := by
  ext q
  simp only [off,wing,Finset.mem_filter]
  refine and_congr_right fun hq => ?_
  constructor
  · intro hd x hx
    have hn := h.tree.below _ hq hx
    rw [← h.cover] at hn
    exact hn.resolve_left (Set.disjoint_left.mp hd hx)
  · exact fun hy => Disjoint.mono_left hy h.part.symm

omit [DecidableEq α] in
theorem Interval.outside_eq (h : Interval E S s X Y) : outside S X = labels Y := by
  ext x
  rw [outside,Finset.mem_filter,← Finset.mem_coe,← h.cover,mem_labels]
  exact ⟨fun h => h.1.resolve_left h.2,fun hx => ⟨Or.inr hx,Set.disjoint_right.mp h.part hx⟩⟩

theorem Interval.signal_one (h : Interval E S s X Y) (hp : p ∈ E) (he : p.1 = X) :
    localSignal s E p S = orientSignal s (bar E Y) (bar E X) (halfHist E S Y) := by
  have hx : p ∈ proper E S s := Finset.mem_erase.mpr ⟨by
    intro hh; subst p; exact h.not_upper he.subset,hp⟩
  have hb : bar E X = p.2 := by
    rw [bar,Finset.sum_eq_single_of_mem p hp,if_pos he]
    intro q hq hn
    exact if_neg fun hi => hn (h.tree.simple _ hq _ hp (hi.trans he.symm))
  have ht := h.tree.max_is_top h.bound hx (congrArg Set.ncard he)
  rw [h.tree.first_signal ht,orientSignal,hb,others,he,h.off_eq,h.outside_eq,h.swap.wing_hist]

theorem signal_zero (s b : ℕ) (x : W) : orientSignal s b 0 x = 0 := by
  simp [orientSignal,firstSignal]

theorem Interval.signal_filter (h : Interval E S s X Y) (hk : X.ncard = k) :
    (∑ p ∈ (level E S s k).filter (fun p => p.1 = X), localSignal s E p S) =
      orientSignal s (bar E Y) (bar E X) (halfHist E S Y) := by
  by_cases hq : ∃ p ∈ E, p.1 = X
  · obtain ⟨p,hp,he⟩ := hq
    have hh : p ∈ level E S s k :=
      (mem_level h.tree (by have := h.tree.nonempty;have := h.size;omega)).mpr
        ⟨hp,by rw [he,hk]⟩
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_filter.mpr ⟨hh,he⟩),h.signal_one hp he]
    intro q hq hn
    obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp hq
    exact (hn (h.tree.simple _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
      _ hp (hq'.trans he.symm))).elim
  · push Not at hq
    have hb : bar E X = 0 := Finset.sum_eq_zero fun p hp => if_neg (hq p hp)
    rw [hb,signal_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    exact (hq _ (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1) he).elim

theorem Interval.signal_sum (h : Interval E S s X Y) (hk : X.ncard = k) :
    (∑ p ∈ level E S s k, localSignal s E p S) =
      pairSignal s (bar E X) (bar E Y) (halfHist E S X) (halfHist E S Y) := by
  have hh : X ≠ Y := by
    obtain ⟨x,hx⟩ := h.live
    exact fun he => Set.disjoint_left.mp h.part hx (he ▸ hx)
  have he : (level E S s k).filter (fun p => ¬p.1 = X) =
      (level E S s k).filter (fun p => p.1 = Y) := by
    ext p
    rw [Finset.mem_filter,Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    obtain ⟨hp,hk'⟩ := Finset.mem_filter.mp hp
    rcases h.only_half hp (hk'.trans hk.symm) with hx|hy
    · simp [hx,hh]
    · simp [hy,Ne.symm hh]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p.1 = X),he,
    h.signal_filter hk,h.swap.signal_filter (h.count.symm.trans hk),pairSignal,add_comm]

end EvansWord

namespace EvansWord
open scoped Classical
open OMA.S_evans_lanoue_tree_from_random_subtree_lengths (labels)
variable {α β : Type} [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]
    {E : Family α} {S : Finset α} {p q : Set α × ℕ}
    {F : Family β} {T : Finset β} {s c k : ℕ} {X Y : Set α} {U V : Set β}

omit [DecidableEq α] [Finite α] in
theorem active_mono (E : Family α) : Monotone (active E E) := by
  intro A B ha
  refine Finset.sum_le_sum fun p _ => ?_
  unfold activeTerm
  split
  · rename_i h
    obtain ⟨⟨x,hx,hy⟩,h⟩ := h
    rw [if_pos ⟨⟨x,hx,ha hy⟩,h.imp_right (fun hn ht => hn (fun _ hz => ht (ha hz)))⟩]
  · exact Nat.zero_le _

omit [Finite α] [Finite β] in
theorem hist_total_eq {f : Finset α → ℕ} {g : Finset β → ℕ} (hf : Monotone f) (hg : Monotone g)
    (hf0 : f ∅ = 0) (hg0 : g ∅ = 0) (he : hist S f = hist T g) : f S = g T := by
  have hx : hist S f ≠ 0 := by
    intro h
    have := mass_hist S f
    simp [h] at this
  obtain ⟨v,hv⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hn := Finsupp.mem_support_iff.mp hv
  have h1 := weight_hist hf S v hn
  rw [he] at hn
  have h2 := weight_hist hg T v hn
  omega

theorem Interval.hist_length (h : Interval E S s X Y) (g : Interval F T s U V)
    (he : halfHist E S X = halfHist F T U) :
    halfCost E S X (labels X) = halfCost F T U (labels U) := by
  rw [h.half_hist,g.half_hist] at he
  rw [h.half_cost,g.half_cost]
  exact hist_total_eq (cost_mono _) (cost_mono _) (cost_empty _) (cost_empty _) he

theorem Trial.plateau (t : Trial c s E S F T) (h : Interval E S s X Y)
    (g : Interval F T s U V) (he : halfHist E S X = halfHist F T U)
    (he' : halfHist E S Y = halfHist F T V) : hist S (cost E) = hist T (cost F) := by
  have hm := h.size
  have hn := g.size
  have ht := t.size
  have hs := t.h.nonempty
  have hat := hist_total_eq (active_mono E) (active_mono F)
    (by simp [active,activeTerm]) (by simp [active,activeTerm]) t.obs
  rw [h.length,g.length,h.hist_length g he,h.swap.hist_length g.swap he'] at hat
  have ha := add_left_cancel hat
  let n := X.ncard-1
  have hx : X.ncard = n+1 := by unfold n; omega
  have hu : U.ncard = n+1 := by omega
  have ho : Ordered E (n+2) := h.tree.ordered (by omega)
  have ho' : Ordered F (n+2) := g.tree.ordered (by omega)
  have a := t.align (by omega : 0 < n+2) (by omega) ho ho'
  have hl := a.signal_eq (by omega) ho ho'
  rw [h.signal_sum hx,g.signal_sum hu,← he,← he'] at hl
  rw [h.body,g.body,← he,← he',signal_unique (t.h.pos _ t.h.root) h.unit h.swap.unit ha hl]

theorem Trial.complete (t : Trial c s E S F T) (he : SameCenter E S F T) :
    hist S (cost E) = hist T (cost F) := by
  by_cases hc : ¬HasHalf E S ∨ Large E S s
  · exact t.center_case he hc
  push Not at hc
  obtain ⟨p,hp⟩ := hc.1
  obtain ⟨u,hu⟩ := he.balanced.mp hc.1
  have h := t.h.interval hc.2 hp
  have g := t.g.interval (mt t.large_iff.mpr hc.2) hu
  rcases he.halves _ _ hp hu with hh|hh
  · exact t.plateau h g hh.1 hh.2
  · exact t.plateau h g.swap hh.1 hh.2

theorem placement (h : Rooted E S s) (g : Rooted F T s) (hs : S.card = T.card)
    (hu : hist S (active E E) = hist T (active F F))
    (ht : SameTest S.card (hist S (cost E)) (hist T (cost F))) (he : SameCenter E S F T) :
    hist S (cost E) = hist T (cost F) := by
  let m := E.sup (fun p => baseline E p S)
  let n := F.sup (fun u => baseline F u T)
  refine Trial.complete (c := m+n+1) (s := s) ⟨h,g,hs,?_,?_,hu,ht⟩ he
  · intro p hp
    have : baseline E p S ≤ m := Finset.le_sup (f := fun p => baseline E p S) hp
    omega
  · intro u hu
    have : baseline F u T ≤ n := Finset.le_sup (f := fun u => baseline F u T) hu
    omega

end EvansWord


/-! ## Restriction of the unrooted induction hypothesis -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical

def WordReconstruction (n : ℕ) : Prop :=
  ∀ (o p : Fin n) (C D : Set (Set (Fin n) × ℕ)),
    ValidCuts o C → ValidCuts p D →
      uword C Finset.univ = uword D Finset.univ → SameCuts C D

theorem cutReconstruction_of_word (h : ∀ n, 2 ≤ n → WordReconstruction n) : CutReconstruction := by
  intro n hn o p C D hc hd he
  apply h n hn o p C D hc hd
  rw [uword_eq_records (by omega),uword_eq_records (by omega),he]

variable {α γ : Type} [Finite α] [Finite γ] [DecidableEq α] [DecidableEq γ]
  {C : Set (Set α × ℕ)} {D : Set (Set γ × ℕ)} {o : α} {p : γ}
  {S : Set α} {T : Set γ} {s t n : ℕ}

omit [DecidableEq α] in
theorem numbered_side (S : Set α) (hn : S.ncard = n) :
    ∃ f : Fin n → α, Function.Injective f ∧ Set.range f = S := by
  let := Fintype.ofFinite S
  have hcard : Fintype.card (Fin n) = Fintype.card S := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact hn.symm
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (e i : α),Subtype.val_injective.comp e.injective,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,by simp⟩

theorem sameCenter_of_smaller (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hsn : S.ncard = n) (htn : T.ncard = n) (hn : 2 ≤ n)
    (ih : WordReconstruction n)
    (he : uword C (labels S) = uword D (labels T)) :
    SameCenter (sideFamily h S) (labels S) (sideFamily k T) (labels T) := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
  obtain ⟨f,hf,hr⟩ := numbered_side S hsn
  obtain ⟨g,hg,hr'⟩ := numbered_side T htn
  let b : Fin n := ⟨0,by omega⟩
  apply sameCenter_of_compress h k hs ht hf hg hr hr' b b
  apply ih b b _ _ (compress_valid h hf b) (compress_valid k hg b)
  rw [uword_compress_range h hf b hr,uword_compress_range k hg b hr',he]

theorem stem_eq_of_primitive (h : ValidCuts o C) (k : ValidCuts p D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hsn : S.ncard = n) (htn : T.ncard = n)
    (he : SameTest n (plantedHist C S) (plantedHist D T)) : s = t := by
  have hn : 0 < n := hsn ▸ (Set.ncard_pos (Set.toFinite _)).mpr (h.all_nonempty hs)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh := he (stemTest m)
  rw [h.stem_score hs hsn,k.stem_score ht htn] at hh
  exact_mod_cast mul_right_cancel₀ (show ((m+1).factorial : ℚ) ≠ 0 by positivity) hh

theorem planted_singleton (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (hn : S.ncard = 1) : plantedHist C S = atom [s] := by
  obtain ⟨b,hb,hstem,hsize⟩ := h.realizes_exact hs
  rw [plantedHist,hb.hist_eq_full h]
  cases b with
  | leaf a =>
    rw [EvansTree.Branch.stem] at hstem
    simp [full,hstem]
  | node a m c =>
    rw [EvansTree.Branch.size,hn] at hsize
    have := EvansTree.child_size m c
    omega

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
variable {α β : Type} [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]
    {C : Set (Set α × ℕ)} {D : Set (Set β × ℕ)} {o : α} {r : β}
    {S : Set α} {T : Set β} {s t n k : ℕ}

theorem planted_identify (h : ValidCuts o C) (g : ValidCuts r D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hsn : S.ncard = n) (htn : T.ncard = n) (ih : 2 ≤ n → WordReconstruction n)
    (hu : uword C (labels S) = uword D (labels T))
    (he : SameTest n (plantedHist C S) (plantedHist D T)) :
    plantedHist C S = plantedHist D T := by
  obtain rfl := stem_eq_of_primitive h g hs ht hsn htn he
  have hn : 0 < n := hsn ▸ (Set.ncard_pos (Set.toFinite _)).mpr (h.all_nonempty hs)
  by_cases hm : n = 1
  · rw [hm] at hsn htn
    rw [planted_singleton h hs hsn,planted_singleton g ht htn]
  have hn' : 2 ≤ n := by omega
  have hc := sameCenter_of_smaller h g hs ht hsn htn hn' (ih hn') hu
  rw [← sideFamily_hist h,← sideFamily_hist g]
  refine placement (sideFamily_rooted h hs) (sideFamily_rooted g ht)
    (by simp [hsn,htn]) ?_ ?_ hc
  · rw [sideFamily_active_hist h hs,sideFamily_active_hist g ht,hu]
  · rw [labels_card,hsn,sideFamily_hist h,sideFamily_hist g]; exact he

variable [Fintype α] [Fintype β] {h : ValidCuts o C} {g : ValidCuts r D}

theorem reverse_unique (he : k+n = Fintype.card α) (hc : slices h n = {(S,s)}) :
    slices h k = {(Sᶜ,s)} := by
  have hh := mem_slices.mp (show (S,s) ∈ slices h n by simp [hc])
  ext p
  rw [mem_slices,Finset.mem_singleton]
  constructor
  · intro hp
    have hm : (p.1ᶜ,p.2) ∈ slices h n :=
      mem_slices.mpr ⟨AllCuts.compl hp.1,compl_card_eq he hp.2⟩
    rw [hc,Finset.mem_singleton] at hm
    obtain ⟨h1,h2⟩ := Prod.mk.inj hm
    exact Prod.ext (by rw [← h1,compl_compl]) h2
  · rintro rfl
    exact ⟨AllCuts.compl hh.1,compl_card_eq (by omega) (show S.ncard = n from hh.2)⟩

theorem singleton_observations (hk : 0 < k) (hn : 0 < n)
    (he : k+n = Fintype.card α) (he' : k+n = Fintype.card β)
    (hc : slices h n = {(S,s)}) (hd : slices g n = {(T,t)})
    (ho : uword C Finset.univ = uword D Finset.univ) :
    SameTest n (plantedHist C S) (plantedHist D T) ∧
    uword C (labels Sᶜ) = uword D (labels Tᶜ) := by
  have ha (P : Test n) :
      score P (plantedHist C S) • uword C (labels Sᶜ) =
        score P (plantedHist D T) • uword D (labels Tᶜ) := by
    have hh := congrArg (terminal P) ho
    rw [h.extract hk hn he,g.extract hk hn he',hc,hd,
      Finset.sum_singleton,Finset.sum_singleton] at hh
    exact hh
  have hp : SameTest n (plantedHist C S) (plantedHist D T) := by
    intro P
    simpa [uword] using congrArg mass (ha P)
  refine ⟨hp,?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh := ha (stemTest n)
  rw [← hp (stemTest n)] at hh
  refine smul_right_injective _ ?_ hh
  obtain ⟨hs,hsize⟩ := mem_slices.mp (show (S,s) ∈ slices h (n+1) by simp [hc])
  rw [h.stem_score hs hsize]
  have := h.all_positive hs
  positivity

theorem unique_reconstruction {D : Set (Set α × ℕ)} {r : α} {g : ValidCuts r D}
    {T : Set α} (hk : 0 < k) (hn : 0 < n) (he : k+n = Fintype.card α)
    (hc : slices h n = {(S,s)}) (hd : slices g n = {(T,t)})
    (ih : ∀ i, 2 ≤ i → i < Fintype.card α → WordReconstruction i)
    (ho : uword C Finset.univ = uword D Finset.univ) : SameCuts C D := by
  obtain ⟨hs,hsize⟩ := mem_slices.mp (show (S,s) ∈ slices h n by simp [hc])
  obtain ⟨ht,htsize⟩ := mem_slices.mp (show (T,t) ∈ slices g n by simp [hd])
  obtain ⟨hp,hh⟩ := singleton_observations hk hn he he hc hd ho
  have he' : n+k = Fintype.card α := by omega
  obtain ⟨hp',hh'⟩ := singleton_observations hn hk he' he'
    (reverse_unique he hc) (reverse_unique he hd) ho
  rw [compl_compl,compl_compl] at hh'
  exact sameCuts_of_planted h g hs ht
    (planted_identify h g hs ht hsize htsize (fun h2 => ih n h2 (by omega)) hh' hp)
    (planted_identify h g (AllCuts.compl hs) (AllCuts.compl ht)
      (compl_card_eq he' hsize) (compl_card_eq he' htsize)
      (fun h2 => ih k h2 (by omega)) hh hp')

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Separating the two halves by a prefix observation -/

namespace EvansWord

abbrev Lin := W →ₗ[ℚ] ℚ

noncomputable def sample (k : ℕ) (L : Lin) (D : Op) : Op :=
  Finsupp.linearCombination ℚ fun v => L (atom (v.take k)) • D (atom (v.drop k))

theorem sample_cat {k : ℕ} (L : Lin) (D : Op) {x : W} (h : Pure k x) (y : W) :
    sample k L D (cat x y) = L x • D y := by
  refine on_pure (P := fun x => sample k L D (cat x y) = L x • D y) ?_ ?_ ?_ ?_ h
  · simp
  · intro x y hx hy; simp [hx,hy,add_smul]
  · intro r x hx; simp [hx,mul_smul]
  · intro v hv
    refine on_atoms (P := fun y => sample k L D (cat (atom v) y) = L (atom v) • D y)
      ?_ ?_ ?_ ?_ y
    · simp
    · intro x y hx hy; simp [hx,hy,smul_add]
    · intro r x hx; simp [hx,smul_comm r]
    · intro w; rw [cat_atom]; simp [sample,atom,← hv]

theorem sample_hist {α : Type} [DecidableEq α] {S : Finset α} {k : ℕ} (hk : k ≤ S.card)
    (L : Lin) (D : Op) (f : Finset α → ℕ) :
    sample k L D (hist S f) = ∑ A ∈ S.powersetCard k,
      L (hist A f) • D (hist (S \ A) (fun B => f (A ∪ B))) := by
  rw [hist_split hk,map_sum]
  refine Finset.sum_congr rfl fun A ha => sample_cat _ _ ?_ _
  rw [← (Finset.mem_powersetCard.mp ha).2]
  exact pure_hist _ _

noncomputable def tailOp (k : ℕ) : Op := oneLetter.op ^ k

theorem tailOp_eq (k : ℕ) (x : W) : tailOp k x = tails k x := by
  rw [tailOp,Module.End.pow_apply]
  rfl

variable {x y u v : W} {a b d e : ℚ}

theorem cross_cancel (h : x+y = u+v) (he : a • y + b • x = a • v + b • u) (hn : a ≠ b) :
    x = u ∧ y = v := by
  have hh : (a-b) • y = (a-b) • v := by
    rw [sub_smul,sub_smul]
    have h1 := congrArg (b • ·) h
    rw [smul_add,smul_add] at h1
    rw [sub_eq_iff_eq_add]
    calc
      a • y = (a • y + b • x) - b • x := by abel
      _ = (a • v + b • u) - b • x := by rw [he]
      _ = a • v - b • v + (b • u + b • v) - b • x := by abel
      _ = _ := by rw [← h1]; abel
  have hy := smul_right_injective _ (sub_ne_zero.mpr hn) hh
  exact ⟨add_right_cancel (by rw [h,hy] : x+y = u+y),hy⟩

theorem weight_cancel (h : mass x = 1) (g : mass y = 1) (hn : x ≠ y)
    (he : a • y + b • x = d • y + e • x) : a = d ∧ b = e := by
  have hs := congrArg mass he
  simp only [map_add,map_smul,h,g,smul_eq_mul,mul_one] at hs
  by_cases h1 : a = d
  · exact ⟨h1,by linarith⟩
  exfalso
  apply hn
  apply smul_right_injective _ (sub_ne_zero.mpr h1)
  change (a-d) • x = (a-d) • y
  rw [show a-d = e-b by linarith,sub_smul,show e-b = a-d by linarith,sub_smul,
    sub_eq_sub_iff_add_eq_add,add_comm (e • x)]
  exact he.symm

theorem cross_pair (h : x+y = u+v) (P : Lin)
    (he : P x • y + P y • x = P u • v + P v • u) :
    (P x = P y ∧ P u = P v) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hs := congrArg P h
  simp only [map_add] at hs
  have hp := congrArg P he
  simp only [map_add,map_smul,smul_eq_mul] at hp
  have hz : (P x - P u)*(P x - P v) = 0 := by
    linear_combination P x * hs - hp / 2
  by_cases hn : P x = P y
  · left
    exact ⟨hn,by rcases mul_eq_zero.mp hz with hh|hh <;> linarith⟩
  right
  rcases mul_eq_zero.mp hz with hh|hh
  · left
    rw [← sub_eq_zero.mp hh,show P v = P y by linarith] at he
    exact cross_cancel h he hn
  · right
    rw [← sub_eq_zero.mp hh,show P u = P y by linarith,add_comm (P y • v)] at he
    exact cross_cancel (h.trans (add_comm ..)) he hn

theorem tensor_pair (h : x+y = u+v) (D : Op)
    (he : ∀ L : Lin, L x • D y + L y • D x = L u • D v + L v • D u) :
    (D x = D y ∧ D u = D v) ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases hp : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · exact Or.inr hp
  left
  have hh (w : List ℕ) : D x w = D y w ∧ D u w = D v w := by
    apply (cross_pair h ((Finsupp.lapply w).comp D) _).resolve_right hp
    ext z
    have ht := DFunLike.congr_fun (he (Finsupp.lapply z)) w
    simpa [mul_comm,add_comm] using ht
  exact ⟨Finsupp.ext (fun w => (hh w).1),Finsupp.ext (fun w => (hh w).2)⟩

end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical

variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S T R : Set α} {m n s t : ℕ}

def Gap (C : Set (Set α × ℕ)) (m j : ℕ) : Prop :=
  ∀ p ∈ AllCuts C, p.1.ncard < m → p.1.ncard < j

theorem Gap.transfer (h : ValidCuts o C) (g : ValidCuts r D)
    (he : uword C Finset.univ = uword D Finset.univ) (hg : Gap C m n) :
    Gap D m n := by
  intro p hp hm
  obtain ⟨q,hq⟩ := (slices_nonempty_iff h g he p.1.ncard).mpr
    ⟨p,mem_slices.mpr ⟨hp,rfl⟩⟩
  obtain ⟨hq,hh⟩ := mem_slices.mp hq
  rw [← hh]
  exact hg _ hq (by rwa [hh])

theorem Gap.suffix (h : ValidCuts o C) (hg : Gap C m (n+1))
    (hs : (S,s) ∈ AllCuts C) (hm : S.ncard = m) :
    tails (n+1) (plantedHist C S) = tails (n+1) (uword C (labels S)) := by
  have hr := sideFamily_rooted h hs
  rw [← sideFamily_hist h,← sideFamily_active_hist h hs,hr.tails_eq,layers]
  rw [Finset.sum_eq_zero,add_zero]
  intro p hp
  have he := (hr.proper_size (Finset.mem_of_mem_erase hp)).mp hp
  rw [labels_card,hm] at he
  rw [suffix_zero,map_zero]
  rw [hr.inside_card (Finset.mem_of_mem_erase hp)]
  exact hg _ (mem_sideFamily.mp (Finset.mem_of_mem_erase hp)).1 he

omit [DecidableEq α] in
theorem select_small (hg : Gap C m (n+1)) (h : ValidCuts o C) (hm : R.ncard = m)
    {p : Set α × ℕ} (hp : p ∈ sideFamily h R) (hn : p.1 ≠ R) :
    ((labels R).filter (fun x => x ∈ p.1)).card < n+1 := by
  obtain ⟨hc,hs⟩ := mem_sideFamily.mp hp
  have he : (labels R).filter (fun x => x ∈ p.1) = labels p.1 := by
    ext x; simp only [Finset.mem_filter,mem_labels]; exact and_iff_right_of_imp (fun hx => hs hx)
  rw [he,labels_card]
  exact hg _ hc ((Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩)).trans_eq hm)

theorem Gap.hit (hg : Gap C m (n+1)) (h : ValidCuts o C) (hm : R.ncard = m)
    (hr : (R,s) ∈ AllCuts C) :
    (stemTest n).op (plantedHist C R) = (s : ℚ) • tails (n+1) (uword C (labels R)) := by
  rw [← Gap.suffix h hg hr hm,← sideFamily_hist h,stem_select]
  have hp : (R,s) ∈ sideFamily h R := mem_sideFamily.mpr ⟨hr,Set.Subset.rfl⟩
  rw [Finset.sum_eq_single_of_mem (R,s) hp,select_all (by simp)]
  intro p hq hn
  have he : p.1 ≠ R := fun he => hn (h.unique_weight (mem_sideFamily.mp hq).1 hr he)
  rw [select_zero_of_small _ _ _ _ (select_small hg h hm hq he),smul_zero]

theorem Gap.miss (hg : Gap C m (n+1)) (h : ValidCuts o C) (hm : R.ncard = m)
    (hr : ∀ t, (R,t) ∉ AllCuts C) :
    (stemTest n).op (plantedHist C R) = 0 := by
  rw [← sideFamily_hist h,stem_select]
  refine Finset.sum_eq_zero fun p hp => ?_
  have he : p.1 ≠ R := fun he => hr p.2 (by rw [← he]; exact (mem_sideFamily.mp hp).1)
  rw [select_zero_of_small _ _ _ _ (select_small hg h hm hp he),smul_zero]

theorem ValidCuts.probe (h : ValidCuts o C) (hg : Gap C m (n+1))
    (hm : 0 < m) (he : m+m = Fintype.card α) (hs : (S,s) ∈ slices h m) (L : Lin) :
    sample m L (stemTest n).op (uword C Finset.univ) =
      (s : ℚ) • (L (uword C (labels S)) • tails (n+1) (uword C (labels Sᶜ)) +
        L (uword C (labels Sᶜ)) • tails (n+1) (uword C (labels S))) := by
  obtain ⟨hc,hsize⟩ := mem_slices.mp hs
  change S.ncard = m at hsize
  have hc' := AllCuts.compl hc
  have hsize' := compl_card_eq he hsize
  let P := (Finset.univ : Finset α).powersetCard m
  let Z := ({labels S,labels Sᶜ} : Finset (Finset α))
  let F (T : Finset α) := L (uword C T) • (stemTest n).op (plantedHist C (↑T)ᶜ)
  have hz : Z ⊆ P := by
    intro T ht
    simp only [Z, Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> simp [P,hsize,hsize']
  unfold uword
  rw [sample_hist (by rw [Finset.card_univ];omega)]
  trans ∑ T ∈ P, F T
  · refine Finset.sum_congr rfl fun T ht => ?_
    rw [h.suffix (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp ht).2]; exact hm))]
    rfl
  rw [← Finset.sum_subset hz]
  · have hn : labels S ∉ ({labels Sᶜ} : Finset (Finset α)) := by
      rw [Finset.mem_singleton]
      intro h
      have he : S = Sᶜ := by simpa using congrArg (fun X : Finset α => (↑X : Set α)) h
      exact iff_not_self (Set.ext_iff.mp he o)
    rw [show Z = insert (labels S) {labels Sᶜ} by rfl,Finset.sum_insert hn,Finset.sum_singleton]
    simp only [F,coe_labels,compl_compl,hg.hit h hsize hc,hg.hit h hsize' hc',smul_add]
    rw [smul_comm _ (s : ℚ),smul_comm (L (uword C (labels Sᶜ))) (s : ℚ)]
    rfl
  · intro T ht hn
    have hsizeT : (↑T : Set α).ncard = m := by
      rw [Set.ncard_coe_finset]; exact (Finset.mem_powersetCard.mp ht).2
    have hx : ∀ t, ((↑T)ᶜ,t) ∉ AllCuts C := by
      intro t hh
      have hi : ((↑T : Set α),t) ∈ slices h m := mem_slices.mpr
        ⟨by simpa using AllCuts.compl hh,hsizeT⟩
      rw [balance_slices h he hs] at hi
      simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hi
      apply hn
      simp only [Z,Finset.mem_insert,Finset.mem_singleton]
      rcases hi with hh|hh
      · left; rw [← hh.1]; ext; simp
      · right; rw [← hh.1]; ext; simp
    unfold F; rw [hg.miss h (compl_card_eq he hsizeT) hx,smul_zero]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
variable {x y u v : W} {a b : ℕ}

theorem weight_unique (h : Weight a x) (g : Weight b x) (hx : mass x = 1) : a = b := by
  have hn : x ≠ 0 := fun he => by simp [he] at hx
  obtain ⟨w,hw⟩ := Finsupp.support_nonempty_iff.mpr hn
  exact (h w (Finsupp.mem_support_iff.mp hw)).symm.trans (g w (Finsupp.mem_support_iff.mp hw))

theorem weight_pair (h : Weight a x) (g : Weight b y) (hu : ∃ k, Weight k u)
    (hv : ∃ k, Weight k v) (hx : mass x = 1) (hy : mass y = 1)
    (hu' : mass u = 1) (hv' : mass v = 1) (he : x+y = u+v) (hab : a < b) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hl : Leading a 1 x (u+v) := by
    rw [← he]
    exact ⟨h,hx,by norm_num,by rw [one_smul,add_sub_cancel_left]; exact g.lower.weaken hab⟩
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  rcases lt_trichotomy i j with hij|hij|hij
  · have hm : Leading i 1 u (u+v) :=
      ⟨hi,hu',by norm_num,by rw [one_smul,add_sub_cancel_left]; exact hj.lower.weaken hij⟩
    have h1 := (hl.unique hm).2.2
    exact Or.inl ⟨h1,add_left_cancel (by rw [← he,← h1])⟩
  · subst j
    have hw : Weight i (u+v) := by
      intro w h
      by_cases hu : u w = 0
      · exact hj _ (by simpa [hu] using h)
      exact hi _ hu
    obtain ⟨w,hw',ha⟩ := hl.witness
    have hh : a = i := ha.symm.trans (hw w hw')
    have hg : Weight a y := by
      intro w hne
      by_cases hh' : x w = 0
      · exact (hw w (by rw [← he]; simpa [hh'] using hne)).trans hh.symm
      exact h _ hh'
    exact (hab.ne (weight_unique hg g hy)).elim
  · have hm : Leading j 1 v (u+v) :=
      ⟨hj,hv',by norm_num,by rw [one_smul,add_sub_cancel_right]; exact hi.lower.weaken hij⟩
    have h1 := (hl.unique hm).2.2
    exact Or.inr ⟨h1,add_left_cancel (by rw [he,h1,add_comm] : x+y = x+u)⟩
end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S T : Set α} {m n s : ℕ}

structure Bisect (h : ValidCuts o C) (g : ValidCuts r D) (S T : Set α) (m s : ℕ) : Prop where
  obs : uword C Finset.univ = uword D Finset.univ
  pos : 0 < m
  size : m+m = Fintype.card α
  left : (S,s) ∈ slices h m
  right : (T,s) ∈ slices g m
  ih : 2 ≤ m → WordReconstruction m

variable {h : ValidCuts o C} {g : ValidCuts r D}

theorem Bisect.flip (b : Bisect h g S T m s) : Bisect h g S Tᶜ m s := by
  refine ⟨b.obs,b.pos,b.size,b.left,?_,b.ih⟩
  rw [balance_slices g b.size b.right]
  simp

theorem Bisect.rev (b : Bisect h g S T m s) : Bisect g h T S m s :=
  ⟨b.obs.symm,b.pos,b.size,b.right,b.left,b.ih⟩

theorem Bisect.cross (b : Bisect h g S T m s) (L : Test m) :
    score L (plantedHist C S) • uword C (labels Sᶜ) +
      score L (plantedHist C Sᶜ) • uword C (labels S) =
    score L (plantedHist D T) • uword D (labels Tᶜ) +
      score L (plantedHist D Tᶜ) • uword D (labels T) :=
  (balanced_observation h g b.obs b.pos b.size b.left b.right).2 L

theorem Bisect.sum (b : Bisect h g S T m s) :
    uword C (labels S) + uword C (labels Sᶜ) =
      uword D (labels T) + uword D (labels Tᶜ) := by
  obtain ⟨hs,hn⟩ := mem_slices.mp b.left
  obtain ⟨ht,hk⟩ := mem_slices.mp b.right
  have hp := h.all_positive hs
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.pos.ne'
  have he := b.cross (stemTest j)
  rw [h.stem_score hs hn,h.stem_score (AllCuts.compl hs) (compl_card_eq b.size hn),
    g.stem_score ht hk,g.stem_score (AllCuts.compl ht) (compl_card_eq b.size hk),
    ← smul_add,← smul_add,add_comm (uword C _),add_comm (uword D _)] at he
  exact smul_right_injective _ (by positivity : (s : ℚ) * ((j+1).factorial : ℚ) ≠ 0) he

theorem Bisect.identify (b : Bisect h g S T m s) (hu : uword C (labels S) = uword D (labels T))
    (hv : uword C (labels Sᶜ) = uword D (labels Tᶜ))
    (hn : uword C (labels S) ≠ uword C (labels Sᶜ)) : SameCuts C D := by
  obtain ⟨hs,h1⟩ := mem_slices.mp b.left
  obtain ⟨ht,h2⟩ := mem_slices.mp b.right
  have ha (L : Test m) := b.cross L
  simp only [← hu,← hv] at ha
  have hh (L : Test m) := weight_cancel (mass_hist _ _) (mass_hist _ _) hn (ha L)
  exact sameCuts_of_planted h g hs ht
    (planted_identify h g hs ht h1 h2 b.ih hu (fun L => (hh L).1))
    (planted_identify h g (AllCuts.compl hs) (AllCuts.compl ht) (compl_card_eq b.size h1)
      (compl_card_eq b.size h2) b.ih hv (fun L => (hh L).2))

theorem Bisect.tail_same (b : Bisect h g S T m s) (hg : Gap C m (n+1)) (hno : ¬SameCuts C D) :
    tails (n+1) (plantedHist C S) = tails (n+1) (plantedHist C Sᶜ) := by
  obtain ⟨hs,h1⟩ := mem_slices.mp b.left
  rw [Gap.suffix h hg hs h1,Gap.suffix h hg (AllCuts.compl hs) (compl_card_eq b.size h1)]
  by_contra hn
  have hu : uword C (labels S) ≠ uword C (labels Sᶜ) := fun he => hn (by rw [he])
  have hd := hg.transfer h g b.obs
  have hh (L : Lin) := h.probe hg b.pos b.size b.left L
  have hpair (L : Lin) :
      L (uword C (labels S)) • tailOp (n+1) (uword C (labels Sᶜ)) +
        L (uword C (labels Sᶜ)) • tailOp (n+1) (uword C (labels S)) =
      L (uword D (labels T)) • tailOp (n+1) (uword D (labels Tᶜ)) +
        L (uword D (labels Tᶜ)) • tailOp (n+1) (uword D (labels T)) := by
    simp only [tailOp_eq]
    have ht := hh L
    rw [b.obs,g.probe hd b.pos b.size b.right] at ht
    exact smul_right_injective _ (by exact_mod_cast (h.all_positive hs).ne' : (s : ℚ) ≠ 0) ht.symm
  rcases tensor_pair b.sum _ hpair with h1|h2|h3
  · exact hn (by simpa only [tailOp_eq] using h1.1)
  · exact hno (b.identify h2.1 h2.2 hu)
  · exact hno (b.flip.identify h3.1 (by rw [compl_compl]; exact h3.2) hu)

theorem span_weight (h : ValidCuts o C) (S : Set α) :
    Weight (cutSpan C S) (uword C (labels S)) := by
  have hh := weight_hist (f := fun A : Finset α => cutSpan C ↑A)
    (fun _ _ hA => cutSpan_mono h.finite (Finset.coe_subset.mpr hA)) (labels S)
  rwa [coe_labels,Finset.coe_empty,cutSpan_nil,Nat.sub_zero] at hh

theorem Bisect.same_total (b : Bisect h g S T m s) (hno : ¬SameCuts C D) :
    cutSpan C S = cutSpan C Sᶜ := by
  by_contra hn
  have hu : uword C (labels S) ≠ uword C (labels Sᶜ) := by
    intro he
    have hw := span_weight h S
    rw [he] at hw
    exact hn (weight_unique hw (span_weight h Sᶜ) (mass_hist _ _))
  have h1 : ∃ k, Weight k (uword D (labels T)) := ⟨_,span_weight g T⟩
  have h2 : ∃ k, Weight k (uword D (labels Tᶜ)) := ⟨_,span_weight g Tᶜ⟩
  rcases lt_or_gt_of_ne hn with hl|hl
  · rcases weight_pair (span_weight h S) (span_weight h Sᶜ) h1 h2 (mass_hist _ _) (mass_hist _ _)
      (mass_hist _ _) (mass_hist _ _) b.sum hl with he|he
    · exact hno (b.identify he.1 he.2 hu)
    · exact hno (b.flip.identify he.1 (by rw [compl_compl]; exact he.2) hu)
  · rcases weight_pair (span_weight h Sᶜ) (span_weight h S) h1 h2 (mass_hist _ _) (mass_hist _ _)
      (mass_hist _ _) (mass_hist _ _) ((add_comm ..).trans b.sum) hl with he|he
    · exact hno (b.flip.identify he.2 (by rw [compl_compl]; exact he.1) hu)
    · exact hno (b.identify he.2 he.1 hu)

theorem rooted_weight (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    Weight (cutSpan C S + s) (plantedHist C S) := by
  let E := sideFamily h S
  have hr := sideFamily_rooted h hs
  have hw := weight_hist (cost_mono E) (labels S)
  have he : cost E (labels S) = cost (proper E (labels S) s) (labels S) + s := by
    have hn : ((↑(labels S) : Set α) ∩ (↑(labels S) : Set α)).Nonempty := by
      simpa using h.all_nonempty hs
    rw [cost,← Finset.add_sum_erase _ _ hr.root,add_comm]
    simp [h.all_nonempty hs,cost,proper,E]
  have ht := sideFamily_active h hs (labels S) (by simp)
  rw [hr.active_total,coe_labels] at ht
  rw [he,cost_empty,Nat.sub_zero] at hw
  rw [← sideFamily_hist h,← ht]
  exact hw

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open Polynomial EvansTree
noncomputable def residual (n : ℕ) : W →ₗ[ℚ] B :=
  Finsupp.linearCombination ℚ fun w => C ((1-X : K)^(n-w.sum)) * momentWord w

@[simp] theorem residual_atom (n : ℕ) (w : List ℕ) :
    residual n (atom w) = C ((1-X : K)^(n-w.sum)) * momentWord w := by simp [residual,atom]

theorem derivative_tail_atom (n k : ℕ) (w : List ℕ) (hw : w.sum ≤ n) :
    residual n (tails k (atom w)) =
      C ((1-X : K)^(n-w.sum)) * derivative^[k] (moment (atom w)) := by
  induction k generalizing w with
  | zero => simp [tails]
  | succ k ih =>
    rw [tails,Function.iterate_succ_apply,Function.iterate_succ_apply derivative]
    cases w with
    | nil =>
      have hz : oneLetter.op (atom []) = 0 := testLetter_nil _
      rw [hz,Function.iterate_fixed (map_zero oneLetter.op),map_zero,moment_atom,
        momentWord,derivative_one,iterate_derivative_zero,mul_zero]
    | cons a v =>
      have hz : oneLetter.op (atom (a::v)) = atom v := by
        change testLetter (fun _ => 1) _ = _
        rw [testLetter_cons,one_smul]
      rw [List.sum_cons] at hw
      rw [hz,← push_atom a v,moment_push,iterate_derivative_C_mul,← mul_assoc,← map_mul,
        ← pow_add,List.sum_cons,show n-(a+v.sum)+a = n-v.sum by omega]
      exact ih _ (by omega)

theorem derivative_tail {n : ℕ} {x : W} (hw : Weight n x) (k : ℕ) :
    residual n (tails k x) = derivative^[k] (moment x) := by
  have ha (p q : B) : derivative^[k] (p+q) = derivative^[k] p + derivative^[k] q := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply',ih,map_add]
  refine on_supported (P := fun x => residual n (tails k x) =
    derivative^[k] (moment x)) ?_ ?_ ?_ ?_
  · rw [← tailOp_eq,map_zero,map_zero,map_zero,iterate_derivative_zero]
  · intro x y hx hy; rw [tails_add,map_add,map_add,ha,hx,hy]
  · intro r x hx; rw [← tailOp_eq,map_smul,tailOp_eq,map_smul,hx,map_smul,iterate_derivative_smul]
  · intro v hv
    rw [derivative_tail_atom _ _ _ (hw v hv).le,hw _ hv,Nat.sub_self,pow_zero,map_one,one_mul]

theorem degree_of_iter_zero (p : B) (n : ℕ) (h : derivative^[n+1] p = 0) : p.natDegree ≤ n := by
  induction n generalizing p with
  | zero => simpa [Function.iterate_one,derivative_eq_zero] using h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have he := ih _ h
    rw [natDegree_derivative] at he
    omega

theorem degree_of_tail {n k : ℕ} {x y : W} (hx : Weight n x) (hy : Weight n y)
    (ht : tails (k+1) x = tails (k+1) y) : (moment x - moment y).natDegree ≤ k := by
  apply degree_of_iter_zero
  rw [iterate_derivative_sub,← derivative_tail hx,← derivative_tail hy,ht,sub_self]

end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o : α}
    {C : Set (Set α × ℕ)} {S T A : Set α} {s t : ℕ}

omit [Fintype α] [DecidableEq α] in
theorem hitsBoth_compl (A S : Set α) : HitsBoth A Sᶜ ↔ HitsBoth A S := by
  simp [HitsBoth,and_comm]


theorem glue_term (h : Compatible S T) (ha : HitsBoth A S) (t : ℕ) :
    spanTerm (S ∪ A) (T,t) + spanTerm (Sᶜ ∪ A) (T,t) =
      spanTerm A (T,t) + spanTerm Set.univ (T,t) := by
  have aux (S T : Set α) (hs : T ⊆ S) (ha : HitsBoth A S) :
      HitsBoth (S ∪ A) T ↔ HitsBoth Set.univ T := by
    obtain ⟨y,hy,hys⟩ := ha.2
    exact ⟨fun ⟨⟨x,_,hx⟩,⟨z,_,hz⟩⟩ => ⟨⟨x,Set.mem_univ _,hx⟩,⟨z,Set.mem_univ _,hz⟩⟩,
      fun ⟨⟨x,_,hx⟩,_⟩ => ⟨⟨x,Or.inl (hs hx),hx⟩,⟨y,Or.inr hy,fun hh => hys (hs hh)⟩⟩⟩
  have other (S T : Set α) (hs : T ⊆ S) (ha : HitsBoth A S) :
      HitsBoth (Sᶜ ∪ A) T ↔ HitsBoth A T := by
    obtain ⟨y,hy,hys⟩ := ha.2
    refine ⟨fun ⟨⟨x,hx,hx'⟩,_⟩ => ⟨⟨x,hx.resolve_left (not_not.mpr (hs hx')),hx'⟩,
      ⟨y,hy,fun hh => hys (hs hh)⟩⟩,?_⟩
    exact fun ⟨⟨x,hx,hx'⟩,⟨z,hz,hz'⟩⟩ => ⟨⟨x,Or.inr hx,hx'⟩,⟨z,Or.inr hz,hz'⟩⟩
  have both (T : Set α) (hT : T ⊆ S ∨ T ⊆ Sᶜ) :
      spanTerm (S ∪ A) (T,t) + spanTerm (Sᶜ ∪ A) (T,t) =
        spanTerm A (T,t) + spanTerm Set.univ (T,t) := by
    rcases hT with hT|hT
    · simp only [spanTerm,aux _ _ hT ha,other _ _ hT ha,add_comm]
    · have hb := (hitsBoth_compl _ _).mpr ha
      have ho := other _ _ hT hb
      rw [compl_compl] at ho
      simp only [spanTerm,aux _ _ hT hb,ho]
  rcases h.cases with ht|ht|ht
  · exact both T (Or.inl ht)
  · exact both T (Or.inr ht)
  · simpa only [spanTerm,hitsBoth_compl] using both Tᶜ ht

omit [Fintype α] [DecidableEq α] in
theorem span_cut_term (h : Compatible S T) (t : ℕ) :
    spanTerm Set.univ (T,t) =
      spanTerm S (T,t) + spanTerm Sᶜ (T,t) +
        if T = S ∨ T = Sᶜ then spanTerm Set.univ (T,t) else 0 := by
  have aux (X Y : Set α) (hs : Y ⊆ X) :
      spanTerm Set.univ (Y,t) =
        spanTerm X (Y,t) + spanTerm Xᶜ (Y,t) +
          if Y = X ∨ Y = Xᶜ then spanTerm Set.univ (Y,t) else 0 := by
    have hn : ¬HitsBoth Xᶜ Y := fun hh => by
      obtain ⟨x,hx,hy⟩ := hh.1
      exact hx (hs hy)
    by_cases he : Y = X
    · subst Y
      have hh : ¬HitsBoth X X := by simp [HitsBoth]
      simp [spanTerm,hn,hh]
    by_cases he' : Y = Xᶜ
    · have hz : Y = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => (show x ∉ X by rwa [he'] at hx) (hs hx))
      simp [hz,spanTerm,HitsBoth]
    have hh : HitsBoth X Y ↔ HitsBoth Set.univ Y := by
      obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (show ¬ X ⊆ Y from
        fun ht => he (Set.Subset.antisymm hs ht))
      exact ⟨fun ⟨⟨x,_,hx⟩,_⟩ => ⟨⟨x,Set.mem_univ _,hx⟩,⟨z,Set.mem_univ _,hz'⟩⟩,
        fun ⟨⟨x,_,hx⟩,_⟩ => ⟨⟨x,hs hx,hx⟩,⟨z,hz,hz'⟩⟩⟩
    simp [spanTerm,hh,hn,he,he']
  have aux' (Y : Set α) (hy : Y ⊆ S ∨ Y ⊆ Sᶜ) :
      spanTerm Set.univ (Y,t) =
        spanTerm S (Y,t) + spanTerm Sᶜ (Y,t) +
          if Y = S ∨ Y = Sᶜ then spanTerm Set.univ (Y,t) else 0 := by
    rcases hy with hh|hh
    · exact aux S Y hh
    · simpa only [compl_compl,or_comm,add_comm] using aux Sᶜ Y hh
  rcases h.cases with ht|ht|ht
  · exact aux' T (Or.inl ht)
  · exact aux' T (Or.inr ht)
  · have he : Tᶜ = S ∨ Tᶜ = Sᶜ ↔ T = S ∨ T = Sᶜ := by
      have h1 : Tᶜ = S ↔ T = Sᶜ := ⟨fun h => by rw [← h,compl_compl],fun h => by rw [h,compl_compl]⟩
      rw [h1,compl_inj_iff,or_comm]
    simpa only [spanTerm,hitsBoth_compl,he] using aux' Tᶜ ht

theorem span_cut_of_mem (h : ValidCuts o C) (hs : (S,s) ∈ C) :
    cutSpan C Set.univ = cutSpan C S + cutSpan C Sᶜ + s := by
  have he : ∑ p ∈ h.finite.toFinset, (if p = (S,s) then s else 0) = s := by simp [hs]
  conv_rhs => rhs; rw [← he]
  simp only [cutSpan_eq_sum h.finite,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨T,t⟩ ht
  have ht' := h.finite.mem_toFinset.mp ht
  rw [span_cut_term (h.compatible hs ht')]
  have hn : T ≠ Sᶜ := fun he => h.away _ ht' (by
    change o ∈ T; rw [he]; exact h.away _ hs)
  by_cases hh : T = S
  · subst T
    have hp := h.functional _ ht' _ hs rfl
    have hh : HitsBoth Set.univ S := by
      simp [HitsBoth,h.all_nonempty (show (S,s) ∈ AllCuts C from Or.inl hs),
        h.all_nonempty (AllCuts.compl (show (S,s) ∈ AllCuts C from Or.inl hs))]
    rw [hp]; simp [spanTerm,hh]
  · simp [hh,hn]

theorem span_cut (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    cutSpan C Set.univ = cutSpan C S + cutSpan C Sᶜ + s := by
  rcases hs with h1|h1
  · exact span_cut_of_mem h h1
  · have he := span_cut_of_mem h (show (Sᶜ,s) ∈ C from h1)
    rw [compl_compl,add_comm (cutSpan C Sᶜ)] at he
    exact he

theorem span_glue (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) (ha : HitsBoth A S) :
    plantedSpan (AllCuts C) S A + plantedSpan (AllCuts C) Sᶜ A = s + cutSpan C A := by
  have he : cutSpan C (S ∪ A) + cutSpan C (Sᶜ ∪ A) = cutSpan C A + cutSpan C Set.univ := by
    simp only [cutSpan_eq_sum h.finite,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    rintro ⟨T,t⟩ ht
    exact glue_term (h.all_compatible hs
      (show (T,t) ∈ AllCuts C from Or.inl (h.finite.mem_toFinset.mp ht))) ha t
  rw [h.span_add (h.all_nonempty hs),h.span_add (h.all_nonempty (AllCuts.compl hs)),
    compl_compl,span_cut h hs] at he
  omega

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S T : Set α} {m s : ℕ}

theorem product_subset (h : ValidCuts o C) (S : Set α) :
    plantedPoly C S * plantedPoly C Sᶜ = subsetPoly (labels (Set.univ : Set α))
      (fun A => plantedSpan (AllCuts C) S A + plantedSpan (AllCuts C) Sᶜ A) := by
  have hd : Disjoint (labels S) (labels Sᶜ) := by
    rw [Finset.disjoint_left]; simp
  have he : labels (Set.univ : Set α) = labels S ∪ labels Sᶜ := by ext; simp; tauto
  let f := fun A : Finset α => plantedSpan (AllCuts C) S A + plantedSpan (AllCuts C) Sᶜ A
  have hm : Monotone f := fun _ _ hst => Nat.add_le_add
    (plantedSpan_mono h.all_finite _ (Finset.coe_subset.mpr hst))
    (plantedSpan_mono h.all_finite _ (Finset.coe_subset.mpr hst))
  rw [plantedPoly,plantedPoly,plantedHist,plantedHist,← moment_sh,he,
    ← moment_hist_subsetPoly _ f hm (by simp [f])]
  congr 1
  symm
  apply hist_union hd
  intro A ha B hb
  apply congrArg₂ Nat.add <;> apply plantedSpan_congr <;> intro x hx <;>
    simp only [Finset.mem_coe,Finset.mem_union]
  · exact or_iff_left (fun hh => (show x ∉ S by simpa using hb hh) hx)
  · exact or_iff_right (fun hh => hx (by simpa using ha hh))

theorem product_crossing (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    (plantedPoly C S - 1) * (plantedPoly C Sᶜ - 1) =
      Polynomial.C ((1-X : K)^s) *
        (unrootedPoly C Set.univ - unrootedPoly C S - unrootedPoly C Sᶜ + 1) := by
  rw [sub_one_mul,mul_sub_one,product_subset h S]
  simp only [unrootedPoly_eq h,plantedPoly_eq h,subsetPoly_univ]
  let z : Finset α → B := fun A => if A = ∅ then 1 else 0
  have hz : (1:B) = ∑ A ∈ (Finset.univ : Finset α).powerset, z A := by simp [z]
  conv_lhs => rhs; rhs; rw [hz]
  conv_rhs => rhs; rhs; rw [hz]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro A _
  by_cases ha : A = ∅
  · subst A; simp [z,pointTerm,cutSpan_nil]
  have hh : z A = 0 := if_neg ha
  have hn : (A : Set α).Nonempty := Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr ha)
  have he (T : Set α) (ht : (A : Set α) ⊆ T) :
      ¬ (A : Set α) ⊆ Tᶜ ∧ plantedSpan (AllCuts C) Tᶜ A = 0 := by
    obtain ⟨x,hx⟩ := hn
    refine ⟨fun ht' => ht' hx (ht hx),?_⟩
    rw [plantedSpan_congr (AllCuts C) Tᶜ A ∅ (fun x hx => iff_of_false (fun ha => hx (ht ha)) id)]
    simp
  simp only [hh,Set.subset_univ,if_true]
  by_cases ht : (A : Set α) ⊆ S
  · simp [ht,(he S ht).1,(he S ht).2]
  by_cases ht' : (A : Set α) ⊆ Sᶜ
  · have he' := (he Sᶜ ht').2
    rw [compl_compl] at he'
    simp [ht,ht',he']
  have hb : HitsBoth (A : Set α) S := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp ht
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp ht'
    exact ⟨⟨y,hy,not_not.mp hy'⟩,⟨x,hx,hx'⟩⟩
  simp [ht,ht',span_glue h hs hb,pointTerm,pow_add,mul_assoc]

theorem Bisect.product {h : ValidCuts o C} {g : ValidCuts r D} (b : Bisect h g S T m s) :
    (plantedPoly C S - 1) * (plantedPoly C Sᶜ - 1) =
    (plantedPoly D T - 1) * (plantedPoly D Tᶜ - 1) := by
  have he : labels (Set.univ : Set α) = Finset.univ := by ext; simp
  rw [product_crossing h (mem_slices.mp b.left).1,product_crossing g (mem_slices.mp b.right).1,
    sub_sub,sub_sub]
  simp only [unrootedPoly,he,b.obs,← map_add,b.sum]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## The balanced case when all children are small -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S T : Set α} {m s n : ℕ}

theorem SameCuts.symm (he : SameCuts C D) : SameCuts D C := by
  obtain ⟨π,hπ⟩ := he
  refine ⟨π.symm, fun S t => ?_⟩
  rw [hπ,π.image_symm_image]

theorem planted_special (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (hm : S.ncard = m) : Polynomial.map (evalRingHom 0) (plantedPoly C S) = X^m := by
  obtain ⟨a,ha,_,hsize⟩ := h.realizes_exact hs
  rw [plantedPoly,plantedHist,ha.hist_eq_full h,moment_full,a.specialize,hsize,hm]

theorem planted_eval (h : ValidCuts o C) (S : Set α) : eval 1 (plantedPoly C S) = 1 := by
  rw [plantedPoly_eq h,subsetPoly_eval]; simp

theorem planted_part (h : ValidCuts o C) (g : ValidCuts r D)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,s) ∈ AllCuts D)
    (hp : plantedPoly C S = plantedPoly D T) : PartIso (AllCuts C) (AllCuts D) S T := by
  obtain ⟨a,ha⟩ := h.realizes hs
  obtain ⟨b,hb⟩ := g.realizes ht
  apply partIso_of_poly h g ha hb
  rwa [plantedPoly,plantedPoly,plantedHist,plantedHist,ha.hist_eq_full h,hb.hist_eq_full g,
    moment_full,moment_full] at hp

variable {h : ValidCuts o C} {g : ValidCuts r D}

theorem Bisect.by_sum (b : Bisect h g S T m s)
    (he : plantedPoly C S + plantedPoly C Sᶜ = plantedPoly D T + plantedPoly D Tᶜ) :
    SameCuts C D := by
  have hh : (plantedPoly C S - plantedPoly D T)*(plantedPoly C S - plantedPoly D Tᶜ) = 0 := by
    linear_combination (plantedPoly C S - 1)*he - b.product
  have hs := (mem_slices.mp b.left).1
  have ht := (mem_slices.mp b.right).1
  rcases mul_eq_zero.mp hh with hh|hh
  · have hp := sub_eq_zero.mp hh
    rw [hp] at he
    exact sameCuts_of_parts h g hs ht (planted_part h g hs ht hp)
      (planted_part h g (AllCuts.compl hs) (AllCuts.compl ht) (add_left_cancel he))
  · have hp := sub_eq_zero.mp hh
    rw [hp,add_comm (plantedPoly D T)] at he
    apply sameCuts_of_parts h g hs (AllCuts.compl ht) (planted_part h g hs (AllCuts.compl ht) hp)
    rw [compl_compl]
    exact planted_part h g (AllCuts.compl hs) ht (add_left_cancel he)

theorem Bisect.small_difference (b : Bisect h g S T m s) (hg : Gap C m (n+1))
    (hno : ¬ SameCuts C D) : (plantedPoly C S - plantedPoly C Sᶜ).natDegree ≤ n := by
  have hs := (mem_slices.mp b.left).1
  have ht := rooted_weight h hs
  rw [b.same_total hno] at ht
  exact degree_of_tail ht (rooted_weight h (AllCuts.compl hs)) (b.tail_same hg hno)

theorem Bisect.small (b : Bisect h g S T m s) (hg : Gap C m (n+1))
    (hn : n+n ≤ m) : SameCuts C D := by
  by_contra hno
  obtain ⟨hs,hs'⟩ := mem_slices.mp b.left
  obtain ⟨ht,ht'⟩ := mem_slices.mp b.right
  let A := plantedPoly C S
  let R := plantedPoly C Sᶜ
  let F := plantedPoly D T
  let G := plantedPoly D Tᶜ
  let u := A+R-(F+G)
  let v := A+R+(F+G)-4
  have hu : u ≠ 0 := fun hh => hno (b.by_sum (sub_eq_zero.mp hh))
  have hp : 0 < u.natDegree := by
    by_contra! hd
    have he : eval 1 u = 0 := by simp [u,A,R,F,G,planted_eval h,planted_eval g]
    have hh := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    rw [hh,eval_C] at he
    exact hu (hh.trans (by rw [he,map_zero]))
  have hc : (Polynomial.map (evalRingHom 0) v).coeff m = (4 : ℚ) := by
    have hm := b.pos.ne'
    simp only [v,A,R,F,G,Polynomial.map_sub,Polynomial.map_add,
      planted_special h hs hs',planted_special h (AllCuts.compl hs) (compl_card_eq b.size hs'),
      planted_special g ht ht',planted_special g (AllCuts.compl ht) (compl_card_eq b.size ht')]
    norm_num [coeff_X_pow,hm]
    exact coeff_eq_zero_of_natDegree_lt (by simpa using b.pos)
  have hv : v.coeff m ≠ 0 := by
    intro hz; rw [coeff_map,hz,map_zero] at hc; norm_num at hc
  have hm := le_natDegree_of_ne_zero hv
  have hv' : v ≠ 0 := by intro he; simp [he] at hv
  have he : u*v = (A-R)^2 - (F-G)^2 := by
    dsimp [u,v,A,R,F,G]
    linear_combination 4*b.product
  have ha : (A-R).natDegree ≤ n := b.small_difference hg hno
  have hf : (F-G).natDegree ≤ n := b.rev.small_difference (hg.transfer h g b.obs)
    (fun hh => hno hh.symm)
  have hb : (u*v).natDegree ≤ n+n := by
    rw [he]
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_pow,natDegree_pow]; omega
  rw [natDegree_mul hu hv'] at hb
  omega

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {S : Finset α} {n : ℕ}

theorem score_subfamily (E : Family α) (hn : S.card = n+1) :
    score (stemTest n) (hist S (cost E)) =
      ∑ p ∈ E, if (↑S : Set α) ⊆ p.1 then (p.2 * ((n+1).factorial : ℚ)) else 0 := by
  rw [score,LinearMap.comp_apply,stem_select,map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hs : (↑S : Set α) ⊆ p.1
  · rw [if_pos hs,select_all hs,← hn,tails_full]
    simp [atom]
  rw [if_neg hs,select_zero_of_small,smul_zero,map_zero]
  rw [← hn]
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset ..,?_⟩
  exact fun h => hs (fun _ hx => (Finset.mem_filter.mp (h hx)).2)

end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o : α}
    {C : Set (Set α × ℕ)} {P : Set α} {k n : ℕ}

theorem restricted_score (h : ValidCuts o C) (hk : 0 < k)
    (he : k+(n+1) = P.ncard) (T : Finset α) (ht : T ∈ (labels P).powersetCard k) :
    score (stemTest n) (hist (labels P \ T) (fun A => cutSpan C ↑(T ∪ A))) =
      ∑ p ∈ h.all_finite.toFinset, if labels (P ∩ p.1) = T then
        (p.2 * ((n+1).factorial : ℚ)) else 0 := by
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp ht
  have hn : (labels P \ T).card = n+1 := by
    rw [Finset.card_sdiff_of_subset hsub,labels_card,hcard];omega
  have hne := Finset.coe_nonempty.mpr (Finset.card_pos.mp (hk.trans_eq hcard.symm))
  have hh : hist (labels P \ T) (fun A => cutSpan C ↑(T ∪ A)) =
      hist (labels P \ T) (cost (sideFamily h (↑T)ᶜ)) := by
    apply hist_congr (k := cutSpan C T)
    intro A _
    rw [Finset.coe_union,h.span_add hne,sideFamily_cost]
  rw [hh,score_subfamily _ hn,sideFamily,Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => (p.1ᶜ,p.2)) ?_ ?_ ?_ ?_
  · intro p hp; exact h.all_finite.mem_toFinset.mpr (AllCuts.compl (h.all_finite.mem_toFinset.mp hp))
  · intro p hp q hq hh
    exact Prod.ext (compl_inj_iff.mp (Prod.mk.inj hh).1) (Prod.mk.inj hh).2
  · intro p hp
    exact ⟨(p.1ᶜ,p.2),h.all_finite.mem_toFinset.mpr (AllCuts.compl (h.all_finite.mem_toFinset.mp hp)),
      by simp⟩
  · intro p hp
    have heq : labels (P ∩ p.1ᶜ) = T ↔
        p.1 ⊆ (↑T : Set α)ᶜ ∧ (↑(labels P \ T) : Set α) ⊆ p.1 := by
      constructor
      · intro hx
        rw [← hx]
        simp only [coe_labels,Finset.coe_sdiff]
        constructor <;> intro x hx <;> simp_all only [Set.mem_compl_iff,Set.mem_inter_iff,
          Set.mem_sdiff] <;> tauto
      · rintro ⟨h1,h2⟩
        ext x
        simp only [mem_labels,Set.mem_inter_iff,Set.mem_compl_iff]
        exact ⟨fun hx => by_contra fun ht' => hx.2
          (h2 (Finset.mem_sdiff.mpr ⟨mem_labels.mpr hx.1,ht'⟩)),
          fun hx => ⟨mem_labels.mp (hsub hx),fun hp => h1 hp hx⟩⟩
    simp only [heq,ite_and]

theorem restricted_terminal (h : ValidCuts o C) (hk : 0 < k) (he : k+(n+1) = P.ncard) :
    EvansWord.terminal (stemTest n) (uword C (labels P)) =
      ∑ p ∈ h.all_finite.toFinset, if (P ∩ p.1).ncard = k then
        (p.2 * ((n+1).factorial : ℚ)) • uword C (labels (P ∩ p.1)) else 0 := by
  unfold uword
  rw [terminal_hist (k := k) _ (by rwa [labels_card])]
  rw [Finset.sum_congr (s₁ := (labels P).powersetCard k) rfl (fun T ht => congrArg
    (fun r : ℚ => r • hist T (fun A => cutSpan C A)) (restricted_score h hk he T ht))]
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hh : labels (P ∩ p.1) ⊆ labels P := fun _ hx => mem_labels.mpr (mem_labels.mp hx).1
  simp [ite_smul,hh,uword]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## The balanced case with a heavy child -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] {o : α}
    {C : Set (Set α × ℕ)} {S X Y R : Set α} {k d s a b t : ℕ}
    {h : ValidCuts o C}

structure Mid (h : ValidCuts o C) (S : Set α) (s k d : ℕ) : Prop where
  cut : (S,s) ∈ AllCuts C
  size : S.ncard = k+d
  size' : Sᶜ.ncard = k+d
  pos : 0 < d
  large : d < k
  gap : Gap C (k+d) (k+1)

theorem Mid.flip (w : Mid h S s k d) : Mid h Sᶜ s k d :=
  ⟨AllCuts.compl w.cut,w.size',by rw [compl_compl]; exact w.size,w.pos,w.large,w.gap⟩

theorem Mid.split (w : Mid h S s k d) (hr : (R,t) ∈ AllCuts C)
    (hn : R.ncard < k+d) : R ⊆ S ∨ R ⊆ Sᶜ := by
  have hm := Set.ncard_add_ncard_compl S
  have hp := Set.ncard_add_ncard_compl R
  rw [w.size,w.size'] at hm
  rcases (h.all_compatible w.cut hr).cases with h1|h2|h3|h4
  · exact Or.inl h1
  · exact Or.inr h2
  · have he := (Set.ncard_le_ncard h3).trans_eq w.size
    omega
  · have he := (Set.ncard_le_ncard h4).trans_eq w.size'
    omega

structure Wing (h : ValidCuts o C) (S X : Set α) (s k d a : ℕ) : Prop extends Mid h S s k d where
  child : (X,a) ∈ AllCuts C
  cover : X ⊆ S
  number : X.ncard = k

theorem Wing.rest (w : Wing h S X s k d a) : (S \ X).ncard = d := by
  have hh := Set.ncard_sdiff_add_ncard_of_subset w.cover
  rw [w.number,w.size] at hh
  omega

theorem Wing.maximal (w : Wing h S X s k d a) (hr : (R,t) ∈ AllCuts C)
    (hs : R ⊂ S) : R ⊆ X ∨ R ⊆ S \ X := by
  have hc : R.ncard ≤ k := Nat.le_of_lt_succ
    (w.gap _ hr ((Set.ncard_lt_ncard hs).trans_eq w.size))
  rcases (h.all_compatible w.child hr).cases with h1|h2|h3|h4
  · exact Or.inl h1
  · exact Or.inr (fun x hx => ⟨hs.1 hx,h2 hx⟩)
  · obtain ⟨x,hx⟩ := h.all_nonempty (AllCuts.compl w.cut)
    exact (hx (w.cover (h3 (fun hh => hx (hs.1 hh))))).elim
  · have he : X ⊆ R := fun x hx => by_contra fun hh => h4 hh hx
    exact Or.inl (Set.eq_of_subset_of_ncard_le he (hc.trans_eq w.number.symm)).ge

theorem Wing.below (w : Wing h S X s k d a) (hr : (R,t) ∈ AllCuts C)
    (hs : R ⊆ S) (hn : d < R.ncard) (hm : R.ncard < k+d) : R ⊆ X := by
  rcases w.maximal hr (Set.ssubset_iff_subset_ne.mpr ⟨hs,fun he => by
    rw [he,w.size] at hm;omega⟩) with he|he
  · exact he
  · exact (hn.not_ge ((Set.ncard_le_ncard he).trans_eq w.rest)).elim

theorem Wing.only (w : Wing h S X s k d a) (hr : (R,t) ∈ AllCuts C)
    (hs : R ⊆ S) (hn : R.ncard = k) : (R,t) = (X,a) := by
  have hh := w.pos
  exact h.unique_weight hr w.child (Set.eq_of_subset_of_ncard_le
    (w.below hr hs (by rw [hn]; exact w.large) (by rw [hn]; omega)) (by rw [hn,w.number]))

structure Twin (h : ValidCuts o C) (S X Y : Set α) (s k d a b : ℕ) : Prop where
  west : Wing h S X s k d a
  east : Wing h Sᶜ Y s k d b

theorem Twin.flip (w : Twin h S X Y s k d a b) : Twin h Sᶜ Y X s k d b a :=
  ⟨w.east,by rw [compl_compl]; exact w.west⟩

theorem Twin.separate (w : Twin h S X Y s k d a b) : Disjoint X Y :=
  Set.disjoint_left.mpr fun _ hx hy => w.east.cover hy (w.west.cover hx)

theorem Twin.slices (w : Twin h S X Y s k d a b) : slices h k = {(X,a),(Y,b)} := by
  ext p
  rw [mem_slices,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hr,hn⟩
    rcases w.west.split hr (hn.trans_lt (Nat.lt_add_of_pos_right w.west.pos)) with hh|hh
    · exact Or.inl (w.west.only hr hh hn)
    · exact Or.inr (w.east.only hr hh hn)
  · rintro (rfl|rfl)
    · exact ⟨w.west.child,w.west.number⟩
    · exact ⟨w.east.child,w.east.number⟩

theorem Twin.distinct (w : Twin h S X Y s k d a b) : (X,a) ≠ (Y,b) := by
  obtain ⟨x,hx⟩ := h.all_nonempty w.west.child
  exact fun he => Set.disjoint_left.mp w.separate hx (by rwa [← (Prod.mk.inj he).1])

theorem Twin.lateral (w : Twin h S X Y s k d a b) :
    Xᶜ ∩ Yᶜ = (S \ X) ∪ (Sᶜ \ Y) := by
  have hw := w.west.cover
  have he := w.east.cover
  grind

theorem Twin.lateral_size (w : Twin h S X Y s k d a b) :
    (Xᶜ ∩ Yᶜ).ncard = d+d := by
  rw [w.lateral,Set.ncard_union_eq,w.west.rest,w.east.rest]
  exact Set.disjoint_left.mpr fun _ hx hy => hy.1 hx.1

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o : α}
    {C : Set (Set α × ℕ)} {S X Y R P : Set α} {k d s a b t n : ℕ}
    {h : ValidCuts o C}

noncomputable def traceTerm (C : Set (Set α × ℕ)) (k : ℕ) (P : Set α) (p : Set α × ℕ) : W :=
  if (P ∩ p.1).ncard = k then (p.2 : ℚ) • uword C (labels (P ∩ p.1)) else 0

noncomputable def traces (h : ValidCuts o C) (k : ℕ) (P : Set α) : W :=
  ∑ p ∈ h.all_finite.toFinset, traceTerm C k P p

theorem terminal_traces (h : ValidCuts o C) (hk : 0 < k) (hn : 0 < n) (he : k+n = P.ncard) :
    EvansWord.terminal (stemTest (n-1)) (uword C (labels P)) = (n.factorial : ℚ) • traces h k P := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one,restricted_terminal h hk he,traces,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold traceTerm
  split
  · rw [smul_smul,mul_comm]
  · rw [smul_zero]

omit [DecidableEq α] in
theorem Twin.N (w : Twin h S X Y s k d a b) : Fintype.card α = (k+d)+(k+d) := by
  rw [← w.west.size,← show Sᶜ.ncard = S.ncard by rw [w.west.size,w.west.size']]
  have hh := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card,w.west.size,w.west.size'] at hh
  rw [w.west.size']; exact hh.symm

omit [DecidableEq α] in
theorem Twin.complement_size (w : Twin h S X Y s k d a b) :
    Xᶜ.ncard = d+d+k := by
  have hh := Set.ncard_add_ncard_compl X
  rw [Nat.card_eq_fintype_card,w.N,w.west.number] at hh
  omega

theorem Twin.restricted_term (w : Twin h S X Y s k d a b) (hr : (R,t) ∈ AllCuts C) :
    traceTerm C (d+d) Xᶜ (R,t) =
      (if R ⊆ Y then traceTerm C (d+d) Set.univ (R,t) else 0) +
      if (R,t) = (Yᶜ,b) then (b : ℚ) • uword C (labels (Xᶜ ∩ Yᶜ)) else 0 := by
  have hl := w.west.large
  have hd := w.west.pos
  have hn : ¬ Yᶜ ⊆ Y := by
    obtain ⟨x,hx⟩ := h.all_nonempty (AllCuts.compl w.east.child)
    exact fun he => hx (he hx)
  by_cases he : (R,t) = (Yᶜ,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp [traceTerm,w.lateral_size,hn]
  rw [if_neg he,add_zero]
  by_cases hy : R ⊆ Y
  · have hc : R ⊆ Xᶜ := fun _ hx h' => Set.disjoint_left.mp w.separate h' (hy hx)
    simp [hy,traceTerm,Set.inter_eq_self_of_subset_right hc]
  rw [if_neg hy]
  unfold traceTerm
  apply if_neg
  change (Xᶜ ∩ R).ncard ≠ d+d
  intro hn'
  rcases (h.all_compatible w.west.child hr).cases with hx|hx|hx|hx
  · have hh : Xᶜ ∩ R = ∅ := by grind
    rw [hh,Set.ncard_empty] at hn';omega
  · rw [Set.inter_eq_self_of_subset_right hx] at hn'
    rcases w.west.split hr (by rw [hn']; omega) with h'|h'
    · have hb := w.west.below hr h' (by omega) (by omega)
      obtain ⟨x,hh⟩ := h.all_nonempty hr
      exact hx hh (hb hh)
    · exact hy (w.east.below hr h' (by omega) (by omega))
  · have hh : Xᶜ ⊆ R := fun _ ha => by_contra fun hb => ha (hx hb)
    rw [Set.inter_eq_self_of_subset_left hh,w.complement_size] at hn';omega
  · have hh := Set.ncard_sdiff_add_ncard_of_subset hx
    have hz : Xᶜ \ Rᶜ = Xᶜ ∩ R := by ext;simp
    rw [hz,hn',w.complement_size] at hh
    have hp : (Rᶜ,t) ∈ OMA.S_evans_lanoue_tree_from_random_subtree_lengths.slices h k := mem_slices.mpr ⟨AllCuts.compl hr,by dsimp;omega⟩
    rw [w.slices,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with hp|hp
    · obtain ⟨x,hx'⟩ := h.all_nonempty w.west.child
      exact hx (by rw [(Prod.mk.inj hp).1]; exact hx') hx'
    · exact he (Prod.ext (by rw [← (Prod.mk.inj hp).1,compl_compl]) (Prod.mk.inj hp).2)

theorem Twin.both (w : Twin h S X Y s k d a b) :
    traces h (d+d) Xᶜ + traces h (d+d) Yᶜ =
      traces h (d+d) Set.univ + ((a : ℚ)+b) • uword C (labels (Xᶜ ∩ Yᶜ)) := by
  let J := uword C (labels (Xᶜ ∩ Yᶜ))
  have ha : ∑ p ∈ h.all_finite.toFinset, (if p = (Xᶜ,a) then (a : ℚ) • J else 0) =
      (a : ℚ) • J := by simp [AllCuts.compl w.west.child]
  have hb : ∑ p ∈ h.all_finite.toFinset, (if p = (Yᶜ,b) then (b : ℚ) • J else 0) =
      (b : ℚ) • J := by simp [AllCuts.compl w.east.child]
  rw [add_smul,← ha,← hb,traces,traces,traces,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨R,t⟩ ht
  have hr : (R,t) ∈ AllCuts C := h.all_finite.mem_toFinset.mp ht
  rw [w.restricted_term hr,w.flip.restricted_term hr,Set.inter_comm Yᶜ Xᶜ,
    add_add_add_comm,add_comm (if (R,t) = (Yᶜ,b) then _ else _)]
  congr 1
  have hn : ¬ (R ⊆ X ∧ R ⊆ Y) := by
    obtain ⟨x,hx⟩ := h.all_nonempty hr
    exact fun hh => Set.disjoint_left.mp w.separate (hh.1 hx) (hh.2 hx)
  by_cases he : R.ncard = d+d
  · have hd := w.west.pos
    have hl := w.west.large
    have hh : R ⊆ X ∨ R ⊆ Y := by
      rcases w.west.split hr (by omega) with hh|hh
      · exact Or.inl (w.west.below hr hh (by omega) (by omega))
      · exact Or.inr (w.east.below hr hh (by omega) (by omega))
    rcases hh with hh|hh
    · simp [hh,show ¬R ⊆ Y from fun hh' => hn ⟨hh,hh'⟩]
    · simp [hh,show ¬R ⊆ X from fun hh' => hn ⟨hh',hh⟩]
  · simp [traceTerm,he]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S X Y R P T Q : Set α} {k d s a b t n : ℕ}
    {h : ValidCuts o C} {g : ValidCuts r D}

omit [DecidableEq α] in
theorem weighted_traces_eq (h : ValidCuts o C) (F : Set α × ℕ → W) :
    ∑ p ∈ h.all_finite.toFinset, F p =
      ∑ p ∈ h.all_finite.toFinset, F (p.1ᶜ,p.2) := by
  symm
  refine Finset.sum_bij (fun p _ => (p.1ᶜ,p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; exact h.all_finite.mem_toFinset.mpr (AllCuts.compl (h.all_finite.mem_toFinset.mp hp))
  · intro p hp q hq hh
    exact Prod.ext (compl_inj_iff.mp (Prod.mk.inj hh).1) (Prod.mk.inj hh).2
  · intro p hp
    exact ⟨(p.1ᶜ,p.2),h.all_finite.mem_toFinset.mpr (AllCuts.compl (h.all_finite.mem_toFinset.mp hp)),
      by simp⟩

omit [DecidableEq α] in
theorem split_count (P R : Set α) : (P ∩ R).ncard + (P ∩ Rᶜ).ncard = P.ncard := by
  rw [← Set.ncard_union_eq,← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ]
  exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2

theorem resplit (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C)
    (ha : (P ∩ S).ncard = d) (hb : (P ∩ Sᶜ).ncard = d) :
    ∃ c : ℚ, 0 < c ∧ traces h d P + traces h d P =
      c • (uword C (labels (P ∩ S)) + uword C (labels (P ∩ Sᶜ))) := by
  refine ⟨∑ p ∈ h.all_finite.toFinset, if (P ∩ p.1).ncard = d then (p.2 : ℚ) else 0,?_,?_⟩
  · apply Finset.sum_pos'
    · intro p hp; split <;> positivity
    · refine ⟨(S,s),h.all_finite.mem_toFinset.mpr hs,?_⟩
      simp [ha,h.all_positive hs]
  unfold traces
  conv_lhs => rhs; rw [weighted_traces_eq h]
  rw [← Finset.sum_add_distrib,Finset.sum_smul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨R,t⟩ hr
  have hp := split_count P S
  rw [ha,hb] at hp
  have hc := (split_count P R).trans hp.symm
  by_cases hn : (P ∩ R).ncard = d
  · have hn' : (P ∩ Rᶜ).ncard = d := by omega
    simp only [traceTerm,hn,hn',if_true,← smul_add]
    have aux (R T : Set α) (hh : R ⊆ T) (hr : (P ∩ R).ncard = d) (ht : (P ∩ T).ncard = d) :
        P ∩ R = P ∩ T ∧ P ∩ Rᶜ = P ∩ Tᶜ := by
      have he := Set.eq_of_subset_of_ncard_le (Set.inter_subset_inter_right P hh) (ht.trans hr.symm).le
      exact ⟨he,Set.ext fun x => ⟨fun hx => ⟨hx.1,fun ht => hx.2 ((show x ∈ P ∩ R by rw [he]; exact ⟨hx.1,ht⟩).2)⟩,fun hx => ⟨hx.1,fun ht => hx.2 ((show x ∈ P ∩ T by rw [← he]; exact ⟨hx.1,ht⟩).2)⟩⟩⟩
    have ht : (R,t) ∈ AllCuts C := h.all_finite.mem_toFinset.mp hr
    rcases (h.all_compatible hs ht).cases with hx|hx|hx|hx
    · rw [(aux R S hx hn ha).1,(aux R S hx hn ha).2]
    · rw [(aux R Sᶜ hx hn hb).1,(aux R Sᶜ hx hn hb).2,compl_compl,add_comm]
    · have hh := aux Rᶜ S hx hn' ha
      rw [compl_compl] at hh
      rw [hh.1,hh.2,add_comm]
    · have hh := aux Rᶜ Sᶜ hx hn' hb
      simp only [compl_compl] at hh
      rw [hh.1,hh.2]
  · have hn' : (P ∩ Rᶜ).ncard ≠ d := by omega
    simp [traceTerm,hn,hn']

theorem traces_eq (h : ValidCuts o C) (g : ValidCuts r D) (hk : 0 < k) (hn : 0 < n)
    (hp : k+n = P.ncard) (hq : k+n = Q.ncard)
    (ho : uword C (labels P) = uword D (labels Q)) : traces h k P = traces g k Q := by
  have hh := congrArg (EvansWord.terminal (stemTest (n-1))) ho
  rw [terminal_traces h hk hn hp,terminal_traces g hk hn hq] at hh
  exact smul_right_injective _ (by positivity : (n.factorial : ℚ) ≠ 0) hh

theorem resplit_eq (h : ValidCuts o C) (g : ValidCuts r D) (hd : 0 < d)
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (ha : (P ∩ S).ncard = d) (hb : (P ∩ Sᶜ).ncard = d)
    (hc : (Q ∩ T).ncard = d) (he : (Q ∩ Tᶜ).ncard = d)
    (ho : uword C (labels P) = uword D (labels Q)) :
    uword C (labels (P ∩ S)) + uword C (labels (P ∩ Sᶜ)) =
      uword D (labels (Q ∩ T)) + uword D (labels (Q ∩ Tᶜ)) := by
  obtain ⟨x,hx,hx'⟩ := resplit h hs ha hb
  obtain ⟨y,hy,hy'⟩ := resplit g ht hc he
  have hp := split_count P S
  have hq := split_count Q T
  rw [ha,hb] at hp
  rw [hc,he] at hq
  rw [traces_eq h g hd hd hp hq ho,hy'] at hx'
  have hz := congrArg mass hx'
  simp only [map_smul,map_add,uword,mass_hist,smul_eq_mul] at hz
  rw [show y = x by linarith] at hx'
  exact smul_right_injective _ hx.ne' hx'.symm

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Two successive deletions and the surviving lateral forests -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S X Y T P Q : Set α} {k d s a b : ℕ}
    {h : ValidCuts o C} {g : ValidCuts r D}

theorem Twin.direct (w : Twin h S X Y s k d a b) :
    traces h k Set.univ =
      (a : ℚ) • uword C (labels X) + (b : ℚ) • uword C (labels Y) := by
  trans ∑ p ∈ OMA.S_evans_lanoue_tree_from_random_subtree_lengths.slices h k,
    (p.2 : ℚ) • uword C (labels p.1)
  · simp only [traces,traceTerm,Set.univ_inter,
      OMA.S_evans_lanoue_tree_from_random_subtree_lengths.slices,Finset.sum_filter]
  rw [w.slices,Finset.sum_insert (by simp [w.distinct]),Finset.sum_singleton]

theorem Twin.back (w : Twin h S X Y s k d a b) :
    traces h (d+d+k) Set.univ =
      (a : ℚ) • uword C (labels Xᶜ) + (b : ℚ) • uword C (labels Yᶜ) := by
  trans ∑ p ∈ OMA.S_evans_lanoue_tree_from_random_subtree_lengths.slices h k,
    (p.2 : ℚ) • uword C (labels p.1ᶜ)
  · rw [traces,weighted_traces_eq h,
      OMA.S_evans_lanoue_tree_from_random_subtree_lengths.slices,Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hh := Set.ncard_add_ncard_compl p.1
    rw [Nat.card_eq_fintype_card,w.N] at hh
    have he : p.1ᶜ.ncard = d+d+k ↔ p.1.ncard = k := by omega
    simp [traceTerm,he]
  rw [w.slices,Finset.sum_insert (by simp [w.distinct]),Finset.sum_singleton]

theorem Twin.obs (w : Twin h S X Y s k d a b) (v : Twin g T P Q s k d a b)
    (ho : uword C Finset.univ = uword D Finset.univ) :
    (a : ℚ) • uword C (labels X) + (b : ℚ) • uword C (labels Y) =
      (a : ℚ) • uword D (labels P) + (b : ℚ) • uword D (labels Q) ∧
    (a : ℚ) • uword C (labels Xᶜ) + (b : ℚ) • uword C (labels Yᶜ) =
      (a : ℚ) • uword D (labels Pᶜ) + (b : ℚ) • uword D (labels Qᶜ) := by
  have hd := w.west.pos
  have hk : 0 < k := hd.trans w.west.large
  have hu : (Set.univ : Set α).ncard = (k+d)+(k+d) := by simpa using w.N
  have he : labels (Set.univ : Set α) = Finset.univ := by ext;simp
  rw [← he] at ho
  rw [← w.direct,← v.direct,← w.back,← v.back]
  exact ⟨traces_eq h g hk (show 0 < d+d+k by omega) (by omega) (by omega) ho,
    traces_eq h g (by omega) hk (by omega) (by omega) ho⟩

theorem Twin.joint (w : Twin h S X Y s k d a a) (v : Twin g T P Q s k d a a)
    (ho : uword C Finset.univ = uword D Finset.univ) :
    uword C (labels (Xᶜ ∩ Yᶜ)) = uword D (labels (Pᶜ ∩ Qᶜ)) := by
  have hd := w.west.pos
  have hk : 0 < k := hd.trans w.west.large
  have ha := h.all_positive w.west.child
  have hu : (Set.univ : Set α).ncard = (k+d)+(k+d) := by simpa using w.N
  have he := (w.obs v ho).2
  rw [← smul_add,← smul_add] at he
  have hf := smul_right_injective _ (by positivity : (a : ℚ) ≠ 0) he
  have hh := congrArg (EvansWord.terminal (stemTest (k-1))) hf
  rw [map_add,map_add,terminal_traces h (by omega) hk w.complement_size.symm,
    terminal_traces h (by omega) hk w.flip.complement_size.symm,
    terminal_traces g (by omega) hk v.complement_size.symm,
    terminal_traces g (by omega) hk v.flip.complement_size.symm,← smul_add,← smul_add,
    w.both,v.both] at hh
  have hh' := smul_right_injective _ (by positivity : (k.factorial : ℚ) ≠ 0) hh
  have h1 : labels (Set.univ : Set α) = Finset.univ := by ext;simp
  rw [← h1] at ho
  rw [traces_eq h g (show 0 < d+d by omega) (show 0 < k+k by omega) (by omega) (by omega) ho] at hh'
  exact smul_right_injective _ (by positivity : (a : ℚ)+a ≠ 0) (add_left_cancel hh')

omit [DecidableEq α] in
theorem Twin.inter (w : Twin h S X Y s k d a b) : (Xᶜ ∩ Yᶜ) ∩ S = S \ X := by
  have he := w.east.cover
  grind

omit [DecidableEq α] in
theorem Twin.inter' (w : Twin h S X Y s k d a b) : (Xᶜ ∩ Yᶜ) ∩ Sᶜ = Sᶜ \ Y := by
  rw [Set.inter_comm Xᶜ Yᶜ]; exact w.flip.inter

theorem Twin.joint_sum (w : Twin h S X Y s k d a a) (v : Twin g T P Q s k d a a)
    (ho : uword C Finset.univ = uword D Finset.univ) :
    uword C (labels (S \ X)) + uword C (labels (Sᶜ \ Y)) =
      uword D (labels (T \ P)) + uword D (labels (Tᶜ \ Q)) := by
  rw [← w.inter,← w.inter',← v.inter,← v.inter']
  exact resplit_eq h g w.west.pos w.west.cut v.west.cut (by rw [w.inter,w.west.rest])
    (by rw [w.inter',w.east.rest]) (by rw [v.inter,v.west.rest]) (by rw [v.inter',v.east.rest])
    (w.joint v ho)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S T : Set α} {m s : ℕ}

noncomputable def edgePoly (C : Set (Set α × ℕ)) (S P : Set α) : B :=
  moment (hist (labels (P ∩ S)) (fun A => plantedSpan (AllCuts C) S A))

theorem edge_subset_eq (h : ValidCuts o C) (S P : Set α) :
    edgePoly C S P = subsetPoly (labels (P ∩ S)) (fun A => plantedSpan (AllCuts C) S A) :=
  moment_hist_subsetPoly _ _ (fun _ _ hs =>
    plantedSpan_mono h.all_finite S (Finset.coe_subset.mpr hs)) (by simp)

theorem edge_full (S P : Set α) (hp : S ⊆ P) : edgePoly C S P = plantedPoly C S := by
  rw [edgePoly,Set.inter_eq_self_of_subset_right hp];rfl

theorem edge_subset (h : ValidCuts o C) (S P : Set α) :
    edgePoly C S P * edgePoly C Sᶜ P = subsetPoly (labels P)
      (fun A => plantedSpan (AllCuts C) S A + plantedSpan (AllCuts C) Sᶜ A) := by
  have hd : Disjoint (labels (P ∩ S)) (labels (P ∩ Sᶜ)) := by
    rw [Finset.disjoint_left]; simp; tauto
  have he : labels P = labels (P ∩ S) ∪ labels (P ∩ Sᶜ) := by ext; simp; tauto
  let f := fun A : Finset α => plantedSpan (AllCuts C) S A + plantedSpan (AllCuts C) Sᶜ A
  have hm : Monotone f := fun _ _ hst => Nat.add_le_add
    (plantedSpan_mono h.all_finite _ (Finset.coe_subset.mpr hst))
    (plantedSpan_mono h.all_finite _ (Finset.coe_subset.mpr hst))
  rw [edgePoly,edgePoly,← moment_sh,he,
    ← moment_hist_subsetPoly _ f hm (by simp [f])]
  congr 1
  symm
  apply hist_union hd
  intro A ha B hb
  apply congrArg₂ Nat.add <;> apply plantedSpan_congr <;> intro x hx <;>
    simp only [Finset.mem_coe,Finset.mem_union]
  · exact or_iff_left (fun hh => (mem_labels.mp (hb hh)).2 hx)
  · exact or_iff_right (fun hh => hx (mem_labels.mp (ha hh)).2)

theorem edge_crossing (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) (P : Set α) :
    (edgePoly C S P - 1) * (edgePoly C Sᶜ P - 1) =
      Polynomial.C ((1-X : K)^s) *
        (unrootedPoly C P - unrootedPoly C (P ∩ S) - unrootedPoly C (P ∩ Sᶜ) + 1) := by
  rw [sub_one_mul,mul_sub_one,edge_subset h S P]
  simp only [unrootedPoly_eq h,edge_subset_eq h,subsetPoly_univ]
  let z : Finset α → B := fun A => if A = ∅ then 1 else 0
  have hz : (1:B) = ∑ A ∈ (Finset.univ : Finset α).powerset, z A := by simp [z]
  conv_lhs => rhs; rhs; rw [hz]
  conv_rhs => rhs; rhs; rw [hz]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro A _
  by_cases ha : A = ∅
  · subst A; simp [z,pointTerm,cutSpan_nil]
  have hh : z A = 0 := if_neg ha
  have hn : (A : Set α).Nonempty := Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr ha)
  have he (T : Set α) (ht : (A : Set α) ⊆ T) :
      ¬ (A : Set α) ⊆ Tᶜ ∧ plantedSpan (AllCuts C) Tᶜ A = 0 := by
    obtain ⟨x,hx⟩ := hn
    refine ⟨fun ht' => ht' hx (ht hx),?_⟩
    rw [plantedSpan_congr (AllCuts C) Tᶜ A ∅ (fun x hx => iff_of_false (fun ha => hx (ht ha)) id)]
    simp
  simp only [hh,Set.subset_inter_iff]
  by_cases hp : (A : Set α) ⊆ P
  case neg => simp [hp]
  simp only [hp,true_and,if_true]
  
  by_cases ht : (A : Set α) ⊆ S
  · simp [ht,(he S ht).1,(he S ht).2]
  by_cases ht' : (A : Set α) ⊆ Sᶜ
  · have he' := (he Sᶜ ht').2
    rw [compl_compl] at he'
    simp [ht,ht',he']
  have hb : HitsBoth (A : Set α) S := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp ht
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp ht'
    exact ⟨⟨y,hy,not_not.mp hy'⟩,⟨x,hx,hx'⟩⟩
  simp [ht,ht',span_glue h hs hb,pointTerm,pow_add,mul_assoc]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o : α}
    {C : Set (Set α × ℕ)} {S R P : Set α} {k d s a : ℕ}
    {h : ValidCuts o C}

structure Forked (h : ValidCuts o C) (S R : Set α) (s a : ℕ) : Prop where
  upper : (S,s) ∈ AllCuts C
  lower : (R,a) ∈ AllCuts C
  sub : R ⊂ S
  close : ∀ p ∈ AllCuts C, R ⊂ p.1 → p.1 ⊂ S → False

omit [DecidableEq α] in
theorem Wing.fork (w : Wing h S R s k d a) : Forked h S R s a := by
  refine ⟨w.cut,w.child,Set.ssubset_iff_subset_ne.mpr ⟨w.cover,?_⟩,?_⟩
  · intro he
    have hh := w.number
    rw [he,w.size] at hh
    have := w.pos;omega
  · intro p hp h1 h2
    have hc := w.gap p hp ((Set.ncard_lt_ncard h2).trans_eq w.size)
    have he := w.number.symm.trans_lt (Set.ncard_lt_ncard h1)
    omega

omit [DecidableEq α] in
theorem Forked.turn (w : Forked h S R s a) : Forked h Rᶜ Sᶜ a s := by
  have compl_lt_compl {A B : Set α} (hh : A ⊂ B) : Bᶜ ⊂ Aᶜ := by
    exact Set.ssubset_iff_subset_ne.mpr ⟨Set.compl_subset_compl.mpr hh.1,fun he => hh.2 (compl_inj_iff.mp he).le⟩
  refine ⟨AllCuts.compl w.lower,AllCuts.compl w.upper,compl_lt_compl w.sub,?_⟩
  intro p hp h1 h2
  apply w.close (p.1ᶜ,p.2) (AllCuts.compl hp)
  · simpa using compl_lt_compl h2
  · simpa using compl_lt_compl h1

theorem Forked.top (w : Forked h S R s a) :
    Top (sideFamily h S) (labels S) s (R,a) := by
  rw [EvansWord.Top,coe_labels]
  refine ⟨mem_sideFamily.mpr ⟨w.lower,w.sub.1⟩,w.sub,?_⟩
  intro p hp hh
  obtain ⟨hp,hs⟩ := mem_sideFamily.mp hp
  apply h.unique_weight hp w.upper
  exact Set.Subset.antisymm hs (by_contra fun hn => w.close _ hp hh ⟨hs,hn⟩)

theorem off_side (h : ValidCuts o C) (S R : Set α) :
    off (sideFamily h S) R = sideFamily h (S \ R) := by
  ext p
  simp only [off,Finset.mem_filter,mem_sideFamily,Set.disjoint_left]
  grind

theorem outside_labels (S R : Set α) : outside (labels S) R = labels (S \ R) := by
  ext;simp [outside]

theorem others_side (h : ValidCuts o C) (S R : Set α) (a : ℕ) :
    others (sideFamily h S) (labels S) (R,a) = plantedHist C (S \ R) := by
  rw [others,off_side,outside_labels,sideFamily_hist]

noncomputable def coefY (s : ℕ) : B := Polynomial.C ((1-X : K)^s)

theorem coefY_ne (s : ℕ) : coefY s ≠ 0 := by
  have hn : (1-X : K) ≠ 0 := by intro he; have hh := congrArg (fun p : K => eval 0 p) he; simp at hh
  exact Polynomial.C_ne_zero.mpr (pow_ne_zero _ hn)

theorem Forked.side (w : Forked h S R s a) (hp : P ∩ S = S \ R) :
    edgePoly C S P - 1 = coefY s * (plantedPoly C (S \ R) - 1) := by
  have he : hist (labels (S \ R)) (cost (sideFamily h S)) =
      shift s (plantedHist C (S \ R)) := by
    rw [← sideFamily_hist h,← off_side h]
    apply hist_shift (cost_empty _) (cost_empty _)
    intro A ha hn
    exact (sideFamily_rooted h w.upper).top_cost w.top _ (by rwa [outside_labels]) hn
  rw [edgePoly,hp,← funext (sideFamily_cost h S),he,moment_shift]
  simp [plantedHist,mass_hist,coefY,plantedPoly]

theorem Forked.unrooted (w : Forked h S R s a) :
    unrootedPoly C S - unrootedPoly C R - unrootedPoly C (S \ R) + 1 =
      (plantedPoly C R - 1) * (plantedPoly C (S \ R) - 1) := by
  have hh : S ∩ Rᶜ = Rᶜ \ Sᶜ := by ext;simp [and_comm]
  have ht := w.turn.side hh
  rw [← hh,← Set.sdiff_eq] at ht
  have he := edge_crossing h w.lower S
  rw [edge_full R S w.sub.1,ht,Set.inter_eq_self_of_subset_right w.sub.1,← Set.sdiff_eq] at he
  apply mul_left_cancel₀ (coefY_ne a)
  rw [mul_left_comm] at he
  exact he.symm

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o : α}
    {C : Set (Set α × ℕ)} {S X Y A : Set α} {k d s a b : ℕ}
    {h : ValidCuts o C}

omit [DecidableEq α] in
theorem Wing.partition (w : Wing h S X s k d a) (ha : A ⊆ S) (hn : A.Nonempty) :
    plantedSpan (AllCuts C) S A = plantedSpan (AllCuts C) X A +
      plantedSpan (AllCuts C) (S \ X) A + s := by
  let Y := fun i : Bool => if i then X else S \ X
  have hsmall : ∀ i, Y i ⊂ S := by
    rintro (_|_)
    · obtain ⟨x,hx⟩ := h.all_nonempty w.child
      exact ⟨Set.sdiff_subset, fun h' => (h' (w.cover hx)).2 hx⟩
    · exact w.fork.sub
  have hd : Pairwise (Function.onFun Disjoint Y) := by
    rintro (_|_) (_|_) he <;> simp_all [Function.onFun,Y,Set.disjoint_left]
  have hb : ∀ U t, (U,t) ∈ AllCuts C → U ⊂ S → ∃ i, U ⊆ Y i := by
    intro U t hu hU
    rcases w.maximal hu hU with hx|hx
    · exact ⟨true,hx⟩
    · exact ⟨false,hx⟩
  simpa [Y,Fintype.sum_bool,add_comm] using plantedSpan_partition h w.cut Y hsmall hd hb ha hn

theorem Wing.plant (w : Wing h S X s k d a) :
    plantedHist C S = shift s (sh (plantedHist C X) (plantedHist C (S \ X))) := by
  let f := fun A : Finset α => plantedSpan (AllCuts C) X A + plantedSpan (AllCuts C) (S \ X) A
  trans shift s (hist (labels S) f)
  · exact hist_shift (by simp) (by simp [f]) (fun T ht hn =>
      w.partition (fun _ hx => mem_labels.mp (ht hx)) hn)
  congr 1
  have he : labels S = labels X ∪ labels (S \ X) := by rw [← labels_union,Set.union_sdiff_cancel w.cover]
  rw [he,plantedHist,plantedHist]
  apply hist_union (by rw [← Finset.disjoint_coe,coe_labels,coe_labels];exact Set.disjoint_sdiff_right)
  intro A ha B hb
  apply congrArg₂ Nat.add <;> apply plantedSpan_congr <;> intro x hx <;>
    simp only [Finset.mem_coe,Finset.mem_union]
  · exact or_iff_left (fun hh => (mem_labels.mp (hb hh)).2 hx)
  · exact or_iff_right (fun hh => hx.2 (mem_labels.mp (ha hh)))

theorem Wing.poly (w : Wing h S X s k d a) :
    plantedPoly C S - 1 = coefY s * (plantedPoly C X * plantedPoly C (S \ X) - 1) := by
  have hm := congrArg mass w.plant
  rw [mass_shift] at hm
  have hh : mass (plantedHist C S) = 1 := mass_hist ..
  rw [hh] at hm
  rw [plantedPoly,w.plant,moment_shift,moment_sh,← hm]
  simp [plantedHist,plantedPoly,coefY]

theorem Twin.V (w : Twin h S X Y s k d a b) :
    unrootedPoly C Yᶜ - unrootedPoly C S - unrootedPoly C (Sᶜ \ Y) + 1 =
      coefY s * (plantedPoly C X * plantedPoly C (S \ X) - 1) *
        (plantedPoly C (Sᶜ \ Y) - 1) := by
  have hh : Yᶜ ∩ Sᶜ = Sᶜ \ Y := by ext;simp [and_comm]
  have hn : S ⊆ Yᶜ := fun _ hx hy => w.east.cover hy hx
  have he := edge_crossing h w.west.cut Yᶜ
  rw [edge_full S Yᶜ hn,w.west.poly,w.east.fork.side hh,hh,
    Set.inter_eq_self_of_subset_right hn,← mul_assoc,mul_comm _ (coefY s)] at he
  apply mul_left_cancel₀ (coefY_ne s)
  rw [mul_assoc] at he
  exact he.symm

theorem Twin.J (w : Twin h S X Y s k d a b) :
    unrootedPoly C (Xᶜ ∩ Yᶜ) - unrootedPoly C (S \ X) - unrootedPoly C (Sᶜ \ Y) + 1 =
      coefY s * (plantedPoly C (S \ X) - 1) * (plantedPoly C (Sᶜ \ Y) - 1) := by
  have he := edge_crossing h w.west.cut (Xᶜ ∩ Yᶜ)
  rw [w.west.fork.side w.inter,w.east.fork.side w.inter',w.inter,w.inter',
    ← mul_assoc,mul_comm _ (coefY s)] at he
  apply mul_left_cancel₀ (coefY_ne s)
  rw [mul_assoc] at he
  exact he.symm

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Equal heavy stems -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S R Y T P Q : Set α} {k d s a b : ℕ}
    {h : ValidCuts o C} {g : ValidCuts r D}

noncomputable def countAt : B →+* ℚ :=
  (evalRingHom 2).comp (mapRingHom (evalRingHom 0))

theorem countAt_y (s : ℕ) : countAt (coefY s) = 1 := by simp [countAt,coefY]

theorem countAt_cut (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    countAt (plantedPoly C S) = 2^S.ncard := by
  change eval 2 (Polynomial.map (evalRingHom 0) (plantedPoly C S)) = _
  rw [planted_special h hs rfl];simp

theorem Wing.count (w : Wing h S R s k d a) :
    countAt (plantedPoly C (S \ R)) = 2^d := by
  have he := congrArg countAt w.poly
  rw [map_sub,map_one,map_mul,countAt_y,one_mul,map_sub,map_one,map_mul,
    countAt_cut h w.cut,countAt_cut h w.child,w.size,w.number,pow_add] at he
  exact mul_left_cancel₀ (by positivity : (2 : ℚ)^k ≠ 0) (sub_left_inj.mp he.symm)

theorem Wing.count_gt (w : Wing h S R s k d a) :
    1 < countAt (plantedPoly C (S \ R)) := by
  rw [w.count]; exact one_lt_pow₀ (by norm_num) w.pos.ne'

noncomputable def body (C : Set (Set α × ℕ)) (S R Y : Set α) : B :=
  plantedPoly C R * plantedPoly C (S \ R) + plantedPoly C Y * plantedPoly C (Sᶜ \ Y)

theorem Twin.conclude (w : Twin h S R Y s k d a b) (v : Twin g T P Q s k d a b)
    (u : Bisect h g S T (k+d) s) (he : body C S R Y = body D T P Q) :
    SameCuts C D := by
  apply u.by_sum
  unfold body at he
  linear_combination w.west.poly + w.east.poly - v.west.poly - v.east.poly + coefY s * he

theorem Twin.swapV (w : Twin h S R Y s k d a b) :
    unrootedPoly C Rᶜ - unrootedPoly C Sᶜ - unrootedPoly C (S \ R) + 1 =
      coefY s * (plantedPoly C Y * plantedPoly C (Sᶜ \ Y) - 1) *
        (plantedPoly C (S \ R) - 1) := by
  simpa only [compl_compl] using w.flip.V

theorem Twin.equal (w : Twin h S R Y s k d a a) (v : Twin g T P Q s k d a a)
    (u : Bisect h g S T (k+d) s)
    (hs : plantedPoly C (S \ R) + plantedPoly C (Sᶜ \ Y) =
      plantedPoly D (T \ P) + plantedPoly D (Tᶜ \ Q)) : SameCuts C D := by
  have hu : unrootedPoly C S + unrootedPoly C Sᶜ =
      unrootedPoly D T + unrootedPoly D Tᶜ := by
    simp only [unrootedPoly,← map_add,u.sum]
  have hr : unrootedPoly C (S \ R) + unrootedPoly C (Sᶜ \ Y) =
      unrootedPoly D (T \ P) + unrootedPoly D (Tᶜ \ Q) := by
    simp only [unrootedPoly,← map_add,w.joint_sum v u.obs]
  have hj : unrootedPoly C (Rᶜ ∩ Yᶜ) = unrootedPoly D (Pᶜ ∩ Qᶜ) :=
    congrArg moment (w.joint v u.obs)
  have hg : plantedPoly C (S \ R) * plantedPoly C (Sᶜ \ Y) =
      plantedPoly D (T \ P) * plantedPoly D (Tᶜ \ Q) := by
    apply mul_left_cancel₀ (coefY_ne s)
    linear_combination hj - hr - w.J + v.J + coefY s * hs
  obtain ⟨hx,hv⟩ := w.obs v u.obs
  rw [← smul_add,← smul_add] at hx hv
  have hp := h.all_positive w.west.child
  have hh : Function.Injective ((a : ℚ) • · : W → W) := smul_right_injective _ (by positivity : (a : ℚ) ≠ 0)
  have hx' := congrArg moment (hh hx)
  have hv' := congrArg moment (hh hv)
  have hrw (E : Set (Set α × ℕ)) (A : Set α) : moment (uword E (labels A)) = unrootedPoly E A := rfl
  simp only [map_add,hrw] at hx' hv'
  have hf : body C S R Y - body D T P Q =
      (plantedPoly C R + plantedPoly C Y) - (plantedPoly D P + plantedPoly D Q) := by
    unfold body
    linear_combination hu - hr - hx' + hs - w.west.fork.unrooted - w.east.fork.unrooted +
      v.west.fork.unrooted + v.east.fork.unrooted
  have ht : plantedPoly C (S \ R) * plantedPoly C (Sᶜ \ Y) - 1 ≠ 0 := by
    intro hz
    have hh' := congrArg countAt (sub_eq_zero.mp hz)
    rw [map_mul,map_one] at hh'
    exact (one_lt_mul_of_lt_of_le w.west.count_gt w.east.count_gt.le).ne hh'.symm
  apply w.conclude v u
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ ht
  apply mul_left_cancel₀ (coefY_ne s)
  unfold body at hf ⊢
  linear_combination hv' - hu - hr - w.V - w.swapV + v.V + v.swapV +
    coefY s * (hs + plantedPoly C (S \ R) * plantedPoly C (Sᶜ \ Y) * hf -
      (plantedPoly D P + plantedPoly D Q) * hg)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
variable {x y u v : W} {a b : ℚ} {n m : ℕ}

theorem separate_weight (ha : a ≠ 0) (hb : b ≠ 0) (hx : Weight n x) (hy : Weight m y)
    (hu : Weight n u) (hv : Weight m v) (hn : n ≠ m) (he : a • x + b • y = a • u + b • v) :
    x = u ∧ y = v := by
  have hh : x = u := by
    ext z
    by_cases h : z.sum = n
    · have hzy : y z = 0 := by_contra (fun hne => hn (h.symm.trans (hy _ hne)))
      have hzv : v z = 0 := by_contra (fun hne => hn (h.symm.trans (hv _ hne)))
      have he' := DFunLike.congr_fun he z
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hzy,hzv,mul_zero,add_zero] at he'
      exact mul_left_cancel₀ ha he'
    · exact (show x z = 0 from by_contra (fun hne => h (hx _ hne))).trans
        (by_contra fun hne => h ((hu z) (Ne.symm hne)))
  rw [hh] at he
  exact ⟨hh,smul_right_injective _ hb (add_left_cancel he)⟩
end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S R Y T P Q : Set α} {k d s a b : ℕ}
    {h : ValidCuts o C} {g : ValidCuts r D}

noncomputable def volume (C : Set (Set α × ℕ)) (S : Set α) := plantedSpan (AllCuts C) S S

theorem volume_weight (h : ValidCuts o C) (S : Set α) :
    Weight (volume C S) (plantedHist C S) := by
  have hh := weight_hist (cost_mono (sideFamily h S)) (labels S)
  rwa [sideFamily_hist h,cost_empty,Nat.sub_zero,sideFamily_cost,coe_labels] at hh

theorem volume_same (h : ValidCuts o C) (g : ValidCuts r D)
    (he : plantedHist C S = plantedHist D T) : volume C S = volume D T := by
  have hh := volume_weight h S
  rw [he] at hh
  exact weight_unique hh (volume_weight g _) (mass_hist ..)

theorem volume_cut (h : ValidCuts o C) (hs : (S,s) ∈ AllCuts C) :
    volume C S = cutSpan C S + s :=
  weight_unique (volume_weight h _) (rooted_weight h hs) (mass_hist ..)

theorem Wing.vol (w : Wing h S R s k d a) :
    cutSpan C S = cutSpan C R + a + volume C (S \ R) := by
  have hh := w.partition Set.Subset.rfl (h.all_nonempty w.cut)
  have he (A : Set α) (ha : A ⊆ S) : plantedSpan (AllCuts C) A S = volume C A :=
    plantedSpan_congr _ A _ _ (fun _ hx => iff_of_true (ha hx) hx)
  rw [he S Set.Subset.rfl,he R w.cover,he _ Set.sdiff_subset,volume_cut h w.cut,
    volume_cut h w.child] at hh
  omega

structure Duo (h : ValidCuts o C) (g : ValidCuts r D) (S R Y T P Q : Set α) (s k d a b : ℕ) : Prop where
  w : Twin h S R Y s k d a b
  v : Twin g T P Q s k d a b
  u : Bisect h g S T (k+d) s
  no : ¬SameCuts C D
  ne : a ≠ b
  left : plantedHist C (S \ R) = plantedHist D (T \ P)
  right : plantedHist C (Sᶜ \ Y) = plantedHist D (Tᶜ \ Q)

variable (z : Duo h g S R Y T P Q s k d a b)

include z in
theorem Duo.totals :
    cutSpan C R = cutSpan D P ∧ cutSpan C Y = cutSpan D Q ∧
    cutSpan C Rᶜ = cutSpan D Pᶜ ∧ cutSpan C Yᶜ = cutSpan D Qᶜ ∧
    (cutSpan C R ≠ cutSpan C Y ∨ cutSpan C Rᶜ ≠ cutSpan C Yᶜ) := by
  have hh : cutSpan C Set.univ = cutSpan D Set.univ := by
    have he : labels (Set.univ : Set α) = Finset.univ := by ext;simp
    have hu := span_weight h Set.univ
    have hv := span_weight g Set.univ
    rw [he,z.u.obs] at hu
    rw [he] at hv
    exact weight_unique hu hv (mass_hist ..)
  have h1 := span_cut h z.w.west.cut
  have h2 := span_cut g z.v.west.cut
  have h3 := z.u.same_total z.no
  have h4 := z.u.rev.same_total (fun h => z.no h.symm)
  have h5 := z.w.west.vol
  have h6 := z.w.east.vol
  have h7 := z.v.west.vol
  have h8 := z.v.east.vol
  have h9 := volume_same h g z.left
  have h10 := volume_same h g z.right
  have h11 := span_cut h z.w.west.child
  have h12 := span_cut h z.w.east.child
  have h13 := span_cut g z.v.west.child
  have h14 := span_cut g z.v.east.child
  have h15 := z.ne
  omega

include z in
theorem Duo.separate :
    (unrootedPoly C R = unrootedPoly D P ∧ unrootedPoly C Y = unrootedPoly D Q) ∨
    (unrootedPoly C Rᶜ = unrootedPoly D Pᶜ ∧ unrootedPoly C Yᶜ = unrootedPoly D Qᶜ) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := z.totals
  have ha := h.all_positive z.w.west.child
  have hb := h.all_positive z.w.east.child
  obtain ⟨hx,hy⟩ := z.w.obs z.v z.u.obs
  rcases h5 with hn|hn
  · obtain ⟨he,hf⟩ := separate_weight (by positivity) (by positivity) (span_weight h R)
      (span_weight h Y) (by rw [h1];exact span_weight g P) (by rw [h2];exact span_weight g Q) hn hx
    exact Or.inl ⟨congrArg moment he,congrArg moment hf⟩
  · obtain ⟨he,hf⟩ := separate_weight (by positivity) (by positivity) (span_weight h Rᶜ)
      (span_weight h Yᶜ) (by rw [h3];exact span_weight g Pᶜ) (by rw [h4];exact span_weight g Qᶜ) hn hy
    exact Or.inr ⟨congrArg moment he,congrArg moment hf⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] {C : Set (Set α × ℕ)} {o : α} {h : ValidCuts o C}
    {I : Finset ↥(arms h)} {m k : ℕ} {T A R : Set α}

theorem LargestSmall.light_of_avoids (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    {s : ℕ} (hs : (R,s) ∈ AllCuts C) (ht : m < T.ncard) (ha : R ⊆ Tᶜ) : LightSide C R := by
  rcases lt_or_gt_of_ne (hm.noBalanced hl hs) with h1 | h2
  · exact ⟨⟨s,hs⟩,h1⟩
  · have hr : LightSide C Rᶜ := ⟨⟨s,AllCuts.compl hs⟩,by simpa⟩
    exact (ht.not_ge ((Set.ncard_le_ncard (Set.subset_compl_comm.mp ha)).trans (hm.bound hr))).elim

theorem LargestSmall.forest_local (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (ht : m < T.ncard) (ha : A ⊆ forestSet h I) :
    plantedSpan (AllCuts C) Tᶜ A = plantedSpan (AllCuts C) (forestSet h I \ T) A := by
  rw [plantedSpan_eq_sum h.all_finite,plantedSpan_eq_sum h.all_finite]
  apply Finset.sum_congr rfl
  rintro ⟨U,s⟩ hu
  have hh : (U ⊆ Tᶜ ∧ (U ∩ A).Nonempty) ↔ U ⊆ forestSet h I \ T ∧ (U ∩ A).Nonempty := by
    constructor
    · rintro ⟨hus,hn⟩
      obtain ⟨q,hq,hsub⟩ := arm_above h (hm.light_of_avoids hl (s := s)
        (h.all_finite.mem_toFinset.mp hu) ht hus)
      obtain ⟨x,hx,hx'⟩ := hn
      obtain ⟨i,hi,hxi⟩ := (mem_forestSet h I x).mp (ha hx')
      have hqi : (⟨q,hq⟩ : ↥(arms h)) = i := by
        by_contra hne
        exact Set.disjoint_left.mp (armSet_disjoint h hne) (hsub hx) hxi
      refine ⟨fun y hy => ⟨?_,hus hy⟩,x,hx,hx'⟩
      exact (mem_forestSet h I y).mpr ⟨i,hi,by rw [← hqi];exact hsub hy⟩
    · rintro ⟨hsub,hn⟩
      exact ⟨fun y hy => (hsub hy).2,hn⟩
  unfold plantedTerm
  split <;> split <;> first | rfl | exfalso;grind

variable [DecidableEq α]

theorem LargestSmall.forest_suffix (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (I : Finset ↥(arms h)) {P : Finset α} (hp : m < P.card) :
    hist (labels (forestSet h I) \ P) (fun A => cutSpan C ↑(P ∪ A)) =
      plantedHist C (forestSet h I \ (P : Set α)) := by
  have he : labels (forestSet h I \ (P : Set α)) = labels (forestSet h I) \ P := by
    ext; simp
  rw [plantedHist,he]
  apply hist_congr (k := cutSpan C P)
  intro A ha
  have hnep : (P : Set α).Nonempty := Finset.coe_nonempty.mpr
    (Finset.card_pos.mp (Nat.zero_le m |>.trans_lt hp))
  have hsub : (A : Set α) ⊆ forestSet h I := fun x hx =>
    mem_labels.mp (Finset.mem_sdiff.mp (ha hx)).1
  rw [Finset.coe_union,h.span_add hnep,hm.forest_local hl (by rwa [Set.ncard_coe_finset]) hsub]

theorem LargestSmall.forest_terminal (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (I : Finset ↥(arms h)) (hk : m < k) (he : k+m = (forestSet h I).ncard) (L : Test m) :
    EvansWord.terminal L (uword C (labels (forestSet h I))) =
      ∑ P ∈ (labels (forestSet h I)).powersetCard k,
        score L (plantedHist C (forestSet h I \ (P : Set α))) • uword C P := by
  unfold uword
  rw [terminal_hist (k := k) _ (by rwa [labels_card])]
  apply Finset.sum_congr rfl
  intro P hp
  rw [hm.forest_suffix hl I (by rwa [(Finset.mem_powersetCard.mp hp).2])]

omit [DecidableEq α] in
theorem forestSet_erase {i : ↥(arms h)} (hi : i ∈ I) :
    forestSet h I = armSet h i ∪ forestSet h (I.erase i) := by
  rw [← forestSet_insert,Finset.insert_erase hi]

omit [DecidableEq α] in
theorem forestSet_missing {i : ↥(arms h)} (hi : i ∈ I) :
    forestSet h I \ (labels (forestSet h (I.erase i)) : Set α) = armSet h i := by
  rw [coe_labels]
  have hd := forestSet_disjoint h (Finset.notMem_erase i I)
  nth_rw 1 [forestSet_erase hi]
  exact Set.union_sdiff_cancel_right hd.le_bot

omit [DecidableEq α] in
theorem forestSet_left {i : ↥(arms h)} (hi : i ∈ I) :
    forestSet h I \ armSet h i = forestSet h (I.erase i) := by
  have hd := forestSet_disjoint h (Finset.notMem_erase i I)
  nth_rw 1 [forestSet_erase hi]
  rw [Set.union_comm]
  exact Set.union_sdiff_cancel_right hd.symm.le_bot

theorem LargestSmall.forest_extract (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (I : Finset ↥(arms h)) (hk : m < k) (he : k+m = (forestSet h I).ncard) (L : Test m) :
    EvansWord.terminal L (uword C (labels (forestSet h I))) =
      ∑ i ∈ I.filter (fun i => (armSet h i).ncard = m),
        score L (plantedHist C (armSet h i)) • uword C (labels (forestSet h (I.erase i))) := by
  rw [hm.forest_terminal hl I hk he]
  symm
  refine Finset.sum_of_injOn (fun i => labels (forestSet h (I.erase i))) ?_ ?_ ?_ ?_
  · intro i hi j hj e
    have ei := forestSet_missing (Finset.mem_filter.mp hi).1
    dsimp only at e
    rw [e,forestSet_missing (Finset.mem_filter.mp hj).1] at ei
    exact Subtype.ext (h.unique_weight (mem_arms.mp i.property).1 (mem_arms.mp j.property).1 ei.symm)
  · intro i hi
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_powersetCard.mpr
    constructor
    · rw [← Finset.coe_subset,coe_labels,coe_labels,← forestSet_left hi]
      exact Set.sdiff_subset
    · rw [forestSet_erase hi,Set.ncard_union_eq (forestSet_disjoint h (Finset.notMem_erase i I)),hc] at he
      rw [labels_card]
      omega
  · intro P hp hP
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hp
    rw [← Finset.coe_subset,coe_labels] at hs
    have hm' : (forestSet h I \ (P : Set α)).ncard = m := by
      have hh := Set.ncard_sdiff_add_ncard_of_subset hs (Set.toFinite _)
      rw [Set.ncard_coe_finset,hc] at hh
      omega
    have hn : 0 < m := by
      obtain ⟨⟨S,s⟩,hS⟩ := hm.1
      obtain ⟨hS,ht⟩ := mem_slices.mp hS
      rw [← ht]
      exact (Set.ncard_pos (Set.toFinite _)).mpr (h.all_nonempty hS)
    have hn' := (Set.ncard_pos (Set.toFinite _)).mp (hm'.symm ▸ hn : 0 < (forestSet h I \ (P : Set α)).ncard)
    have hz : (forestSet h I \ (P : Set α))ᶜ.Nonempty := by
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
      exact ⟨x,fun hx' => hx'.2 hx⟩
    rw [h.kill hn' hz _ hm' L,zero_smul]
    intro s hu
    have hi : (forestSet h I \ (P : Set α),s) ∈ slices h m := mem_slices.mpr ⟨hu,hm'⟩
    rw [hm.slices_eq_arms hl] at hi
    let i : ↥(arms h) := ⟨_,(Finset.mem_filter.mp hi).1⟩
    have hi' : i ∈ I := by
      by_contra hni
      obtain ⟨x,hx⟩ := hn'
      exact Set.disjoint_left.mp (forestSet_disjoint h hni) hx hx.1
    apply hP
    refine ⟨i,Finset.mem_filter.mpr ⟨hi',hm'⟩,?_⟩
    dsimp only
    rw [← forestSet_left hi']
    change labels (forestSet h I \ (forestSet h I \ (P : Set α))) = P
    apply Finset.coe_injective
    rw [coe_labels]
    exact Set.sdiff_sdiff_cancel_left hs
  · intro i hi
    rw [forestSet_missing (Finset.mem_filter.mp hi).1]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Repeated deletion at the centroid -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical

theorem sum_pointed {ι M : Type} [DecidableEq ι] [AddCommMonoid M]
    (E : Finset ι) (p : ℕ) (f : Finset ι → M) :
    (∑ J ∈ E.powersetCard p, ∑ i ∈ E \ J, f (insert i J)) =
      (p+1) • ∑ J ∈ E.powersetCard (p+1), f J := by
  have hr : (p+1) • ∑ J ∈ E.powersetCard (p+1), f J =
      ∑ J ∈ E.powersetCard (p+1), ∑ _i ∈ J, f J := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [Finset.sum_const,(Finset.mem_powersetCard.mp hJ).2]
  rw [hr, Finset.sum_sigma' _ (fun J => E \ J), Finset.sum_sigma' _ (fun J => J)]
  refine Finset.sum_nbij' (fun x => ⟨insert x.2 x.1,x.2⟩) (fun x => ⟨x.1.erase x.2,x.2⟩)
    ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨Finset.insert_subset hx.2.1 hx.1.1,by rw [Finset.card_insert_of_notMem hx.2.2,hx.1.2]⟩,
      Finset.mem_insert_self i J⟩
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨(Finset.erase_subset _ _).trans hx.1.1,by rw [Finset.card_erase_of_mem hx.2,hx.1.2];rfl⟩,
      hx.1.1 hx.2,Finset.notMem_erase i J⟩
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_sdiff] at hx
    simp [hx.2.2]
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma] at hx
    simp [hx.2]

theorem weighted_deletions {ι : Type} [DecidableEq ι] (E : Finset ι)
    (a : ι → ℚ) (F : Finset ι → W) (D : Op) (p : ℕ)
    (h : ∀ J ⊆ E, J.card < p → D (F J) = ∑ i ∈ E \ J, a i • F (insert i J)) :
    (D ^ p) (F ∅) =
      p.factorial • ∑ J ∈ E.powersetCard p, (∏ i ∈ J, a i) • F J := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',Module.End.mul_apply,ih (fun J hs hc => h J hs (by omega)),
      map_nsmul,map_sum,Nat.factorial_succ,mul_comm, mul_smul,
      ← sum_pointed E p (fun J => (∏ i ∈ J,a i) • F J)]
    congr 1
    apply Finset.sum_congr rfl
    intro J hJ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [map_smul,h J hs (by omega),Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.prod_insert (Finset.mem_sdiff.mp hi).2,smul_smul,mul_comm]

variable {α : Type} [Fintype α] {C : Set (Set α × ℕ)} {o : α} {h : ValidCuts o C}
    {I J : Finset ↥(arms h)} {m : ℕ}

noncomputable def bigArms (h : ValidCuts o C) (I : Finset ↥(arms h)) (m : ℕ) :=
  I.filter (fun i => (armSet h i).ncard = m)

theorem forestSet_sdiff_card (hj : J ⊆ bigArms h I m) :
    (forestSet h (I \ J)).ncard + J.card * m = (forestSet h I).ncard := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    obtain ⟨hi',hj'⟩ := Finset.insert_subset_iff.mp hj
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi'
    have ht := ih hj'
    rw [forestSet_erase (Finset.mem_sdiff.mpr ⟨h1,hi⟩),
      Set.ncard_union_eq (forestSet_disjoint h (Finset.notMem_erase i (I \ J))),h2] at ht
    rw [Finset.card_insert_of_notMem hi,Finset.sdiff_insert,Nat.succ_mul]
    omega

variable [DecidableEq α]

theorem LargestSmall.repeated (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (I : Finset ↥(arms h)) (p : ℕ) (hp : (p+1)*m < (forestSet h I).ncard) (L : Test m) :
    (EvansWord.terminal L ^ p) (uword C (labels (forestSet h I))) =
      p.factorial • ∑ J ∈ (bigArms h I m).powersetCard p,
        (∏ i ∈ J, score L (plantedHist C (armSet h i))) •
          uword C (labels (forestSet h (I \ J))) := by
  let F := fun J => uword C (labels (forestSet h (I \ J)))
  have he : uword C (labels (forestSet h I)) = F ∅ := by simp [F]
  rw [he]
  apply weighted_deletions _ (fun i => score L (plantedHist C (armSet h i))) F
  intro J hj hjp
  have hh := forestSet_sdiff_card hj
  have hk : 2*m < (forestSet h (I \ J)).ncard := by
    have := Nat.mul_le_mul_right m (show J.card+2 ≤ p+1 by omega)
    rw [Nat.add_mul] at this
    omega
  have hsub : (bigArms h I m) \ J = (I \ J).filter (fun i => (armSet h i).ncard = m) := by
    ext i
    simp [bigArms]
    tauto
  unfold F
  rw [hm.forest_extract hl (I \ J) (k := (forestSet h (I \ J)).ncard - m) (by omega)
    (by omega),hsub]
  simp only [Finset.sdiff_insert]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o p : α}
    {h : ValidCuts o C} {k : ValidCuts p D} {m : ℕ}

omit [DecidableEq α] in
theorem forestSet_univ (h : ValidCuts o C) (hn : NoBalanced C) :
    forestSet h Finset.univ = Set.univ := by
  simpa [forestSet] using armSet_cover h hn

noncomputable def maximalArms (h : ValidCuts o C) (m : ℕ) := bigArms h Finset.univ m

noncomputable def stemElementary (h : ValidCuts o C) (m j : ℕ) : ℚ :=
  ∑ J ∈ (maximalArms h m).powersetCard j, ∏ i ∈ J, (i.val.2 : ℚ)

theorem LargestSmall.repeat_full (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (j : ℕ) (hj : (j+1)*m < Fintype.card α) (L : Test m) :
    (EvansWord.terminal L ^ j) (uword C Finset.univ) =
      j.factorial • ∑ J ∈ (maximalArms h m).powersetCard j,
        (∏ i ∈ J, score L (plantedHist C (armSet h i))) •
          uword C (labels (forestSet h Jᶜ)) := by
  have he := forestSet_univ h (hm.noBalanced hl)
  have hs := hm.repeated hl Finset.univ j (by rwa [he,Set.ncard_univ,Nat.card_eq_fintype_card]) L
  rw [he,show labels (Set.univ : Set α) = Finset.univ by ext; simp] at hs
  simpa only [Finset.compl_eq_univ_sdiff,maximalArms] using hs

theorem LargestSmall.repeat_mass (hm : LargestSmall h (m+1)) (hl : 2*(m+1) < Fintype.card α)
    (j : ℕ) (hj : (j+1)*(m+1) < Fintype.card α) :
    mass ((EvansWord.terminal (stemTest m) ^ j) (uword C Finset.univ)) =
      (j.factorial : ℚ) * (stemElementary h (m+1) j * (↑(m+1).factorial)^j) := by
  rw [hm.repeat_full hl j hj,map_nsmul,nsmul_eq_mul,map_sum,stemElementary,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
  rw [map_smul,smul_eq_mul,uword,mass_hist,mul_one]
  have he : ∏ i ∈ J, score (stemTest m) (plantedHist C (armSet h i)) =
      ∏ i ∈ J, (i.val.2 * ((m+1).factorial : ℚ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact h.stem_score (mem_arms.mp i.property).1 (Finset.mem_filter.mp (hs hi)).2
  rw [he,Finset.prod_mul_distrib,Finset.prod_const,hc]

theorem stemElementary_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (j : ℕ) (hj : (j+1)*m < Fintype.card α) :
    stemElementary h m j = stemElementary k m j := by
  obtain ⟨⟨S,s⟩,hs⟩ := hm.1
  obtain ⟨hs,hc⟩ := mem_slices.mp hs
  have hp : 0 < m := by
    rw [← hc]
    exact (Set.ncard_pos (Set.toFinite _)).mpr (h.all_nonempty hs)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have e := hm.repeat_mass hl j hj
  rw [hu,hn.repeat_mass hl j hj] at e
  exact (mul_right_cancel₀ (by positivity) (mul_left_cancel₀ (by positivity) e)).symm

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open scoped Classical
variable {α ι : Type} [DecidableEq α] {S U A : Finset α} {f : Finset α → ℕ}

noncomputable def suffixLaw (S : Finset α) (f : Finset α → ℕ) (U : Finset α) : W :=
  hist U (fun A => f ((S \ U) ∪ A))

theorem next_suffixLaw (h : U ⊆ S) (f : Finset α → ℕ) :
    oneLetter.op (suffixLaw S f U) = ∑ x ∈ U, suffixLaw S f (U.erase x) := by
  rcases U.eq_empty_or_nonempty with rfl|hu
  · simp [suffixLaw,oneLetter,letter]
  unfold suffixLaw
  rw [hist_step hu,map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  change testLetter (fun _ => 1) _ = _
  rw [testLetter_push, one_smul]
  congr 1
  funext T
  rw [Finset.sdiff_erase (h hx), Finset.insert_union, Finset.union_insert]

noncomputable def alive (E : Finset ι) (c : ι → Finset α) (a : ι → ℚ) (U : Finset α) :=
  ∑ i ∈ E, if c i ⊆ U then a i else 0

theorem next_alive (E : Finset ι) (c : ι → Finset α) (a : ι → ℚ) (U : Finset α) :
    (∑ x ∈ U, alive E c a (U.erase x)) =
      alive E c (fun i => (U.card - ((c i).card : ℚ)) * a i) U := by
  unfold alive
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : c i ⊆ U
  · rw [if_pos h]
    have hp : ∀ x ∈ U, (c i ⊆ U.erase x) ↔ x ∉ c i := by
      intro x _
      exact ⟨fun he hx => (Finset.mem_erase.mp (he hx)).1 rfl,fun hn y hy =>
        Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hy),h hy⟩⟩
    trans ∑ x ∈ U, if x ∉ c i then a i else 0
    · apply Finset.sum_congr rfl
      intro x hx
      simp only [hp x hx]
    rw [← Finset.sum_filter, ← Finset.sdiff_eq_filter, Finset.sum_const,nsmul_eq_mul,
      Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h)]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun x _ => if_neg fun he => h (he.trans (Finset.erase_subset x U))

abbrev SizeReader := ℕ → W →ₗ[ℚ] ℚ

noncomputable def sieveStep (t : ℕ) (F : SizeReader) : SizeReader :=
  fun d => ((d : ℚ) - t) • F d - (F (d-1)).comp oneLetter.op

def Detects (S : Finset α) (f : Finset α → ℕ) (E : Finset ι)
    (c : ι → Finset α) (a : ι → ℚ) (F : SizeReader) : Prop :=
  ∀ U ⊆ S, F U.card (suffixLaw S f U) = alive E c a U

variable {E : Finset ι} {c : ι → Finset α} {a : ι → ℚ} {F : SizeReader}

theorem Detects.step (h : Detects S f E c a F) (t : ℕ) :
    Detects S f E c (fun i => ((c i).card - (t : ℚ)) * a i) (sieveStep t F) := by
  intro U hu
  have hh : (F (U.card-1)) (oneLetter.op (suffixLaw S f U)) =
      ∑ x ∈ U, alive E c a (U.erase x) := by
    rw [next_suffixLaw hu,map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.card_erase_of_mem hx,h _ ((Finset.erase_subset x U).trans hu)]
  rw [sieveStep,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    smul_eq_mul,h U hu,hh,next_alive]
  unfold alive
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> ring

noncomputable def sieveMany (F : SizeReader) : List ℕ → SizeReader
  | [] => F
  | t::l => sieveStep t (sieveMany F l)

theorem Detects.many (h : Detects S f E c a F) (l : List ℕ) :
    Detects S f E c (fun i => (l.map (fun t : ℕ => ((c i).card : ℚ) - t)).prod * a i)
      (sieveMany F l) := by
  induction l with
  | nil => simpa [sieveMany] using h
  | cons t l ih => simpa [sieveMany,mul_assoc] using ih.step t

noncomputable def sieve (n r : ℕ) (F : SizeReader) : SizeReader :=
  let e := (Finset.range (n+1)).erase r
  (∏ t ∈ e, ((r : ℚ) - t))⁻¹ • sieveMany F e.toList

theorem Detects.only_size (h : Detects S f E c a F) (hc : ∀ i ∈ E, c i ⊆ S) (r : ℕ) :
    Detects S f E c (fun i => if (c i).card = r then a i else 0) (sieve S.card r F) := by
  intro U hu
  let e := (Finset.range (S.card+1)).erase r
  have he : (∏ t ∈ e, ((r : ℚ) - t)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    exact sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp ht).1.symm)
  rw [sieve,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,(h.many e.toList) U hu]
  unfold alive
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases ht : c i ⊆ U
  · rw [if_pos ht,if_pos ht]
    simp only [Finset.prod_map_toList]
    by_cases hr : (c i).card = r
    · rw [if_pos hr,hr,← mul_assoc,inv_mul_cancel₀ he,one_mul]
    · have hi' : (c i).card ∈ e := Finset.mem_erase.mpr ⟨hr,Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (hc i hi)))⟩
      rw [if_neg hr,Finset.prod_eq_zero (f := fun t : ℕ => ((c i).card : ℚ) - t) hi' (sub_self _),zero_mul,mul_zero]
  · simp [ht]
end EvansWord


/-! ## Recovering the final stem moments -/

namespace EvansWord
open scoped Classical
variable {α ι : Type} [DecidableEq α] {S U : Finset α} {f : Finset α → ℕ}
    {E : Finset ι} {c : ι → Finset α} {a : ι → ℚ} {F : SizeReader}

noncomputable def gainScale : Op :=
  Finsupp.linearCombination ℚ fun w => (w.sum : ℚ) • atom w

theorem Weight.gainScale_eq {k : ℕ} {x : W} (h : Weight k x) :
    gainScale x = (k : ℚ) • x := by
  apply on_supported (P := fun y => gainScale y = (k : ℚ) • y)
  · simp
  · intro y z hy hz
    rw [map_add,hy,hz,smul_add]
  · intro r y hy
    rw [map_smul,hy,smul_comm]
  · intro v hv
    simp [gainScale,atom,← h v hv]

noncomputable def gainReader (n : ℕ) (F : SizeReader) : SizeReader :=
  fun d => (if d = n then 2 else 1 : ℚ) • ((F d).comp gainScale)

def HasClades (S : Finset α) (f : Finset α → ℕ) (E : Finset ι)
    (c : ι → Finset α) (a : ι → ℚ) : Prop :=
  ∀ U ⊆ S, (if U.card = S.card then 2 else 1 : ℚ) * ↑(f S - f (S \ U)) = alive E c a U

theorem HasClades.read (h : HasClades S f E c a) (hf : Monotone f) (F : SizeReader)
    (hu : U ⊆ S) :
    gainReader S.card F U.card (suffixLaw S f U) =
      alive E c a U * F U.card (suffixLaw S f U) := by
  have ht := weight_hist (f := fun A => f ((S \ U) ∪ A))
    (fun _ _ h => hf (Finset.union_subset_union (Finset.Subset.refl _) h)) U
  rw [Finset.sdiff_union_of_subset hu,Finset.union_empty] at ht
  rw [gainReader,LinearMap.smul_apply,LinearMap.comp_apply,suffixLaw,ht.gainScale_eq,
    map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,h U hu]

theorem HasClades.detects (h : HasClades S f E c a) (hf : Monotone f) :
    Detects S f E c a (gainReader S.card (fun _ => mass)) := by
  intro U hu
  rw [h.read hf _ hu,suffixLaw,mass_hist,mul_one]

theorem HasClades.pairs (h : HasClades S f E c a) (hf : Monotone f)
    (hc : ∀ i ∈ E, c i ⊆ S) (r : ℕ) :
    Detects S f (E ×ˢ E) (fun p => c p.1 ∪ c p.2)
      (fun p => a p.1 * if (c p.2).card = r then a p.2 else 0)
      (gainReader S.card (sieve S.card r (gainReader S.card (fun _ => mass)))) := by
  intro U hu
  rw [h.read hf _ hu,((h.detects hf).only_size hc r) U hu]
  unfold alive
  rw [Finset.sum_product,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : c i ⊆ U <;> by_cases hj : c j ⊆ U <;> simp [Finset.union_subset_iff,hi,hj]

noncomputable def unionMoment (n t r : ℕ) : W →ₗ[ℚ] ℚ :=
  sieve n t (gainReader n (sieve n r (gainReader n (fun _ => mass)))) n

theorem HasClades.unionMoment_eq (h : HasClades S f E c a) (hf : Monotone f)
    (hc : ∀ i ∈ E, c i ⊆ S) (t r : ℕ) :
    unionMoment S.card t r (hist S f) =
      ∑ i ∈ E, ∑ j ∈ E, if (c i ∪ c j).card = t ∧ (c j).card = r then a i * a j else 0 := by
  have hp : ∀ p ∈ E ×ˢ E, c p.1 ∪ c p.2 ⊆ S := fun p h =>
    Finset.union_subset (hc _ (Finset.mem_product.mp h).1) (hc _ (Finset.mem_product.mp h).2)
  have ht := ((h.pairs hf hc r).only_size hp t) S (Finset.Subset.refl _)
  rw [show suffixLaw S f S = hist S f by simp [suffixLaw],alive,Finset.sum_product] at ht
  unfold unionMoment
  rw [ht]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hs := Finset.union_subset (hc i hi) (hc j hj)
  by_cases ht : (c i ∪ c j).card = t <;> by_cases hr : (c j).card = r <;> simp [hs,ht,hr]

end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {S U : Finset α}

noncomputable def openCuts (h : ValidCuts o C) (S : Finset α) :=
  h.all_finite.toFinset.filter fun p => HitsBoth (S : Set α) p.1

noncomputable def clade (S : Finset α) (p : Set α × ℕ) : Finset α :=
  S.filter fun x => x ∈ p.1

omit [Fintype α] [DecidableEq α] in
theorem clade_sub (S : Finset α) (p : Set α × ℕ) : clade S p ⊆ S := Finset.filter_subset _ _

omit [Fintype α] in
theorem clade_miss (S U : Finset α) (p : Set α × ℕ) :
    clade S p ⊆ U ↔ ¬ ((↑(S \ U) : Set α) ∩ p.1).Nonempty := by
  simp only [clade,Finset.subset_iff,Finset.mem_filter,Set.nonempty_def,Set.mem_inter_iff,
    Finset.mem_coe,Finset.mem_sdiff]
  grind

omit [Fintype α] in
theorem miss_identity (hu : U ⊆ S) (p : Set α × ℕ) :
    (if U.card = S.card then 2 else 1) * spanTerm S p =
      (if HitsBoth (S : Set α) p.1 then (if clade S p ⊆ U then p.2 else 0) else 0) +
      (if HitsBoth (S : Set α) (reverseCut p).1 then
        (if clade S (reverseCut p) ⊆ U then (reverseCut p).2 else 0) else 0) +
      (if U.card = S.card then 2 else 1) * spanTerm (S \ U : Finset α) p := by
  simp only [clade_miss]
  simp only [reverseCut,HitsBoth.compl_iff,spanTerm]
  by_cases he : HitsBoth (S : Set α) p.1
  · rw [if_pos he,if_pos he,if_pos he]
    by_cases hc : U.card = S.card
    · have := Finset.eq_of_subset_of_card_le hu hc.ge
      subst U
      simp [HitsBoth,two_mul]
    · obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr (show ¬ S ⊆ U from fun hh =>
        hc (Finset.Subset.antisymm hu hh ▸ rfl))
      have hor : ((↑(S \ U) : Set α) ∩ p.1).Nonempty ∨
          ((↑(S \ U) : Set α) ∩ p.1ᶜ).Nonempty := by
        by_cases h : x ∈ p.1
        · exact Or.inl ⟨x,hx,h⟩
        exact Or.inr ⟨x,hx,h⟩
      rw [if_neg hc]
      unfold HitsBoth
      by_cases h1 : ((↑(S \ U) : Set α) ∩ p.1).Nonempty <;>
        by_cases h2 : ((↑(S \ U) : Set α) ∩ p.1ᶜ).Nonempty <;> simp [-Finset.coe_sdiff,h1,h2] at hor ⊢
  · have hn : ¬ HitsBoth (↑(S \ U) : Set α) p.1 := by
      rintro ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩
      exact he ⟨⟨x,(Finset.mem_sdiff.mp hx).1,hx'⟩,y,(Finset.mem_sdiff.mp hy).1,hy'⟩
    simp [-Finset.coe_sdiff,he,hn]

omit [Fintype α] in
theorem hasClades_cutSpan (h : ValidCuts o C) (S : Finset α) :
    HasClades S (fun A => cutSpan C A) (openCuts h S) (clade S) (fun p => p.2) := by
  intro U hu
  let m : ℕ := if U.card = S.card then 2 else 1
  have he : m * cutSpan C S = (∑ p ∈ openCuts h S, if clade S p ⊆ U then p.2 else 0) +
      m * cutSpan C (S \ U : Finset α) := by
    rw [cutSpan_eq_sum h.finite,cutSpan_eq_sum h.finite,Finset.mul_sum,Finset.mul_sum,
      openCuts,Finset.sum_filter,← finsum_mem_eq_finite_toFinset_sum _ h.all_finite,
      h.sum_allCuts_finset,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => miss_identity hu p
  have hh : m * (cutSpan C S - cutSpan C (S \ U : Finset α)) =
      ∑ p ∈ openCuts h S, if clade S p ⊆ U then p.2 else 0 := by
    rw [Nat.mul_sub,he,Nat.add_sub_cancel]
  unfold alive
  simpa [m] using congrArg (Nat.cast : ℕ → ℚ) hh

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {S : Finset α} {p q : Set α × ℕ} {u v w : ℕ}

omit [DecidableEq α] in
@[simp] theorem mem_openCuts : p ∈ openCuts h S ↔ p ∈ AllCuts C ∧ HitsBoth (S : Set α) p.1 := by
  simp [openCuts]

omit [DecidableEq α] in
theorem reverse_mem_openCuts (hp : p ∈ openCuts h S) : reverseCut p ∈ openCuts h S := by
  obtain ⟨hs,ht⟩ := mem_openCuts.mp hp
  exact mem_openCuts.mpr ⟨AllCuts.compl hs,(HitsBoth.compl_iff _ _).mpr ht⟩

theorem clade_reverse (S : Finset α) (p : Set α × ℕ) :
    clade S (reverseCut p) = S \ clade S p := by
  ext x
  simp [clade,reverseCut]
  tauto

theorem clade_compat (hp : p ∈ openCuts h S) (hq : q ∈ openCuts h S)
    (hs : (clade S p ∪ clade S q).card < S.card)
    (ht : (clade S q).card < (clade S p ∪ clade S q).card)
    (hd : ¬ Disjoint (clade S p) (clade S q)) :
    clade S q ⊆ clade S p := by
  have hh := h.all_compatible (S := p.1) (s := p.2) (T := q.1) (t := q.2)
    (mem_openCuts.mp hp).1 (mem_openCuts.mp hq).1
  obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨b,hb⟩ := Finset.sdiff_nonempty.mpr (fun he => hs.not_ge (Finset.card_le_card he))
  obtain ⟨x,hx⟩ := Finset.sdiff_nonempty.mpr (fun he => ht.not_ge (Finset.card_le_card he))
  intro y hy
  simp only [clade,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_union] at ha ha' hb hx hy ⊢
  grind [Compatible]

noncomputable def dterm (S : Finset α) (u v : ℕ) (p q : Set α × ℕ) : ℚ :=
  if (clade S p).card = u ∧ (clade S q).card = v ∧ Disjoint (clade S p) (clade S q)
    then (p.2 : ℚ) * q.2 else 0

theorem moment_term (hp : p ∈ openCuts h S) (hq : q ∈ openCuts h S)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (he : u+v+w = S.card) :
    (if (clade S p ∪ clade S q).card = u+v ∧ (clade S q).card = v then
      (p.2 : ℚ)*q.2 else 0) = dterm S u v p q + dterm S w v (reverseCut p) q := by
  have hr : Disjoint (clade S (reverseCut p)) (clade S q) ↔ clade S q ⊆ clade S p := by
    have hh := clade_sub S q
    rw [clade_reverse,Finset.disjoint_left]
    simp only [Finset.subset_iff,Finset.mem_sdiff] at hh ⊢
    grind
  have hc := Finset.card_sdiff_of_subset (clade_sub S p)
  have ht := Finset.card_le_card (clade_sub S p)
  rw [← clade_reverse] at hc
  unfold dterm
  by_cases hq' : (clade S q).card = v
  · by_cases hd : Disjoint (clade S p) (clade S q)
    · have hh : ¬ Disjoint (clade S (reverseCut p)) (clade S q) := by
        intro hr'
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (clade S q).card by omega)
        exact Finset.disjoint_left.mp hd (hr.mp hr' hx) hx
      simp [hh,hd,Finset.card_union_of_disjoint hd,hq']
    · by_cases hs : clade S q ⊆ clade S p
      · have hne : (clade S p).card = u+v ↔ (clade S (reverseCut p)).card = w := by omega
        simp only [hd,hr.mpr hs,hq',Finset.union_eq_left.mpr hs,hne,and_true,and_false,
          if_false,zero_add]
        rfl
      have hs' : ¬ (clade S p ∪ clade S q).card = u+v :=
        fun he' => hs (clade_compat hp hq (by omega) (by omega) hd)
      simp [hs',hd,mt hr.mp hs]
  · simp [hq']
noncomputable def disjointWeight (h : ValidCuts o C) (S : Finset α) (u v : ℕ) : ℚ :=
  ∑ p ∈ openCuts h S, ∑ q ∈ openCuts h S, dterm S u v p q

theorem disjointWeight_comm (h : ValidCuts o C) (S : Finset α) (u v : ℕ) :
    disjointWeight h S u v = disjointWeight h S v u := by
  unfold disjointWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  unfold dterm
  rw [mul_comm]
  congr 1
  apply propext
  rw [disjoint_comm]
  tauto

theorem unionMoment_cutSpan (h : ValidCuts o C)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (he : u+v+w = S.card) :
    unionMoment S.card (u+v) v (uword C S) = disjointWeight h S u v + disjointWeight h S w v := by
  rw [uword,(hasClades_cutSpan h S).unionMoment_eq
    (fun _ _ hs => cutSpan_mono h.finite (Finset.coe_subset.mpr hs)) (fun p _ => clade_sub S p)]
  have hr : disjointWeight h S w v =
      ∑ p ∈ openCuts h S, ∑ q ∈ openCuts h S, dterm S w v (reverseCut p) q := by
    symm
    exact Finset.sum_nbij' reverseCut reverseCut (fun _ hp => reverse_mem_openCuts hp)
      (fun _ hp => reverse_mem_openCuts hp) (fun p _ => reverseCut_involutive p)
      (fun p _ => reverseCut_involutive p) (fun _ _ => rfl)
  rw [hr,disjointWeight,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q hq => moment_term hp hq hu hv hw he

noncomputable def disjointMoment (n u v w : ℕ) : W →ₗ[ℚ] ℚ :=
  (2 : ℚ)⁻¹ • (unionMoment n (u+v) v + unionMoment n (v+u) u - unionMoment n (u+w) w)

theorem disjointMoment_cutSpan (h : ValidCuts o C)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (he : u+v+w = S.card) :
    disjointMoment S.card u v w (uword C S) = disjointWeight h S u v := by
  rw [disjointMoment,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,
    unionMoment_cutSpan h hu hv hw he,unionMoment_cutSpan h hv hu hw (by omega),
    unionMoment_cutSpan h hu hw hv (by omega),disjointWeight_comm h S v u,
    disjointWeight_comm h S w v,disjointWeight_comm h S w u,smul_eq_mul]
  ring

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {I : Finset ↥(arms h)} {p q : Set α × ℕ} {m : ℕ}

noncomputable def canopy (h : ValidCuts o C) (I : Finset ↥(arms h)) : Finset α :=
  labels (forestSet h I)

omit [DecidableEq α] in
@[simp] theorem canopy_coe (h : ValidCuts o C) (I : Finset ↥(arms h)) :
    (canopy h I : Set α) = forestSet h I := coe_labels _

omit [DecidableEq α] in
@[simp] theorem canopy_card (h : ValidCuts o C) (I : Finset ↥(arms h)) :
    (canopy h I).card = (forestSet h I).ncard := labels_card _

omit [DecidableEq α] in
theorem visible_sub (hp : p ∈ openCuts h (canopy h I)) (hl : p.1.ncard < p.1ᶜ.ncard) :
    p.1 ⊆ forestSet h I := by
  obtain ⟨ha,hh⟩ := mem_openCuts.mp hp
  rw [canopy_coe] at hh
  obtain ⟨x,hx,hx'⟩ := hh.1
  obtain ⟨i,hi,hxi⟩ := (mem_forestSet h I x).mp hx
  obtain ⟨q,hq,hsub⟩ := arm_above h ⟨⟨p.2,ha⟩,hl⟩
  have he : (⟨q,hq⟩ : ↥(arms h)) = i := by
    by_contra hn
    exact Set.disjoint_left.mp (armSet_disjoint h hn) (hsub hx') hxi
  intro y hy
  exact (mem_forestSet h I y).mpr ⟨i,hi,by rw [← he]; exact hsub hy⟩

omit [DecidableEq α] in
theorem clade_full (hp : p.1 ⊆ forestSet h I) : clade (canopy h I) p = labels p.1 := by
  ext x
  simp only [clade,Finset.mem_filter,canopy,mem_labels]
  exact and_iff_right_of_imp fun hx => hp hx

omit [DecidableEq α] in
theorem clade_arm {i : ↥(arms h)} (hi : i ∈ I) :
    clade (canopy h I) i.val = labels (armSet h i) :=
  clade_full fun x hx => (mem_forestSet h I x).mpr ⟨i,hi,hx⟩

omit [DecidableEq α] in
theorem big_visible (he : m < (canopy h I).card) {i : ↥(arms h)} (hi : i ∈ bigArms h I m) :
    i.val ∈ openCuts h (canopy h I) := by
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  have hp := (mem_arms.mp i.property).1
  refine mem_openCuts.mpr ⟨hp,?_⟩
  rw [canopy_coe]
  obtain ⟨x,hx⟩ := h.all_nonempty (S := i.val.1) (s := i.val.2) hp
  refine ⟨⟨x,(mem_forestSet h I x).mpr ⟨i,hi,hx⟩,hx⟩,?_⟩
  rw [canopy_card] at he
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬ forestSet h I ⊆ armSet h i from
    fun hs => he.not_ge ((Set.ncard_le_ncard hs).trans hc.le))
  exact ⟨y,hy,hy'⟩

omit [DecidableEq α] in
theorem LargestSmall.visible_big (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hp : p ∈ openCuts h (canopy h I)) (hsmall : p.1.ncard < p.1ᶜ.ncard)
    (hc : (clade (canopy h I) p).card = m) : ∃ i ∈ bigArms h I m, i.val = p := by
  rw [clade_full (visible_sub hp hsmall),labels_card] at hc
  have ht : p ∈ slices h m := mem_slices.mpr ⟨(mem_openCuts.mp hp).1,hc⟩
  rw [hm.slices_eq_arms hl] at ht
  let i : ↥(arms h) := ⟨p,(Finset.mem_filter.mp ht).1⟩
  refine ⟨i,Finset.mem_filter.mpr ⟨?_,hc⟩,rfl⟩
  by_contra hn
  obtain ⟨x,hx⟩ := h.all_nonempty (S := p.1) (s := p.2) (mem_openCuts.mp hp).1
  exact Set.disjoint_left.mp (forestSet_disjoint h hn) hx (visible_sub hp hsmall hx)

omit [Fintype α] [DecidableEq α] in
theorem sum_light (h : ValidCuts o C) (hn : NoBalanced C) (S : Finset α)
    (F : Set α × ℕ → ℚ) :
    ∑ p ∈ openCuts h S, F p =
      ∑ p ∈ (openCuts h S).filter (fun p => p.1.ncard < p.1ᶜ.ncard),
        (F p + F (reverseCut p)) := by
  rw [Finset.sum_add_distrib]
  conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p.1.ncard < p.1ᶜ.ncard)]
  congr 1
  symm
  refine Finset.sum_nbij' reverseCut reverseCut ?_ ?_
    (fun p _ => reverseCut_involutive p) (fun p _ => reverseCut_involutive p) (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨reverse_mem_openCuts hp,by simpa [reverseCut] using hl.not_gt⟩
  · intro p hp
    obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
    have ht := hn (S := p.1) (s := p.2) (mem_openCuts.mp hp).1
    exact Finset.mem_filter.mpr ⟨reverse_mem_openCuts hp,by
      simpa [reverseCut] using lt_of_le_of_ne (le_of_not_gt hl) ht.symm⟩

theorem LargestSmall.sum_visible (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : 2*m ≤ (canopy h I).card) (hm' : 0 < m) (F : Set α × ℕ → ℚ) :
    ∑ p ∈ openCuts h (canopy h I), (if (clade (canopy h I) p).card = m then F p else 0) =
      ∑ i ∈ bigArms h I m, (F i.val + if (canopy h I).card = 2*m then F (reverseCut i.val) else 0) := by
  rw [sum_light h (hm.noBalanced hl)]
  symm
  refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨big_visible (m := m) (by omega) hi,(armSet_light h i).2⟩
  · intro p hp hne
    obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hp
    have hs : (clade (canopy h I) p).card ≠ m := fun hh => hne (hm.visible_big hl hp hlt hh)
    have hx : (clade (canopy h I) p).card ≤ m := by
      rw [clade_full (visible_sub hp hlt),labels_card]
      exact hm.bound ⟨⟨p.2,(mem_openCuts.mp hp).1⟩,hlt⟩
    have hy : (clade (canopy h I) (reverseCut p)).card ≠ m := by
      rw [clade_reverse,Finset.card_sdiff_of_subset (clade_sub _ _)]
      omega
    simp [hs,hy]
  · intro i hi
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
    have hs : (clade (canopy h I) i.val).card = m := by rw [clade_arm hi,labels_card,hc]
    have hr : (clade (canopy h I) (reverseCut i.val)).card = m ↔ (canopy h I).card = 2*m := by
      rw [clade_reverse,Finset.card_sdiff_of_subset (clade_sub _ _),hs]
      omega
    simp only [hs,hr,if_true]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {I : Finset ↥(arms h)} {m : ℕ}

theorem LargestSmall.sum_visible_on (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : 2*m < (canopy h I).card) (hm' : 0 < m)
    (F : Set α × ℕ → ℚ) (hz : ∀ p, (clade (canopy h I) p).card ≠ m → F p = 0) :
    ∑ p ∈ openCuts h (canopy h I), F p = ∑ i ∈ bigArms h I m, F i.val := by
  have ht := hm.sum_visible hl he.le hm' F
  simp only [if_neg he.ne',add_zero] at ht
  rw [← ht]
  apply Finset.sum_congr rfl
  intro p _
  split
  · rfl
  · exact hz p ‹_›

noncomputable def armStem (h : ValidCuts o C) (i : ↥(arms h)) : ℚ := i.val.2

theorem LargestSmall.disjoint_big (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : 2*m < (canopy h I).card) (hm' : 0 < m) :
    disjointWeight h (canopy h I) m m =
      ∑ i ∈ bigArms h I m, ∑ j ∈ (bigArms h I m).erase i, armStem h i * armStem h j := by
  unfold disjointWeight
  rw [hm.sum_visible_on hl he hm' _ (by intro p hp; simp [dterm,hp])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hm.sum_visible_on hl he hm' _ (by intro q hq; simp [dterm,hq]),
    ← Finset.filter_ne']
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hj,hd⟩ := Finset.mem_filter.mp hj
  unfold dterm
  rw [clade_arm hi,clade_arm hj,labels_card,labels_card,hc,hd]
  by_cases hji : j = i
  · subst j
    have hh : ¬ Disjoint (labels (armSet h i)) (labels (armSet h i)) := by
      obtain ⟨x,hx⟩ := h.all_nonempty (S := i.val.1) (s := i.val.2) (mem_arms.mp i.property).1
      exact fun hn => Finset.disjoint_left.mp hn (mem_labels.mpr hx) (mem_labels.mpr hx)
    simp only [hh,and_false,if_false,ne_eq,not_true_eq_false]
  · have hh : Disjoint (labels (armSet h i)) (labels (armSet h j)) := by
      rw [← Finset.disjoint_coe,coe_labels,coe_labels]
      exact armSet_disjoint h (Ne.symm hji)
    simp [hh,hji,armStem]

noncomputable def singleMoment (n m : ℕ) : W →ₗ[ℚ] ℚ :=
  sieve n m (gainReader n (fun _ => mass)) n

omit [Fintype α] in
theorem singleMoment_cutSpan (h : ValidCuts o C) (S : Finset α) (m : ℕ) :
    singleMoment S.card m (uword C S) =
      ∑ p ∈ openCuts h S, if (clade S p).card = m then (p.2 : ℚ) else 0 := by
  have hh := ((hasClades_cutSpan h S).detects
    (fun _ _ hs => cutSpan_mono h.finite (Finset.coe_subset.mpr hs))).only_size
      (fun p _ => clade_sub S p) m S (Finset.Subset.refl _)
  simpa only [uword,singleMoment,suffixLaw,Finset.sdiff_self,Finset.empty_union,alive,clade_sub,if_true]
    using hh

theorem LargestSmall.single_big (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : 2*m = (canopy h I).card) (hm' : 0 < m) :
    singleMoment (canopy h I).card m (uword C (canopy h I)) =
      2 * ∑ i ∈ bigArms h I m, armStem h i := by
  rw [singleMoment_cutSpan h,hm.sum_visible hl he.le hm' (fun p => p.2)]
  simp only [if_pos he.symm,armStem,reverseCut]
  rw [two_mul,Finset.sum_add_distrib]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {S : Finset α} {p q : Set α × ℕ} {m : ℕ}

omit [DecidableEq α] in
theorem clade_pos (hp : p ∈ openCuts h S) : (clade S p).Nonempty := by
  obtain ⟨x,hx,hy⟩ := (mem_openCuts.mp hp).2.1
  exact ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩⟩

theorem half_split (hp : p ∈ openCuts h S) (hq : q ∈ openCuts h S)
    (he : 2*m = S.card) (hc : (clade S q).card = m) (hs : (clade S p).card ≤ m) :
    clade S p ⊆ clade S q ∨ clade S p ⊆ clade S (reverseCut q) := by
  by_cases hd : Disjoint (clade S p) (clade S q)
  · right
    rw [clade_reverse]
    exact fun x hx => Finset.mem_sdiff.mpr ⟨clade_sub S p hx,Finset.disjoint_left.mp hd hx⟩
  left
  by_contra hn
  have ht : (clade S p ∪ clade S q).card < S.card := by
    have hx := Finset.card_union_add_card_inter (clade S p) (clade S q)
    have hy := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
    omega
  have hsub := clade_compat hp hq ht
    (show (clade S q).card < (clade S p ∪ clade S q).card by
      apply Finset.card_lt_card
      exact ⟨Finset.subset_union_right,fun he => hn (Finset.subset_union_left.trans he)⟩) hd
  exact hn (Finset.eq_of_subset_of_card_le hsub (by omega)).ge

noncomputable def insideWeight (h : ValidCuts o C) (S : Finset α) (q : Set α × ℕ) : ℚ :=
  ∑ p ∈ openCuts h S, if clade S p ⊆ clade S q then (p.2 : ℚ) else 0

theorem inside_pair (hp : p ∈ openCuts h S) (hq : q ∈ openCuts h S)
    (he : 2*m = S.card) (hc : (clade S q).card = m) :
    (if clade S p ⊆ clade S q then (p.2 : ℚ) else 0) +
      (if clade S p ⊆ clade S (reverseCut q) then (p.2 : ℚ) else 0) =
        if (clade S p).card ≤ m then (p.2 : ℚ) else 0 := by
  by_cases hs : (clade S p).card ≤ m
  · rw [if_pos hs]
    have hn : ¬(clade S p ⊆ clade S q ∧ clade S p ⊆ clade S (reverseCut q)) := by
      obtain ⟨x,hx⟩ := clade_pos hp
      rw [clade_reverse]
      exact fun ht => (Finset.mem_sdiff.mp (ht.2 hx)).2 (ht.1 hx)
    have hor := half_split hp hq he hc hs
    split <;> split <;> first | tauto | ring
  · rw [if_neg hs,if_neg (show ¬ clade S p ⊆ clade S q from
      fun ht => hs ((Finset.card_le_card ht).trans hc.le)),zero_add]
    apply if_neg
    rw [clade_reverse]
    intro ht
    have := Finset.card_le_card ht
    rw [Finset.card_sdiff_of_subset (clade_sub S q)] at this
    omega

theorem inside_add (hq : q ∈ openCuts h S) (he : 2*m = S.card) (hc : (clade S q).card = m) :
    2 * (insideWeight h S q + insideWeight h S (reverseCut q)) =
      2 * (cutSpan C S : ℚ) + singleMoment S.card m (uword C S) := by
  have ha : insideWeight h S q + insideWeight h S (reverseCut q) =
      ∑ p ∈ openCuts h S, if (clade S p).card ≤ m then (p.2 : ℚ) else 0 := by
    unfold insideWeight
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => inside_pair hp hq he hc
  have hr : (∑ p ∈ openCuts h S, if (clade S p).card ≤ m then (p.2 : ℚ) else 0) =
      ∑ p ∈ openCuts h S, if m ≤ (clade S p).card then (p.2 : ℚ) else 0 := by
    refine Finset.sum_nbij' reverseCut reverseCut (fun _ hp => reverse_mem_openCuts hp)
      (fun _ hp => reverse_mem_openCuts hp) (fun p _ => reverseCut_involutive p)
      (fun p _ => reverseCut_involutive p) ?_
    intro p _
    have hh : m ≤ (clade S (reverseCut p)).card ↔ (clade S p).card ≤ m := by
      rw [clade_reverse,Finset.card_sdiff_of_subset (clade_sub _ _)]
      have := Finset.card_le_card (clade_sub S p)
      omega
    simp only [hh]
    rfl
  have ht : 2 * (cutSpan C S : ℚ) = ∑ p ∈ openCuts h S, (p.2 : ℚ) := by
    have hh := hasClades_cutSpan h S S (Finset.Subset.refl _)
    simpa [cutSpan_nil,alive,clade_sub] using hh
  rw [ha,ht,singleMoment_cutSpan h,two_mul]
  nth_rw 1 [hr]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_trichotomy (clade S p).card m with hp | hp | hp
  · simp [hp.le,hp.not_ge,hp.ne]
  · simp [hp]
  · simp [hp.le,hp.not_ge,hp.ne']
theorem half_union (h : ValidCuts o C) (S : Finset α) (m : ℕ) :
    unionMoment S.card m m (uword C S) =
      ∑ q ∈ openCuts h S, if (clade S q).card = m then insideWeight h S q * q.2 else 0 := by
  rw [uword,(hasClades_cutSpan h S).unionMoment_eq
    (fun _ _ hs => cutSpan_mono h.finite (Finset.coe_subset.mpr hs)) (fun p _ => clade_sub S p),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hc : (clade S q).card = m
  · rw [if_pos hc,insideWeight,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    have hh : (clade S p ∪ clade S q).card = m ↔ clade S p ⊆ clade S q := by
      refine ⟨fun hh => ?_,fun hs => by rw [Finset.union_eq_right.mpr hs,hc]⟩
      have e := Finset.eq_of_subset_of_card_le
        (show clade S q ⊆ clade S p ∪ clade S q from Finset.subset_union_right) (by omega)
      exact (show clade S p ⊆ clade S p ∪ clade S q from Finset.subset_union_left).trans e.ge
    simp only [hc,and_true,hh,ite_mul,zero_mul]
  · simp [hc]

noncomputable def squareMoment (n m : ℕ) : W →ₗ[ℚ] ℚ :=
  unionMoment n m m - (2 : ℚ)⁻¹ • (singleMoment n m).comp gainScale

theorem gainScale_uword (h : ValidCuts o C) (S : Finset α) :
    gainScale (uword C S) = (cutSpan C S : ℚ) • uword C S := by
  have hw := weight_hist (f := fun A => cutSpan C A)
    (fun _ _ hs => cutSpan_mono h.finite (Finset.coe_subset.mpr hs)) S
  rw [Finset.coe_empty,cutSpan_nil,Nat.sub_zero] at hw
  exact hw.gainScale_eq

variable [Fintype α] {I : Finset ↥(arms h)}
theorem LargestSmall.square_big (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : 2*m = (canopy h I).card) (hm' : 0 < m) :
    squareMoment (canopy h I).card m (uword C (canopy h I)) =
      (∑ i ∈ bigArms h I m, armStem h i)^2 := by
  have hs := hm.single_big hl he hm'
  have hu : unionMoment (canopy h I).card m m (uword C (canopy h I)) =
      ((cutSpan C (canopy h I) : ℚ) + ∑ i ∈ bigArms h I m, armStem h i) *
        ∑ i ∈ bigArms h I m, armStem h i := by
    rw [half_union h,hm.sum_visible hl he.le hm' (fun q => insideWeight h (canopy h I) q * q.2),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := big_visible (m := m) (by omega) hi
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
    have hh := inside_add hp he (by rw [clade_arm hi,labels_card,hc])
    rw [hs] at hh
    rw [if_pos he.symm]
    change _ + _ * (i.val.2 : ℚ) = _ * (i.val.2 : ℚ)
    rw [← add_mul]
    congr 1
    linarith
  rw [squareMoment,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    gainScale_uword h,map_smul,hu,hs,smul_eq_mul,smul_eq_mul]
  ring

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open scoped Classical
variable {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℚ) (p : ℕ)

noncomputable def esp (E : Finset ι) (a : ι → ℚ) (p : ℕ) : ℚ :=
  ∑ J ∈ E.powersetCard p, ∏ i ∈ J, a i

theorem esp_add (F : Finset ι → ℚ) :
    ∑ J ∈ E.powersetCard p, (∏ i ∈ J,a i) * ∑ i ∈ E \ J, a i * F (insert i J) =
      (p+1 : ℚ) * ∑ K ∈ E.powersetCard (p+1), (∏ i ∈ K,a i) * F K := by
  have hh := sum_pointed E p (fun K => (∏ i ∈ K,a i) * F K)
  rw [nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  rw [← hh]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.prod_insert (Finset.mem_sdiff.mp hi).2]
  ring

theorem esp_next :
    ∑ J ∈ E.powersetCard p, (∏ i ∈ J,a i) * ∑ i ∈ E \ J, a i = (p+1 : ℚ) * esp E a (p+1) := by
  simpa [esp] using esp_add E a p (fun _ => 1)

theorem esp_two :
    ∑ J ∈ E.powersetCard p, (∏ i ∈ J,a i) *
      (∑ i ∈ E \ J, ∑ j ∈ (E \ J).erase i, a i * a j) =
      (p+1 : ℚ) * ((p+2) * esp E a (p+2)) := by
  have hh := esp_add E a p (fun K => ∑ i ∈ E \ K, a i)
  simp only [Finset.sdiff_insert] at hh
  rw [esp_next] at hh
  simpa only [Finset.mul_sum,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hh

theorem esp_diag :
    ∑ J ∈ E.powersetCard p, (∏ i ∈ J,a i) * ∑ i ∈ E \ J, (a i)^2 =
      ∑ K ∈ E.powersetCard (p+1), (∏ i ∈ K,a i) * ∑ i ∈ K, a i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' _ (fun J => E \ J), Finset.sum_sigma' _ (fun J => J)]
  refine Finset.sum_nbij' (fun x => ⟨insert x.2 x.1,x.2⟩) (fun x => ⟨x.1.erase x.2,x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨Finset.insert_subset hx.2.1 hx.1.1,by rw [Finset.card_insert_of_notMem hx.2.2,hx.1.2]⟩,
      Finset.mem_insert_self i J⟩
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨(Finset.erase_subset _ _).trans hx.1.1,by rw [Finset.card_erase_of_mem hx.2,hx.1.2];rfl⟩,
      hx.1.1 hx.2,Finset.notMem_erase i J⟩
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_sdiff] at hx
    simp [hx.2.2]
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma] at hx
    simp [hx.2]
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_sdiff] at hx
    simp only [Finset.prod_insert hx.2.2]
    ring

theorem esp_square :
    ∑ J ∈ E.powersetCard p, (∏ i ∈ J,a i) * (∑ i ∈ E \ J, a i)^2 =
      esp E a (p+1) * (∑ i ∈ E,a i) + p * ((p+2 : ℚ) * esp E a (p+2)) := by
  have hs (T : Finset ι) : (∑ i ∈ T, a i)^2 =
      (∑ i ∈ T, ∑ j ∈ T.erase i, a i * a j) + ∑ i ∈ T, (a i)^2 := by
    rw [sq,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum,sq,Finset.sum_erase_add _ _ hi]
  simp_rw [hs,mul_add]
  rw [Finset.sum_add_distrib,esp_two,esp_diag]
  have ht : (∑ K ∈ E.powersetCard (p+1), (∏ i ∈ K,a i) * ∑ i ∈ K,a i) +
      ((p+2 : ℚ) * esp E a (p+2)) = esp E a (p+1) * ∑ i ∈ E,a i := by
    have hh := esp_next E a (p+1)
    rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at hh
    rw [← hh,← Finset.sum_add_distrib,esp,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro K hK
    rw [← mul_add,add_comm,Finset.sum_sdiff (Finset.mem_powersetCard.mp hK).1]
  rw [← ht]
  ring

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p d : ℕ}

omit [DecidableEq α] in
theorem LargestSmall.positive (hm : LargestSmall h m) : 0 < m := by
  obtain ⟨⟨S,s⟩,hs⟩ := hm.1
  obtain ⟨hs,hc⟩ := mem_slices.mp hs
  rw [← hc]
  exact (Set.ncard_pos (Set.toFinite _)).mpr (h.all_nonempty hs)

noncomputable def deleted (h : ValidCuts o C) (m p : ℕ) : W :=
  ∑ J ∈ (maximalArms h m).powersetCard p,
    (∏ i ∈ J,armStem h i) • uword C (canopy h Jᶜ)

theorem LargestSmall.stem_repeat (hm : LargestSmall h (m+1)) (hl : 2*(m+1) < Fintype.card α)
    (hp : (p+1)*(m+1) < Fintype.card α) :
    (EvansWord.terminal (stemTest m) ^ p) (uword C Finset.univ) =
      ((p.factorial : ℚ) * ((↑(m+1).factorial : ℚ)^p)) • deleted h (m+1) p := by
  rw [hm.repeat_full hl p hp,← Nat.cast_smul_eq_nsmul ℚ,mul_smul,deleted]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
  have he : ∏ i ∈ J, score (stemTest m) (plantedHist C (armSet h i)) =
      ∏ i ∈ J, (armStem h i * ((m+1).factorial : ℚ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact h.stem_score (mem_arms.mp i.property).1 (Finset.mem_filter.mp (hs hi)).2
  rw [he,Finset.prod_mul_distrib,Finset.prod_const,hc,mul_comm,mul_smul]
  rfl

theorem deleted_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hp : (p+1)*m < Fintype.card α) : deleted h m p = deleted k m p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.positive.ne'
  have ht := hm.stem_repeat hl hp
  rw [hu,hn.stem_repeat hl hp] at ht
  apply smul_right_injective W (show ((p.factorial : ℚ) * ((↑(m+1).factorial : ℚ)^p)) ≠ 0 by positivity)
  exact ht.symm

omit [Fintype α] [DecidableEq α] in
theorem maximalArms_sdiff (h : ValidCuts o C) (m : ℕ) (J : Finset ↥(arms h)) :
    bigArms h Jᶜ m = maximalArms h m \ J := by
  ext i
  simp [maximalArms,bigArms,and_comm]

theorem LargestSmall.deleted_apply (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (F : W →ₗ[ℚ] ℚ) (g : Finset ↥(arms h) → ℚ)
    (he : p*m+d = Fintype.card α)
    (hg : ∀ I, (canopy h I).card = d → F (uword C (canopy h I)) = g (bigArms h I m)) :
    F (deleted h m p) =
      ∑ J ∈ (maximalArms h m).powersetCard p, (∏ i ∈ J,armStem h i) * g (maximalArms h m \ J) := by
  rw [deleted,map_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
  have hh := forestSet_sdiff_card (I := Finset.univ) (m := m) hs
  rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,hc,
    ← Finset.compl_eq_univ_sdiff] at hh
  rw [map_smul,smul_eq_mul,hg Jᶜ (by rw [canopy_card];omega),maximalArms_sdiff]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p d : ℕ}

theorem LargestSmall.disjoint_deleted (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hd : 0 < d) (he : p*m+(m+m+d) = Fintype.card α) :
    disjointMoment (m+m+d) m m d (deleted h m p) =
      (p+1 : ℚ) * ((p+2) * stemElementary h m (p+2)) := by
  rw [hm.deleted_apply hl _ (fun E => ∑ i ∈ E, ∑ j ∈ E.erase i, armStem h i * armStem h j) he]
  · exact esp_two (maximalArms h m) (armStem h) p
  · intro I hc
    rw [← hc,disjointMoment_cutSpan h hm.positive hm.positive hd hc.symm]
    exact hm.disjoint_big hl (by omega) hm.positive

theorem LargestSmall.square_deleted (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : p*m+2*m = Fintype.card α) :
    squareMoment (2*m) m (deleted h m p) =
      stemElementary h m (p+1) * (∑ i ∈ maximalArms h m,armStem h i) +
        p * ((p+2 : ℚ) * stemElementary h m (p+2)) := by
  rw [hm.deleted_apply hl _ (fun E => (∑ i ∈ E,armStem h i)^2) he]
  · exact esp_square (maximalArms h m) (armStem h) p
  · intro I hc
    rw [← hc]
    exact hm.square_big hl hc.symm hm.positive

theorem elementary_below (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (j : ℕ) (hj : j*m < Fintype.card α) :
    stemElementary h m j = stemElementary k m j := by
  match j with
  | 0 => exact stemElementary_eq hm hn hl hu _ (by simpa using (show m < Fintype.card α by omega))
  | 1 => exact stemElementary_eq hm hn hl hu _ hl
  | p+2 =>
    rw [Nat.add_mul] at hj
    let d := Fintype.card α - (p*m+2*m)
    have hd : 0 < d := by unfold d; omega
    have he : p*m+(m+m+d) = Fintype.card α := by unfold d; omega
    have hh := hm.disjoint_deleted hl hd he
    rw [deleted_eq hm hn hl hu (by rw [Nat.add_mul];omega),hn.disjoint_deleted hl hd he] at hh
    exact (mul_left_cancel₀ (by positivity) (mul_left_cancel₀ (by positivity) hh)).symm

omit [DecidableEq α] in
theorem LargestSmall.stem_zero (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hj : Fintype.card α < p*m) : stemElementary h m p = 0 := by
  have he : (maximalArms h m).powersetCard p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro J hJ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    have hh := forestSet_sdiff_card (I := Finset.univ) (m := m) hs
    rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,hc] at hh
    omega
  rw [stemElementary,he,Finset.sum_empty]

omit [Fintype α] [DecidableEq α] in
theorem stemElementary_one (h : ValidCuts o C) (m : ℕ) :
    stemElementary h m 1 = ∑ i ∈ maximalArms h m,armStem h i := by
  have hh := esp_next (maximalArms h m) (armStem h) 0
  simpa [esp,stemElementary,armStem] using hh.symm

theorem stemElementary_all (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (j : ℕ) : stemElementary h m j = stemElementary k m j := by
  rcases lt_trichotomy (j*m) (Fintype.card α) with hj | hj | hj
  · exact elementary_below hm hn hl hu _ hj
  · have hj' : 2 < j := Nat.lt_of_mul_lt_mul_right (hj ▸ hl : 2*m < j*m)
    obtain ⟨p,rfl⟩ : ∃ p, j = p+2 := ⟨j-2,by omega⟩
    rw [Nat.add_mul] at hj
    have hp : (p+1)*m < Fintype.card α := by
      have := hm.positive
      rw [Nat.add_mul]
      omega
    have he := hm.square_deleted hl hj
    rw [deleted_eq hm hn hl hu hp,hn.square_deleted hl hj,
      elementary_below hm hn hl hu (p+1) hp,← stemElementary_one h,← stemElementary_one k,
      elementary_below hm hn hl hu 1 (by simp;omega)] at he
    have hp' : 0 < p := by omega
    exact (mul_left_cancel₀ (by positivity) (mul_left_cancel₀ (by positivity)
      (add_left_cancel he))).symm
  · rw [hm.stem_zero hl hj,hn.stem_zero hl hj]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Determining the number of maximal arms and all their stems -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m : ℕ}

omit [Fintype α] [DecidableEq α] in
theorem armStem_pos (h : ValidCuts o C) (i : ↥(arms h)) : 0 < armStem h i := by
  unfold armStem
  exact_mod_cast h.all_positive (S := i.val.1) (s := i.val.2) (mem_arms.mp i.property).1

omit [Fintype α] [DecidableEq α] in
theorem esp_card_le (a : ∀ j, stemElementary h m j = stemElementary k m j) :
    (maximalArms h m).card ≤ (maximalArms k m).card := by
  by_contra! ht
  have he := a (maximalArms h m).card
  rw [stemElementary,Finset.powersetCard_self,Finset.sum_singleton,stemElementary,
    Finset.powersetCard_eq_empty.mpr ht,Finset.sum_empty] at he
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => (armStem_pos h i).ne')) he

theorem esp_roots {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℚ) :
    (∑ j ∈ Finset.range (E.card+1),
      Polynomial.C (esp E a j) * (-X : ℚ[X])^(E.card-j)).roots = E.val.map a := by
  have he : (∏ i ∈ E, (Polynomial.C (a i) + (-X : ℚ[X]))) =
      ∑ j ∈ Finset.range (E.card+1),
        Polynomial.C (esp E a j) * (-X : ℚ[X])^(E.card-j) := by
    rw [Finset.prod_add,Finset.sum_powerset]
    apply Finset.sum_congr rfl
    intro j _
    rw [esp,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro J hJ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.prod_const,Finset.card_sdiff_of_subset hs,hc,map_prod]
  rw [← he]
  have hh (i : ι) : Polynomial.C (a i) + (-X : ℚ[X]) = -(X - Polynomial.C (a i)) := by ring
  simp_rw [hh]
  rw [Finset.prod_neg,roots_mul (by
    apply mul_ne_zero
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · exact (monic_prod_X_sub_C a E).ne_zero),roots_pow,roots_neg,roots_one]
  rw [show (∅ : Multiset ℚ) = 0 by rfl,nsmul_zero,zero_add]
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod] using roots_multiset_prod_X_sub_C (E.val.map a)

noncomputable def stems (h : ValidCuts o C) (m : ℕ) : Multiset ℚ :=
  (maximalArms h m).val.map (armStem h)

theorem stems_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ) :
    stems h m = stems k m := by
  have he := stemElementary_all hm hn hl hu
  have hc := le_antisymm (esp_card_le he) (esp_card_le (fun j => (he j).symm))
  unfold stems
  rw [← esp_roots,← esp_roots,hc]
  have hh : esp (maximalArms h m) (armStem h) = esp (maximalArms k m) (armStem k) := funext he
  rw [hh]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {I : Finset ↥(arms h)} {m : ℕ}

omit [DecidableEq α] in
theorem arm_total (h : ValidCuts o C) (i : ↥(arms h)) :
    plantedSpan (AllCuts C) (armSet h i) (armSet h i) =
      cutSpan C (armSet h i) + i.val.2 := by
  let A := armSet h i
  have hi : (A,i.val.2) ∈ AllCuts C := (mem_arms.mp i.property).1
  have hr := sideFamily_rooted h hi
  have ha := sideFamily_active h hi (labels A) (coe_labels A).le
  have hc := sideFamily_cost h A (labels A)
  rw [coe_labels] at ha hc
  rw [hr.active_total] at ha
  change plantedSpan _ A A = cutSpan _ A + _
  rw [← hc,← ha,cost,← Finset.add_sum_erase _ _ hr.root]
  have hh : ((labels A : Set α) ∩ (labels A : Set α)).Nonempty := by
    rw [coe_labels,Set.inter_self]
    exact h.all_nonempty hi
  rw [if_pos hh,add_comm]
  rfl

noncomputable def canopyHist (h : ValidCuts o C) (I : Finset ↥(arms h)) :=
  hist (canopy h I) (fun A => centerSpan h A)

theorem canopy_remove {i : ↥(arms h)} (hi : i ∈ I) :
    canopy h I \ labels (armSet h i) = canopy h (I.erase i) := by
  apply Finset.coe_injective
  rw [Finset.coe_sdiff,canopy_coe,coe_labels,canopy_coe,forestSet_left hi]

theorem LargestSmall.prefix_arm (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    {i : ↥(arms h)} (hi : i ∈ bigArms h I m) :
    hist (canopy h I \ labels (armSet h i))
      (fun A => cutSpan C ↑(labels (armSet h i) ∪ A)) =
        shift i.val.2 (canopyHist h (I.erase i)) := by
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  rw [canopy_remove hi]
  let G := fun A : Finset α => if A = ∅ then 0 else centerSpan h A + i.val.2
  have ht : hist (canopy h (I.erase i)) G = shift i.val.2 (canopyHist h (I.erase i)) := by
    apply hist_shift (by simp [G]) (by simp [centerSpan])
    intro T _ ht
    simp [G,ht.ne_empty]
  rw [← ht]
  apply hist_congr (k := cutSpan C (armSet h i))
  intro T ht
  by_cases he : T = ∅
  · simp [he,G]
  have hs : (T : Set α) ⊆ forestSet h (I.erase i) := by
    rw [← canopy_coe]
    exact Finset.coe_subset.mpr ht
  have hd := forestSet_disjoint h (Finset.notMem_erase i I)
  have hn : m < (armSet h i ∪ (T : Set α)).ncard := by
    rw [Set.ncard_union_eq (hd.mono_right hs),hc,Set.ncard_coe_finset]
    exact Nat.lt_add_of_pos_right (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  unfold G
  rw [Finset.coe_union,coe_labels,← hm.centerSpan_large hl hn,
    centerSpan_insensitive h i Set.Subset.rfl hs hd,arm_total,if_neg he]
  omega

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {I : Finset ↥(arms h)} {m n : ℕ}

theorem center_score_zero (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (P T : Finset α) (ht : m < T.card) (he : T.card = n) (L : Test n) :
    score L (hist T (fun A => centerSpan h ↑(P ∪ A))) = 0 := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt ht)
  obtain ⟨q,hq,hx'⟩ := arm_cover h (hm.noBalanced hl) x
  let i : ↥(arms h) := ⟨q,hq⟩
  let A := inside T (armSet h i)
  let B := outside T (armSet h i)
  have hd : Disjoint A B := by
    exact Finset.disjoint_left.mpr fun y ha hb => (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hu : A ∪ B = T := Finset.filter_union_filter_not_eq _ _
  have hs : 0 < A.card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hx'⟩⟩
  have ha : A.card ≤ m := by
    have hsub : (A : Set α) ⊆ armSet h i := fun y hy => (Finset.mem_filter.mp hy).2
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub).trans (hm.bound (armSet_light h i))
  have hb := Finset.card_union_of_disjoint hd
  rw [hu] at hb
  let F := fun U : Finset α => plantedSpan (AllCuts C) (armSet h i) ↑(P ∪ U)
  let G := fun V : Finset α => ∑ j ∈ Finset.univ.erase i,
    plantedSpan (AllCuts C) (armSet h j) ↑(P ∪ V)
  have hc : ∀ U ⊆ A, ∀ V ⊆ B, centerSpan h ↑(P ∪ (U ∪ V)) = F U + G V := by
    intro U hu V hv
    rw [centerSpan,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · apply plantedSpan_congr
      intro y hy
      have hn : y ∉ V := fun hh => (Finset.mem_filter.mp (hv hh)).2 hy
      simp [hn]
    · apply Finset.sum_congr rfl
      intro j hj
      apply plantedSpan_congr
      intro y hy
      have hn : y ∉ U := fun hh => Set.disjoint_left.mp (armSet_disjoint h
        (Finset.mem_erase.mp hj).1) hy (Finset.mem_filter.mp (hu hh)).2
      simp [hn]
  rw [← hu,hist_union hd hc]
  exact score_sh L (pure_hist _ _) (pure_hist _ _) (by omega) (by omega)

theorem LargestSmall.prefix_kill (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hn : m < n) (he : m+n = (canopy h I).card) (L : Test n)
    {P : Finset α} (hp : P ∈ (canopy h I).powersetCard m)
    (hx : P ∉ (fun i => labels (armSet h i)) '' (bigArms h I m : Set ↥(arms h))) :
    score L (hist (canopy h I \ P) (fun A => cutSpan C ↑(P ∪ A))) = 0 := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hp
  have ht : (canopy h I \ P).card = n := by rw [Finset.card_sdiff_of_subset hs,hc];omega
  have hh : ∀ i, ¬ (P : Set α) ⊆ armSet h i := by
    intro i hi
    have hh := hm.bound (armSet_light h i)
    have hc' : (P : Set α).ncard = m := by rwa [Set.ncard_coe_finset]
    have hu : (P : Set α) = armSet h i :=
      Set.eq_of_subset_of_ncard_le hi (by omega)
    apply hx
    refine ⟨i,Finset.mem_filter.mpr ⟨?_,by rwa [← hu]⟩,?_⟩
    · by_contra hni
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (hc.symm ▸ hm.positive : 0 < P.card)
      have hi' : x ∈ (canopy h I : Set α) := hs hx
      rw [canopy_coe] at hi'
      exact Set.disjoint_left.mp (forestSet_disjoint h hni) (hi hx) hi'
    · apply Finset.coe_injective
      rw [coe_labels,hu]
  have eq : (fun A : Finset α => cutSpan C ↑(P ∪ A)) = fun A => centerSpan h ↑(P ∪ A) := by
    funext A
    symm
    apply centerSpan_eq_cutSpan h (hm.noBalanced hl)
    intro i hi
    exact hh i ((Finset.coe_subset.mpr Finset.subset_union_left).trans hi)
  rw [eq]
  exact center_score_zero hm hl P _ (by omega) ht L

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {I : Finset ↥(arms h)} {m n p : ℕ}

noncomputable def armLaw (h : ValidCuts o C) (i : ↥(arms h)) : W :=
  uword C (labels (armSet h i))

noncomputable def otherHist (h : ValidCuts o C) (I : Finset ↥(arms h)) (i : ↥(arms h)) : W :=
  shift i.val.2 (canopyHist h (I.erase i))

omit [DecidableEq α] in
theorem bigArm_mem {i : ↥(arms h)} (hi : i ∈ bigArms h I m) :
    labels (armSet h i) ∈ (canopy h I).powersetCard m := by
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_powersetCard.mpr ⟨fun x hx => mem_labels.mpr
    ((mem_forestSet h I x).mpr ⟨i,hi,mem_labels.mp hx⟩),(labels_card _).trans hc⟩

omit [DecidableEq α] in
theorem armLabels_injective (h : ValidCuts o C) :
    Function.Injective (fun i => labels (armSet h i)) := by
  intro i j he
  have hh := congrArg (fun T : Finset α => (T : Set α)) he
  simp only [coe_labels] at hh
  exact Subtype.ext (h.unique_weight (mem_arms.mp i.property).1 (mem_arms.mp j.property).1 hh)

theorem LargestSmall.complement (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hn : m < n) (he : m+n = (canopy h I).card) (L : Test n) :
    EvansWord.terminal L (uword C (canopy h I)) =
      ∑ i ∈ bigArms h I m, score L (otherHist h I i) • armLaw h i := by
  rw [uword,terminal_hist L he]
  symm
  refine Finset.sum_of_injOn _ (armLabels_injective h).injOn (fun _ hi => bigArm_mem hi) ?_ ?_
  · intro P hp hx
    rw [hm.prefix_kill hl hn he L hp hx,zero_smul]
  · intro i hi
    rw [hm.prefix_arm hl (Finset.mem_coe.mp hi)]
    rfl

theorem LargestSmall.other_stem (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hn : m < n+1) (he : m+(n+1) = (canopy h I).card) {i : ↥(arms h)} (hi : i ∈ bigArms h I m) :
    score (stemTest n) (otherHist h I i) = armStem h i * (↑(n+1).factorial : ℚ) := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp (bigArm_mem hi)
  have hh : (canopy h (I.erase i)).card = n+1 := by
    rw [← canopy_remove (Finset.mem_filter.mp hi).1,Finset.card_sdiff_of_subset hs,hc]
    omega
  have hz : score (stemTest n) (canopyHist h (I.erase i)) = 0 := by
    simpa [canopyHist] using center_score_zero hm hl ∅ _ (by omega) hh (stemTest n)
  have hp : Pure (n+1) (canopyHist h (I.erase i)) := by
    rw [← hh]
    exact pure_hist _ _
  rw [otherHist,stem_shift _ hp,hz,canopyHist,mass_hist,mul_one,zero_add]
  rfl

theorem LargestSmall.complement_stem (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hn : m < n+1) (he : m+(n+1) = (canopy h I).card) :
    EvansWord.terminal (stemTest n) (uword C (canopy h I)) =
      (↑(n+1).factorial : ℚ) • ∑ i ∈ bigArms h I m, armStem h i • armLaw h i := by
  rw [hm.complement hl hn he,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hm.other_stem hl hn he hi,mul_comm,mul_smul]

theorem LargestSmall.repeated_complement (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hn : m < n) (he : p*m+(m+n) = Fintype.card α) (L : Test n) :
    EvansWord.terminal L (deleted h m p) =
      ∑ J ∈ (maximalArms h m).powersetCard p, (∏ j ∈ J,armStem h j) •
        ∑ i ∈ maximalArms h m \ J, score L (otherHist h Jᶜ i) • armLaw h i := by
  rw [deleted,map_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
  have hh := forestSet_sdiff_card (I := Finset.univ) (m := m) hs
  rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,hc,
    ← Finset.compl_eq_univ_sdiff] at hh
  rw [map_smul,hm.complement hl hn (by rw [canopy_card];omega),maximalArms_sdiff]

theorem sum_sdiff_swap {ι M : Type} [DecidableEq ι] [AddCommMonoid M]
    (E : Finset ι) (p : ℕ) (F : Finset ι → ι → M) :
    (∑ J ∈ E.powersetCard p, ∑ i ∈ E \ J, F J i) =
      ∑ i ∈ E, ∑ J ∈ (E.erase i).powersetCard p, F J i := by
  rw [Finset.sum_sigma' _ (fun J => E \ J), Finset.sum_sigma' _ (fun i => (E.erase i).powersetCard p)]
  refine Finset.sum_nbij' (fun x => ⟨x.2,x.1⟩) (fun x => ⟨x.2,x.1⟩)
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hx ⊢
    exact ⟨hx.2.1,(fun j hj => Finset.mem_erase.mpr ⟨fun e => hx.2.2 (e ▸ hj),hx.1.1 hj⟩),hx.1.2⟩
  · rintro ⟨i,J⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨hx.2.1.trans (Finset.erase_subset i E),hx.2.2⟩,hx.1,
      fun hi => Finset.notMem_erase i E (hx.2.1 hi)⟩

noncomputable def weightedArms (h : ValidCuts o C) (m p : ℕ) :=
  ∑ i ∈ maximalArms h m,
    (armStem h i * esp ((maximalArms h m).erase i) (armStem h) p) • armLaw h i

theorem LargestSmall.repeated_complement_stem (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hn : m < n+1) (he : p*m+(m+(n+1)) = Fintype.card α) :
    EvansWord.terminal (stemTest n) (deleted h m p) =
      (↑(n+1).factorial : ℚ) • weightedArms h m p := by
  rw [deleted,map_sum]
  trans (↑(n+1).factorial : ℚ) •
    ∑ J ∈ (maximalArms h m).powersetCard p, ∑ i ∈ maximalArms h m \ J,
      ((∏ j ∈ J,armStem h j) * armStem h i) • armLaw h i
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    have hh := forestSet_sdiff_card (I := Finset.univ) (m := m) hs
    rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,hc,
      ← Finset.compl_eq_univ_sdiff] at hh
    rw [map_smul,hm.complement_stem hl hn (by rw [canopy_card];omega),maximalArms_sdiff,
      smul_comm,Finset.smul_sum]
    simp only [mul_smul]
  · rw [sum_sdiff_swap]
    congr 1
    unfold weightedArms
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm,esp,Finset.sum_mul,Finset.sum_smul]

theorem weightedArms_eq {D : Set (Set α × ℕ)} {b : α} {k : ValidCuts b D}
    (hm : LargestSmall h m) (hn : LargestSmall k m) (hl : 2*m < Fintype.card α)
    (hu : uword C Finset.univ = uword D Finset.univ)
    (hp : (p+2)*m < Fintype.card α) : weightedArms h m p = weightedArms k m p := by
  rw [Nat.add_mul] at hp
  let n := Fintype.card α - (p*m+m+1)
  have hx : m < n+1 := by unfold n;omega
  have he : p*m+(m+(n+1)) = Fintype.card α := by unfold n;omega
  have hh := hm.repeated_complement_stem hl hx he
  rw [deleted_eq hm hn hl hu (by rw [Nat.add_mul];omega),
    hn.repeated_complement_stem hl hx he] at hh
  exact smul_right_injective W (show (↑(n+1).factorial : ℚ) ≠ 0 by positivity) hh.symm

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical

theorem esp_erase {ι : Type} [DecidableEq ι] {E : Finset ι} {i : ι}
    (hi : i ∈ E) (a : ι → ℚ) (p : ℕ) :
    esp E a (p+1) = esp (E.erase i) a (p+1) + a i * esp (E.erase i) a p := by
  have he := Finset.powersetCard_succ_insert (Finset.notMem_erase i E) p
  rw [Finset.insert_erase hi] at he
  have hn {J : Finset ι} {j : ℕ} (hj : J ∈ (E.erase i).powersetCard j) : i ∉ J :=
    fun h => Finset.notMem_erase i E ((Finset.mem_powersetCard.mp hj).1 h)
  have hd : Disjoint ((E.erase i).powersetCard (p+1))
      (((E.erase i).powersetCard p).image (insert i)) := by
    apply Finset.disjoint_left.mpr
    intro J hJ hJ'
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hJ'
    exact hn hJ (Finset.mem_insert_self _ _)
  unfold esp
  rw [he,Finset.sum_union hd,Finset.mul_sum]
  congr 1
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun J hJ => Finset.prod_insert (hn hJ)
  · intro J hJ K hK he
    have ht := congrArg (fun T : Finset ι => T.erase i) he
    simpa [hn hJ,hn hK] using ht

variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p : ℕ}

omit [Fintype α] [DecidableEq α] in
theorem esp_last (h : ValidCuts o C) (hc : (maximalArms h m).card = p+1)
    {i : ↥(arms h)} (hi : i ∈ maximalArms h m) :
    esp ((maximalArms h m).erase i) (armStem h) p =
      ∏ j ∈ (maximalArms h m).erase i, armStem h j := by
  have hh : ((maximalArms h m).erase i).card = p := by rw [Finset.card_erase_of_mem hi,hc];rfl
  rw [esp,← hh,Finset.powersetCard_self,Finset.sum_singleton]

omit [Fintype α] [DecidableEq α] in
theorem esp_full (h : ValidCuts o C) (hc : (maximalArms h m).card = p) :
    stemElementary h m p = ∏ j ∈ maximalArms h m, armStem h j := by
  rw [stemElementary,← hc,Finset.powersetCard_self,Finset.sum_singleton]
  rfl

theorem weightedArms_top (h : ValidCuts o C) (hc : (maximalArms h m).card = p+1) :
    weightedArms h m p =
      stemElementary h m (p+1) • ∑ i ∈ maximalArms h m, armLaw h i := by
  rw [weightedArms,Finset.smul_sum,esp_full h hc]
  apply Finset.sum_congr rfl
  intro i hi
  rw [esp_last h hc hi,Finset.mul_prod_erase _ _ hi]

noncomputable def lastArms (h : ValidCuts o C) (m : ℕ) :=
  ∑ i ∈ maximalArms h m, (∏ j ∈ (maximalArms h m).erase i,armStem h j) • armLaw h i

theorem weightedArms_previous (h : ValidCuts o C) (hc : (maximalArms h m).card = p+2) :
    lastArms h m + weightedArms h m p =
      stemElementary h m (p+1) • ∑ i ∈ maximalArms h m, armLaw h i := by
  rw [lastArms,weightedArms,← Finset.sum_add_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← add_smul,← esp_last h hc hi,← esp_erase hi]
  rfl

theorem lastArms_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hc : (maximalArms h m).card = p+2) (hp : (p+3)*m < Fintype.card α) :
    lastArms h m = lastArms k m := by
  have he := stemElementary_all hm hn hl hu
  have hc' := (le_antisymm (esp_card_le he) (esp_card_le (fun j => (he j).symm))).symm.trans hc
  have hh := weightedArms_eq hm hn hl hu (p := p+1) hp
  rw [weightedArms_top h hc,weightedArms_top k hc',← he] at hh
  have hz : stemElementary h m (p+2) ≠ 0 := by
    rw [esp_full h hc]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (armStem_pos h i).ne')
  have hs := smul_right_injective W hz hh
  have hg := weightedArms_previous h hc
  rw [weightedArms_eq hm hn hl hu (by rw [Nat.add_mul] at hp ⊢;omega),he,hs,
    ← weightedArms_previous k hc'] at hg
  exact add_right_cancel hg

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m : ℕ} {I : Finset ↥(arms h)}

noncomputable def specZero : B →+* ℚ[X] := mapRingHom (evalRingHom (0 : ℚ))

theorem specZero_smul (a : ℚ) (F : B) : specZero (a • F) = a • specZero F := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul]
  simp [specZero]

theorem eval_one_smul (a : ℚ) (F : B) : eval 1 (a • F) = a • eval 1 F := by
  change evalRingHom (1 : K) (a • F) = a • evalRingHom (1 : K) F
  rw [Algebra.smul_def,Algebra.smul_def,map_mul]
  simp

omit [Fintype α] [DecidableEq α] in
theorem subsetPoly_degree (S : Finset α) (f : Finset α → ℕ) :
    (subsetPoly S f).natDegree ≤ S.card := by
  apply natDegree_sum_le_of_forall_le
  intro A hA
  unfold pointTerm
  apply le_trans (natDegree_C_mul_le _ _)
  rw [natDegree_pow,show (X-1 : B).natDegree = 1 by simpa using natDegree_X_sub_C (R := K) 1,mul_one]
  exact Finset.card_le_card (Finset.mem_powerset.mp hA)

noncomputable def canopyPoly (h : ValidCuts o C) (I : Finset ↥(arms h)) :=
  ∏ i ∈ I, plantedPoly C (armSet h i)

theorem armPlant_poly (h : ValidCuts o C) (i : ↥(arms h)) :
    ∃ t : Branch, plantedPoly C (armSet h i) = t.poly ∧ t.size = (armSet h i).ncard := by
  obtain ⟨t,ht⟩ := h.realizes (S := armSet h i) (s := i.val.2) (mem_arms.mp i.property).1
  exact ⟨t,by rw [plantedPoly,plantedHist,ht.hist_eq_full h,moment_full],ht.size⟩

theorem canopy_eval (h : ValidCuts o C) (I : Finset ↥(arms h)) :
    eval 1 (canopyPoly h I) = 1 := by
  change evalRingHom (1 : K) (∏ i ∈ I, plantedPoly C (armSet h i)) = 1
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i _
  obtain ⟨t,ht,_⟩ := armPlant_poly h i
  rw [ht]
  exact t.eval_one

theorem canopy_spec (h : ValidCuts o C) (I : Finset ↥(arms h)) :
    specZero (canopyPoly h I) = X ^ (canopy h I).card := by
  induction I using Finset.induction_on with
  | empty => simp [canopyPoly,forestSet]
  | @insert i I hi ih =>
    have he : specZero (plantedPoly C (armSet h i)) = X ^ (armSet h i).ncard := by
      obtain ⟨t,ht,hs⟩ := armPlant_poly h i
      rw [ht,← hs]
      exact t.specialize
    rw [canopyPoly,Finset.prod_insert hi,map_mul,he,← canopyPoly,ih,canopy_card,canopy_card,
      forestSet_insert,Set.ncard_union_eq (forestSet_disjoint h hi),pow_add]

theorem canopy_degree (h : ValidCuts o C) (I : Finset ↥(arms h)) :
    (canopyPoly h I).natDegree = (canopy h I).card := by
  apply le_antisymm
  · rw [canopyPoly,← forest_product,moment_hist_subsetPoly _ _
      (fun _ _ hs => centerSpan_mono h (Finset.coe_subset.mpr hs)) (by simp [centerSpan])]
    exact subsetPoly_degree _ _
  · have hh : (specZero (canopyPoly h I)).natDegree ≤ (canopyPoly h I).natDegree :=
      natDegree_map_le
    rwa [canopy_spec,natDegree_X_pow] at hh

theorem canopy_factor (h : ValidCuts o C) (hn : NoBalanced C) (I : Finset ↥(arms h)) :
    canopyPoly h I ∣ centerPoly h := by
  have he : centerPoly h = canopyPoly h Finset.univ := by
    rw [canopyPoly,← forest_product,forestSet_univ h hn]
    rfl
  rw [he,canopyPoly,canopyPoly]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ I)

theorem LargestSmall.canopy_gap (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (I : Finset ↥(arms h)) :
    (canopyPoly h I - unrootedPoly C (forestSet h I)).natDegree ≤ m := by
  rw [canopyPoly,← forest_product,unrootedPoly,uword]
  exact moment_degree_of_agree (fun _ _ hs => centerSpan_mono h (Finset.coe_subset.mpr hs))
    (fun _ _ hs => cutSpan_mono h.finite (Finset.coe_subset.mpr hs)) (by simp [centerSpan])
    (by simp [cutSpan_nil]) _ (fun _ _ hc => hm.centerSpan_large hl (by rwa [Set.ncard_coe_finset]))

theorem canopy_add (h : ValidCuts o C) (hn : NoBalanced C) {i : ↥(arms h)} (hi : i ∉ I) :
    unrootedPoly C (forestSet h (insert i I)) =
      unrootedPoly C (forestSet h I) + unrootedPoly C (armSet h i) - 1 +
        (canopyPoly h I - 1) * (plantedPoly C (armSet h i) - 1) := by
  have hh := forest_correction h hn (insert i I)
  rw [Finset.prod_insert hi,Finset.sum_insert hi,← forest_correction h hn I] at hh
  unfold canopyPoly
  linear_combination -hh

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## A determinant bound for unequal heavy stems -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial

theorem cramer_zero {p q x : B} {d : ℕ} (hd : 0 < d)
    (hp : d ≤ (specZero p).natDegree) (hq : q.natDegree ≤ d) (hx : eval 1 x = 0)
    (he : p*x = q) : x = 0 := by
  have h : (specZero p).natDegree ≤ p.natDegree := natDegree_map_le
  have hn : p ≠ 0 := by intro he;rw [he,map_zero,natDegree_zero] at hp;omega
  by_contra hu
  rw [← he,natDegree_mul hn hu] at hq
  have hh := eq_C_of_natDegree_eq_zero (show x.natDegree = 0 by omega)
  rw [hh,eval_C] at hx
  exact hu (hh.trans (by rw [hx,map_zero]))

def Limited (d : ℕ) (x : B) := x.natDegree ≤ d

theorem Limited.add {d : ℕ} {x y : B} (hx : Limited d x) (hy : Limited d y) : Limited d (x+y) :=
  natDegree_add_le _ _ |>.trans (max_le hx hy)

theorem Limited.sub {d : ℕ} {x y : B} (hx : Limited d x) (hy : Limited d y) : Limited d (x-y) :=
  natDegree_sub_le _ _ |>.trans (max_le hx hy)

theorem Limited.mul {d n : ℕ} {x y : B} (hx : Limited d x) (hy : Limited n y) :
    Limited (d+n) (x*y) := natDegree_mul_le.trans (Nat.add_le_add hx hy)

theorem Limited.nat {d : ℕ} {x : B} (hx : Limited d x) (a : ℕ) :
    Limited d (a*x) := by
  have h : Limited 0 (a : B) := by simp [Limited]
  simpa using h.mul hx

theorem cramer {n m : ℕ} {A B' C D x y u v : B} (hn : 0 < n)
    (ha : Limited n A) (hb : Limited n B') (hc : Limited m C) (hd : Limited m D)
    (hu : Limited n u) (hv : Limited m v)
    (he : n+m ≤ (specZero (A*D - B'*C)).natDegree) (hx : eval 1 x = 0) (hy : eval 1 y = 0)
    (h1 : A*x + B'*y = u) (h2 : C*x + D*y = v) : x = 0 ∧ y = 0 := by
  have hn' : 0 < n+m := by omega
  constructor
  · apply cramer_zero hn' he ((hu.mul hd).sub (hb.mul hv)) hx
    linear_combination D*h1 - B'*h2
  · apply cramer_zero hn' he ((ha.mul hv).sub (hu.mul hc)) hy
    linear_combination A*h2 - C*h1

theorem degree_diff (d : ℕ) (hd : 0 < d) : (X^d-1 : ℚ[X]).natDegree = d := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one,natDegree_X_pow];exact hd),
    natDegree_X_pow]

theorem degree_det {n m : ℕ} {A B' C D : B} {a b : ℕ} {G H : ℚ[X]}
    (hne : a ≠ b) (ha : specZero A = G) (hb : specZero B' = G)
    (hc : specZero C = a*H) (hd : specZero D = b*H)
    (hg : G.natDegree = n) (hh : H.natDegree = m) (hp : 0 < n) (hq : 0 < m) :
    n+m ≤ (specZero (A*D-B'*C)).natDegree := by
  have hx : G ≠ 0 := by intro he;rw [he,natDegree_zero] at hg;omega
  have hy : H ≠ 0 := by intro he;rw [he,natDegree_zero] at hh;omega
  have hz : (b : ℚ[X]) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  rw [map_sub,map_mul,map_mul,ha,hb,hc,hd,
    show G*(b*H)-G*(a*H) = G*H*((b : ℚ[X])-a) by ring,
    natDegree_mul (mul_ne_zero hx hy) hz,natDegree_mul hx hy,hg,hh]
  omega

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial

theorem Limited.raise {d m : ℕ} {x : B} (hx : Limited d x) (h : d ≤ m) : Limited m x :=
  le_trans hx h

theorem inexact_solve {a b d : ℕ} {G H q x y u v r t p z e f : B}
    (ha : a ≠ b) (hd : 0 < d)
    (hg : specZero G = X^d) (hh : specZero H = X^d) (hq : specZero q = 1)
    (hg' : Limited d G) (hh' : Limited d H) (hq' : Limited 0 q)
    (he : Limited d e) (hf : Limited d f) (hx : eval 1 x = 0) (hy : eval 1 y = 0)
    (hu : u + v = 0) (hr : a*r + b*t = 0) (hp : b*p + a*z = 0)
    (h1 : u - r - e = (G-1)*x) (h2 : v - t - f = (H-1)*y)
    (h3 : p - u - f = q*G*(H-1)*x) (h4 : z - v - e = q*H*(G-1)*y)
    (hsep : (r = 0 ∧ t = 0) ∨ (p = 0 ∧ z = 0)) : x = 0 ∧ y = 0 := by
  have h0 : Limited d 1 := by simp [Limited]
  have hj : Limited (d+d) (q*G*(H-1)) := by simpa using (hq'.mul hg').mul (hh'.sub h0)
  have hk : Limited (d+d) (q*H*(G-1)) := by simpa using (hq'.mul hh').mul (hg'.sub h0)
  have hl := ((hg'.sub h0).raise (Nat.le_add_right d d)).add hj
  have hm := ((hh'.sub h0).raise (Nat.le_add_right d d)).add hk
  have hs : Limited d (0 - (e+f)) := (show Limited d 0 by simp [Limited]).sub (he.add hf)
  have h2d : Limited (d+d) ((a+b:B)*(0-(e+f))) := by
    rw [← Nat.cast_add];exact (hs.nat _).raise (by omega)
  have hs1 : specZero (G-1+q*G*(H-1)) = X^(d+d)-1 := by
    simp only [map_add,map_mul,map_sub,hq,hg,hh,map_one,pow_add];ring
  have hs2 : specZero (H-1+q*H*(G-1)) = X^(d+d)-1 := by
    simp only [map_add,map_mul,map_sub,hq,hg,hh,map_one,pow_add];ring
  have hd' : 0 < d+d := by omega
  rcases hsep with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply cramer hd (hg'.sub h0) (hh'.sub h0) (hl.nat b) (hm.nat a) hs h2d _ hx hy
    · linear_combination hu - h1 - h2
    · linear_combination hp - b*(h1+h3) - a*(h2+h4)
    · exact degree_det ha.symm (by rw [map_sub,map_one,hg]) (by rw [map_sub,map_one,hh])
        (by rw [map_mul,map_natCast,hs1]) (by rw [map_mul,map_natCast,hs2])
        (degree_diff d hd) (degree_diff _ hd') hd hd'
  · apply cramer hd' hj hk (hl.nat a) (hm.nat b) (hs.raise (by omega)) h2d _ hx hy
    · linear_combination -hu - h3 - h4
    · linear_combination -hr - a*(h1+h3) - b*(h2+h4)
    · have hdeg : (X^d*(X^d-1) : ℚ[X]).natDegree = d+d := by
        have hdg := degree_diff d hd
        have hn : (X^d-1 : ℚ[X]) ≠ 0 := by intro he;rw [he,natDegree_zero] at hdg;omega
        rw [natDegree_mul (by simp) hn,natDegree_X_pow,hdg]
      exact degree_det ha (by simp only [map_mul,map_sub,map_one,hq,hg,hh,one_mul])
        (by simp only [map_mul,map_sub,map_one,hq,hg,hh,one_mul])
        (by rw [map_mul,map_natCast,hs1]) (by rw [map_mul,map_natCast,hs2])
        hdeg (degree_diff _ hd') hd' hd'

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial

variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S R Y T P Q : Set α} {k d s a b : ℕ}
    {h : ValidCuts o C} {g : ValidCuts r D}

theorem weighted_U (h : (a : ℚ) • uword C (labels R) + (b : ℚ) • uword C (labels Y) =
      (a : ℚ) • uword D (labels P) + (b : ℚ) • uword D (labels Q)) :
    a*(unrootedPoly C R - unrootedPoly D P) + b*(unrootedPoly C Y - unrootedPoly D Q) = 0 := by
  have hh := congrArg moment h
  simp only [map_add,map_smul] at hh
  simp only [Nat.cast_smul_eq_nsmul,nsmul_eq_mul] at hh
  unfold unrootedPoly
  linear_combination hh

theorem Wing.degree_G (w : Wing h S R s k d a) : Limited d (plantedPoly C (S \ R)) := by
  rw [plantedPoly_eq h,← w.rest,← labels_card]; exact subsetPoly_degree _ _

theorem Wing.degree_U (w : Wing h S R s k d a) : Limited d (unrootedPoly C (S \ R)) := by
  rw [unrootedPoly_eq h,← w.rest,← labels_card]; exact subsetPoly_degree _ _

theorem Wing.spec_G (w : Wing h S R s k d a) :
    specZero (plantedPoly C (S \ R)) = X^d := by
  have hh := congrArg specZero w.poly
  have hs : specZero (coefY s) = 1 := by simp [coefY,specZero]
  have ht : specZero (plantedPoly C S) = X^(k+d) := planted_special h w.cut w.size
  have hu : specZero (plantedPoly C R) = X^k := planted_special h w.child w.number
  rw [map_sub,map_one,map_mul,hs,one_mul,map_sub,map_one,map_mul,ht,hu,pow_add] at hh
  exact mul_left_cancel₀ (by simp : (X:ℚ[X])^k ≠ 0) (sub_left_inj.mp hh.symm)

theorem Duo.false (z : Duo h g S R Y T P Q s k d a b) : False := by
  have hu : unrootedPoly C S + unrootedPoly C Sᶜ =
      unrootedPoly D T + unrootedPoly D Tᶜ := by
    simp only [unrootedPoly,← map_add,z.u.sum]
  have h1 : plantedPoly C (S \ R) = plantedPoly D (T \ P) := congrArg moment z.left
  have h2 : plantedPoly C (Sᶜ \ Y) = plantedPoly D (Tᶜ \ Q) := congrArg moment z.right
  obtain ⟨hx,hv⟩ := z.w.obs z.v z.u.obs
  suffices he : plantedPoly C R - plantedPoly D P = 0 ∧ plantedPoly C Y - plantedPoly D Q = 0 by
    apply z.no (z.w.conclude z.v z.u ?_)
    rw [body,body,h1,h2,sub_eq_zero.mp he.1,sub_eq_zero.mp he.2]
  apply inexact_solve z.ne z.w.west.pos z.w.west.spec_G z.w.east.spec_G
    (q := coefY s) (by simp [specZero,coefY]) z.w.west.degree_G z.w.east.degree_G
    (by simp [Limited,coefY]) (z.w.west.degree_U.sub z.v.west.degree_U)
    (z.w.east.degree_U.sub z.v.east.degree_U)
    (by simp [planted_eval h,planted_eval g]) (by simp [planted_eval h,planted_eval g])
    (r := unrootedPoly C R - unrootedPoly D P) (t := unrootedPoly C Y - unrootedPoly D Q)
    (u := unrootedPoly C S - unrootedPoly D T) (v := unrootedPoly C Sᶜ - unrootedPoly D Tᶜ)
    (p := unrootedPoly C Yᶜ - unrootedPoly D Qᶜ) (z := unrootedPoly C Rᶜ - unrootedPoly D Pᶜ)
  · linear_combination hu
  · exact weighted_U hx
  · rw [add_comm]; exact weighted_U hv
  · have ht := z.v.west.fork.unrooted
    rw [← h1] at ht
    linear_combination z.w.west.fork.unrooted - ht
  · have ht := z.v.east.fork.unrooted
    rw [← h2] at ht
    linear_combination z.w.east.fork.unrooted - ht
  · have ht := z.v.V
    rw [← h1,← h2] at ht
    linear_combination z.w.V - ht
  · have ht := z.v.swapV
    rw [← h1,← h2] at ht
    linear_combination z.w.swapV - ht
  · simpa only [sub_eq_zero,and_comm] using z.separate

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Distinguishing overlapping leading terms -/

namespace EvansWord

variable {x y u v w z : W} {a b c d k j s t : ℕ} {r q : ℚ}

theorem Weight.smul (h : Weight k x) (r : ℚ) : Weight k (r • x) :=
  fun _ hv => h _ (fun hh => hv (by simp [hh]))

theorem Weight.add (h : Weight k x) (g : Weight k y) : Weight k (x+y) := by
  intro v hv
  by_cases he : x v = 0
  · exact g _ (by simpa [he] using hv)
  exact h _ he

theorem Leading.combine (h : Leading k r x z) (g : Leading k q y w) :
    ∃ u, Leading k (r+q) u (z+w) := by
  have hp := add_pos h.pos g.pos
  refine ⟨(r+q)⁻¹ • (r • x + q • y),((h.weight.smul _).add (g.weight.smul _)).smul _,?_,hp,?_⟩
  · rw [map_smul,map_add,map_smul,map_smul,h.norm,g.norm];simp only [smul_eq_mul,mul_one,inv_mul_cancel₀ hp.ne']
  · rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul,add_sub_add_comm]
    exact h.rest.add g.rest

theorem Leading.before (h : Leading k r x z) (g : Leading j q y w) (hk : k < j) :
    Leading k r x (z+w) := by
  refine ⟨h.weight,h.norm,h.pos,?_⟩
  rw [add_sub_right_comm];exact h.rest.add (g.lower.weaken hk)

noncomputable def grade (k : ℕ) : Op :=
  Finsupp.linearCombination ℚ fun w => if w.sum = k then atom w else 0

theorem Weight.grade_eq (h : Weight k x) (j : ℕ) : grade j x = if k = j then x else 0 := by
  refine on_supported (P := fun x => grade j x = if k = j then x else 0) ?_ ?_ ?_ ?_
  · simp
  · intro y z hy hz; rw [map_add,hy,hz]; split <;> simp
  · intro a y hy; rw [map_smul,hy];split <;> simp
  · intro w hw; simp [grade,atom,h _ hw]

theorem shifted_grade (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t)
    (hx : UnitWord x) (hw : Weight k x) (a : ℕ) :
    grade (t+k) (firstSignal s a x) =
      if a = t then -((s : ℚ) • shift t x) else 0 := by
  have hz : k ≠ t+k := by omega
  rw [firstSignal,map_sub,map_sub,map_smul,map_smul,map_smul,hw.grade_eq,
    (hw.shifted hx.nonempty s).grade_eq,(hw.shifted hx.nonempty a).grade_eq]
  by_cases ha : a = t
  · simp [ha,hz,hne,ht.ne']
  · simp [ha,hz,hne,ht.ne']

theorem tie_grade (hs : 0 < s) (ht : 0 < t) (hne : t ≠ s)
    (hx : UnitWord x) (hy : UnitWord y) (hu : UnitWord u) (hv : UnitWord v)
    (h1 : Weight k x) (h2 : Weight k y) (h3 : Weight k u) (h4 : Weight k v)
    (he : firstSignal s a x + firstSignal s b y = firstSignal s c u + firstSignal s d v) :
    (if a = t then x else 0) + (if b = t then y else 0) =
      (if c = t then u else 0) + (if d = t then v else 0) := by
  have hh := congrArg (grade (t+k)) he
  rw [map_add,map_add,shifted_grade hs ht hne.symm hx h1,shifted_grade hs ht hne.symm hy h2,
    shifted_grade hs ht hne.symm hu h3,shifted_grade hs ht hne.symm hv h4] at hh
  apply shift_inj t
  apply smul_right_injective _ (by positivity : (s : ℚ) ≠ 0)
  apply neg_injective
  have hneg (P : Prop) [Decidable P] (x : W) : -(if P then x else 0) = if P then -x else 0 := by split <;> simp
  simpa only [map_add,apply_ite (shift t),map_zero,smul_add,smul_ite,smul_zero,neg_add,hneg,
    neg_zero] using hh

theorem tie_total (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : UnitWord x) (hy : UnitWord y) (hu : UnitWord u) (hv : UnitWord v)
    (h1 : Weight k x) (h2 : Weight k y) (h3 : Weight k u) (h4 : Weight k v)
    (he : firstSignal s a x + firstSignal s b y = firstSignal s c u + firstSignal s d v) :
    x+y = u+v := by
  have hg := congrArg (grade k) he
  have hdg (a : ℕ) (ha : 0 < a) (x : W) (hx : UnitWord x) (h : Weight k x) :
      grade k (firstSignal s a x) = ((a : ℚ)+s) • x := by
    rw [firstSignal,map_sub,map_sub,map_smul,map_smul,map_smul,h.grade_eq,
      (h.shifted hx.nonempty s).grade_eq,(h.shifted hx.nonempty a).grade_eq]
    simp [ha.ne',hs.ne']
  rw [map_add,map_add,hdg a ha x hx h1,hdg b hb y hy h2,
    hdg c hc u hu h3,hdg d hd v hv h4] at hg
  have hm (t : ℕ) (ht : 0 < t) :
      ((t : ℚ) - s) • ((if a = t then x else 0) + (if b = t then y else 0)) =
      ((t : ℚ) - s) • ((if c = t then u else 0) + (if d = t then v else 0)) := by
    by_cases hn : t = s
    · simp [hn]
    rw [tie_grade hs ht hn hx hy hu hv h1 h2 h3 h4 he]
  let F := ({a,b,c,d} : Finset ℕ)
  have hsum := Finset.sum_congr (s₁ := F) rfl (fun i hi => hm i (by
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hi;omega))
  simp only [smul_add,smul_ite,smul_zero,Finset.sum_add_distrib] at hsum
  simp [F] at hsum
  apply smul_right_injective _ (by positivity : (2:ℚ)*s ≠ 0)
  change ((2:ℚ)*s) • (x+y) = ((2:ℚ)*s) • (u+v)
  rw [← sub_eq_zero]
  have hz := congrArg₂ (fun (x y : W) => x-y) hg hsum
  simp only [add_smul,sub_smul] at hz
  rw [← sub_eq_zero] at hz
  rw [show ((2:ℚ)*s) • (x+y) - ((2:ℚ)*s) • (u+v) =
      ((((a:ℚ) • x + (s:ℚ) • x) + ((b:ℚ) • y + (s:ℚ) • y)) -
       (((a:ℚ) • x - (s:ℚ) • x) + ((b:ℚ) • y - (s:ℚ) • y))) -
      ((((c:ℚ) • u + (s:ℚ) • u) + ((d:ℚ) • v + (s:ℚ) • v)) -
       (((c:ℚ) • u - (s:ℚ) • u) + ((d:ℚ) • v - (s:ℚ) • v))) by module]
  exact hz

end EvansWord

namespace EvansWord
variable {x y u v : W} {a b c d k j i l s : ℕ}

def Coincide (a b c d : ℕ) (x y u v : W) :=
  a = c ∧ b = d ∧ x+y = u+v ∧ (a ≠ b → x = u ∧ y = v)

def EitherPair (a b c d : ℕ) (x y u v : W) :=
  Coincide a b c d x y u v ∨ Coincide a b d c x y v u

theorem EitherPair.rev (h : EitherPair a b c d x y u v) : EitherPair a b d c x y v u := h.symm

theorem EitherPair.flip (h : EitherPair a b c d x y u v) : EitherPair b a c d y x u v := by
  rcases h with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
  · exact Or.inr ⟨h2,h1,by rw [add_comm,h3,add_comm],fun e => (h4 e.symm).symm⟩
  · exact Or.inl ⟨h2,h1,by rw [add_comm,h3,add_comm],fun e => (h4 e.symm).symm⟩

theorem tie_match (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hx : UnitWord x) (hy : UnitWord y) (hu : UnitWord u) (hv : UnitWord v)
    (h1 : Weight k x) (h2 : Weight k y) (h3 : Weight k u) (h4 : Weight k v)
    (he : firstSignal s a x + firstSignal s b y = firstSignal s a u + firstSignal s b v) :
    Coincide a b a b x y u v := by
  have ht := tie_total hs ha hb ha hb hx hy hu hv h1 h2 h3 h4 he
  refine ⟨rfl,rfl,ht,?_⟩
  intro hn
  by_cases h : a = s
  · have hh := tie_grade hs hb (by omega) hx hy hu hv h1 h2 h3 h4 he
    simp [hn] at hh
    exact ⟨add_right_cancel (by rw [ht,hh] : x+y = u+y),hh⟩
  · have hh := tie_grade hs ha h hx hy hu hv h1 h2 h3 h4 he
    simp [hn.symm] at hh
    exact ⟨hh,add_left_cancel (by rw [ht,hh] : x+y = x+v)⟩

theorem tie_pair (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : UnitWord x) (hy : UnitWord y) (hu : UnitWord u) (hv : UnitWord v)
    (h1 : Weight k x) (h2 : Weight k y) (h3 : Weight k u) (h4 : Weight k v)
    (ht : a+b=c+d)
    (he : firstSignal s a x + firstSignal s b y = firstSignal s c u + firstSignal s d v) :
    EitherPair a b c d x y u v := by
  have hcase : a = c ∨ a = d := by
    by_contra! hn
    have hne : b ≠ c := by omega
    have hne' : b ≠ d := by omega
    by_cases h : a = s
    · by_cases h' : b = s
      · have hh := congrArg mass (tie_grade hs hc (by omega) hx hy hu hv h1 h2 h3 h4 he)
        by_cases hh' : d = c <;>
          norm_num [hn.1,hne,hh',hu.mass_one,hv.mass_one] at hh
      · have hh := congrArg mass (tie_grade hs hb h' hx hy hu hv h1 h2 h3 h4 he)
        simp [show a ≠ b by omega,hne.symm,hne'.symm,hy.mass_one] at hh
    · have hh := congrArg mass (tie_grade hs ha h hx hy hu hv h1 h2 h3 h4 he)
      by_cases hh' : b = a <;>
        norm_num [hn.1.symm,hn.2.symm,hh',hx.mass_one,hy.mass_one] at hh
  rcases hcase with rfl|rfl
  · obtain rfl := Nat.add_left_cancel ht
    exact Or.inl (tie_match hs ha hb hx hy hu hv h1 h2 h3 h4 he)
  · have h : b = c := by omega
    subst c
    rw [add_comm (firstSignal s b u)] at he
    exact Or.inr (tie_match hs ha hb hx hy hv hu h1 h2 h4 h3 he)

theorem ordered_pair (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : UnitWord x) (hy : UnitWord y) (hu : UnitWord u) (hv : UnitWord v)
    (h1 : Weight k x) (h2 : Weight j y) (h3 : Weight i u) (h4 : Weight l v)
    (hk : k ≤ j) (hi : i ≤ l) (ht : a+b=c+d)
    (he : firstSignal s a x + firstSignal s b y = firstSignal s c u + firstSignal s d v) :
    EitherPair a b c d x y u v := by
  have ha' := first_leading s a hs ha h1 hx.mass_one hx.nonempty
  have hb' := first_leading s b hs hb h2 hy.mass_one hy.nonempty
  have hc' := first_leading s c hs hc h3 hu.mass_one hu.nonempty
  have hd' := first_leading s d hs hd h4 hv.mass_one hv.nonempty
  rcases hk.eq_or_lt with rfl|hk
  · obtain ⟨w,hw⟩ := ha'.combine hb'
    rw [he] at hw
    rcases hi.eq_or_lt with rfl|hi
    · obtain ⟨w',hw'⟩ := hc'.combine hd'
      obtain rfl := (hw.unique hw').1
      exact tie_pair hs ha hb hc hd hx hy hu hv h1 h2 h3 h4 ht he
    · have hh := (hw.unique (hc'.before hd' hi)).2.1
      have : a+s+(b+s) = c+s := by exact_mod_cast hh
      omega
  · have hw := ha'.before hb' hk
    rw [he] at hw
    rcases hi.eq_or_lt with rfl|hi
    · obtain ⟨w',hw'⟩ := hc'.combine hd'
      have hh := (hw.unique hw').2.1
      have : a+s = c+s+(d+s) := by exact_mod_cast hh
      omega
    · obtain ⟨_,hh,hxu⟩ := hw.unique (hc'.before hd' hi)
      have h : a = c := by exact_mod_cast add_right_cancel hh
      subst c
      obtain rfl := Nat.add_left_cancel ht
      rw [hxu] at he
      rw [add_left_cancel he] at hb'
      have hyv := (hb'.unique hd').2.2
      exact Or.inl ⟨rfl,rfl,by rw [hxu,hyv],fun _ => ⟨hxu,hyv⟩⟩

theorem mixed_pair (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : UnitWord x) (hy : UnitWord y) (hu : UnitWord u) (hv : UnitWord v)
    (ht : a+b=c+d)
    (he : firstSignal s a x + firstSignal s b y = firstSignal s c u + firstSignal s d v) :
    EitherPair a b c d x y u v := by
  obtain ⟨k,h1⟩ := hx.total
  obtain ⟨j,h2⟩ := hy.total
  obtain ⟨i,h3⟩ := hu.total
  obtain ⟨l,h4⟩ := hv.total
  rcases le_total k j with hk|hk <;> rcases le_total i l with hi|hi
  · exact ordered_pair hs ha hb hc hd hx hy hu hv h1 h2 h3 h4 hk hi ht he
  · rw [add_comm (firstSignal s c u)] at he
    exact (ordered_pair hs ha hb hd hc hx hy hv hu h1 h2 h4 h3 hk hi (by omega) he).rev
  · rw [add_comm (firstSignal s a x)] at he
    exact (ordered_pair hs hb ha hc hd hy hx hu hv h2 h1 h3 h4 hk hi (by omega) he).flip
  · rw [add_comm (firstSignal s a x),add_comm (firstSignal s c u)] at he
    exact (ordered_pair hs hb ha hd hc hy hx hv hu h2 h1 h4 h3 hk hi (by omega) he).rev.flip

theorem not_single (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hx : UnitWord x) (hy : UnitWord y) (hu : UnitWord u) (ht : a+b=c)
    (he : firstSignal s a x + firstSignal s b y = firstSignal s c u) : False := by
  obtain ⟨k,h1⟩ := hx.total
  obtain ⟨j,h2⟩ := hy.total
  obtain ⟨i,h3⟩ := hu.total
  have ha' := first_leading s a hs ha h1 hx.mass_one hx.nonempty
  have hb' := first_leading s b hs hb h2 hy.mass_one hy.nonempty
  have hc' := first_leading s c hs (by omega) h3 hu.mass_one hu.nonempty
  rw [← he] at hc'
  rcases lt_trichotomy k j with hk|rfl|hk
  · have hh := ((ha'.before hb' hk).unique hc').2.1
    have : a+s = c+s := by exact_mod_cast hh
    omega
  · obtain ⟨w,hw⟩ := ha'.combine hb'
    have : a+s+(b+s) = c+s := by exact_mod_cast (hw.unique hc').2.1
    omega
  · rw [add_comm (firstSignal s a x)] at hc'
    have hh := ((hb'.before ha' hk).unique hc').2.1
    have : b+s = c+s := by exact_mod_cast hh
    omega
end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S R Y T P Q : Set α} {k d s a b : ℕ}
    {h : ValidCuts o C} {g : ValidCuts r D}

noncomputable def hear (h : ValidCuts o C) (S : Set α) (s k : ℕ) :=
  ∑ p ∈ (slices h k).filter (fun p => p.1 ⊆ S),
    firstSignal s p.2 (plantedHist C (S \ p.1))

theorem Mid.receive (w : Mid h S s k d) :
    twist (stemTest (k-1)).op (atom []) (plantedHist C S) -
      (s : ℚ) • tails k (uword C (labels S)) = (k.factorial : ℚ) • hear h S s k := by
  have hk := w.pos.trans w.large
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let E := sideFamily h S
  have hr := sideFamily_rooted h w.cut
  have hm (q : Set α × ℕ) (hq : q ∈ proper E (labels S) s) : q.1.ncard ≤ k+1 := by
    have ht := (hr.proper_size (Finset.mem_of_mem_erase hq)).mp hq
    rw [labels_card,w.size] at ht
    exact Nat.le_of_lt_succ (w.gap _ (mem_sideFamily.mp (Finset.mem_of_mem_erase hq)).1 ht)
  have he : (proper E (labels S) s).filter (fun q => q.1.ncard = k+1) =
      (slices h (k+1)).filter (fun q => q.1 ⊆ S) := by
    ext p
    simp only [Finset.mem_filter,mem_slices]
    constructor
    · rintro ⟨hp,hp'⟩
      obtain ⟨hh,hs⟩ := mem_sideFamily.mp (Finset.mem_of_mem_erase hp)
      exact ⟨⟨hh,hp'⟩,hs⟩
    · rintro ⟨⟨hh,hp'⟩,hs⟩
      refine ⟨(hr.proper_size (mem_sideFamily.mpr ⟨hh,hs⟩)).mpr ?_,hp'⟩
      rw [labels_card,w.size,hp']
      exact Nat.lt_add_of_pos_right w.pos
  have ht := hr.first_total k hm
  rw [he,sideFamily_active_hist h w.cut,sideFamily_hist h] at ht
  rw [Nat.succ_sub_one,ht,hear]
  congr 1
  refine Finset.sum_congr rfl ?_
  rintro ⟨R,t⟩ hp
  rw [others_side]

theorem Bisect.hear_eq (u : Bisect h g S T (k+d) s)
    (w : Mid h S s k d) (v : Mid g T s k d) :
    hear h S s k + hear h Sᶜ s k = hear g T s k + hear g Tᶜ s k := by
  have he : SameTest (k+d) (plantedHist C S + plantedHist C Sᶜ)
      (plantedHist D T + plantedHist D Tᶜ) := by
    intro L
    rw [map_add,map_add]
    simpa [uword] using congrArg mass (u.cross L)
  have hp (E : Set (Set α × ℕ)) (A : Set α) (ha : A.ncard = k+d) :
      Pure (k+d) (plantedHist E A) := ha ▸ pure_plantedHist E A
  have hn := w.pos.trans w.large
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd := he.twist_eq ((hp C S w.size).add (hp C Sᶜ w.size'))
    ((hp D T v.size).add (hp D Tᶜ v.size')) (stemTest k)
  apply smul_right_injective _ (by positivity : ((k+1).factorial : ℚ) ≠ 0)
  change ((k+1).factorial : ℚ) • _ = ((k+1).factorial : ℚ) • _
  rw [smul_add,smul_add,← w.receive,← w.flip.receive,← v.receive,← v.flip.receive,
    Nat.succ_sub_one,sub_add_sub_comm,sub_add_sub_comm,
    ← map_add,← map_add,← smul_add,← smul_add,← tails_add,← tails_add,hd,u.sum]

theorem Wing.unit (w : Wing h S R s k d a) : UnitWord (plantedHist C (S \ R)) := by
  have hn : (labels (S \ R)).Nonempty := Finset.card_pos.mp (by rw [labels_card,w.rest]; exact w.pos)
  exact ⟨mass_hist ..,hist_nil hn _,_,volume_weight h _⟩

theorem Wing.hear (w : Wing h S R s k d a) :
    hear h S s k = firstSignal s a (plantedHist C (S \ R)) := by
  unfold OMA.S_evans_lanoue_tree_from_random_subtree_lengths.hear
  rw [Finset.sum_eq_single_of_mem (R,a) (Finset.mem_filter.mpr
    ⟨mem_slices.mpr ⟨w.child,w.number⟩,w.cover⟩)]
  rintro ⟨A,t⟩ hp hn
  obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
  exact (hn (w.only (mem_slices.mp hp).1 hs (mem_slices.mp hp).2)).elim

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {S R Y T P Q : Set α} {k d s a b c e : ℕ}
    {h : ValidCuts o C} {g : ValidCuts r D}

omit [DecidableEq α] in
theorem Mid.wing (w : Mid h S s k d) (hp : (slices h k).Nonempty) :
    ∃ T R a, Wing h T R s k d a := by
  obtain ⟨⟨R,a⟩,hh⟩ := hp
  obtain ⟨hr,hn⟩ := mem_slices.mp hh
  rcases w.split hr (hn.trans_lt (Nat.lt_add_of_pos_right w.pos)) with hs|hs
  · exact ⟨S,R,a,w,hr,hs,hn⟩
  · exact ⟨Sᶜ,R,a,w.flip,hr,hs,hn⟩

theorem Wing.cases (w : Wing h S R s k d a) :
    (∃ Y b, Twin h S R Y s k d a b) ∨
    (slices h k = {(R,a)} ∧ OMA.S_evans_lanoue_tree_from_random_subtree_lengths.hear h Sᶜ s k = 0) := by
  by_cases hn : ((slices h k).filter (fun p => p.1 ⊆ Sᶜ)).Nonempty
  · obtain ⟨⟨Y,b⟩,hh⟩ := hn
    obtain ⟨hp,hy⟩ := Finset.mem_filter.mp hh
    obtain ⟨hr,hk⟩ := mem_slices.mp hp
    exact Or.inl ⟨Y,b,w,w.toMid.flip,hr,hy,hk⟩
  right
  refine ⟨?_,?_⟩
  · ext p
    rw [mem_slices,Finset.mem_singleton]
    constructor
    · rintro ⟨hr,he⟩
      rcases w.split hr (he.trans_lt (Nat.lt_add_of_pos_right w.pos)) with hs|hs
      · exact w.only hr hs he
      · exact (hn ⟨p,Finset.mem_filter.mpr ⟨mem_slices.mpr ⟨hr,he⟩,hs⟩⟩).elim
    · rintro rfl;exact ⟨w.child,w.number⟩
  · rw [OMA.S_evans_lanoue_tree_from_random_subtree_lengths.hear,
      Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]

omit [DecidableEq α] in
theorem Twin.sum_stem (w : Twin h S R Y s k d a b) :
    ∑ p ∈ OMA.S_evans_lanoue_tree_from_random_subtree_lengths.slices h k, p.2 = a+b := by
  rw [w.slices,Finset.sum_insert (by simp [w.distinct]),Finset.sum_singleton]

theorem Twin.other (w : Twin h S R Y s k d a b) (v : Wing g T P s k d c)
    (u : Bisect h g S T (k+d) s) : ∃ Q e, Twin g T P Q s k d c e := by
  rcases v.cases with hv|⟨hv,hs⟩
  · exact hv
  have hd := w.west.pos
  have ht := slice_weight_eq h g u.obs (hd.trans w.west.large) (by rw [w.N]; omega)
  rw [w.sum_stem,hv,Finset.sum_singleton] at ht
  have hh := u.hear_eq w.west.toMid v.toMid
  rw [w.west.hear,w.east.hear,v.hear,hs,add_zero] at hh
  exact (not_single (h.all_positive w.west.cut) (h.all_positive w.west.child)
    (h.all_positive w.east.child) w.west.unit w.east.unit v.unit ht hh).elim

theorem Twin.coincide (w : Twin h S R Y s k d a b) (v : Twin g T P Q s k d c e)
    (u : Bisect h g S T (k+d) s)
    (hh : Coincide a b c e (plantedHist C (S \ R)) (plantedHist C (Sᶜ \ Y))
      (plantedHist D (T \ P)) (plantedHist D (Tᶜ \ Q))) : SameCuts C D := by
  obtain ⟨rfl,rfl,he,hp⟩ := hh
  by_cases hn : a = b
  · subst b
    apply w.equal v u
    simp only [plantedPoly,← map_add,he]
  by_contra hno
  exact (show Duo h g S R Y T P Q s k d a b from ⟨w,v,u,hno,hn,(hp hn).1,(hp hn).2⟩).false

theorem Twin.finish (w : Twin h S R Y s k d a b) (v : Wing g T P s k d c)
    (u : Bisect h g S T (k+d) s) : SameCuts C D := by
  obtain ⟨Q,e,v⟩ := w.other v u
  have hd := w.west.pos
  have ht := slice_weight_eq h g u.obs (hd.trans w.west.large) (by rw [w.N]; omega)
  rw [w.sum_stem,v.sum_stem] at ht
  have hh := u.hear_eq w.west.toMid v.west.toMid
  rw [w.west.hear,w.east.hear,v.west.hear,v.east.hear] at hh
  rcases mixed_pair (h.all_positive w.west.cut) (h.all_positive w.west.child)
    (h.all_positive w.east.child) (g.all_positive v.west.child) (g.all_positive v.east.child)
    w.west.unit w.east.unit v.west.unit v.east.unit ht hh with he|he
  · exact w.coincide v u he
  · apply w.coincide v.flip u.flip
    rw [compl_compl];exact he

theorem Bisect.heavy (u : Bisect h g S T (k+d) s)
    (hg : Gap C (k+d) (k+1)) (hd : 0 < d) (hk : d < k) (hn : (slices h k).Nonempty)
    (ih : ∀ i, 2 ≤ i → i < Fintype.card α → WordReconstruction i) :
    SameCuts C D := by
  obtain ⟨hs,hs'⟩ := mem_slices.mp u.left
  obtain ⟨ht,ht'⟩ := mem_slices.mp u.right
  have hw : Mid h S s k d := ⟨hs,hs',compl_card_eq u.size hs',hd,hk,hg⟩
  have hv : Mid g T s k d := ⟨ht,ht',compl_card_eq u.size ht',hd,hk,hg.transfer h g u.obs⟩
  obtain ⟨A,R,a,w⟩ := hw.wing hn
  obtain ⟨B,P,c,v⟩ := hv.wing ((slices_nonempty_iff h g u.obs k).mp hn)
  have hu : Bisect h g A B (k+d) s := ⟨u.obs,u.pos,u.size,mem_slices.mpr ⟨w.cut,w.size⟩,
    mem_slices.mpr ⟨v.cut,v.size⟩,u.ih⟩
  rcases w.cases with ⟨Y,b,hw⟩|⟨hw,_⟩
  · exact hw.finish v hu
  rcases v.cases with ⟨Q,e,hv⟩|⟨hv,_⟩
  · exact (hv.finish w hu.rev).symm
  exact unique_reconstruction (show 0 < d+d+k by omega) (hd.trans hk)
    (by rw [← u.size]; omega) hw hv ih u.obs

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Completion of the balanced case -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {o r : α}
    {C D : Set (Set α × ℕ)} {m : ℕ} {h : ValidCuts o C} {g : ValidCuts r D}

theorem sameCuts_of_balance (hm : LargestSmall h m) (hn : LargestSmall g m)
    (he : 2*m = Fintype.card α) (ho : uword C Finset.univ = uword D Finset.univ)
    (ih : ∀ i, 2 ≤ i → i < Fintype.card α → WordReconstruction i) : SameCuts C D := by
  obtain ⟨⟨S,s⟩,hs⟩ := hm.1
  obtain ⟨⟨T,t⟩,ht⟩ := hn.1
  have hp := hm.positive
  have h2 : m+m = Fintype.card α := by omega
  obtain rfl := (balanced_observation h g ho hp h2 hs ht).1
  have u : Bisect h g S T m s := ⟨ho,hp,h2,hs,ht,fun hh => ih m hh (by omega)⟩
  by_cases hh : Gap C m (m/2+1)
  · exact u.small hh (by omega)
  let E := (Finset.range m).filter (fun k => (slices h k).Nonempty)
  unfold Gap at hh
  push Not at hh
  obtain ⟨p,hp,hlt,hgt⟩ := hh
  have hx : p.1.ncard ∈ E := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hlt,p,mem_slices.mpr ⟨hp,rfl⟩⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image E id ⟨_,hx⟩
  obtain ⟨hk,hn⟩ := Finset.mem_filter.mp hk
  have hm := Finset.mem_range.mp hk
  have hb : p.1.ncard ≤ k := hmax _ hx
  have hg : Gap C m (k+1) := by
    intro q hq hl
    exact Nat.lt_succ_of_le (hmax _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hl,q,mem_slices.mpr ⟨hq,rfl⟩⟩))
  let d := m-k
  have hd : 0 < d := by unfold d;omega
  have hl : d < k := by unfold d;omega
  have he' : m = k+d := by unfold d;omega
  rw [he'] at u hg
  exact u.heavy hg hd hl hn ih

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical

theorem cutoff_cancel {P Q : B} {m : ℕ} (hm : 0 < m)
    (hp : m ≤ P.natDegree) (hq : eval 1 Q = 0) (he : (P*Q).natDegree ≤ m) : Q = 0 := by
  by_contra hne
  have hn : P ≠ 0 := fun he => by rw [he,natDegree_zero] at hp;omega
  rw [natDegree_mul hn hne] at he
  have hh := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  rw [hh,eval_C] at hq
  exact hne (hh.trans (by rw [hq,map_zero]))

theorem selectable_poly {P Q A B' U V : B} {m : ℕ} (hm : 0 < m)
    (hp : 2*m ≤ P.natDegree) (hg : (Q-P).natDegree ≤ m)
    (hv : eval 1 P = eval 1 Q) (ha : eval 1 A = eval 1 B') (hb : B'.natDegree = m)
    (hu : U.natDegree ≤ m) (hw : V.natDegree ≤ m)
    (he : U + (P-1)*A = V + (Q-1)*B') : P = Q := by
  have hh : (V-U).natDegree ≤ m := (natDegree_sub_le _ _).trans (max_le hw hu)
  have hs : A = B' := by
    apply sub_eq_zero.mp
    apply cutoff_cancel (P := P-1) (m := 2*m) (by omega)
    · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one];omega)]
      exact hp
    · rw [eval_sub,ha,sub_self]
    · have ht : (P-1)*(A-B') = V-U+(Q-P)*B' := by linear_combination he
      rw [ht]
      exact (natDegree_add_le _ _).trans (max_le (by omega)
        (natDegree_mul_le.trans (by omega)))
  apply sub_eq_zero.mp
  apply cutoff_cancel (P := B') hm hb.ge
  · rw [eval_sub,hv,sub_self]
  · rw [hs] at he
    rw [show B'*(P-Q) = V-U by linear_combination he]
    exact hh

variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m : ℕ} {I : Finset ↥(arms h)}

noncomputable def mixedPlant (h : ValidCuts o C) (I : Finset ↥(arms h)) (a : ↥(arms h) → ℚ) :=
  ∑ i ∈ I, a i • (plantedPoly C (armSet h i) - 1)

noncomputable def mixedFree (h : ValidCuts o C) (I : Finset ↥(arms h)) (a : ↥(arms h) → ℚ) :=
  ∑ i ∈ I, a i • (unrootedPoly C (armSet h i) - 1)

noncomputable def mixedLaw (h : ValidCuts o C) (I : Finset ↥(arms h)) (a : ↥(arms h) → ℚ) :=
  ∑ i ∈ I, a i • uword C (canopy h (insert i Iᶜ))

theorem mixedPlant_eval (h : ValidCuts o C) (I : Finset ↥(arms h)) (a : ↥(arms h) → ℚ) :
    eval 1 (mixedPlant h I a) = 0 := by
  rw [mixedPlant,eval_finsetSum]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨t,ht,_⟩ := armPlant_poly h i
  rw [eval_one_smul,eval_sub,ht,t.eval_one,eval_one,sub_self,smul_zero]

theorem mixedPlant_degree (hm : 0 < m) (hi : I ⊆ maximalArms h m)
    (a : ↥(arms h) → ℚ) (ha : ∑ i ∈ I, a i ≠ 0) :
    (mixedPlant h I a).natDegree = m := by
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro i hI
    obtain ⟨t,ht,hs⟩ := armPlant_poly h i
    rw [ht]
    exact (natDegree_smul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le (by rw [t.degree_eq,hs,(Finset.mem_filter.mp (hi hI)).2]) (by simp)))
  · have hh : specZero (mixedPlant h I a) = (∑ i ∈ I,a i) • (X^m-1 : ℚ[X]) := by
      rw [mixedPlant,map_sum,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hI
      obtain ⟨t,ht,hs⟩ := armPlant_poly h i
      rw [specZero_smul,map_sub,map_one,ht,show specZero t.poly = X^t.size from t.specialize,
        hs,(Finset.mem_filter.mp (hi hI)).2]
    have ht : (specZero (mixedPlant h I a)).natDegree ≤ (mixedPlant h I a).natDegree :=
      natDegree_map_le
    rwa [hh,natDegree_smul_of_smul_regular _ (smul_right_injective ℚ ha),
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one,natDegree_X_pow];exact hm),
      natDegree_X_pow] at ht

theorem mixedFree_degree (hi : I ⊆ maximalArms h m) (a : ↥(arms h) → ℚ) :
    (mixedFree h I a).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro i hI
  rw [unrootedPoly_eq h]
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_sub_le _ _).trans
  exact max_le ((subsetPoly_degree _ _).trans (by rw [labels_card,(Finset.mem_filter.mp (hi hI)).2]))
    (by simp)

theorem mixedLaw_moment (h : ValidCuts o C) (hn : NoBalanced C) (I : Finset ↥(arms h))
    (a : ↥(arms h) → ℚ) :
    moment (mixedLaw h I a) = (∑ i ∈ I,a i) • unrootedPoly C (forestSet h Iᶜ) +
      (mixedFree h I a + (canopyPoly h Iᶜ - 1)*mixedPlant h I a) := by
  rw [mixedLaw,map_sum,Finset.sum_smul,mixedFree,mixedPlant,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  change a i • unrootedPoly C (forestSet h (insert i Iᶜ)) = _
  rw [canopy_add h hn (by simpa),mul_smul_comm,← smul_add,← smul_add]
  congr 1
  ring

theorem sameCuts_of_selectable (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    {J : Finset ↥(arms k)} (hi : I ⊆ maximalArms h m) (hj : J ⊆ maximalArms k m)
    (hd : 2*m ≤ (canopy h Iᶜ).card)
    {a : ↥(arms h) → ℚ} {c : ↥(arms k) → ℚ}
    (ha : ∑ i ∈ I,a i ≠ 0) (hs : uword C (canopy h Iᶜ) = uword D (canopy k Jᶜ))
    (he : mixedLaw h I a = mixedLaw k J c) : SameCuts C D := by
  have hh := congrArg mass he
  simp only [mixedLaw,map_sum,map_smul,smul_eq_mul,uword,mass_hist,mul_one] at hh
  have hu' : unrootedPoly C (forestSet h Iᶜ) = unrootedPoly D (forestSet k Jᶜ) :=
    congrArg moment hs
  have hg := hn.canopy_gap hl Jᶜ
  rw [← hu'] at hg
  have he' := congrArg moment he
  rw [mixedLaw_moment h (hm.noBalanced hl),mixedLaw_moment k (hn.noBalanced hl),hh,hu'] at he'
  have hp := selectable_poly hm.positive (hd.trans (canopy_degree h Iᶜ).ge)
    (show (canopyPoly k Jᶜ - canopyPoly h Iᶜ).natDegree ≤ m by
      simpa only [sub_sub_sub_cancel_right] using
        (natDegree_sub_le _ _).trans (max_le hg (hm.canopy_gap hl Iᶜ)))
    ((canopy_eval h _).trans (canopy_eval k _).symm)
    ((mixedPlant_eval h _ a).trans (mixedPlant_eval k _ c).symm)
    (mixedPlant_degree hm.positive hj c (hh ▸ ha))
    (mixedFree_degree hi a) (mixedFree_degree hj c) (add_left_cancel he')
  apply sameCuts_of_common_factor hm hn hl hu (canopyPoly h Iᶜ)
  · intro hz
    have hv := canopy_eval h Iᶜ
    rw [hz,eval_zero] at hv
    exact zero_ne_one hv
  · exact canopy_eval h _
  · rw [canopy_degree]
    omega
  · exact canopy_factor h (hm.noBalanced hl) _
  · rw [hp]
    exact canopy_factor k (hn.noBalanced hl) _

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
noncomputable def scaleGain (f : ℕ → ℚ) : Op :=
  Finsupp.linearCombination ℚ fun w => f w.sum • atom w

noncomputable def gate (f : ℕ → ℚ) (D : Op) : Op :=
  Finsupp.linearCombination ℚ fun w => scaleGain (fun n => f (w.sum - n)) (D (atom w))

theorem Weight.scaleGain {n : ℕ} {x : W} (h : Weight n x) (f : ℕ → ℚ) :
    scaleGain f x = f n • x := by
  apply on_supported (P := fun y => EvansWord.scaleGain f y = f n • y)
  · simp
  · intro y z hy hz
    rw [map_add,hy,hz,smul_add]
  · intro r y hy
    rw [map_smul,hy,smul_comm]
  · intro w hw
    simp [EvansWord.scaleGain,atom,h w hw]

theorem Weight.gate {n : ℕ} {x : W} (h : Weight n x) (f : ℕ → ℚ) (D : Op) :
    gate f D x = EvansWord.scaleGain (fun k => f (n-k)) (D x) := by
  apply on_supported (P := fun y => EvansWord.gate f D y = EvansWord.scaleGain (fun k => f (n-k)) (D y))
  · simp
  · intro y z hy hz
    rw [map_add,hy,hz,map_add,map_add]
  · intro r y hy
    rw [map_smul,hy,map_smul,map_smul]
  · intro w hw
    simp [EvansWord.gate,atom,h w hw]

end EvansWord
namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {I E : Finset ↥(arms h)} {m : ℕ} {D : Op} {a : ↥(arms h) → ℚ}

def Selection (h : ValidCuts o C) (m : ℕ) (D : Op)
    (E : Finset ↥(arms h)) (a : ↥(arms h) → ℚ) : Prop :=
  E ⊆ maximalArms h m ∧ ∀ I, 2*m < (canopy h I).card →
    D (uword C (canopy h I)) = ∑ i ∈ E ∩ I, a i • uword C (canopy h (I.erase i))

noncomputable def armLength (h : ValidCuts o C) (i : ↥(arms h)) :=
  plantedSpan (AllCuts C) (armSet h i) (armSet h i)

omit [Fintype α] in
theorem weight_uword (h : ValidCuts o C) (S : Finset α) :
    Weight (cutSpan C S) (uword C S) := by
  have hw := weight_hist (f := fun A => cutSpan C A)
    (fun _ _ hs => cutSpan_mono h.finite (Finset.coe_subset.mpr hs)) S
  rw [Finset.coe_empty,cutSpan_nil,Nat.sub_zero] at hw
  exact hw

omit [DecidableEq α] in
theorem LargestSmall.canopy_loss (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : 2*m < (canopy h I).card) {i : ↥(arms h)} (hi : i ∈ I) :
    cutSpan C (canopy h I) - cutSpan C (canopy h (I.erase i)) = armLength h i := by
  rw [canopy_card] at he
  have ht := he
  rw [forestSet_erase hi,Set.ncard_union_eq (forestSet_disjoint h (Finset.notMem_erase i I))] at ht
  have hs := hm.bound (armSet_light h i)
  rw [canopy_coe,canopy_coe,← hm.centerSpan_large hl (by omega),
    ← hm.centerSpan_large hl (by omega),forestSet_erase hi,
    centerSpan_insensitive h i Set.Subset.rfl Set.Subset.rfl
      (forestSet_disjoint h (Finset.notMem_erase i I)),Nat.add_sub_cancel]
  rfl

theorem Selection.gated (ha : Selection h m D E a) (hm : LargestSmall h m)
    (hl : 2*m < Fintype.card α) (g : ℕ → ℚ) :
    Selection h m (gate g D) E (fun i => g (armLength h i) * a i) := by
  refine ⟨ha.1,fun I he => ?_⟩
  rw [(weight_uword h _).gate,ha.2 I he,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,(weight_uword h _).scaleGain,hm.canopy_loss hl he (Finset.mem_inter.mp hi).2,
    smul_comm,mul_smul]

theorem Selection.trim (ha : Selection h m D E a) (P : ↥(arms h) → Prop)
    (hz : ∀ i ∈ E, ¬ P i → a i = 0) :
    Selection h m D (E.filter P) a := by
  refine ⟨(Finset.filter_subset _ _).trans ha.1,fun I he => ?_⟩
  rw [ha.2 I he]
  symm
  apply Finset.sum_subset (Finset.inter_subset_inter (Finset.filter_subset _ _) (Finset.Subset.refl _))
  intro i hi hn
  obtain ⟨hi,hI⟩ := Finset.mem_inter.mp hi
  rw [hz i hi (fun hp => hn (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hi,hp⟩,hI⟩)),zero_smul]

theorem LargestSmall.selection (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (L : Test m) : Selection h m (EvansWord.terminal L) (maximalArms h m)
      (fun i => score L (plantedHist C (armSet h i))) := by
  refine ⟨Finset.Subset.refl _,fun I he => ?_⟩
  rw [canopy_card] at he
  have ht : maximalArms h m ∩ I = I.filter (fun i => (armSet h i).ncard = m) := by
    ext i
    simp [maximalArms,bigArms,and_comm]
  rw [ht]
  exact hm.forest_extract hl I (k := (forestSet h I).ncard-m) (by omega) (by omega) L

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Selecting groups of arms with positive weights -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {E : Finset ↥(arms h)} {m p : ℕ} {D : Op} {a : ↥(arms h) → ℚ}

noncomputable def mixture (h : ValidCuts o C) (E : Finset ↥(arms h)) (a : ↥(arms h) → ℚ) (p : ℕ) :=
  ∑ J ∈ E.powersetCard p, (∏ i ∈ J, a i) • uword C (canopy h Jᶜ)

theorem Selection.repeat (ha : Selection h m D E a) (hm : LargestSmall h m)
    (hl : 2*m < Fintype.card α) (hp : (p+1)*m < Fintype.card α) :
    (D^p) (uword C Finset.univ) = p.factorial • mixture h E a p := by
  let F := fun J : Finset ↥(arms h) => uword C (canopy h Jᶜ)
  have he : uword C Finset.univ = F ∅ := by
    have ht : labels (Set.univ : Set α) = Finset.univ := by ext; simp
    unfold F canopy
    rw [show (∅ : Finset ↥(arms h))ᶜ = Finset.univ by ext; simp,forestSet_univ h (hm.noBalanced hl),ht]
  rw [he]
  apply weighted_deletions E a F
  intro J hj hjp
  have hh := forestSet_sdiff_card (I := Finset.univ) (m := m) (hj.trans ha.1)
  rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,
    ← Finset.compl_eq_univ_sdiff] at hh
  have hk : 2*m < (canopy h Jᶜ).card := by
    rw [canopy_card]
    have := Nat.mul_le_mul_right m (show J.card+2 ≤ p+1 by omega)
    rw [Nat.add_mul] at this
    omega
  unfold F
  rw [ha.2 _ hk,show E ∩ Jᶜ = E \ J by ext; simp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.compl_eq_univ_sdiff,Finset.compl_eq_univ_sdiff,Finset.sdiff_insert]

theorem mixture_mass (h : ValidCuts o C) (E : Finset ↥(arms h)) (a : ↥(arms h) → ℚ) (p : ℕ) :
    mass (mixture h E a p) = esp E a p := by
  simp only [mixture,esp,map_sum,map_smul,uword,mass_hist,smul_eq_mul,mul_one]

omit [Fintype α] [DecidableEq α] in
theorem esp_pos_iff {ι : Type} {E : Finset ι} {a : ι → ℚ}
    (ha : ∀ i ∈ E, 0 < a i) (p : ℕ) : 0 < esp E a p ↔ p ≤ E.card := by
  constructor
  · intro ht
    by_contra! hn
    rw [esp,Finset.powersetCard_eq_empty.mpr hn,Finset.sum_empty] at ht
    exact lt_irrefl _ ht
  · intro ht
    exact Finset.sum_pos (fun J hj =>
      Finset.prod_pos (fun i hi => ha i ((Finset.mem_powersetCard.mp hj).1 hi)))
      (Finset.powersetCard_nonempty.mpr ht)

theorem mixture_top (h : ValidCuts o C) (a : ↥(arms h) → ℚ) (he : E.card = p) :
    mixture h E a p = (∏ i ∈ E,a i) • uword C (canopy h Eᶜ) := by
  rw [mixture,← he,Finset.powersetCard_self,Finset.sum_singleton]

theorem mixture_previous (h : ValidCuts o C) (a : ↥(arms h) → ℚ) (he : E.card = p+1) :
    mixture h E a p = mixedLaw h E (fun i => ∏ j ∈ E.erase i,a j) := by
  symm
  refine Finset.sum_bij (fun i _ => E.erase i) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _,
      by rw [Finset.card_erase_of_mem hi,he];rfl⟩
  · intro i hi j hj hE
    by_contra hn
    have hx := Finset.mem_erase.mpr ⟨hn,hi⟩
    rw [← hE] at hx
    exact Finset.notMem_erase i E hx
  · intro J hJ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    have hh : (E \ J).card = 1 := by rw [Finset.card_sdiff_of_subset hs,he,hc];omega
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hh
    have hi' : i ∈ E := (Finset.mem_sdiff.mp (hi.symm ▸ Finset.mem_singleton_self i : i ∈ E \ J)).1
    refine ⟨i,hi',?_⟩
    ext x
    have ht := Finset.ext_iff.mp hi x
    simp only [Finset.mem_erase,Finset.mem_sdiff,Finset.mem_singleton] at ht ⊢
    exact ⟨fun hx => Classical.byContradiction fun hn => hx.1 (ht.mp ⟨hx.2,hn⟩),
      fun hx => ⟨fun e => (ht.mpr e).2 hx,hs hx⟩⟩
  · intro i hi
    rw [Finset.compl_eq_univ_sdiff,Finset.compl_eq_univ_sdiff,
      Finset.sdiff_erase (Finset.mem_univ i)]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p : ℕ} {T : Op}
    {I : Finset ↥(arms h)} {J : Finset ↥(arms k)}
    {a : ↥(arms h) → ℚ} {c : ↥(arms k) → ℚ}

structure Selects (h : ValidCuts o C) (m : ℕ) (T : Op)
    (I : Finset ↥(arms h)) (a : ↥(arms h) → ℚ) : Prop where
  toSelection : Selection h m T I a
  pos : ∀ i ∈ I, 0 < a i

theorem selection_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hi : Selects h m T I a) (hj : Selects k m T J c)
    (hp : (p+1)*m < Fintype.card α) :
    mixture h I a p = mixture k J c p := by
  have hh := hi.toSelection.repeat hm hl hp
  rw [hu,hj.toSelection.repeat hn hl hp,← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at hh
  exact smul_right_injective W (show (p.factorial : ℚ) ≠ 0 by positivity) hh.symm

theorem selection_count (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hi : Selects h m T I a) (hj : Selects k m T J c)
    (hp : (p+1)*m < Fintype.card α) :
    p ≤ I.card ↔ p ≤ J.card := by
  rw [← esp_pos_iff hi.pos,← esp_pos_iff hj.pos,← mixture_mass h,← mixture_mass k,
    selection_eq hm hn hl hu hi hj hp]

theorem selection_card_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hi : Selects h m T I a) (hj : Selects k m T J c)
    (hp : (I.card+2)*m < Fintype.card α) :
    I.card = J.card := by
  have hh := selection_count hm hn hl hu hi hj (p := I.card+1) hp
  have hg := selection_count hm hn hl hu hi hj (p := I.card)
    (by rw [Nat.add_mul] at hp ⊢;omega)
  omega

theorem sameCuts_of_selection (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hi : Selects h m T I a) (hj : Selects k m T J c)
    (hI : I.Nonempty) (he : I.card = J.card)
    (hp : (I.card+2)*m ≤ Fintype.card α) : SameCuts C D := by
  have hm' := hm.positive
  rw [Nat.add_mul] at hp
  obtain ⟨p,hp'⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hI).ne'
  have hq := he.symm.trans hp'
  have htop := selection_eq hm hn hl hu hi hj (p := I.card) (by rw [Nat.add_mul];omega)
  rw [mixture_top h a rfl,mixture_top k c he.symm] at htop
  have hmass := congrArg mass htop
  simp only [map_smul,uword,mass_hist,smul_eq_mul,mul_one] at hmass
  rw [← hmass] at htop
  have hs := smul_right_injective W (Finset.prod_pos hi.pos).ne' htop
  have hprev := selection_eq hm hn hl hu hi hj (p := p) (by change p.succ * m < _;rw [← hp'];omega)
  rw [mixture_previous h a hp',mixture_previous k c hq] at hprev
  refine sameCuts_of_selectable hm hn hl hu hi.1.1 hj.1.1 ?_ ?_ hs hprev
  · have hh := forestSet_sdiff_card (I := Finset.univ) (m := m) hi.1.1
    rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,
      ← Finset.compl_eq_univ_sdiff] at hh
    rw [canopy_card]
    omega
  · exact (Finset.sum_pos (fun i _ => Finset.prod_pos
      (fun j hj => hi.pos j (Finset.mem_erase.mp hj).2)) hI).ne'

theorem sameCuts_of_small_selection (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hi : Selects h m T I a) (hj : Selects k m T J c)
    (hI : I.Nonempty) (hp : (I.card+2)*m < Fintype.card α) : SameCuts C D :=
  sameCuts_of_selection hm hn hl hu hi hj hI (selection_card_eq hm hn hl hu hi hj hp) hp.le

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m z t : ℕ}

noncomputable def lengthGroup (h : ValidCuts o C) (m z : ℕ) :=
  (maximalArms h m).filter fun i => armLength h i = z

noncomputable def lengthSelector (m z : ℕ) :=
  gate (fun n => if n = z then 1 else 0) (EvansWord.terminal (stemTest (m-1)))

theorem LargestSmall.length_group (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (z : ℕ) : ∃ a, Selects h m (lengthSelector m z) (lengthGroup h m z) a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.positive.ne'
  have hg := ((hm.selection hl (stemTest m)).gated hm hl (fun n => if n = z then 1 else 0)).trim
    (fun i => armLength h i = z) (by intro i _ hi; simp [hi])
  refine ⟨fun i => (if armLength h i = z then 1 else 0) * score (stemTest m) (plantedHist C (armSet h i)),?_,?_⟩
  · convert! hg using 1
    ext i
    simp [lengthGroup]
  intro i hi
  obtain ⟨hi,hz⟩ := Finset.mem_filter.mp hi
  have hh := h.stem_score (s := i.val.2) (R := armSet h i) (mem_arms.mp i.property).1
    (k := m) (Finset.mem_filter.mp hi).2
  rw [if_pos hz,one_mul,hh]
  exact mul_pos (armStem_pos h i) (by positivity)

theorem lengthGroup_nonempty_iff (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ) (z : ℕ) :
    (lengthGroup h m z).Nonempty ↔ (lengthGroup k m z).Nonempty := by
  obtain ⟨a,hi⟩ := hm.length_group hl z
  obtain ⟨c,hj⟩ := hn.length_group hl z
  exact Finset.card_pos.symm.trans ((selection_count hm hn hl hu hi hj (p := 1) hl).trans
    Finset.card_pos)

omit [DecidableEq α] in
theorem LargestSmall.maximal_count (hm : LargestSmall h m) (hl : 2*m < Fintype.card α) :
    (maximalArms h m).card*m ≤ Fintype.card α := by
  have hh := forestSet_sdiff_card (I := Finset.univ) (m := m)
    (show maximalArms h m ⊆ bigArms h Finset.univ m from Finset.Subset.refl _)
  rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card] at hh
  omega

theorem maximal_count_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ) :
    (maximalArms h m).card = (maximalArms k m).card :=
  le_antisymm (esp_card_le (stemElementary_all hm hn hl hu))
    (esp_card_le (stemElementary_all hn hm hl hu.symm))

theorem lengthGroup_bound (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hx : ¬ SameCuts C D) (hz : (lengthGroup h m z).Nonempty) :
    Fintype.card α ≤ ((lengthGroup h m z).card+2)*m ∧
      (maximalArms h m).card ≤ (lengthGroup h m z).card+2 := by
  obtain ⟨a,hi⟩ := hm.length_group hl z
  obtain ⟨c,hj⟩ := hn.length_group hl z
  have hh := le_of_not_gt fun hh => hx (sameCuts_of_small_selection hm hn hl hu hi hj hz hh)
  exact ⟨hh, Nat.le_of_mul_le_mul_right ((hm.maximal_count hl).trans hh) hm.positive⟩

omit [Fintype α] [DecidableEq α] in
theorem lengthGroup_disjoint (h : ValidCuts o C) (m : ℕ) (ht : z ≠ t) :
    Disjoint (lengthGroup h m z) (lengthGroup h m t) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact ht ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

omit [Fintype α] [DecidableEq α] in
theorem lengthGroup_union (h : ValidCuts o C) (m z t : ℕ) :
    lengthGroup h m z ∪ lengthGroup h m t ⊆ maximalArms h m :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

omit [Fintype α] [DecidableEq α] in
theorem lengthGroup_card (h : ValidCuts o C) (m : ℕ) (ht : z ≠ t) :
    (lengthGroup h m z).card + (lengthGroup h m t).card ≤ (maximalArms h m).card := by
  rw [← Finset.card_union_of_disjoint (lengthGroup_disjoint h m ht)]
  exact Finset.card_le_card (lengthGroup_union h m z t)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m z t : ℕ}

omit [Fintype α] [DecidableEq α] in
theorem sameCuts_flip (he : SameCuts C D) : SameCuts D C := by
  obtain ⟨e,he⟩ := he
  refine ⟨e.symm,fun S s => ?_⟩
  simpa using (he (e.symm '' S) s).symm

omit [DecidableEq α] in
theorem LargestSmall.maximal_univ (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : (maximalArms h m).card*m = Fintype.card α) :
    maximalArms h m = Finset.univ := by
  have hh := forestSet_sdiff_card (I := Finset.univ) (m := m)
    (show maximalArms h m ⊆ bigArms h Finset.univ m from Finset.Subset.refl _)
  rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,he] at hh
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hi
  obtain ⟨x,hx⟩ := h.all_nonempty (S := i.val.1) (s := i.val.2) (mem_arms.mp i.property).1
  have hx' : x ∈ forestSet h (Finset.univ \ maximalArms h m) :=
    (mem_forestSet _ _ _).mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩,hx⟩
  have := (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_of_mem hx')
  omega

omit [Fintype α] [DecidableEq α] in
theorem lengthGroup_sum (h : ValidCuts o C) (m z : ℕ) :
    ∑ i ∈ lengthGroup h m z, armLength h i = (lengthGroup h m z).card*z := by
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2

omit [DecidableEq α] in
theorem lengthGroup_total (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : (maximalArms h m).card*m = Fintype.card α) (ht : z ≠ t)
    (hg : (lengthGroup h m z).card + (lengthGroup h m t).card = (maximalArms h m).card) :
    cutSpan C (Finset.univ : Finset α) =
      (lengthGroup h m z).card*z + (lengthGroup h m t).card*t := by
  have hd := lengthGroup_disjoint h m ht
  have ha := Finset.eq_of_subset_of_card_le (lengthGroup_union h m z t)
    (by rw [Finset.card_union_of_disjoint hd,hg])
  rw [← lengthGroup_sum h,← lengthGroup_sum h,← Finset.sum_union hd,ha,hm.maximal_univ hl he,
    Finset.coe_univ,← hm.centerSpan_large hl (by rw [Set.ncard_univ,Nat.card_eq_fintype_card];omega)]
  exact Finset.sum_congr rfl fun i _ =>
    plantedSpan_congr _ _ _ _ fun x hx => iff_of_true (Set.mem_univ x) hx

theorem cut_total_eq (h : ValidCuts o C) (k : ValidCuts b D)
    (hu : uword C Finset.univ = uword D Finset.univ) :
    cutSpan C (Finset.univ : Finset α) = cutSpan D (Finset.univ : Finset α) := by
  have hh := congrArg (fun x => mass (gainScale x)) hu
  simp only [gainScale_uword h,gainScale_uword k,map_smul,smul_eq_mul] at hh
  simp only [uword,mass_hist,mul_one] at hh
  exact_mod_cast hh

theorem lengthGroup_cover (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (ht : z ≠ t) (hg : (lengthGroup k m z).card + (lengthGroup k m t).card = (maximalArms k m).card) :
    (lengthGroup h m z).card + (lengthGroup h m t).card = (maximalArms h m).card := by
  have hk := Finset.eq_of_subset_of_card_le (lengthGroup_union k m z t)
    (by rw [Finset.card_union_of_disjoint (lengthGroup_disjoint k m ht),hg])
  rw [← Finset.card_union_of_disjoint (lengthGroup_disjoint h m ht)]
  apply congrArg Finset.card
  apply Finset.Subset.antisymm (lengthGroup_union h m z t)
  intro i hi
  obtain ⟨j,hj⟩ := (lengthGroup_nonempty_iff hm hn hl hu (armLength h i)).mp
    ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
  rw [← hk] at hj
  rw [Finset.mem_union]
  rcases Finset.mem_union.mp hj with hz|ht'
  · exact Or.inl (Finset.mem_filter.mpr ⟨hi,he.symm.trans (Finset.mem_filter.mp hz).2⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hi,he.symm.trans (Finset.mem_filter.mp ht').2⟩)

theorem sameCuts_of_length_pair (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hr : 3 ≤ (maximalArms h m).card)
    (hz : (lengthGroup h m z).Nonempty) (ht : (lengthGroup h m t).Nonempty)
    (hd : z ≠ t) (hle : (lengthGroup h m z).card ≤ (lengthGroup h m t).card) : SameCuts C D := by
  by_contra hx
  have hy : ¬ SameCuts D C := fun he => hx (sameCuts_flip he)
  have he := maximal_count_eq hm hn hl hu
  have hz' := (lengthGroup_nonempty_iff hm hn hl hu z).mp hz
  have ht' := (lengthGroup_nonempty_iff hm hn hl hu t).mp ht
  obtain ⟨hu₁,hr₁⟩ := lengthGroup_bound hm hn hl hu hx hz
  have hr₂ := (lengthGroup_bound hn hm hl hu.symm hy hz').2
  have hr₃ := (lengthGroup_bound hn hm hl hu.symm hy ht').2
  have hc := lengthGroup_card h m hd
  have hc' := lengthGroup_card k m hd
  have hh : ((lengthGroup h m z).card+2)*m ≤ Fintype.card α :=
    (Nat.mul_le_mul_right m (by omega)).trans (hm.maximal_count hl)
  have hne : (lengthGroup h m z).card ≠ (lengthGroup k m z).card := by
    intro heq
    obtain ⟨a,ha⟩ := hm.length_group hl z
    obtain ⟨c,hd'⟩ := hn.length_group hl z
    exact hx (sameCuts_of_selection hm hn hl hu ha hd' hz heq hh)
  have h₁ : (lengthGroup h m z).card = 1 := by omega
  have h₂ : (lengthGroup k m z).card = 2 := by omega
  have h₃ : (lengthGroup k m t).card = 1 := by omega
  have h₄ : (maximalArms h m).card = 3 := by omega
  have h₅ : (lengthGroup k m z).card+(lengthGroup k m t).card = (maximalArms k m).card := by omega
  have h₆ := lengthGroup_cover hm hn hl hu hd h₅
  have h₇ : (maximalArms h m).card*m = Fintype.card α := by rw [h₄];rw [h₁] at hu₁ hh;omega
  have h₈ := cut_total_eq h k hu
  rw [lengthGroup_total hm hl h₇ hd h₆,lengthGroup_total hn hl (by rw [← he];exact h₇) hd h₅,
    h₁,h₂,h₃,show (lengthGroup h m t).card = 2 by omega] at h₈
  omega

theorem sameCuts_of_unequal_lengths (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hr : 3 ≤ (maximalArms h m).card) {i j : ↥(arms h)}
    (hi : i ∈ maximalArms h m) (hj : j ∈ maximalArms h m)
    (hd : armLength h i ≠ armLength h j) : SameCuts C D := by
  have hz : (lengthGroup h m (armLength h i)).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have ht : (lengthGroup h m (armLength h j)).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
  exact (le_total _ _).elim (sameCuts_of_length_pair hm hn hl hu hr hz ht hd)
    (sameCuts_of_length_pair hm hn hl hu hr ht hz hd.symm)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## A separate argument for a large residual forest -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical

theorem shifted_degree {n : ℕ} (hn : 0 < n) : (X^n-1 : ℚ[X]).natDegree = n := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one,natDegree_X_pow];exact hn),
    natDegree_X_pow]

theorem large_factor {F G P Q : B} {m n : ℕ} {s : ℚ}
    (hn : m < n) (hs : s ≠ 0)
    (hf : specZero F = X^n-1) (hq : specZero Q = s • (X^m-1 : ℚ[X]))
    (hd : (F-G).natDegree < m) (he : F*P = G*Q) : F = G := by
  by_contra hne
  have hv : F ∣ (F-G)*Q := ⟨Q-P,by linear_combination he⟩
  obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul hv
  have ha' : (specZero a).natDegree < m :=
    lt_of_le_of_lt natDegree_map_le ((natDegree_le_of_dvd ha (sub_ne_zero.mpr hne)).trans_lt hd)
  have hb' : specZero b ∣ (X^m-1 : ℚ[X]) := by
    have hh := map_dvd specZero hb
    rw [hq] at hh
    rw [← inv_smul_smul₀ hs (X^m-1 : ℚ[X]),Algebra.smul_def]
    exact dvd_mul_of_dvd_right hh _
  have hh : specZero b ∣ X^(n-m)-1 := by
    have hh' : specZero b ∣ X^n-1 := by rw [← hf,hab,map_mul]; exact dvd_mul_left _ _
    have ht := dvd_sub hh' (dvd_mul_of_dvd_right hb' (X^(n-m)))
    rwa [show (X^n-1 : ℚ[X])-X^(n-m)*(X^m-1) = X^(n-m)-1 by
      rw [mul_sub,← pow_add,Nat.sub_add_cancel hn.le];ring] at ht
  have hdeg := shifted_degree (show 0 < n-m by omega)
  have hz : (X^(n-m)-1 : ℚ[X]) ≠ 0 := fun he => by rw [he,natDegree_zero] at hdeg;omega
  have hm := natDegree_le_of_dvd hh hz
  have hn' := shifted_degree (show 0 < n by omega)
  rw [← hf,hab,map_mul] at hn'
  have : (specZero a * specZero b).natDegree ≤ (specZero a).natDegree + (specZero b).natDegree :=
    natDegree_mul_le
  omega

variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p : ℕ}

theorem mixedPlant_spec (h : ValidCuts o C) {I : Finset ↥(arms h)}
    (hi : I ⊆ maximalArms h m) (a : ↥(arms h) → ℚ) :
    specZero (mixedPlant h I a) = (∑ i ∈ I,a i) • (X^m-1 : ℚ[X]) := by
  rw [mixedPlant,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hI
  obtain ⟨t,ht,hs⟩ := armPlant_poly h i
  rw [specZero_smul,map_sub,map_one,ht,show specZero t.poly = X^t.size from t.specialize,
    hs,(Finset.mem_filter.mp (hi hI)).2]

noncomputable def residual (h : ValidCuts o C) (m : ℕ) := (maximalArms h m)ᶜ

theorem LargestSmall.residual_gap (hm : LargestSmall h m) (hl : 2*m < Fintype.card α) :
    (canopyPoly h (residual h m) - unrootedPoly C (forestSet h (residual h m))).natDegree < m := by
  rw [canopyPoly,forest_correction h (hm.noBalanced hl)]
  refine lt_of_le_of_lt ?_ (show m-1 < m by have := hm.positive;omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hs := hm.bound (armSet_light h i)
  have ht : (armSet h i).ncard ≤ m-1 := by
    have hn : (armSet h i).ncard ≠ m := fun he =>
      (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩)
    omega
  rw [plantedPoly_eq h,unrootedPoly_eq h]
  exact (natDegree_sub_le _ _).trans (max_le
    ((subsetPoly_degree _ _).trans (by rw [labels_card];exact ht))
    ((subsetPoly_degree _ _).trans (by rw [labels_card];exact ht)))

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p : ℕ}

noncomputable def lastWeight (h : ValidCuts o C) (m : ℕ) (i : ↥(arms h)) :=
  ∏ j ∈ (maximalArms h m).erase i, armStem h j

omit [Fintype α] [DecidableEq α] in
theorem lastWeight_pos (h : ValidCuts o C) (m : ℕ) (i : ↥(arms h)) :
    0 < lastWeight h m i := Finset.prod_pos fun j _ => armStem_pos h j

theorem residual_observe (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hp : ((maximalArms h m).card+1)*m < Fintype.card α) :
    unrootedPoly C (forestSet h (residual h m)) = unrootedPoly D (forestSet k (residual k m)) := by
  have hc := maximal_count_eq hm hn hl hu
  have hg := deleted_eq hm hn hl hu hp
  change mixture h (maximalArms h m) (armStem h) _ =
    mixture k (maximalArms k m) (armStem k) _ at hg
  rw [mixture_top h _ rfl,mixture_top k _ hc.symm] at hg
  have hh := congrArg mass hg
  simp only [map_smul,smul_eq_mul,uword,mass_hist,mul_one] at hh
  rw [← hh] at hg
  exact congrArg moment (smul_right_injective W
    (Finset.prod_pos (fun i _ => armStem_pos h i)).ne' hg)

theorem lastArms_moment (h : ValidCuts o C) (m : ℕ) :
    moment (lastArms h m) = mixedFree h (maximalArms h m) (lastWeight h m) +
      (∑ i ∈ maximalArms h m,lastWeight h m i) • (1 : B) := by
  rw [lastArms,map_sum,mixedFree,Finset.sum_smul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,← smul_add,sub_add_cancel]
  rfl

theorem sameCuts_of_large (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hr : 2 ≤ (maximalArms h m).card)
    (hp : ((maximalArms h m).card+1)*m < Fintype.card α) : SameCuts C D := by
  let p := (maximalArms h m).card-2
  have hc : (maximalArms h m).card = p+2 := by unfold p;omega
  have hc' := (maximal_count_eq hm hn hl hu).symm.trans hc
  have hj := residual_observe hm hn hl hu hp
  rw [hc] at hp
  have hg := deleted_eq hm hn hl hu (p := p+1) (by simp only [Nat.add_mul,Nat.one_mul] at hp ⊢;omega)
  change mixture h (maximalArms h m) (armStem h) _ =
    mixture k (maximalArms k m) (armStem k) _ at hg
  rw [mixture_previous h _ hc,mixture_previous k _ hc'] at hg
  change mixedLaw h _ (lastWeight h m) = mixedLaw k _ (lastWeight k m) at hg
  have hw := congrArg mass hg
  simp only [mixedLaw,map_sum,map_smul,smul_eq_mul,uword,mass_hist,mul_one] at hw
  have hz : (∑ i ∈ maximalArms k m,lastWeight k m i) ≠ 0 :=
    (Finset.sum_pos (fun i _ => lastWeight_pos k m i) (Finset.card_pos.mp (by omega))).ne'
  have ht := congrArg moment (lastArms_eq hm hn hl hu hc hp)
  rw [lastArms_moment,lastArms_moment,hw] at ht
  have hx := congrArg moment hg
  unfold residual at hj
  rw [mixedLaw_moment h (hm.noBalanced hl),mixedLaw_moment k (hn.noBalanced hl),
    hw,hj,add_right_cancel ht] at hx
  have hdeg := hm.residual_gap hl
  have hdeg' := hn.residual_gap hl
  unfold residual at hdeg hdeg'
  rw [hj] at hdeg
  have hd : (canopyPoly h (maximalArms h m)ᶜ - canopyPoly k (maximalArms k m)ᶜ).natDegree < m := by
    simpa only [sub_sub_sub_cancel_right] using
      (natDegree_sub_le _ _).trans_lt (max_lt hdeg hdeg')
  have hh := forestSet_sdiff_card (I := Finset.univ) (m := m)
    (show maximalArms h m ⊆ bigArms h Finset.univ m from Finset.Subset.refl _)
  rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,hc,
    ← Finset.compl_eq_univ_sdiff] at hh
  have hs : m < (canopy h (maximalArms h m)ᶜ).card := by
    rw [canopy_card]
    simp only [Nat.add_mul,Nat.one_mul] at hp hh
    omega
  have he := large_factor hs hz
    (show specZero (canopyPoly h (maximalArms h m)ᶜ-1) = _ by rw [map_sub,map_one,canopy_spec])
    (mixedPlant_spec k (Finset.Subset.refl (maximalArms k m)) (lastWeight k m))
    (by rw [sub_sub_sub_cancel_right];exact hd)
    (add_left_cancel (add_left_cancel hx))
  have he' := sub_left_inj.mp he
  apply sameCuts_of_common_factor hm hn hl hu (canopyPoly h (maximalArms h m)ᶜ)
  · intro hz
    have hv := canopy_eval h (maximalArms h m)ᶜ
    rw [hz,eval_zero] at hv
    exact zero_ne_one hv
  · exact canopy_eval h _
  · rw [canopy_degree]
    exact hs.le
  · exact canopy_factor h (hm.noBalanced hl) _
  · rw [he']
    exact canopy_factor k (hn.noBalanced hl) _

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {m s : ℕ} {I : Finset ↥(arms h)} {p : Set α × ℕ}

noncomputable def canopyEdges (h : ValidCuts o C) (I : Finset ↥(arms h)) : Family α :=
  h.all_finite.toFinset.filter fun p => p.1.ncard < p.1ᶜ.ncard ∧ p.1 ⊆ forestSet h I

noncomputable def canopyFamily (h : ValidCuts o C) (I : Finset ↥(arms h)) (s : ℕ) :=
  insert (forestSet h I,s) (canopyEdges h I)

omit [Fintype α] in
@[simp] theorem mem_canopyEdges : p ∈ canopyEdges h I ↔
    p ∈ AllCuts C ∧ p.1.ncard < p.1ᶜ.ncard ∧ p.1 ⊆ forestSet h I := by
  simp [canopyEdges]

omit [Fintype α] in
theorem canopy_light (hp : p ∈ canopyEdges h I) : LightSide C p.1 :=
  ⟨⟨p.2,(mem_canopyEdges.mp hp).1⟩,(mem_canopyEdges.mp hp).2.1⟩

theorem canopy_contains (hp : p ∈ AllCuts C) (hl : p.1.ncard < p.1ᶜ.ncard)
    (he : (p.1 ∩ forestSet h I).Nonempty) : p.1 ⊆ forestSet h I := by
  obtain ⟨x,hx,hx'⟩ := he
  obtain ⟨i,hi,hxi⟩ := (mem_forestSet h I x).mp hx'
  obtain ⟨q,hq,hsub⟩ := arm_above h ⟨⟨p.2,hp⟩,hl⟩
  have hh : (⟨q,hq⟩ : ↥(arms h)) = i := by
    by_contra hn
    exact Set.disjoint_left.mp (armSet_disjoint h hn) (hsub hx) hxi
  intro y hy
  exact (mem_forestSet h I y).mpr ⟨i,hi,by rw [← hh];exact hsub hy⟩

theorem canopyEdges_sum (h : ValidCuts o C) (I : Finset ↥(arms h)) (F : Set α × ℕ → ℕ)
    (hz : ∀ p ∈ AllCuts C, ¬(p.1 ∩ forestSet h I).Nonempty → F p = 0) :
    ∑ p ∈ canopyEdges h I, F p =
      ∑ᶠ p ∈ AllCuts C, if p.1.ncard < p.1ᶜ.ncard then F p else 0 := by
  rw [canopyEdges,Finset.sum_filter,finsum_mem_eq_finite_toFinset_sum _ h.all_finite]
  apply Finset.sum_congr rfl
  intro p hp
  have hh := h.all_finite.mem_toFinset.mp hp
  by_cases hlt : p.1.ncard < p.1ᶜ.ncard
  · by_cases he : (p.1 ∩ forestSet h I).Nonempty
    · simp [hlt,canopy_contains hh hlt he]
    · simp [hz p hh he]
  · simp [hlt]

theorem canopyEdges_cost (h : ValidCuts o C) {T : Finset α} (ht : (T : Set α) ⊆ forestSet h I) :
    cost (canopyEdges h I) T = centerSpan h T := by
  rw [cost,canopyEdges_sum,centerSpan_sum]
  · simp only [lightTerm,ite_and]
  · intro p _ hp
    exact if_neg (fun hh => hp (hh.mono (Set.inter_subset_inter Set.Subset.rfl ht)))

theorem canopyEdges_free (h : ValidCuts o C) (hn : NoBalanced C) {T : Finset α}
    (ht : (T : Set α) ⊆ forestSet h I) :
    ∑ p ∈ canopyEdges h I, spanTerm T p = cutSpan C T := by
  rw [canopyEdges_sum h I (spanTerm T),h.sum_allCuts_finset,cutSpan_eq_sum h.finite]
  · apply Finset.sum_congr rfl
    rintro ⟨S,s⟩ hp
    have hh : (S,s) ∈ AllCuts C := Or.inl (h.finite.mem_toFinset.mp hp)
    rcases lt_or_gt_of_ne (hn hh) with h1|h1 <;>
      simp [reverseCut,spanTerm,h1,h1.not_gt,HitsBoth.compl_iff]
  · intro p _ hp
    apply if_neg
    intro hh
    obtain ⟨x,hx,hy⟩ := hh.1
    exact hp ⟨x,hy,ht hx⟩

theorem LargestSmall.canopy_root_missing (hm : LargestSmall h m)
    (hc : m < (canopy h I).card) (s : ℕ) : (forestSet h I,s) ∉ canopyEdges h I := by
  intro hp
  rw [canopy_card] at hc
  exact hc.not_ge (hm.bound (canopy_light hp))

theorem LargestSmall.canopy_rooted (hm : LargestSmall h m)
    (hc : m < (canopy h I).card) (hs : 0 < s) :
    Rooted (canopyFamily h I s) (canopy h I) s := by
  have ht : ∀ p ∈ canopyEdges h I, p.1 ≠ forestSet h I := by
    intro p hp he
    apply hm.canopy_root_missing hc p.2
    rwa [← he]
  unfold canopyFamily
  constructor
  · intro p hp q hq he
    rcases Finset.mem_insert.mp hp with rfl|hp <;> rcases Finset.mem_insert.mp hq with rfl|hq
    · exact Or.inl Set.Subset.rfl
    · exact Or.inr (mem_canopyEdges.mp hq).2.2
    · exact Or.inl (mem_canopyEdges.mp hp).2.2
    · exact light_laminar h (canopy_light hp) (canopy_light hq) he
  · intro p hp q hq he
    rcases Finset.mem_insert.mp hp with rfl|hp <;> rcases Finset.mem_insert.mp hq with rfl|hq
    · rfl
    · exact (ht q hq he.symm).elim
    · exact (ht p hp he).elim
    · exact h.unique_weight (mem_canopyEdges.mp hp).1 (mem_canopyEdges.mp hq).1 he
  · rw [canopy_coe];exact Finset.mem_insert_self _ _
  · intro p hp
    rw [canopy_coe]
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact Set.Subset.rfl
    · exact (mem_canopyEdges.mp hp).2.2
  · rintro ⟨A,a⟩ hp
    rcases Finset.mem_insert.mp hp with he|hp
    · cases he
      rw [canopy_card] at hc
      exact (Set.ncard_pos (Set.toFinite _)).mp (by simpa using (show 0 < (forestSet h I).ncard by omega))
    · exact h.all_nonempty (mem_canopyEdges.mp hp).1
  · rintro ⟨A,a⟩ hp
    rcases Finset.mem_insert.mp hp with he|hp
    · cases he;exact hs
    · exact h.all_positive (mem_canopyEdges.mp hp).1

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {m s : ℕ} {I : Finset ↥(arms h)} {p : Set α × ℕ}

omit [DecidableEq α] in
theorem LargestSmall.canopy_proper (hm : LargestSmall h m)
    (hc : m < (canopy h I).card) (s : ℕ) :
    proper (canopyFamily h I s) (canopy h I) s = canopyEdges h I := by
  rw [proper,canopyFamily,canopy_coe,Finset.erase_insert (hm.canopy_root_missing hc s)]

theorem LargestSmall.canopy_shift (hm : LargestSmall h m)
    (hc : m < (canopy h I).card) (s : ℕ) :
    hist (canopy h I) (cost (canopyFamily h I s)) = shift s (canopyHist h I) := by
  apply hist_shift (cost_empty _) (by simp [centerSpan])
  intro T ht hT
  have hh : (T : Set α) ⊆ forestSet h I := by rw [← canopy_coe]; exact Finset.coe_subset.mpr ht
  obtain ⟨x,hx⟩ := hT
  rw [canopyFamily,cost,Finset.sum_insert (hm.canopy_root_missing hc s),
    if_pos (show (forestSet h I ∩ (T : Set α)).Nonempty from ⟨x,hh hx,hx⟩),add_comm,
    ← canopyEdges_cost h hh]
  rfl

theorem LargestSmall.canopy_active (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hc : m < (canopy h I).card) (s : ℕ) :
    hist (canopy h I) (active (canopyFamily h I s) (canopyFamily h I s)) =
      uword C (canopy h I) := by
  apply hist_congr (k := 0)
  intro T ht
  have hh : (T : Set α) ⊆ forestSet h I := by rw [← canopy_coe];exact Finset.coe_subset.mpr ht
  have hz : activeTerm (canopyFamily h I s) T (forestSet h I,s) = 0 := by
    simp [activeTerm,canopyFamily,hh]
  rw [active]
  conv_lhs => arg 1; rw [canopyFamily]
  rw [Finset.sum_insert (hm.canopy_root_missing hc s),hz,zero_add,add_zero,
    ← canopyEdges_free h (hm.noBalanced hl) hh]
  apply Finset.sum_congr rfl
  intro p hp
  have hn : ¬(T : Set α) ⊆ p.1 ↔ ((T : Set α) ∩ p.1ᶜ).Nonempty := Set.not_subset
  have he : p ∈ canopyFamily h I s := Finset.mem_insert_of_mem hp
  simp only [activeTerm,spanTerm,HitsBoth,he,not_true_eq_false,false_or,hn,Set.inter_comm p.1]
  congr 1

omit [DecidableEq α] in
theorem off_arm (h : ValidCuts o C) (s : ℕ) {i : ↥(arms h)} (hi : i ∈ I) :
    off (canopyFamily h I s) i.val.1 = canopyEdges h (I.erase i) := by
  have hd := forestSet_disjoint h (Finset.notMem_erase i I)
  have hi' : armSet h i ⊆ forestSet h I := fun x hx => (mem_forestSet _ _ x).mpr ⟨i,hi,hx⟩
  have hn : ¬ Disjoint (forestSet h I) (armSet h i) := by
    obtain ⟨x,hx⟩ := h.all_nonempty (S := i.val.1) (s := i.val.2) (mem_arms.mp i.property).1
    exact fun he => Set.disjoint_left.mp he (hi' hx) hx
  ext p
  rw [off,Finset.mem_filter,canopyFamily,Finset.mem_insert,mem_canopyEdges,
    mem_canopyEdges,← forestSet_left hi]
  change (_ ∨ _) ∧ Disjoint _ (armSet h i) ↔ _
  constructor
  · rintro ⟨rfl|⟨hp,hl,hs⟩,ht⟩
    · exact (hn ht).elim
    · exact ⟨hp,hl,fun x hx => ⟨hs hx,Set.disjoint_left.mp ht hx⟩⟩
  · rintro ⟨hp,hl,hs⟩
    exact ⟨Or.inr ⟨hp,hl,fun x hx => (hs hx).1⟩,Set.disjoint_left.mpr fun x hx => (hs hx).2⟩

theorem others_arm (h : ValidCuts o C) (s : ℕ) {i : ↥(arms h)} (hi : i ∈ I) :
    others (canopyFamily h I s) (canopy h I) i.val = canopyHist h (I.erase i) := by
  have hh : outside (canopy h I) i.val.1 = canopy h (I.erase i) := by
    rw [← canopy_remove hi]
    ext x
    simp [outside,armSet]
  rw [others,hh,off_arm h s hi]
  apply hist_congr (k := 0)
  intro T ht
  have hs : (T : Set α) ⊆ forestSet h (I.erase i) := by
    rw [← canopy_coe];exact Finset.coe_subset.mpr ht
  exact canopyEdges_cost h hs

omit [DecidableEq α] in
theorem LargestSmall.big_canopy (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (I : Finset ↥(arms h)) : (canopyEdges h I).filter (fun q => q.1.ncard = m) =
      (bigArms h I m).image Subtype.val := by
  ext p
  rw [Finset.mem_filter,mem_canopyEdges,Finset.mem_image]
  constructor
  · rintro ⟨⟨hp,ht,hs⟩,hc⟩
    have hh : p ∈ slices h m := mem_slices.mpr ⟨hp,hc⟩
    rw [hm.slices_eq_arms hl] at hh
    let i : ↥(arms h) := ⟨p,(Finset.mem_filter.mp hh).1⟩
    refine ⟨i,Finset.mem_filter.mpr ⟨?_,hc⟩,rfl⟩
    by_contra hn
    obtain ⟨x,hx⟩ := h.all_nonempty (S := p.1) (s := p.2) hp
    exact Set.disjoint_left.mp (forestSet_disjoint h hn) hx (hs hx)
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨(mem_arms.mp i.property).1,(armSet_light h i).2,
      fun x hx => (mem_forestSet h I x).mpr ⟨i,hi,hx⟩⟩,hc⟩

theorem LargestSmall.canopy_first (hm : LargestSmall h (m+1)) (hl : 2*(m+1) < Fintype.card α)
    (hc : m+1 < (canopy h I).card) (hs : 0 < s) :
    twist (stemTest m).op (atom []) (shift s (canopyHist h I)) -
      (s : ℚ) • tails (m+1) (uword C (canopy h I)) =
      ((m+1).factorial : ℚ) • ∑ i ∈ bigArms h I (m+1),
        firstSignal s i.val.2 (canopyHist h (I.erase i)) := by
  have hh := (hm.canopy_rooted hc hs).first_total m (by
    rw [hm.canopy_proper hc s]
    exact fun q hq => hm.bound (canopy_light hq))
  rw [hm.canopy_proper hc s,hm.canopy_shift hc s,hm.canopy_active hl hc s,
    hm.big_canopy hl I,Finset.sum_image Subtype.val_injective.injOn] at hh
  rw [hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [others_arm h s (Finset.mem_filter.mp hi).1]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## A pair of maximal arms and recovery of the residual forest -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {m s : ℕ} {I : Finset ↥(arms h)} {p : Set α × ℕ}

theorem LargestSmall.sample_complement (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hc : 2*m < (canopy h I).card) (D : Test m) :
    sample m mass (twist D.op (atom [])) (uword C (canopy h I)) =
      ∑ i ∈ bigArms h I m, twist D.op (atom []) (otherHist h I i) := by
  rw [uword,sample_hist (by omega)]
  symm
  refine Finset.sum_of_injOn _ (armLabels_injective h).injOn (fun _ hi => bigArm_mem hi) ?_ ?_
  · intro P hp hx
    have hh := Finset.mem_powersetCard.mp hp
    let d := (canopy h I).card - 2*m
    have he : m+(m+d) = (canopy h I).card := by unfold d;omega
    have ht : (canopy h I \ P).card = m+d := by
      rw [Finset.card_sdiff_of_subset hh.1,hh.2]
      omega
    have hs : SameTest (m+d) (hist (canopy h I \ P) (fun A => cutSpan C ↑(P ∪ A))) 0 := by
      intro L
      rw [hm.prefix_kill hl (by omega) he L hp hx,map_zero]
    have hz := hs.twist_eq (by rw [← ht];exact pure_hist _ _)
      (by intro v hv; simp at hv) D
    rw [hz,map_zero,smul_zero]
  · intro i hi
    rw [hm.prefix_arm hl (Finset.mem_coe.mp hi),mass_hist,one_smul]
    rfl

noncomputable def pairRead (m : ℕ) : Op :=
  (↑(m+1).factorial : ℚ) • sample (m+1) mass (twist (stemTest m).op (atom [])) -
    (tailOp (m+1)).comp (EvansWord.terminal (stemTest m))

theorem LargestSmall.pair_read (hm : LargestSmall h (m+1)) (hl : 2*(m+1) < Fintype.card α)
    (hc : 2*(m+1) < (canopy h I).card) :
    pairRead m (uword C (canopy h I)) =
      ((↑(m+1).factorial : ℚ)^2) • ∑ i ∈ bigArms h I (m+1),
        ∑ j ∈ bigArms h (I.erase i) (m+1),
          firstSignal i.val.2 j.val.2 (canopyHist h ((I.erase i).erase j)) := by
  rw [pairRead,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    hm.sample_complement hl hc,canopy,hm.forest_extract hl I (k := (canopy h I).card-(m+1))
      (by omega) (by rw [← canopy_card];omega),map_sum,
    Finset.smul_sum,Finset.smul_sum]
  simp only [bigArms]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hsize⟩ := Finset.mem_filter.mp hi
  have hx : 0 < i.val.2 := h.all_positive (S := i.val.1) (s := i.val.2) (mem_arms.mp i.property).1
  have ht : m+1 < (canopy h (I.erase i)).card := by
    rw [canopy_card,forestSet_erase hi,Set.ncard_union_eq
      (forestSet_disjoint h (Finset.notMem_erase i I)),hsize] at hc
    rw [canopy_card]
    omega
  rw [map_smul,tailOp_eq,h.stem_score (R := armSet h i) (s := i.val.2) (mem_arms.mp i.property).1 hsize,
    mul_comm,mul_smul,← smul_sub,sq,mul_smul]
  exact congrArg (fun x => (↑(m+1).factorial : ℚ) • x) (hm.canopy_first hl ht hx)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open scoped Classical

def Emerges (k : ℕ) (v z : W) : Prop := ∃ t, Leading k t v z

theorem Emerges.pos_smul {k : ℕ} {v z : W} (h : Emerges k v z) {r : ℚ} (hr : 0 < r) :
    Emerges k v (r • z) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨r*t,ht.weight,ht.norm,mul_pos hr ht.pos,by rw [mul_smul,← smul_sub]; exact ht.rest.smul r⟩

theorem Emerges.sum {ι : Type} {k : ℕ} {v : W} {I : Finset ι} {F : ι → W}
    (hi : I.Nonempty) (h : ∀ i ∈ I, Emerges k v (F i)) :
    Emerges k v (∑ i ∈ I,F i) := by
  unfold Emerges at h
  choose! t ht using h
  obtain ⟨j,hj⟩ := hi
  refine ⟨∑ i ∈ I,t i,(ht j hj).weight,(ht j hj).norm,
    Finset.sum_pos (fun i hi => (ht i hi).pos) ⟨j,hj⟩,?_⟩
  rw [Finset.sum_smul,← Finset.sum_sub_distrib]
  exact Floor.sum (fun i hi => (ht i hi).rest)

theorem Emerges.unique {k j : ℕ} {v w z : W} (h : Emerges k v z) (g : Emerges j w z) :
    v = w := by
  obtain ⟨_,hh⟩ := h
  obtain ⟨_,hg⟩ := g
  exact (hh.unique hg).2.2

end EvansWord
namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p : ℕ}

omit [DecidableEq α] in
theorem LargestSmall.residual_card (hm : LargestSmall h m) (hl : 2*m < Fintype.card α) :
    (canopy h (residual h m)).card + (maximalArms h m).card*m = Fintype.card α := by
  have hh := forestSet_sdiff_card (I := Finset.univ) (m := m)
    (show maximalArms h m ⊆ bigArms h Finset.univ m from Finset.Subset.refl _)
  rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,
    ← Finset.compl_eq_univ_sdiff] at hh
  rw [canopy_card]
  exact hh

omit [Fintype α] [DecidableEq α] in
theorem bigArms_erase (h : ValidCuts o C) (I : Finset ↥(arms h)) (i : ↥(arms h)) (m : ℕ) :
    bigArms h (I.erase i) m = (bigArms h I m).erase i := by
  ext j
  simp [bigArms,and_assoc]

omit [Fintype α] [DecidableEq α] in
theorem last_pair_compl {E J : Finset ↥(arms h)} {i j : ↥(arms h)}
    (hs : J ⊆ E) (hc : (E \ J).card = 2) (hi : i ∈ E \ J) (hj : j ∈ (E \ J).erase i) :
    (Jᶜ.erase i).erase j = Eᶜ := by
  have ht : (E \ J).erase i = {j} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj)
    rw [Finset.card_erase_of_mem hi,hc,Finset.card_singleton]
  ext x
  have hx := Finset.ext_iff.mp ht x
  have hs' : x ∈ J → x ∈ E := fun h => hs h
  simp only [Finset.mem_erase,Finset.mem_compl,Finset.mem_sdiff,Finset.mem_singleton] at hx hi hj ⊢
  exact ⟨fun hy he => hy.1 (hx.mp ⟨hy.2.1,he,hy.2.2⟩),fun hn =>
    ⟨fun e => hn (hx.mpr e).2.1,fun e => hn (e.symm ▸ hi.1),fun hj => hn (hs' hj)⟩⟩

theorem LargestSmall.residual_emerges (hm : LargestSmall h (m+1))
    (hl : 2*(m+1) < Fintype.card α) (hr : (maximalArms h (m+1)).card = p+2)
    (hp : (maximalArms h (m+1)).card*(m+1) < Fintype.card α) :
    Emerges (centerSpan h (canopy h (residual h (m+1))))
      (canopyHist h (residual h (m+1))) (pairRead m (deleted h (m+1) p)) := by
  have hc := hm.residual_card hl
  have hR : (canopy h (residual h (m+1))).Nonempty := Finset.card_pos.mp (by omega)
  rw [deleted,map_sum]
  apply Emerges.sum (Finset.powersetCard_nonempty.mpr (by omega))
  intro J hJ
  obtain ⟨hs,hc'⟩ := Finset.mem_powersetCard.mp hJ
  have ht : 2*(m+1) < (canopy h Jᶜ).card := by
    have hh := forestSet_sdiff_card (I := Finset.univ) (m := m+1) hs
    rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,hc',
      ← Finset.compl_eq_univ_sdiff] at hh
    rw [canopy_card]
    rw [hr,Nat.add_mul] at hp
    omega
  rw [map_smul,hm.pair_read hl ht,maximalArms_sdiff]
  apply Emerges.pos_smul _ (Finset.prod_pos (fun i _ => armStem_pos h i))
  apply Emerges.pos_smul _ (by positivity)
  have hj : (maximalArms h (m+1) \ J).card = 2 := by
    rw [Finset.card_sdiff_of_subset hs,hc',hr];omega
  apply Emerges.sum (Finset.card_pos.mp (by omega))
  intro i hi
  rw [bigArms_erase,maximalArms_sdiff]
  apply Emerges.sum (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi,hj];decide))
  intro j hj'
  rw [last_pair_compl hs hj hi hj']
  have hw := weight_hist (f := fun A => centerSpan h A)
    (fun _ _ hs => centerSpan_mono h (Finset.coe_subset.mpr hs)) (canopy h (residual h (m+1)))
  rw [Finset.coe_empty,show centerSpan h ∅ = 0 by simp [centerSpan],Nat.sub_zero] at hw
  exact ⟨_,first_leading i.val.2 j.val.2
    (h.all_positive (S := i.val.1) (mem_arms.mp i.property).1)
    (h.all_positive (S := j.val.1) (mem_arms.mp j.property).1) hw (mass_hist _ _) (hist_nil hR _)⟩

theorem residual_hist_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hr : 2 ≤ (maximalArms h m).card)
    (hp : (maximalArms h m).card*m < Fintype.card α) :
    canopyHist h (residual h m) = canopyHist k (residual k m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.positive.ne'
  change 2 ≤ (maximalArms h (m+1)).card at hr
  change (maximalArms h (m+1)).card*(m+1) < Fintype.card α at hp
  have hc := maximal_count_eq hm hn hl hu
  let p := (maximalArms h (m+1)).card-2
  have hh : (maximalArms h (m+1)).card = p+2 := by unfold p;omega
  have ht := hm.residual_emerges hl hh hp
  rw [deleted_eq hm hn hl hu (by change (p+1)*(m+1) < _;rw [hh,Nat.add_mul] at hp;rw [Nat.add_mul];omega)] at ht
  exact ht.unique (hn.residual_emerges hl (hc.symm.trans hh) (by rwa [← hc]))

theorem residual_poly_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hr : 2 ≤ (maximalArms h m).card)
    (hp : (maximalArms h m).card*m < Fintype.card α) :
    canopyPoly h (residual h m) = canopyPoly k (residual k m) := by
  rw [canopyPoly,canopyPoly,← forest_product,← forest_product]
  exact congrArg moment (residual_hist_eq hm hn hl hu hr hp)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m : ℕ} {S T : Set α} {f g : α → α}

omit [DecidableEq α] in
theorem span_sideFamily (h : ValidCuts o C) {s : ℕ} (hs : (S,s) ∈ AllCuts C) {A : Set α}
    (ha : A ⊆ S) : cutSpan C A = ∑ p ∈ sideFamily h S, spanTerm A p := by
  have hh := sideFamily_active h hs (labels A) (by rwa [coe_labels])
  rw [coe_labels] at hh
  rw [← hh,active]
  apply Finset.sum_congr rfl
  intro p hp
  have hn : ¬ A ⊆ p.1 ↔ (A ∩ p.1ᶜ).Nonempty := Set.not_subset
  simp only [activeTerm,spanTerm,HitsBoth,hp,not_true_eq_false,false_or,hn,coe_labels,Set.inter_comm p.1]
  congr 1

omit [Fintype α] [DecidableEq α] in
theorem PartMap.image_cut (hf : PartMap (AllCuts C) (AllCuts D) S T f g)
    {p : Set α × ℕ} (hp : p ∈ sideFamily h S) : (f '' p.1,p.2) ∈ sideFamily k T := by
  obtain ⟨ha,hs⟩ := mem_sideFamily.mp hp
  exact mem_sideFamily.mpr ⟨hf.cuts _ _ ha hs,(hf.maps.mono_left hs).image_subset⟩

omit [Fintype α] [DecidableEq α] in
theorem PartMap.cancel_image (hf : PartMap C D S T f g) {U : Set α} (hu : U ⊆ S) :
    g '' (f '' U) = U := by
  rw [Set.image_image]
  have he : Set.EqOn (fun x => g (f x)) id U := fun _ hx => hf.inv (hu hx)
  rw [he.image_eq,Set.image_id]

omit [DecidableEq α] in
theorem cutSpan_part (h : ValidCuts o C) (k : ValidCuts b D) {s t : ℕ}
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (hf : PartMap (AllCuts C) (AllCuts D) S T f g)
    (hg : PartMap (AllCuts D) (AllCuts C) T S g f) {A : Set α} (ha : A ⊆ S) :
    cutSpan C A = cutSpan D (f '' A) := by
  rw [span_sideFamily h hs ha,span_sideFamily k ht (hf.maps.mono_left ha).image_subset]
  refine Finset.sum_nbij' (fun p => (f '' p.1,p.2)) (fun p => (g '' p.1,p.2))
    (fun _ hp => hf.image_cut hp) (fun _ hp => hg.image_cut hp) ?_ ?_ ?_
  · intro p hp
    simp only [hf.cancel_image (mem_sideFamily.mp hp).2]
  · intro p hp
    simp only [hg.cancel_image (mem_sideFamily.mp hp).2]
  · intro p hp
    have hh : HitsBoth (f '' A) (f '' p.1) ↔ HitsBoth A p.1 := by
      have hu := (mem_sideFamily.mp hp).2
      have h₁ : ∀ x ∈ A, f x ∈ f '' p.1 ↔ x ∈ p.1 := by
        intro x hx
        refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
        rintro ⟨y,hy,e⟩
        exact (hf.inv.injOn (hu hy) (ha hx) e) ▸ hy
      constructor
      · rintro ⟨⟨_,⟨x,hx,rfl⟩,hx'⟩,_,⟨y,hy,rfl⟩,hy'⟩
        exact ⟨⟨x,hx,(h₁ x hx).mp hx'⟩,y,hy,mt (h₁ y hy).mpr hy'⟩
      · rintro ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩
        exact ⟨⟨_,⟨x,hx,rfl⟩,(h₁ x hx).mpr hx'⟩,_,⟨y,hy,rfl⟩,mt (h₁ y hy).mp hy'⟩
    simp [spanTerm,hh]

theorem uword_of_partIso (h : ValidCuts o C) (k : ValidCuts b D) {s t : ℕ}
    (hs : (S,s) ∈ AllCuts C) (ht : (T,t) ∈ AllCuts D)
    (he : PartIso (AllCuts C) (AllCuts D) S T) :
    uword C (labels S) = uword D (labels T) := by
  obtain ⟨f,g,hf,hg⟩ := he
  let e : S ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  let d : S ↪ α := ⟨fun x => f x, fun x y h => Subtype.ext (hf.inv.injOn x.property y.property h)⟩
  have he : labels S = Finset.univ.map e := by ext x; simp [e]
  have hd : labels T = Finset.univ.map d := by
    ext x
    rw [mem_labels,← hf.surj hg,Finset.mem_map]
    exact ⟨fun ⟨y,hy,hx⟩ => ⟨⟨y,hy⟩,Finset.mem_univ _,hx⟩,
      fun ⟨y,_,hx⟩ => ⟨y,y.property,hx⟩⟩
  rw [he,hd,uword,uword,hist_map,hist_map]
  apply hist_congr (k := 0)
  intro A _
  have hu : (A.map e : Set α) ⊆ S := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  rw [cutSpan_part h k hs ht hf hg hu,Finset.coe_map,Finset.coe_map,Set.image_image]
  rfl

theorem canopyPoly_free_eq (h : ValidCuts o C) (k : ValidCuts b D)
    (hn : NoBalanced C) (kn : NoBalanced D) {I : Finset ↥(arms h)} {J : Finset ↥(arms k)}
    (he : canopyPoly h I = canopyPoly k J) :
    unrootedPoly C (forestSet h I) = unrootedPoly D (forestSet k J) := by
  obtain ⟨a,ha⟩ := exists_arm_branches h
  obtain ⟨c,hc⟩ := exists_arm_branches k
  have hh (i : ↥(arms h)) : plantedPoly C (armSet h i) = (a i).poly := by
    rw [plantedPoly,plantedHist,(ha i).hist_eq_full h,moment_full]
  have hk (j : ↥(arms k)) : plantedPoly D (armSet k j) = (c j).poly := by
    rw [plantedPoly,plantedHist,(hc j).hist_eq_full k,moment_full]
  have hf : (∏ i : ↥I, (a i).poly) = ∏ j : ↥J, (c j).poly := by
    unfold canopyPoly at he
    simp_rw [hh,hk] at he
    rw [← Finset.prod_attach I,← Finset.prod_attach J] at he
    exact he
  obtain ⟨e,heq⟩ := eq_prod_equiv (fun i : ↥I => a i) (fun j : ↥J => c j) hf
  have ht := forest_correction h hn I
  have hu := forest_correction k kn J
  change canopyPoly h I - _ = _ at ht
  change canopyPoly k J - _ = _ at hu
  rw [he] at ht
  suffices canopyPoly k J - unrootedPoly C (forestSet h I) = canopyPoly k J - unrootedPoly D (forestSet k J) from sub_right_injective this
  rw [ht,hu,← Finset.sum_attach,← Finset.sum_attach J]
  apply Fintype.sum_equiv e
  intro i
  have hp := partIso_of_poly h k (ha i) (hc (e i)) (heq i)
  have hw := uword_of_partIso h k (S := armSet h i) (T := armSet k (e i))
    (s := i.val.val.2) (t := (e i).val.val.2) (mem_arms.mp i.val.property).1
    (mem_arms.mp (e i).val.property).1 hp
  simp only [hh,hk,unrootedPoly,hw,heq i]

theorem residual_free_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hr : 2 ≤ (maximalArms h m).card)
    (hp : (maximalArms h m).card*m < Fintype.card α) :
    unrootedPoly C (forestSet h (residual h m)) = unrootedPoly D (forestSet k (residual k m)) :=
  canopyPoly_free_eq h k (hm.noBalanced hl) (hn.noBalanced hl) (residual_poly_eq hm hn hl hu hr hp)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical

theorem pair_solve {x y z w H u : B} {a b : ℚ} {m : ℕ}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hh : 0 < H.natDegree)
    (hy : specZero y = X^m-1) (hz : specZero z = X^m-1)
    (hu : u = 0 ∨ u = H-1)
    (hs : a • x + b • y = a • z + b • w)
    (he : H*(x*y) + u*(x+y) = H*(z*w) + u*(z+w)) :
    x+y = z+w ∧ x*y = z*w := by
  have hn : H ≠ 0 := fun h => by rw [h,natDegree_zero] at hh;omega
  have hg : x+y = z+w := by
    by_cases hx : x = z
    · rw [hx] at hs ⊢
      rw [smul_right_injective B hb.ne' (add_left_cancel hs)]
    have hq : H * (b • y - a • z) + (b-a) • u = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
      rw [mul_zero]
      simp only [Algebra.smul_def,map_sub] at hs ⊢
      linear_combination (algebraMap ℚ B b)*he - (H*z+u)*hs
    have heq : b = a := by
      rcases hu with rfl|rfl
      · rw [smul_zero,add_zero] at hq
        have hs := congrArg specZero (sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hn))
        rw [specZero_smul,specZero_smul,hy,hz] at hs
        have hp : (X^m-1 : ℚ[X]) ≠ 0 := by
          intro he
          have := shifted_degree hm
          rw [he,natDegree_zero] at this
          omega
        exact smul_left_injective ℚ hp hs
      · by_contra hba
        have hd : H ∣ (algebraMap ℚ B (b-a)) := by
          refine ⟨b • y - a • z + algebraMap ℚ B (b-a),?_⟩
          simp only [Algebra.smul_def] at hq ⊢
          linear_combination -hq
        have ht := natDegree_le_of_dvd hd (by intro h;apply hba;apply (algebraMap ℚ B).injective;rwa [map_sub,sub_eq_zero] at h)
        simp only [Polynomial.algebraMap_apply,natDegree_C] at ht
        omega
    rw [heq,← smul_add,← smul_add] at hs
    exact smul_right_injective B ha.ne' hs
  rw [hg] at he
  exact ⟨hg,mul_left_cancel₀ hn (add_right_cancel he)⟩


theorem pair_compare {x y z w H R f g u v f' g' u' v' : B} {a b : ℚ} {m : ℕ}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hh : 0 < H.natDegree)
    (hy : specZero y = X^m-1) (hz : specZero z = X^m-1)
    (hu : u = R + f - 1 + (H-1)*x) (hv : v = R + g - 1 + (H-1)*y)
    (hu' : u' = R + f' - 1 + (H-1)*z) (hv' : v' = R + g' - 1 + (H-1)*w)
    (ht : u+v-R + H*(x*y) = u'+v'-R + H*(z*w))
    (hf : a • f + b • g = a • f' + b • g')
    (hg : b • u + a • v = b • u' + a • v')
    (hs : f+g = f'+g' ∨ u+v = u'+v') :
    H*((1+x)*(1+y)) = H*((1+z)*(1+w)) := by
  have hn : H-1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e,natDegree_one] at hh;omega)
  have he : x+y = z+w ∧ x*y = z*w := by
    simp only [Algebra.smul_def] at hf hg
    rcases hs with hs|hs
    · refine pair_solve hm hb ha hh hy hz (u := H-1) (Or.inr rfl) ?_ ?_
      · apply mul_left_cancel₀ hn
        simp only [Algebra.smul_def]
        let A := algebraMap ℚ B a
        let B' := algebraMap ℚ B b
        linear_combination hg - B'*hu - A*hv + B'*hu' + A*hv' - (A+B')*hs + hf
      · linear_combination ht - hu - hv + hu' + hv' - hs
    · refine pair_solve hm ha hb hh hy hz (u := 0) (Or.inl rfl) ?_ ?_
      · apply mul_left_cancel₀ hn
        simp only [Algebra.smul_def]
        let A := algebraMap ℚ B a
        let B' := algebraMap ℚ B b
        linear_combination (A+B')*hs - hg - A*hu - B'*hv + A*hu' + B'*hv' - hf
      · linear_combination ht - hs
  linear_combination H*he.1 + H*he.2

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open scoped Classical

theorem distinct_weight_pair {a b : ℚ} {x y z w : W} {i j k l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : Weight i x) (hy : Weight j y)
    (hz : Weight k z) (hw : Weight l w) (hX : mass x = 1) (hZ : mass z = 1) (hW : mass w = 1)
    (he : a • x + b • y = a • z + b • w) (hd : i ≠ j) : x + y = z + w := by
  by_cases hh : a = b
  · rw [← hh,← smul_add,← smul_add] at he
    exact smul_right_injective W ha.ne' he
  have hp := congrArg (scaleGain (fun r => if r = i then 1 else 0)) he
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,hx.scaleGain,hy.scaleGain,
    hz.scaleGain,hw.scaleGain,if_pos rfl,if_neg hd.symm,one_smul,zero_smul,smul_zero,add_zero] at hp
  have hm := congrArg mass hp
  simp only [map_smul,map_add,hX,hZ,hW,smul_eq_mul,mul_one] at hm
  have ht : k = i ∧ l ≠ i := by
    by_cases h : k = i <;> by_cases g : l = i <;> simp [h,g] at hm ⊢ <;> grind
  rw [if_pos ht.1,if_neg ht.2,one_smul,zero_smul,smul_zero,add_zero] at hp
  have h := smul_right_injective W ha.ne' hp
  rw [h] at he ⊢
  rw [smul_right_injective W hb.ne' (add_left_cancel he)]

end EvansWord
namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m : ℕ}

structure Duet (h : ValidCuts o C) (m : ℕ) where
  i : ↥(arms h)
  j : ↥(arms h)
  ne : i ≠ j
  full : maximalArms h m = {i,j}

omit [Fintype α] [DecidableEq α] in
theorem Duet.card (d : Duet h m) : (maximalArms h m).card = 2 := by simp [d.full,d.ne]

omit [Fintype α] [DecidableEq α] in
theorem Duet.left (d : Duet h m) : d.i ∈ maximalArms h m := by simp [d.full]

omit [Fintype α] [DecidableEq α] in
theorem Duet.right (d : Duet h m) : d.j ∈ maximalArms h m := by simp [d.full]

omit [Fintype α] [DecidableEq α] in
def Duet.swap (d : Duet h m) : Duet h m := ⟨d.j,d.i,d.ne.symm,d.full.trans (Finset.pair_comm _ _)⟩

omit [Fintype α] [DecidableEq α] in
theorem Duet.stem_pair (d : Duet h m) :
    OMA.S_evans_lanoue_tree_from_random_subtree_lengths.stems h m =
      {armStem h d.i,armStem h d.j} := by
  rw [stems,d.full,Finset.insert_val_of_notMem (by simp [d.ne])]
  simp

omit [Fintype α] [DecidableEq α] in
theorem Duet.match_stems (d : Duet h m) (e : Duet k m) (hs : stems h m = stems k m) :
    ∃ e : Duet k m, armStem h d.i = armStem k e.i ∧ armStem h d.j = armStem k e.j := by
  rw [d.stem_pair,e.stem_pair] at hs
  have hh : armStem h d.i = armStem k e.i ∨ armStem h d.i = armStem k e.j := by
    have hmem : armStem h d.i ∈ ({armStem h d.i,armStem h d.j} : Multiset ℚ) := by simp
    rw [hs] at hmem
    simpa using hmem
  have ht := congrArg Multiset.sum hs
  simp at ht
  rcases hh with hh|hh
  · exact ⟨e,hh,by linarith⟩
  · exact ⟨e.swap,hh,show armStem h d.j = armStem k e.i by linarith⟩

noncomputable def withArm (h : ValidCuts o C) (m : ℕ) (i : ↥(arms h)) : W :=
  uword C (canopy h (insert i (residual h m)))

theorem Duet.one_deleted (d : Duet h m) :
    deleted h m 1 = armStem h d.j • withArm h m d.i + armStem h d.i • withArm h m d.j := by
  change mixture h (maximalArms h m) (armStem h) 1 = _
  rw [mixture_previous h _ d.card,mixedLaw,d.full,Finset.sum_pair d.ne]
  have he : ({d.i,d.j} : Finset ↥(arms h)).erase d.j = {d.i} := by rw [Finset.pair_comm]; simp [d.ne.symm]
  rw [he]
  simp [d.ne,withArm,residual,d.full]

theorem Duet.weighted (d : Duet h m) :
    weightedArms h m 0 = armStem h d.i • armLaw h d.i + armStem h d.j • armLaw h d.j := by
  rw [weightedArms,d.full,Finset.sum_pair d.ne]
  simp [esp]

omit [DecidableEq α] in
theorem Duet.loss (d : Duet h m) (hm : LargestSmall h m) (hl : 2*m < Fintype.card α) :
    cutSpan C (Finset.univ : Finset α) - cutSpan C (canopy h (insert d.i (residual h m))) =
      armLength h d.j := by
  have hh : canopy h Finset.univ = Finset.univ := by
    rw [canopy,forestSet_univ h (hm.noBalanced hl)]
    ext; simp
  have hx := hm.canopy_loss hl (I := Finset.univ) (by rwa [hh,Finset.card_univ]) (Finset.mem_univ d.j)
  rw [hh] at hx
  have he : insert d.i (residual h m) = Finset.univ.erase d.j := by
    ext x
    simp [residual,d.full]
    by_cases he : x = d.i <;> simp [he,d.ne]
  rw [he,hx]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m : ℕ}

noncomputable def excess (h : ValidCuts o C) (i : ↥(arms h)) :=
  plantedPoly C (armSet h i) - 1

theorem excess_spec {i : ↥(arms h)} (hi : i ∈ maximalArms h m) :
    specZero (excess h i) = X^m-1 := by
  obtain ⟨t,ht,hs⟩ := armPlant_poly h i
  rw [excess,map_sub,map_one,ht,show specZero t.poly = X^t.size from t.specialize,
    hs,(Finset.mem_filter.mp hi).2]

omit [Fintype α] [DecidableEq α] in
theorem not_residual {i : ↥(arms h)} (hi : i ∈ maximalArms h m) :
    i ∉ residual h m := fun he => (Finset.mem_compl.mp he) hi

omit [Fintype α] [DecidableEq α] in
theorem Duet.cover (d : Duet h m) :
    insert d.i (insert d.j (residual h m)) = Finset.univ := by
  ext x
  simp [residual,d.full]
  tauto

theorem withArm_moment (hn : NoBalanced C) {i : ↥(arms h)} (hi : i ∈ maximalArms h m) :
    moment (withArm h m i) = unrootedPoly C (forestSet h (residual h m)) + moment (armLaw h i)
      - 1 + (canopyPoly h (residual h m)-1)*excess h i := canopy_add h hn (not_residual hi)

theorem Duet.total (d : Duet h m) (hn : NoBalanced C) :
    moment (uword C Finset.univ) =
      moment (withArm h m d.i) + moment (withArm h m d.j) -
      unrootedPoly C (forestSet h (residual h m)) +
      canopyPoly h (residual h m) * (excess h d.i * excess h d.j) := by
  have hi : d.i ∉ insert d.j (residual h m) := by simp only [Finset.mem_insert,d.ne,
    not_residual d.left,false_or,not_false_eq_true]
  have he := canopy_add h hn hi
  rw [d.cover,forestSet_univ h hn,unrootedPoly,
    show labels (Set.univ : Set α) = Finset.univ by ext;simp] at he
  rw [he,withArm_moment hn d.left]
  change _ = _ + unrootedPoly C (forestSet h (insert d.j (residual h m))) - _ + _
  unfold excess canopyPoly
  rw [Finset.prod_insert (not_residual d.right)]
  change _ = (_ + unrootedPoly C (armSet h d.i) - 1 + _) + _ - _ + _
  ring

theorem Duet.center (d : Duet h m) (hn : NoBalanced C) :
    centerPoly h = canopyPoly h (residual h m) * ((1+excess h d.i)*(1+excess h d.j)) := by
  have he : centerPoly h = canopyPoly h Finset.univ := by
    rw [canopyPoly,← forest_product,forestSet_univ h hn];rfl
  have hi : d.i ∉ insert d.j (residual h m) := by simp only [Finset.mem_insert,d.ne,
    not_residual d.left,false_or,not_false_eq_true]
  rw [he,← d.cover,canopyPoly,Finset.prod_insert hi,Finset.prod_insert (not_residual d.right)]
  unfold canopyPoly excess
  ring

theorem Duet.observed (d : Duet h m) (e : Duet k m)
    (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (ha : armStem h d.i = armStem k e.i) (hb : armStem h d.j = armStem k e.j) :
    let a := armStem h d.i
    let r := armStem h d.j
    a • armLaw h d.i + r • armLaw h d.j = a • armLaw k e.i + r • armLaw k e.j ∧
    r • withArm h m d.i + a • withArm h m d.j = r • withArm k m e.i + a • withArm k m e.j ∧
    (armLaw h d.i + armLaw h d.j = armLaw k e.i + armLaw k e.j ∨
      withArm h m d.i + withArm h m d.j = withArm k m e.i + withArm k m e.j) := by
  have hf := weightedArms_eq hm hn hl hu (p := 0) hl
  rw [d.weighted,e.weighted,← ha,← hb] at hf
  have hg := deleted_eq hm hn hl hu (p := 1) hl
  rw [d.one_deleted,e.one_deleted,← ha,← hb] at hg
  refine ⟨hf,hg,?_⟩
  by_cases hs : armStem h d.i = armStem h d.j
  · left
    rw [hs,← smul_add,← smul_add] at hf
    exact smul_right_injective W (armStem_pos h d.j).ne' hf
  by_cases ht : cutSpan C (armSet h d.i) = cutSpan C (armSet h d.j)
  · right
    apply distinct_weight_pair (armStem_pos h d.j) (armStem_pos h d.i)
      (weight_uword h _) (weight_uword h _) (weight_uword k _) (weight_uword k _)
      (mass_hist _ _) (mass_hist _ _) (mass_hist _ _) hg
    intro hh
    have h₁ := d.loss hm hl
    have h₂ := d.swap.loss hm hl
    change _ - cutSpan C (canopy h (insert d.j (residual h m))) = armLength h d.i at h₂
    rw [hh,h₂] at h₁
    unfold armLength at h₁
    rw [arm_total,arm_total,ht] at h₁
    exact hs (congrArg Nat.cast (Nat.add_left_cancel h₁))
  · left
    have hv (i : ↥(arms h)) : Weight (cutSpan C (armSet h i)) (armLaw h i) := by
      simpa [armLaw] using weight_uword h (labels (armSet h i))
    exact distinct_weight_pair (armStem_pos h d.i) (armStem_pos h d.j) (hv d.i) (hv d.j)
      (weight_uword k _) (weight_uword k _) (mass_hist _ _) (mass_hist _ _) (mass_hist _ _) hf ht

theorem sameCuts_of_two (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hr : (maximalArms h m).card = 2) : SameCuts C D := by
  obtain ⟨i,j,hij,hd⟩ := Finset.card_eq_two.mp hr
  let d : Duet h m := ⟨i,j,hij,hd⟩
  obtain ⟨i',j',hij',he⟩ := Finset.card_eq_two.mp ((maximal_count_eq hm hn hl hu).symm.trans hr)
  obtain ⟨e,ha,hb⟩ := d.match_stems ⟨i',j',hij',he⟩ (stems_eq hm hn hl hu)
  obtain ⟨hf,hg,hs⟩ := d.observed e hm hn hl hu ha hb
  have hf' := congrArg moment hf
  have hg' := congrArg moment hg
  simp only [map_add,map_smul] at hf' hg'
  have hp : (maximalArms h m).card*m < Fintype.card α := by rwa [hr]
  have he₁ := residual_poly_eq hm hn hl hu hr.ge hp
  have he₂ := residual_free_eq hm hn hl hu hr.ge hp
  have ht := congrArg moment hu
  rw [d.total (hm.noBalanced hl),e.total (hn.noBalanced hl),← he₁,← he₂] at ht
  have hi := withArm_moment (hn.noBalanced hl) e.left
  have hj := withArm_moment (hn.noBalanced hl) e.right
  rw [← he₁,← he₂] at hi hj
  apply sameCuts_of_centerPoly h k (hm.noBalanced hl) (hn.noBalanced hl)
  rw [d.center (hm.noBalanced hl),e.center (hn.noBalanced hl),← he₁]
  apply pair_compare hm.positive (armStem_pos h d.i) (armStem_pos h d.j) _
    (excess_spec d.right) (excess_spec e.left)
    (withArm_moment (hm.noBalanced hl) d.left) (withArm_moment (hm.noBalanced hl) d.right)
    hi hj ht hf' hg'
  · rcases hs with hs|hs
    · exact Or.inl (by simpa only [map_add] using congrArg moment hs)
    · exact Or.inr (by simpa only [map_add] using congrArg moment hs)
  · rw [canopy_degree]
    have := hm.residual_card hl
    omega

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Sorting retained maximal arms by stem length -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p n Z : ℕ}

def CommonLength (h : ValidCuts o C) (m Z : ℕ) : Prop :=
  ∀ i ∈ maximalArms h m, armLength h i = Z

noncomputable def armScore (h : ValidCuts o C) (L : Test m) (i : ↥(arms h)) : ℚ :=
  score L (plantedHist C (armSet h i))

theorem test_mixture_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hp : (p+1)*m < Fintype.card α) (L : Test m) :
    mixture h (maximalArms h m) (armScore h L) p =
      mixture k (maximalArms k m) (armScore k L) p := by
  have ht := (hm.selection hl L).repeat hm hl hp
  rw [hu,(hn.selection hl L).repeat hn hl hp,← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at ht
  exact smul_right_injective W (show (p.factorial : ℚ) ≠ 0 by positivity) ht.symm

theorem test_esp_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hp : (p+1)*m < Fintype.card α) (L : Test m) :
    esp (maximalArms h m) (armScore h L) p = esp (maximalArms k m) (armScore k L) p := by
  rw [← mixture_mass h,← mixture_mass k,test_mixture_eq hm hn hl hu hp L]

theorem LargestSmall.complement_mixture (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hn : m < n+1) (he : p*m+(m+(n+1)) = Fintype.card α) (a : ↥(arms h) → ℚ) :
    EvansWord.terminal (stemTest n) (mixture h (maximalArms h m) a p) =
      (↑(n+1).factorial : ℚ) • ∑ i ∈ maximalArms h m,
        (armStem h i * esp ((maximalArms h m).erase i) a p) • armLaw h i := by
  rw [mixture,map_sum]
  trans (↑(n+1).factorial : ℚ) •
    ∑ J ∈ (maximalArms h m).powersetCard p, ∑ i ∈ maximalArms h m \ J,
      ((∏ j ∈ J,a j) * armStem h i) • armLaw h i
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    have hh := forestSet_sdiff_card (I := Finset.univ) (m := m) hs
    rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,hc,
      ← Finset.compl_eq_univ_sdiff] at hh
    rw [map_smul,hm.complement_stem hl hn (by rw [canopy_card];omega),maximalArms_sdiff,
      smul_comm,Finset.smul_sum]
    simp only [mul_smul]
  · rw [sum_sdiff_swap]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm,esp,Finset.sum_mul,Finset.sum_smul]

theorem CommonLength.scale (hc : CommonLength h m Z) {i : ↥(arms h)}
    (hi : i ∈ maximalArms h m) (f : ℕ → ℚ) (q : ℚ) :
    scaleGain (fun n => f (Z-n) / ↑(Z-n)) ((armStem h i * q) • armLaw h i) =
      (f i.val.2 * q) • armLaw h i := by
  have hx : Z - cutSpan C (labels (armSet h i)) = i.val.2 := by
    rw [coe_labels,← hc i hi,armLength,arm_total,Nat.add_sub_cancel_left]
  have ht : (i.val.2 : ℚ) ≠ 0 := (armStem_pos h i).ne'
  rw [armLaw,map_smul,(weight_uword h _).scaleGain,hx,smul_smul]
  congr 1
  unfold armStem
  field_simp

theorem class_mixture_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hc : CommonLength h m Z) (hd : CommonLength k m Z)
    (hp : (p+2)*m < Fintype.card α) (L : Test m) (f : ℕ → ℚ) :
    ∑ i ∈ maximalArms h m,
      (f i.val.2 * esp ((maximalArms h m).erase i) (armScore h L) p) • armLaw h i =
    ∑ i ∈ maximalArms k m,
      (f i.val.2 * esp ((maximalArms k m).erase i) (armScore k L) p) • armLaw k i := by
  rw [Nat.add_mul] at hp
  let n := Fintype.card α - (p*m+m+1)
  have hx : m < n+1 := by unfold n;omega
  have he : p*m+(m+(n+1)) = Fintype.card α := by unfold n;omega
  have hh := hm.complement_mixture hl hx he (armScore h L)
  rw [test_mixture_eq hm hn hl hu (by rw [Nat.add_mul];omega),hn.complement_mixture hl hx he] at hh
  have ht := congrArg (scaleGain (fun n => f (Z-n) / ↑(Z-n)))
    (smul_right_injective W (show (↑(n+1).factorial : ℚ) ≠ 0 by positivity) hh.symm)
  rw [map_sum,map_sum] at ht
  exact (Finset.sum_congr rfl (fun i hi => (hc.scale hi f _).symm)).trans
    (ht.trans (Finset.sum_congr rfl (fun i hi => hd.scale hi f _)))

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansTree EvansWord Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p : ℕ} {s : ℚ}

def CommonStem (h : ValidCuts o C) (m : ℕ) (s : ℚ) : Prop :=
  ∀ i ∈ maximalArms h m, armStem h i = s

omit [DecidableEq α] in
theorem LargestSmall.maximal_nonempty (hm : LargestSmall h m) (hl : 2*m < Fintype.card α) :
    (maximalArms h m).Nonempty := by
  obtain ⟨q,hq⟩ := hm.1
  rw [hm.slices_eq_arms hl] at hq
  obtain ⟨hq,hc⟩ := Finset.mem_filter.mp hq
  exact ⟨⟨q,hq⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩

theorem CommonStem.transfer (hs : CommonStem h m s) (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ) :
    CommonStem k m s := by
  intro j hj
  have hh : armStem k j ∈ stems h m := by
    rw [stems_eq hm hn hl hu,stems]
    exact Multiset.mem_map.mpr ⟨j,hj,rfl⟩
  obtain ⟨i,hi,hh⟩ := Multiset.mem_map.mp hh
  exact hh.symm.trans (hs i hi)

theorem CommonStem.deleted (hs : CommonStem h m s) (p : ℕ) :
    OMA.S_evans_lanoue_tree_from_random_subtree_lengths.deleted h m p =
      s^p • mixture h (maximalArms h m) (fun _ => 1) p := by
  rw [OMA.S_evans_lanoue_tree_from_random_subtree_lengths.deleted,mixture,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  obtain ⟨hj,hc⟩ := Finset.mem_powersetCard.mp hJ
  rw [Finset.prod_congr rfl (show ∀ i ∈ J, armStem h i = s from fun i hi => hs i (hj hi)),
    Finset.prod_const,hc,Finset.prod_const_one,one_smul]

theorem CommonStem.weighted (hs : CommonStem h m s) :
    weightedArms h m 0 = s • ∑ i ∈ maximalArms h m, armLaw h i := by
  rw [weightedArms,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hs i hi,esp]

theorem uniform_mixture (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hs : CommonStem h m s) (hp : (p+1)*m < Fintype.card α) :
    mixture h (maximalArms h m) (fun _ => 1) p =
      mixture k (maximalArms k m) (fun _ => 1) p := by
  obtain ⟨i,hi⟩ := hm.maximal_nonempty hl
  have hz := armStem_pos h i
  rw [hs i hi] at hz
  have hh := deleted_eq hm hn hl hu hp
  rw [hs.deleted,(hs.transfer hm hn hl hu).deleted] at hh
  exact smul_right_injective W (pow_ne_zero p hz.ne') hh

theorem uniform_arm_sum (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hs : CommonStem h m s) :
    ∑ i ∈ maximalArms h m, armLaw h i = ∑ i ∈ maximalArms k m, armLaw k i := by
  obtain ⟨i,hi⟩ := hm.maximal_nonempty hl
  have hz := armStem_pos h i
  rw [hs i hi] at hz
  have hh := weightedArms_eq hm hn hl hu (p := 0) hl
  rw [hs.weighted,(hs.transfer hm hn hl hu).weighted] at hh
  exact smul_right_injective W hz.ne' hh

theorem correction_split (h : ValidCuts o C) (hn : NoBalanced C) (m : ℕ) :
    centerPoly h - moment (uword C Finset.univ) =
      (canopyPoly h (residual h m) - unrootedPoly C (forestSet h (residual h m))) +
      (mixedPlant h (maximalArms h m) (fun _ => 1) - mixedFree h (maximalArms h m) (fun _ => 1)) := by
  have he := center_correction h hn
  rw [unrootedPoly,show labels (Set.univ : Set α) = Finset.univ by ext;simp] at he
  rw [he,canopyPoly,forest_correction h hn,mixedPlant,mixedFree,← Finset.sum_sub_distrib]
  simp only [one_smul,sub_sub_sub_cancel_right]
  rw [add_comm]
  exact (Finset.sum_add_sum_compl _ _).symm

theorem mixedFree_one (h : ValidCuts o C) (m : ℕ) :
    mixedFree h (maximalArms h m) (fun _ => 1) =
      moment (∑ i ∈ maximalArms h m, armLaw h i) - (maximalArms h m).card • (1 : B) := by
  rw [mixedFree,map_sum,← Finset.sum_const,← Finset.sum_sub_distrib]
  simp [armLaw,unrootedPoly]

theorem sameCuts_of_patch (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hs : CommonStem h m s)
    (he : canopyPoly h (residual h m) = canopyPoly k (residual k m))
    (hf : unrootedPoly C (forestSet h (residual h m)) = unrootedPoly D (forestSet k (residual k m)))
    (hp : mixedPlant h (maximalArms h m) (fun _ => 1) = mixedPlant k (maximalArms k m) (fun _ => 1)) :
    SameCuts C D := by
  have hh := correction_split h (hm.noBalanced hl) m
  rw [hu,he,hf,hp,mixedFree_one,uniform_arm_sum hm hn hl hu hs,maximal_count_eq hm hn hl hu,
    ← mixedFree_one,← correction_split k (hn.noBalanced hl)] at hh
  exact sameCuts_of_centerPoly h k (hm.noBalanced hl) (hn.noBalanced hl) (sub_left_inj.mp hh)

theorem sameCuts_of_positive_equal (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hr : 2 ≤ (maximalArms h m).card)
    (hp : (maximalArms h m).card*m < Fintype.card α)
    (hs : CommonStem h m s) : SameCuts C D := by
  have he := residual_poly_eq hm hn hl hu hr hp
  have hf := residual_free_eq hm hn hl hu hr hp
  apply sameCuts_of_patch hm hn hl hu hs he hf
  have hc := maximal_count_eq hm hn hl hu
  obtain ⟨p,hp'⟩ := Nat.exists_eq_succ_of_ne_zero (show (maximalArms h m).card ≠ 0 by omega)
  change (maximalArms h m).card = p+1 at hp'
  have hh := uniform_mixture hm hn hl hu hs (p := p) (by rwa [← hp'])
  rw [mixture_previous h _ hp',mixture_previous k _ (hc.symm.trans hp')] at hh
  simp only [Finset.prod_const_one] at hh
  have ht := congrArg moment hh
  rw [mixedLaw_moment h (hm.noBalanced hl),mixedLaw_moment k (hn.noBalanced hl),
    Finset.sum_const,Finset.sum_const,mixedFree_one,mixedFree_one,uniform_arm_sum hm hn hl hu hs,
    hc] at ht
  unfold residual at he hf
  rw [he,hf] at ht
  have hz : canopyPoly k (maximalArms k m)ᶜ - 1 ≠ 0 := by
    intro he'
    have hh := hn.residual_card hl
    unfold residual at hh
    rw [← canopy_degree,sub_eq_zero.mp he',natDegree_one] at hh
    rw [hc] at hp
    omega
  exact mul_left_cancel₀ hz (add_left_cancel (add_left_cancel ht))

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p n Z : ℕ}

noncomputable def classPower (h : ValidCuts o C) (L : Test m) (f : ℕ → ℚ) (p n : ℕ) :=
  ∑ i ∈ maximalArms h m,
    (f i.val.2 * (armScore h L i)^p *
      esp ((maximalArms h m).erase i) (armScore h L) n) • armLaw h i

theorem classPower_step (h : ValidCuts o C) (L : Test m) (f : ℕ → ℚ) (p n : ℕ) :
    classPower h L f (p+1) n = esp (maximalArms h m) (armScore h L) (n+1) • classPower h L f p 0 -
      classPower h L f p (n+1) := by
  rw [classPower,classPower,classPower,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [esp_erase hi,smul_smul,← sub_smul,show esp ((maximalArms h m).erase i) (armScore h L) 0 = 1
    by simp [esp]]
  congr 1
  ring

theorem classPower_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hc : CommonLength h m Z) (hd : CommonLength k m Z)
    (hp : (p+n+2)*m < Fintype.card α) (L : Test m) (f : ℕ → ℚ) :
    classPower h L f p n = classPower k L f p n := by
  induction p generalizing n with
  | zero =>
    rw [zero_add] at hp
    simpa only [classPower,pow_zero,mul_one] using class_mixture_eq hm hn hl hu hc hd hp L f
  | succ p ih =>
    rw [classPower_step,classPower_step k,
      test_esp_eq hm hn hl hu (by exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hp),
      ih (n := 0) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hp),
      ih (n := n+1) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hp)]

theorem class_power_sum (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hc : CommonLength h m Z) (hd : CommonLength k m Z)
    (hp : (p+2)*m < Fintype.card α) (L : Test m) (f : ℕ → ℚ) :
    ∑ i ∈ maximalArms h m, (f i.val.2 * (armScore h L i)^p) • armLaw h i =
    ∑ i ∈ maximalArms k m, (f i.val.2 * (armScore k L i)^p) • armLaw k i := by
  simpa [classPower,esp] using classPower_eq hm hn hl hu hc hd (n := 0) (p := p) hp L f
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## The final pair observation when the residual is empty -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p n Z : ℕ}
    {I : Finset ↥(arms h)}

theorem trace_visible (h : ValidCuts o C) (S : Set α) (hm : 0 < m) (hn : m < S.ncard) (L : Lin) :
    L (traces h m S) =
      ∑ p ∈ openCuts h (labels S), if (clade (labels S) p).card = m then
        (p.2 : ℚ) * L (uword C (clade (labels S) p)) else 0 := by
  rw [traces,map_sum,openCuts,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have he : clade (labels S) p = labels (S ∩ p.1) := by ext;simp [clade]
  rw [traceTerm,he,labels_card,coe_labels]
  by_cases hh : (S ∩ p.1).ncard = m
  · have hn' : (S ∩ p.1ᶜ).Nonempty := by
      have ht := split_count S p.1
      exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    have hs : HitsBoth S p.1 := ⟨(Set.ncard_pos (Set.toFinite _)).mp (by omega),hn'⟩
    simp [hs,hh]
  · simp [hh]

omit [DecidableEq α] in
theorem pair_remains (h : ValidCuts o C) (hs : (canopy h I).card = 2*m)
    {i j : ↥(arms h)} (hi : i ∈ bigArms h I m) (hj : j ∈ bigArms h I m) (hne : i ≠ j) :
    clade (canopy h I) (reverseCut i.val) = labels (armSet h j) := by
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hd⟩ := Finset.mem_filter.mp hj
  have he : (clade (canopy h I) (reverseCut i.val) : Set α) = forestSet h I \ armSet h i := by
    ext;simp [clade,reverseCut,armSet,canopy]
  have hsub : armSet h i ⊆ forestSet h I := fun x hx => (mem_forestSet h I x).mpr ⟨i,hi,hx⟩
  have hh := Set.ncard_sdiff_add_ncard_of_subset hsub
  rw [canopy_card] at hs
  apply Finset.coe_injective
  rw [he,coe_labels]
  symm
  exact Set.eq_of_subset_of_ncard_le
    (fun x hx => ⟨(mem_forestSet h I x).mpr ⟨j,hj,hx⟩,fun hy => Set.disjoint_left.mp (armSet_disjoint h hne) hy hx⟩)
    (by rw [hc,hs] at hh;rw [hd];omega)

theorem LargestSmall.final_pair (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : (canopy h I).card = 2*m) (hc : (bigArms h I m).card = 2) (L : Lin) :
    L (traces h m (forestSet h I)) =
      (∑ j ∈ bigArms h I m, armStem h j) * ∑ i ∈ bigArms h I m, L (armLaw h i) := by
  have hp := hm.positive
  let F := fun p : Set α × ℕ => (p.2 : ℚ) * L (uword C (clade (canopy h I) p))
  have ht := hm.sum_visible hl he.ge hp F
  rw [trace_visible h _ hp (by rw [canopy_card] at he;omega)]
  refine ht.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh : ((bigArms h I m).erase i).card = 1 := by rw [Finset.card_erase_of_mem hi,hc]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hh
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp (show j ∈ (bigArms h I m).erase i by simp [hj])
  rw [if_pos he,← Finset.add_sum_erase _ _ hi,hj,Finset.sum_singleton,mul_add]
  dsimp only [F]
  rw [clade_arm (Finset.mem_filter.mp hi).1,pair_remains h he hi hj' hne.symm]
  rfl

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {ι : Type} [DecidableEq ι]

noncomputable def pairMoment (E : Finset ι) (a z f : ι → ℚ) (p : ℕ) :=
  ∑ J ∈ E.powersetCard p, (∏ j ∈ J,z j) * (∑ j ∈ E \ J,a j) * ∑ i ∈ E \ J,f i

noncomputable def mixedElementary (E : Finset ι) (a z : ι → ℚ) (p : ℕ) :=
  ∑ i ∈ E, a i * esp (E.erase i) z p

theorem mixedElementary_eq (E : Finset ι) (a z : ι → ℚ) (p : ℕ) :
    mixedElementary E a z p = ∑ J ∈ E.powersetCard p, (∏ j ∈ J,z j) * (∑ j ∈ E \ J,a j) := by
  simp only [Finset.mul_sum]
  rw [sum_sdiff_swap]
  unfold mixedElementary
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm,esp,Finset.sum_mul]

theorem pairMoment_one (E : Finset ι) (a z : ι → ℚ) (p : ℕ) (hp : E.card = p+2) :
    pairMoment E a z (fun _ => 1) p = mixedElementary E a z p * 2 := by
  rw [pairMoment,mixedElementary_eq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
  simp [Finset.card_sdiff_of_subset hs,hc,hp]

theorem pairMoment_eq (E : Finset ι) (a z f : ι → ℚ) (p : ℕ) :
    pairMoment E a z f p = ∑ i ∈ E, f i *
      (mixedElementary (E.erase i) a z p + a i * esp (E.erase i) z p) := by
  unfold pairMoment
  simp only [Finset.mul_sum (s := _) (f := f)]
  rw [sum_sdiff_swap]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mixedElementary_eq,esp,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hn : i ∉ J := fun hh => Finset.notMem_erase i E ((Finset.mem_powersetCard.mp hJ).1 hh)
  have he : E.erase i \ J = (E \ J).erase i := by ext; simp;tauto
  rw [he,← Finset.add_sum_erase (E \ J) a (Finset.mem_sdiff.mpr ⟨hi,hn⟩)]
  ring

theorem mixedElementary_step {E : Finset ι} {i : ι} (hi : i ∈ E) (a z : ι → ℚ) (p : ℕ) :
    mixedElementary E a z (p+1) = a i * esp (E.erase i) z (p+1) +
      mixedElementary (E.erase i) a z (p+1) + z i * mixedElementary (E.erase i) a z p := by
  simp only [mixedElementary]
  rw [← Finset.add_sum_erase E _ hi,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  rw [esp_erase (Finset.mem_erase.mpr ⟨hne.symm,hi⟩ : i ∈ E.erase j),Finset.erase_right_comm]
  ring

variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p Z : ℕ}

theorem LargestSmall.final_moment (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : (p+2)*m = Fintype.card α) (hr : (maximalArms h m).card = p+2)
    (hc : CommonLength h m Z) (L : Test m) (f : ℕ → ℚ) :
    mass (scaleGain (fun n => f (Z-n))
      (EvansWord.terminal (stemTest (m-1)) (mixture h (maximalArms h m) (armScore h L) p))) =
    (m.factorial : ℚ) * pairMoment (maximalArms h m) (armStem h) (armScore h L) (fun i => f i.val.2) p := by
  let F : Lin := mass.comp (scaleGain (fun n => f (Z-n)))
  change F _ = _
  rw [mixture,map_sum,map_sum,pairMoment,Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨hs,hj⟩ := Finset.mem_powersetCard.mp hJ
  have hh := forestSet_sdiff_card (I := Finset.univ) (m := m) hs
  rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,hj,
    ← Finset.compl_eq_univ_sdiff] at hh
  have hp : (canopy h Jᶜ).card = 2*m := by rw [Nat.add_mul] at he;rw [canopy_card];omega
  have hq : (bigArms h Jᶜ m).card = 2 := by rw [maximalArms_sdiff,Finset.card_sdiff_of_subset hs,hj,hr];omega
  have hf : ∀ i ∈ maximalArms h m \ J, F (armLaw h i) = f i.val.2 := by
    intro i hi
    have ht := (Finset.mem_sdiff.mp hi).1
    have hx : Z - cutSpan C (labels (armSet h i)) = i.val.2 := by
      rw [coe_labels,← hc i ht,armLength,arm_total,Nat.add_sub_cancel_left]
    rw [armLaw,show F = _ from rfl,LinearMap.comp_apply,(weight_uword h _).scaleGain,hx,
      map_smul,smul_eq_mul,uword,mass_hist,mul_one]
  have ht : m+m = (forestSet h Jᶜ).ncard := by rw [canopy_card,two_mul] at hp;exact hp.symm
  rw [map_smul,canopy,terminal_traces h hm.positive hm.positive ht,map_smul,map_smul,
    hm.final_pair hl hp hq F,maximalArms_sdiff,Finset.sum_congr rfl hf]
  simp only [smul_eq_mul];ring

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {s : ℚ}

noncomputable def ordinarySlot (E I : Finset ι) (z : ι → ℚ) (n t : ℕ) :=
  ∑ i ∈ I, (z i)^n * esp (E.erase i) z t

noncomputable def markedSlot (E I : Finset ι) (a z : ι → ℚ) (n t : ℕ) :=
  ∑ i ∈ I, (z i)^n *
    (mixedElementary (E.erase i) a z t + a i * esp (E.erase i) z t)

theorem ordinarySlot_step {E I : Finset ι} (hi : I ⊆ E) (z : ι → ℚ) (n t : ℕ) :
    ordinarySlot E I z n (t+1) =
      (∑ i ∈ I, (z i)^n) * esp E z (t+1) - ordinarySlot E I z (n+1) t := by
  rw [ordinarySlot,ordinarySlot,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [esp_erase (hi h),pow_succ];ring

theorem markedSlot_step {E I : Finset ι} {a : ι → ℚ} (hi : I ⊆ E)
    (ha : ∀ i ∈ I, a i = s) (z : ι → ℚ) (n t : ℕ) :
    markedSlot E I a z n (t+1) =
      (∑ i ∈ I, (z i)^n) * mixedElementary E a z (t+1) - markedSlot E I a z (n+1) t +
        s * ordinarySlot E I z (n+1) t := by
  rw [markedSlot,markedSlot,ordinarySlot,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i h => ?_
  rw [mixedElementary_step (hi h),pow_succ,ha i h];ring

theorem markedSlot_zero {E I : Finset ι} (hi : I ⊆ E) (a z : ι → ℚ) (n : ℕ) :
    markedSlot E I a z n 0 = (∑ i ∈ I, (z i)^n) * mixedElementary E a z 0 := by
  rw [markedSlot,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i h => ?_
  simp [mixedElementary,esp,Finset.sum_erase_add _ _ (hi h)]

theorem slot_delta {E I : Finset ι} {F J : Finset κ} {a z : ι → ℚ} {b y : κ → ℚ}
    {N : ℕ} (hi : I ⊆ E) (hj : J ⊆ F) (ha : ∀ i ∈ I,a i = s) (hb : ∀ j ∈ J,b j = s)
    (he : ∀ l ≤ N, esp E z l = esp F y l)
    (hm : ∀ l ≤ N, mixedElementary E a z l = mixedElementary F b y l)
    (hp : ∀ l < N, ∑ i ∈ I,(z i)^l = ∑ j ∈ J,(y j)^l) (n t : ℕ) (ht : n+t=N) :
    ordinarySlot E I z n t - ordinarySlot F J y n t =
      (-1:ℚ)^t * ((∑ i ∈ I,(z i)^N) - ∑ j ∈ J,(y j)^N) ∧
    markedSlot E I a z n t - markedSlot F J b y n t =
      (-1:ℚ)^t * (mixedElementary E a z 0 - t*s) *
        ((∑ i ∈ I,(z i)^N) - ∑ j ∈ J,(y j)^N) := by
  induction t generalizing n with
  | zero =>
    rw [Nat.add_zero] at ht
    subst n
    rw [markedSlot_zero hi,markedSlot_zero hj,hm 0 (by omega)]
    simp [ordinarySlot,esp,mul_sub,mul_comm]
  | succ t ih =>
    obtain ⟨h1,h2⟩ := ih (n+1) (by omega)
    rw [ordinarySlot_step hi,ordinarySlot_step hj,markedSlot_step hi ha,markedSlot_step hj hb,
      hp n (by omega),he _ (by omega),hm (t+1) (by omega),pow_succ,Nat.cast_succ]
    constructor
    · linear_combination -h1
    · linear_combination -h2 + s*h1

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Comparing class moments in the two trees -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p n Z d : ℕ}

noncomputable def cohort (h : ValidCuts o C) (m d : ℕ) :=
  (maximalArms h m).filter (fun i => i.val.2 = d)

structure Compare (h : ValidCuts o C) (k : ValidCuts b D) (m Z : ℕ) : Prop where
  west : LargestSmall h m
  east : LargestSmall k m
  lt : 2*m < Fintype.card α
  obs : uword C Finset.univ = uword D Finset.univ
  first : CommonLength h m Z
  second : CommonLength k m Z
  many : 3 ≤ (maximalArms h m).card

variable (v : Compare h k m Z)
include v

theorem Compare.card : (maximalArms h m).card = (maximalArms k m).card :=
  maximal_count_eq v.west v.east v.lt v.obs

theorem Compare.rev : Compare k h m Z :=
  ⟨v.east,v.west,v.lt,v.obs.symm,v.second,v.first,by rw [← v.card];exact v.many⟩

theorem Compare.weighted (L : Test m) (d : ℕ) (hp : (p+2)*m < Fintype.card α) :
    ∑ i ∈ cohort h m d, (armScore h L i)^p • armLaw h i =
      ∑ i ∈ cohort k m d, (armScore k L i)^p • armLaw k i := by
  have hh := class_power_sum v.west v.east v.lt v.obs v.first v.second hp L
    (fun n => if n = d then 1 else 0)
  simpa only [cohort,Finset.sum_filter,ite_mul,one_mul,zero_mul,ite_smul,zero_smul] using hh

theorem Compare.power (L : Test m) (d : ℕ) (hp : (p+2)*m < Fintype.card α) :
    ∑ i ∈ cohort h m d, (armScore h L i)^p =
      ∑ i ∈ cohort k m d, (armScore k L i)^p := by
  simpa only [map_sum,map_smul,smul_eq_mul,armLaw,uword,mass_hist,mul_one] using
    congrArg mass (v.weighted L d hp)

theorem Compare.csize (d : ℕ) : (cohort h m d).card = (cohort k m d).card := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.west.positive.ne'
  simpa using v.power (stemTest m) d (p := 0) v.lt

theorem Compare.last (L : Test m) (f : ℕ → ℚ) (hp : (maximalArms h m).card = p+2)
    (he : (p+2)*m = Fintype.card α) :
    pairMoment (maximalArms h m) (armStem h) (armScore h L) (fun i => f i.val.2) p =
    pairMoment (maximalArms k m) (armStem k) (armScore k L) (fun i => f i.val.2) p := by
  have hm := v.west.positive
  have hh := v.west.final_moment v.lt he hp v.first L f
  rw [test_mixture_eq v.west v.east v.lt v.obs (by rw [← he]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hm),v.east.final_moment v.lt he (v.card.symm.trans hp) v.second] at hh
  exact mul_left_cancel₀ (by positivity : (m.factorial : ℚ) ≠ 0) hh.symm

theorem Compare.mixed (L : Test m) (hp : p+2 ≤ (maximalArms h m).card) :
    mixedElementary (maximalArms h m) (armStem h) (armScore h L) p =
    mixedElementary (maximalArms k m) (armStem k) (armScore k L) p := by
  have hm := v.west.positive
  have hl := v.west.maximal_count v.lt
  rcases ((Nat.mul_le_mul_right m hp).trans hl).eq_or_lt with he|he
  · have hc : (maximalArms h m).card = p+2 := by
      exact Nat.eq_of_mul_eq_mul_right hm (le_antisymm (hl.trans_eq he.symm) (Nat.mul_le_mul_right m hp))
    have hh := v.last L (fun _ => 1) hc he
    rw [pairMoment_one _ _ _ _ hc,pairMoment_one _ _ _ _ (v.card.symm.trans hc)] at hh
    exact mul_right_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) hh
  · have hh := class_mixture_eq v.west v.east v.lt v.obs v.first v.second he L Nat.cast
    simpa only [mixedElementary,armStem,map_sum,map_smul,armLaw,uword,mass_hist,smul_eq_mul,mul_one]
      using congrArg mass hh

theorem Compare.marked (L : Test m) (d : ℕ) (hp : (maximalArms h m).card = p+2)
    (he : (p+2)*m = Fintype.card α) :
    markedSlot (maximalArms h m) (cohort h m d) (armStem h) (armScore h L) 0 p =
    markedSlot (maximalArms k m) (cohort k m d) (armStem k) (armScore k L) 0 p := by
  have hh := v.last L (fun n => if n = d then 1 else 0) hp he
  simpa only [pairMoment_eq,markedSlot,cohort,Finset.sum_filter,ite_mul,one_mul,zero_mul,pow_zero] using hh

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p Z d : ℕ}

omit [DecidableEq α] in
theorem cohort_le (h : ValidCuts o C) (m d : ℕ) : cohort h m d ⊆ maximalArms h m :=
  Finset.filter_subset ..

omit [Fintype α] [DecidableEq α] in
theorem cohort_stem (h : ValidCuts o C) (m d : ℕ) :
    ∀ i ∈ cohort h m d, armStem h i = d := fun i hi => by
  rw [armStem,(Finset.mem_filter.mp hi).2]

theorem mixedElementary_pos (h : ValidCuts o C) (L : Test m)
    (ha : p ≤ (cohort h m d).card) (hb : (cohort h m d).card < (maximalArms h m).card) :
    (p : ℚ) * d < mixedElementary (maximalArms h m) (armStem h) (armScore h L) 0 := by
  have hn : (maximalArms h m \ cohort h m d).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_sdiff_of_subset (cohort_le h m d)]; omega)
  have hh : ∑ i ∈ cohort h m d, armStem h i < ∑ i ∈ maximalArms h m, armStem h i := by
    rw [← Finset.sum_sdiff (cohort_le h m d) (f := armStem h)]
    exact lt_add_of_pos_left _ (Finset.sum_pos (fun i _ => armStem_pos h i) hn)
  rw [Finset.sum_congr rfl (cohort_stem h m d),Finset.sum_const,nsmul_eq_mul] at hh
  have he : (p : ℚ)*d ≤ ((cohort h m d).card : ℚ)*d := by gcongr
  simpa [mixedElementary,esp] using he.trans_lt hh

variable (v : Compare h k m Z)
include v

theorem Compare.full_power (L : Test m) (ha : p ≤ (cohort h m d).card)
    (hb : (cohort h m d).card < (maximalArms h m).card)
    (hp : p+2 ≤ (maximalArms h m).card) :
    ∑ i ∈ cohort h m d, (armScore h L i)^p =
      ∑ i ∈ cohort k m d, (armScore k L i)^p := by
  have hm := v.west.positive
  have hl := v.west.maximal_count v.lt
  rcases ((Nat.mul_le_mul_right m hp).trans hl).eq_or_lt with he|he
  case inr => exact v.power L d he
  have hc : (maximalArms h m).card = p+2 :=
    Nat.eq_of_mul_eq_mul_right hm (le_antisymm (hl.trans_eq he.symm) (Nat.mul_le_mul_right m hp))
  have ht := slot_delta (N := p) (z := armScore h L) (y := armScore k L)
    (cohort_le h m d) (cohort_le k m d) (cohort_stem h m d) (cohort_stem k m d)
    (fun l h' => test_esp_eq v.west v.east v.lt v.obs
      (by rw [← he];exact Nat.mul_lt_mul_of_pos_right (by omega) hm) L)
    (fun l h' => v.mixed L (by omega))
    (fun l h' => v.power L d (by rw [← he];exact Nat.mul_lt_mul_of_pos_right (by omega) hm))
    0 p (Nat.zero_add _)
  have hh := ht.2
  rw [v.marked L d hc he,sub_self] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_ne_zero.mpr
      (mixedElementary_pos h L ha hb).ne')))

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Recovering scores and laws within a stem class -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord Polynomial
open scoped Classical
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {E : Finset ι} {F : Finset κ} {x : ι → ℚ} {y : κ → ℚ} {n p : ℕ}

theorem ordinary_eq (he : ∀ j ≤ p, esp E x j = esp F y j)
    (hh : ∀ j ≤ n+p, ∑ i ∈ E,(x i)^j = ∑ i ∈ F,(y i)^j) :
    ordinarySlot E E x n p = ordinarySlot F F y n p := by
  induction p generalizing n with
  | zero => simpa [ordinarySlot,esp] using hh n (by omega)
  | succ p ih =>
    rw [ordinarySlot_step (Finset.Subset.refl _),ordinarySlot_step (Finset.Subset.refl F),
      hh n (by omega),he _ le_rfl,ih (fun j hj => he j (by omega)) (fun j hj => hh j (by omega))]

theorem ordinary_next (E : Finset ι) (x : ι → ℚ) (p : ℕ) :
    ordinarySlot E E x 1 p = (p+1:ℚ) * esp E x (p+1) := by
  simp only [ordinarySlot,pow_one]
  exact (mixedElementary_eq E x x p).trans (esp_next E x p)

theorem newton_all (hh : ∀ j ≤ p, ∑ i ∈ E,(x i)^j = ∑ i ∈ F,(y i)^j) :
    ∀ j ≤ p, esp E x j = esp F y j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [esp]
    | succ j =>
      have he := ordinary_eq (n := 1) (p := j) (x := x) (y := y)
        (fun i hi => ih i (by omega) (by omega)) (fun i hi => hh i (by omega))
      rw [ordinary_next,ordinary_next] at he
      exact mul_left_cancel₀ (by positivity : (j+1 : ℚ) ≠ 0) he

theorem newton_values (hc : E.card = F.card)
    (hh : ∀ j ≤ E.card, ∑ i ∈ E,(x i)^j = ∑ i ∈ F,(y i)^j) :
    E.val.map x = F.val.map y := by
  rw [← esp_roots,← esp_roots,← hc]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [newton_all hh j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem newton_count (hc : E.val.map x = F.val.map y) (q : ℚ) :
    (E.filter (fun i => x i = q)).card = (F.filter (fun i => y i = q)).card := by
  have he := congrArg (Multiset.count q) hc
  simpa only [Multiset.count_map,Multiset.countP_eq_card_filter,Finset.card_def,Finset.filter_val,eq_comm]
    using he

theorem interpolate {u : ι → W} {v : κ → W}
    (hh : ∀ j ≤ p, ∑ i ∈ E,(x i)^j • u i = ∑ i ∈ F,(y i)^j • v i)
    (P : ℚ[X]) (hp : P.natDegree ≤ p) :
    ∑ i ∈ E,eval (x i) P • u i = ∑ i ∈ F,eval (y i) P • v i := by
  have he (q : ℚ) : eval q P =
      ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * q^j := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp [eval_finsetSum]
  simp_rw [he,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm,Finset.sum_comm (s := F)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.smul_sum,← Finset.smul_sum,hh j (by have := Finset.mem_range.mp hj; omega)]

theorem weighted_value {u : ι → W} {v : κ → W} {a : ι} {b : κ}
    (hc : E.val.map x = F.val.map y) (ha : a ∈ E) (hb : b ∈ F) (he : x a = y b)
    (hu : ∀ i ∈ E, x i = x a → i = a)
    (hv : ∀ i ∈ F, y i = y b → i = b)
    (hh : ∀ j < E.card, ∑ i ∈ E,(x i)^j • u i = ∑ i ∈ F,(y i)^j • v i) :
    u a = v b := by
  let P := ∏ i ∈ E.erase a, (X - C (x i))
  have hp : P.natDegree ≤ E.card - 1 := by
    refine (natDegree_prod_le ..).trans ?_
    simp [natDegree_X_sub_C,Finset.card_erase_of_mem ha]
  have hpos : 0 < E.card := Finset.card_pos.mpr ⟨a,ha⟩
  have h := interpolate (fun j hj => hh j (by omega)) P hp
  have hz (q : ℚ) (hi : q ∈ E.val.map x) (hn : q ≠ x a) : eval q P = 0 := by
    obtain ⟨i,hiE,rfl⟩ := Multiset.mem_map.mp hi
    change evalRingHom (x i) P = _
    rw [show P = _ from rfl,map_prod]
    apply Finset.prod_eq_zero (show i ∈ E.erase a from Finset.mem_erase.mpr ⟨fun he => hn (by rw [he]),hiE⟩)
    simp
  have hp' : eval (x a) P ≠ 0 := by
    change evalRingHom (x a) P ≠ 0
    rw [show P = _ from rfl,map_prod,Finset.prod_ne_zero_iff]
    intro i hi
    obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
    simpa only [map_sub,coe_evalRingHom,eval_X,eval_C,sub_ne_zero] using
      (show x a ≠ x i from fun he => hn (hu i hi he.symm))
  rw [Finset.sum_eq_single_of_mem a ha,Finset.sum_eq_single_of_mem b hb,← he] at h
  · exact smul_right_injective W hp' h
  · intro i hi hn
    rw [hz _ (by rw [hc];exact Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
      (fun ht => hn (hv i hi (ht.trans he))),zero_smul]
  · intro i hi hn
    rw [hz _ (Multiset.mem_map.mpr ⟨i,hi,rfl⟩) (fun ht => hn (hu i hi ht)),zero_smul]
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open scoped Classical
variable {n : ℕ}

noncomputable def Test.diff (L K : Test n) (r : ℚ) : Test n := by
  have hh : Reads n (r • K.op) := by
    constructor
    · intro v hv; simp [K.reads.1 v hv]
    · intro v w hv; simp [K.reads.2 v w hv,mul_smul]
  refine ⟨L.op - r • K.op,?_,L.reads.sub hh⟩
  intro x y
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,L.rule x y,K.rule x y,
    map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_add]
  abel

theorem score_diff (L K : Test n) (r : ℚ) (x : W) :
    score (L.diff K r) x = score L x - r * score K x := by
  simp [score,Test.diff]

theorem generic_avoid (A : Finset W) (L : Test n) :
    ∃ K : Test n, ∀ x ∈ A, score K x = 0 → ∀ J : Test n, score J x = 0 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨L,by simp⟩
  | @insert x A hx ih =>
    obtain ⟨K,hK⟩ := ih
    by_cases hh : score K x = 0 → ∀ J : Test n, score J x = 0
    · exact ⟨K,fun y hy => by rcases Finset.mem_insert.mp hy with rfl|hy;exact hh;exact hK _ hy⟩
    push Not at hh
    obtain ⟨hz,J,hJ⟩ := hh
    obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset ((insert x A).image (fun y => score K y / score J y))
    refine ⟨K.diff J r,?_⟩
    intro y hy he
    rw [score_diff,sub_eq_zero] at he
    have ht : score J y = 0 := by
      by_contra hn
      exact hr (Finset.mem_image.mpr ⟨y,hy,(div_eq_iff hn).mpr he⟩)
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact (hJ ht).elim
    · exact hK _ hy (by rw [he,ht,mul_zero])

theorem generic_test (A : Finset W) (L : Test n) :
    ∃ K : Test n, ∀ x ∈ A, ∀ y ∈ A, score K x = score K y → SameTest n x y := by
  obtain ⟨K,hK⟩ := generic_avoid ((A ×ˢ A).image fun p => p.1 - p.2) L
  refine ⟨K,fun x hx y hy he J => ?_⟩
  have hh := hK (x-y) (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    (by rw [map_sub,he,sub_self]) J
  rwa [map_sub,sub_eq_zero] at hh

end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p Z d : ℕ}

structure Bare (h : ValidCuts o C) (k : ValidCuts b D) (m Z : ℕ) : Prop extends Compare h k m Z where
  no : ¬SameCuts C D
  ih : 2 ≤ m → WordReconstruction m

variable (v : Bare h k m Z)
include v

theorem Bare.rev : Bare k h m Z :=
  ⟨v.toCompare.rev,fun hh => v.no hh.symm,v.ih⟩

theorem Bare.forbid {i : ↥(arms h)} {j : ↥(arms k)}
    (hi : i ∈ maximalArms h m) (hj : j ∈ maximalArms k m)
    (he : SameTest m (plantedHist C (armSet h i)) (plantedHist D (armSet k j)))
    (hu : armLaw h i = armLaw k j) : False := by
  have hs : (armSet h i,i.val.2) ∈ slices h m := mem_slices.mpr
    ⟨(mem_arms.mp i.property).1,(Finset.mem_filter.mp hi).2⟩
  have ht : (armSet k j,j.val.2) ∈ slices k m := mem_slices.mpr
    ⟨(mem_arms.mp j.property).1,(Finset.mem_filter.mp hj).2⟩
  exact v.no (sameCuts_of_common_arm v.west v.east v.lt v.obs hs ht
    (congrArg moment (planted_identify h k (mem_slices.mp hs).1 (mem_slices.mp ht).1
      (mem_slices.mp hs).2 (mem_slices.mp ht).2 v.ih hu he)))

theorem Bare.noSingle (d : ℕ) : (cohort h m d).card ≠ 1 := by
  intro hs
  have ht := (v.csize d).symm.trans hs
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp ht
  apply v.forbid (cohort_le h m d (by rw [hi]; exact Finset.mem_singleton_self i))
    (cohort_le k m d (by rw [hj]; exact Finset.mem_singleton_self j))
  · intro L
    have hh := v.full_power L (d := d) (p := 1) hs.ge
      (by rw [hs]; have := v.many;omega) v.many
    simpa [hi,hj,armScore] using hh
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.west.positive.ne'
    simpa [hi,hj] using v.weighted (stemTest m) d (p := 0) v.lt

omit v [DecidableEq α] in
theorem cohort_misses (h : ValidCuts o C) {i : ↥(arms h)} (hi : i ∈ maximalArms h m)
    (hne : i.val.2 ≠ d) :
    cohort h m i.val.2 ⊆ maximalArms h m \ cohort h m d := by
  intro j hj
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_sdiff.mpr ⟨hj,fun hh => hne (he.symm.trans (Finset.mem_filter.mp hh).2)⟩

theorem Bare.bound (d : ℕ) (hs : ∀ a, ¬CommonStem h m a) :
    (cohort h m d).card + 2 ≤ (maximalArms h m).card := by
  have ht := hs (d:ℚ)
  unfold CommonStem at ht
  push Not at ht
  obtain ⟨i,hi,he⟩ := ht
  have hn : i.val.2 ≠ d := fun hh => he (by rw [armStem,hh])
  have hc : 0 < (cohort h m i.val.2).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have hu := v.noSingle i.val.2
  have hh := Finset.card_le_card (cohort_misses h hi hn)
  rw [Finset.card_sdiff_of_subset (cohort_le h m d)] at hh
  omega

theorem Bare.values (L : Test m) (d : ℕ) (hs : ∀ a, ¬CommonStem h m a) :
    (cohort h m d).val.map (armScore h L) = (cohort k m d).val.map (armScore k L) := by
  have hh := v.bound d hs
  exact newton_values (v.csize d) (fun j hj => v.full_power L hj (by omega) (by omega))

theorem Bare.interpolate {i : ↥(arms h)} {j : ↥(arms k)} (L : Test m)
    (hs : ∀ a, ¬CommonStem h m a)
    (hi : i ∈ cohort h m d) (hj : j ∈ cohort k m d) (he : armScore h L i = armScore k L j)
    (hu : ∀ t ∈ cohort h m d, armScore h L t = armScore h L i → t = i)
    (hv : ∀ t ∈ cohort k m d, armScore k L t = armScore k L j → t = j) :
    armLaw h i = armLaw k j := by
  apply weighted_value (v.values L d hs) hi hj he hu hv
  intro n hn
  have hh := v.bound d hs
  exact v.weighted L d (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) v.west.positive)
    (v.west.maximal_count v.lt))
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p Z d : ℕ}

noncomputable def normArm (h : ValidCuts o C) (i : ↥(arms h)) : W :=
  (armStem h i)⁻¹ • plantedHist C (armSet h i)

theorem score_normal (h : ValidCuts o C) (L : Test m) (i : ↥(arms h)) :
    armScore h L i = armStem h i * score L (normArm h i) := by
  rw [normArm,map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (armStem_pos h i).ne',one_mul]
  rfl

theorem score_normal_stem (h : ValidCuts o C) {i : ↥(arms h)} (hi : i ∈ maximalArms h (m+1)) :
    score (stemTest m) (normArm h i) = ((m+1).factorial : ℚ) := by
  apply mul_left_cancel₀ (armStem_pos h i).ne'
  rw [← score_normal]
  exact h.stem_score (mem_arms.mp i.property).1 (Finset.mem_filter.mp hi).2

def SeparatesAt (h : ValidCuts o C) (k : ValidCuts b D) (L : Test m) :=
  ∀ i ∈ maximalArms h m, ∀ j ∈ maximalArms k m, score L (normArm h i) = score L (normArm k j) →
    SameTest m (normArm h i) (normArm k j)

noncomputable def level (h : ValidCuts o C) (L : Test m) (d : ℕ) (t : ℚ) :=
  (cohort h m d).filter (fun i => score L (normArm h i) = t)

theorem level_eq (h : ValidCuts o C) (L : Test m) (d : ℕ) (t : ℚ) :
    level h L d t = (cohort h m d).filter (fun i => armScore h L i = (d : ℚ)*t) := by
  apply Finset.filter_congr
  intro i hi
  rw [score_normal,← cohort_stem h m d i hi,mul_right_inj' (armStem_pos h i).ne']

variable (v : Bare h k m Z)
include v

theorem Bare.noLevel (L : Test m) (hs : ∀ a, ¬ CommonStem h m a) (hg : SeparatesAt h k L)
    (d : ℕ) (t : ℚ) : (level h L d t).card ≠ 1 := by
  intro he
  have hn : (level h L d t).card = (level k L d t).card := by
    rw [level_eq,level_eq]; exact newton_count (v.values L d hs) _
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp he
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (hn.symm.trans he)
  obtain ⟨hi',hx⟩ := Finset.mem_filter.mp (show i ∈ level h L d t by simp [hi])
  obtain ⟨hj',hy⟩ := Finset.mem_filter.mp (show j ∈ level k L d t by simp [hj])
  have ht := cohort_le _ _ _ hi'
  have hu := cohort_le _ _ _ hj'
  have hsame := hg _ ht _ hu (hx.trans hy.symm)
  have hstem := (cohort_stem h m d _ hi').trans (cohort_stem k m d _ hj').symm
  have hs' : SameTest m (plantedHist C (armSet h i)) (plantedHist D (armSet k j)) := by
    intro J
    change armScore h J i = armScore k J j
    rw [score_normal,score_normal,hstem,hsame J]
  apply v.forbid ht hu hs'
  apply v.interpolate L hs hi' hj' (hs' L)
  · intro x hxx heq
    rw [score_normal,score_normal,cohort_stem h m d _ hxx,← cohort_stem h m d _ hi',
      mul_right_inj' (armStem_pos h i).ne'] at heq
    exact Finset.mem_singleton.mp (hi ▸ (show x ∈ level h L d t from
      Finset.mem_filter.mpr ⟨hxx,heq.trans hx⟩))
  · intro x hxx heq
    rw [score_normal,score_normal,cohort_stem k m d _ hxx,← cohort_stem k m d _ hj',
      mul_right_inj' (armStem_pos k j).ne'] at heq
    exact Finset.mem_singleton.mp (hj ▸ (show x ∈ level k L d t from
      Finset.mem_filter.mpr ⟨hxx,heq.trans hy⟩))

theorem Bare.level_card (L : Test m) (hs : ∀ a, ¬ CommonStem h m a)
    (d : ℕ) (t : ℚ) : (level h L d t).card = (level k L d t).card := by
  rw [level_eq,level_eq];exact newton_count (v.values L d hs) _

theorem Bare.match_score (L : Test m) (hs : ∀ a, ¬ CommonStem h m a)
    {j : ↥(arms k)} (hj : j ∈ maximalArms k m) :
    ∃ i ∈ maximalArms h m, score L (normArm h i) = score L (normArm k j) := by
  have hn : (level k L j.val.2 (score L (normArm k j))).Nonempty :=
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj,rfl⟩,rfl⟩⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp ((Finset.card_pos.mpr hn).trans_eq
    (v.level_card L hs _ _).symm)
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact ⟨i,cohort_le _ _ _ hi,he⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## The only remaining obstruction for unequal stems -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m Z d : ℕ}

def Proportional (h : ValidCuts o C) (k : ValidCuts b D) (m : ℕ) :=
  ∀ i ∈ maximalArms h m, ∀ j ∈ maximalArms k m, SameTest m (normArm h i) (normArm k j)

noncomputable def threshold (L : Test (m+1)) (t : ℚ) :=
  L.diff (stemTest m) (t/((m+1).factorial : ℚ))

noncomputable def higher (h : ValidCuts o C) (L : Test m) (t : ℚ) :=
  (maximalArms h m).filter (fun i => t < score L (normArm h i))

theorem threshold_score (h : ValidCuts o C) (L : Test (m+1)) (t : ℚ)
    {i : ↥(arms h)} (hi : i ∈ maximalArms h (m+1)) :
    armScore h (threshold L t) i = armStem h i * (score L (normArm h i)-t) := by
  rw [score_normal,threshold,score_diff,score_normal_stem h hi,div_mul_cancel₀ _ (by positivity)]

theorem higher_selection (hm : LargestSmall h (m+1)) (hl : 2*(m+1) < Fintype.card α)
    (L : Test (m+1)) (t : ℚ) (ht : ∀ i ∈ maximalArms h (m+1), t ≤ score L (normArm h i)) :
    Selects h (m+1) (EvansWord.terminal (threshold L t)) (higher h L t)
      (armScore h (threshold L t)) := by
  constructor
  · have hx := (hm.selection hl (threshold L t)).trim (fun i => t < score L (normArm h i))
      (by
        intro i hi hn
        change armScore h (threshold L t) i = 0
        rw [threshold_score h L t hi,le_antisymm (not_lt.mp hn) (ht i hi),sub_self,mul_zero])
    unfold armScore
    convert! hx using 1
    ext i
    simp [higher]
  · intro i hi
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    rw [threshold_score h L t hi]
    exact mul_pos (armStem_pos h i) (sub_pos.mpr ht)

theorem higher_bound (h : ValidCuts o C) (L : Test m) (t : ℚ) (hn : 2 ≤ (level h L d t).card) :
    (higher h L t).card + 2 ≤ (maximalArms h m).card := by
  have hs : level h L d t ⊆ maximalArms h m \ higher h L t := by
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_sdiff.mpr ⟨cohort_le _ _ _ hi,fun hh =>
      (Finset.mem_filter.mp hh).2.ne he.symm⟩
  have hc := hn.trans (Finset.card_le_card hs)
  rw [Finset.card_sdiff_of_subset (show higher h L t ⊆ maximalArms h m from Finset.filter_subset ..)] at hc
  omega

variable (v : Bare h k m Z)
include v

theorem Bare.proportional (hs : ∀ a, ¬ CommonStem h m a) : Proportional h k m := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.west.positive.ne'
  let E := maximalArms h (m+1)
  let F := maximalArms k (m+1)
  obtain ⟨L,hL⟩ := generic_test ((E.image (normArm h)) ∪ (F.image (normArm k))) (stemTest m)
  have hg : SeparatesAt h k L := fun i hi j hj => hL _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image E (fun i => score L (normArm h i))
    (v.west.maximal_nonempty v.lt)
  let t := score L (normArm h a)
  have hm : ∀ i ∈ E,t ≤ score L (normArm h i) := hmin
  have hn : ∀ i ∈ F,t ≤ score L (normArm k i) := by
    intro i hi
    obtain ⟨j,hj,he⟩ := v.match_score L hs hi
    rw [← he];exact hm j hj
  have hp : 2 ≤ (level h L a.val.2 t).card := by
    have hu : 0 < (level h L a.val.2 t).card := Finset.card_pos.mpr
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,rfl⟩,rfl⟩⟩
    have hv := v.noLevel L hs hg a.val.2 t
    omega
  have hq := higher_bound h L t hp
  rw [v.level_card L hs] at hp
  have hr := higher_bound k L t hp
  have hx := higher_selection v.west v.lt L t hm
  have hy := higher_selection v.east v.lt L t hn
  have hx' := (Nat.mul_le_mul_right _ hq).trans (v.west.maximal_count v.lt)
  have hy' := (Nat.mul_le_mul_right _ hr).trans (v.east.maximal_count v.lt)
  have hc := selection_count v.west v.east v.lt v.obs hx hy (p := (higher h L t).card)
    ((Nat.mul_lt_mul_of_pos_right (by omega) v.west.positive).trans_le hx')
  have hd := selection_count v.east v.west v.lt v.obs.symm hy hx (p := (higher k L t).card)
    ((Nat.mul_lt_mul_of_pos_right (by omega) v.east.positive).trans_le hy')
  have hn : ∀ i ∈ E, score L (normArm h i) = t := by
    intro i hi
    by_contra he
    have hh : (higher h L t).Nonempty :=
      ⟨i,Finset.mem_filter.mpr ⟨hi,lt_of_le_of_ne (hm i hi) (Ne.symm he)⟩⟩
    exact v.no (sameCuts_of_selection v.west v.east v.lt v.obs hx hy hh
      (le_antisymm (hc.mp le_rfl) (hd.mp le_rfl)) hx')
  intro i hi j hj
  obtain ⟨r,hr,he⟩ := v.match_score L hs hj
  exact hg i hi j hj ((hn i hi).trans ((hn r hr).symm.trans he))

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Observations at the maximum height -/

namespace EvansWord
open scoped Classical
variable {α : Type} [DecidableEq α] {E : Family α} {S : Finset α} {H s : ℕ}

omit [DecidableEq α] in
theorem cost_le_subfamily {F : Family α} (hs : E ⊆ F) (A : Finset α) :
    cost E A ≤ cost F A := Finset.sum_le_sum_of_subset hs

omit [DecidableEq α] in
theorem leftOver_bound (E : Family α) (x y : α) :
    cost (leftOver E x) {y} ≤ cost E {y} := cost_le_subfamily (Finset.filter_subset _ _) _

omit [DecidableEq α] in
theorem Rooted.leftOver_strict (h : Rooted E S s) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    cost (leftOver E x) {y} < cost E {y} := by
  have hs : leftOver E x ⊆ E.erase (↑S,s) := by
    intro p hp
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨by rintro rfl;exact hp' hx,hp⟩
  apply lt_of_le_of_lt (cost_le_subfamily hs _)
  rw [cost_single,cost_single,← Finset.add_sum_erase _ _ h.root,
    if_pos (show y ∈ (S : Set α) from hy)]
  exact Nat.lt_add_of_pos_left (h.pos _ h.root)

theorem hist_after_cost (E : Family α) (S : Finset α) (x : α) :
    hist (S.erase x) (fun T => cost E (insert x T)) = hist (S.erase x) (cost (leftOver E x)) :=
  hist_congr (k := cost E {x}) (fun A _ => cost_after E x A)

theorem twist_below (h : ∀ x ∈ S, cost E {x} < H) (L : W) :
    twist (strip H) L (hist S (cost E)) = 0 := by
  induction S using Finset.strongInductionOn generalizing E L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [twisted]
    rw [hist_step hs,map_sum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [twist_push,cost_empty,Nat.sub_zero,strip_push,if_neg
      (h x hx).ne,map_zero,hist_after_cost,
      ih _ (Finset.erase_ssubset hx) (fun y hy =>
        (leftOver_bound E x y).trans_lt (h y (Finset.mem_erase.mp hy).2)),sub_zero]

theorem twist_at (h : ∀ x ∈ S, ∀ y ∈ S, cost (leftOver E x) {y} < H) :
    twist (strip H) (atom []) (hist S (cost E)) = strip H (hist S (cost E)) := by
  rcases S.eq_empty_or_nonempty with rfl|hs
  · simp [twisted]
  rw [hist_step hs,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [twist_push,sh_nil,hist_after_cost,twist_below
    (fun y hy => h x hx y (Finset.mem_erase.mp hy).2),sub_zero]

theorem strip_twice_cost (h : ∀ x ∈ S, ∀ y ∈ S, cost (leftOver E x) {y} < H) :
    strip H (strip H (hist S (cost E))) = 0 := by
  rw [strip_hist,map_sum]
  apply Finset.sum_eq_zero
  intro x hx
  split
  · rw [hist_after_cost,strip_hist]
    apply Finset.sum_eq_zero
    intro y hy
    rw [cost_empty,Nat.sub_zero,if_neg (h x hx y (Finset.mem_erase.mp hy).2).ne]
  · exact map_zero _

theorem twist_shift_bound (h : ∀ x ∈ S, cost E {x} ≤ H) (hs : 0 < s) :
    twist (strip (s+H)) (atom []) (shift s (hist S (cost E))) = strip H (hist S (cost E)) := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp [twisted]
  rw [hist_step hne,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [shift_push,twist_push,sh_nil,hist_after_cost,twist_below
    (fun y hy => (leftOver_bound E x y).trans_lt ((h y (Finset.mem_erase.mp hy).2).trans_lt
      (Nat.lt_add_of_pos_left hs))),sub_zero]
  simp only [strip_push,add_right_inj]

end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {m H s : ℕ} {I J : Finset ↥(arms h)}

def UpperHeight (h : ValidCuts o C) (I : Finset ↥(arms h)) (H : ℕ) : Prop :=
  ∀ x ∈ canopy h I, centerSpan h {x} ≤ H

structure HasHeight (h : ValidCuts o C) (m H : ℕ) : Prop where
  bound : UpperHeight h (maximalArms h m) H
  hit : ∃ x ∈ canopy h (maximalArms h m), centerSpan h {x} = H

omit [DecidableEq α] in
theorem canopy_arm_mem {i : ↥(arms h)} (hi : i ∈ I) {x : α} (hx : x ∈ armSet h i) :
    x ∈ canopy h I := mem_labels.mpr ((mem_forestSet h I x).mpr ⟨i,hi,hx⟩)

omit [DecidableEq α] in
theorem canopy_mono (hi : I ⊆ J) : canopy h I ⊆ canopy h J := by
  intro x hx
  obtain ⟨i,hi',hx'⟩ := (mem_forestSet h I x).mp (mem_labels.mp hx)
  exact canopy_arm_mem (hi hi') hx'

omit [DecidableEq α] in
theorem UpperHeight.mono (hh : UpperHeight h I H) (hj : J ⊆ I) : UpperHeight h J H :=
  fun _ hx => hh _ (canopy_mono hj hx)

omit [DecidableEq α] in
theorem LargestSmall.height (hm : LargestSmall h m) (hl : 2*m < Fintype.card α) :
    ∃ H, HasHeight h m H := by
  obtain ⟨i,hi⟩ := hm.maximal_nonempty hl
  obtain ⟨x,hx⟩ := h.all_nonempty (S := i.val.1) (s := i.val.2) (mem_arms.mp i.property).1
  obtain ⟨y,hy,hb⟩ := Finset.exists_max_image (canopy h (maximalArms h m))
    (fun y => centerSpan h {y}) ⟨x,canopy_arm_mem hi hx⟩
  exact ⟨_,hb,y,hy,rfl⟩

omit [DecidableEq α] in
theorem arm_cost {i : ↥(arms h)} {A : Finset α} (ha : (A : Set α) ⊆ armSet h i) :
    cost (sideFamily h (armSet h i)) A = centerSpan h A := by
  rw [sideFamily_cost,centerSpan_single_arm h i ha]

omit [DecidableEq α] in
theorem arm_single {i : ↥(arms h)} {x : α} (hx : x ∈ armSet h i) :
    cost (sideFamily h (armSet h i)) {x} = centerSpan h {x} := by
  rw [arm_cost (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hx),
    Finset.coe_singleton]

omit [DecidableEq α] in
theorem UpperHeight.arm_bound (hh : UpperHeight h I H) {i : ↥(arms h)} (hi : i ∈ I) :
    ∀ x ∈ labels (armSet h i), ∀ y ∈ labels (armSet h i),
      cost (leftOver (sideFamily h (armSet h i)) x) {y} < H := by
  intro x hx y hy
  have hr := sideFamily_rooted h (S := armSet h i) (s := i.val.2) (mem_arms.mp i.property).1
  exact (hr.leftOver_strict hx hy).trans_le
    ((arm_single (mem_labels.mp hy)).le.trans (hh y (canopy_arm_mem hi (mem_labels.mp hy))))

theorem UpperHeight.twist_arm (hh : UpperHeight h I H) {i : ↥(arms h)} (hi : i ∈ I) :
    twist (exactLetter H).op (atom []) (plantedHist C (armSet h i)) =
      strip H (plantedHist C (armSet h i)) := by
  rw [← sideFamily_hist h]
  exact twist_at (hh.arm_bound hi)

theorem UpperHeight.twice_arm (hh : UpperHeight h I H) {i : ↥(arms h)} (hi : i ∈ I) :
    strip H (strip H (plantedHist C (armSet h i))) = 0 := by
  rw [← sideFamily_hist h]
  exact strip_twice_cost (hh.arm_bound hi)

theorem canopy_costHist (h : ValidCuts o C) (I : Finset ↥(arms h)) :
    canopyHist h I = hist (canopy h I) (cost (canopyEdges h I)) := by
  symm
  apply hist_congr (k := 0)
  intro T ht
  exact canopyEdges_cost h (I := I) (by rw [← canopy_coe];exact Finset.coe_subset.mpr ht)

theorem UpperHeight.twist_forest (hh : UpperHeight h I H) (hs : 0 < s) :
    twist (exactLetter (s+H)).op (atom []) (shift s (canopyHist h I)) =
      strip H (canopyHist h I) := by
  rw [canopy_costHist]
  apply twist_shift_bound _ hs
  intro x hx
  rw [canopyEdges_cost h (I := I) (by rw [← canopy_coe]; exact Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hx)),Finset.coe_singleton]
  exact hh x hx

theorem mass_peak (h : ValidCuts o C) (i : ↥(arms h)) (H : ℕ) :
    mass (strip H (plantedHist C (armSet h i))) =
      ((labels (armSet h i)).filter fun x => centerSpan h {x} = H).card := by
  rw [← sideFamily_hist h,strip_hist,map_sum]
  trans ∑ x ∈ labels (armSet h i), if centerSpan h {x} = H then (1 : ℚ) else 0
  · apply Finset.sum_congr rfl
    intro x hx
    rw [cost_empty,Nat.sub_zero,arm_single (mem_labels.mp hx)]
    split <;> simp [mass_hist]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem HasHeight.witness (hh : HasHeight h m H) :
    ∃ i ∈ maximalArms h m, 0 < mass (strip H (plantedHist C (armSet h i))) := by
  obtain ⟨x,hx,hx'⟩ := hh.hit
  obtain ⟨i,hi,hy⟩ := (mem_forestSet h _ x).mp (mem_labels.mp hx)
  refine ⟨i,hi,?_⟩
  rw [mass_peak,Nat.cast_pos]
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨mem_labels.mpr hy,hx'⟩⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
theorem Pure.sum_over {ι : Type} {I : Finset ι} {F : ι → W} {m : ℕ}
    (h : ∀ i ∈ I, Pure m (F i)) : Pure m (∑ i ∈ I,F i) := by
  intro w hw
  rw [Finsupp.finsetSum_apply] at hw
  obtain ⟨i,hi,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact h i hi w he
end EvansWord
namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m H G : ℕ}

noncomputable def peakWord (h : ValidCuts o C) (H : ℕ) (i : ↥(arms h)) :=
  strip H (plantedHist C (armSet h i))

noncomputable def plantedSum (h : ValidCuts o C) (m : ℕ) :=
  ∑ i ∈ maximalArms h m, plantedHist C (armSet h i)

theorem pure_plantedSum (h : ValidCuts o C) (m : ℕ) : Pure m (plantedSum h m) := by
  apply Pure.sum_over
  intro i hi
  rw [← (Finset.mem_filter.mp hi).2]
  exact pure_plantedHist _ _

theorem esp_one {ι : Type} (E : Finset ι) (a : ι → ℚ) : esp E a 1 = ∑ i ∈ E,a i := by
  simpa using (esp_next E a 0).symm

theorem plantedSum_sameTest (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ) :
    SameTest m (plantedSum h m) (plantedSum k m) := by
  intro L
  have ht := test_esp_eq hm hn hl hu (p := 1) hl L
  rw [esp_one,esp_one] at ht
  rw [plantedSum,plantedSum,map_sum,map_sum]
  exact ht

theorem peakWord_sum (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hh : UpperHeight h (maximalArms h m) H) (hk : UpperHeight k (maximalArms k m) H) :
    ∑ i ∈ maximalArms h m, peakWord h H i = ∑ i ∈ maximalArms k m, peakWord k H i := by
  have hs := plantedSum_sameTest hm hn hl hu
  have hx := pure_plantedSum h m
  have hy := pure_plantedSum k m
  have he : SameTest (1+(m-1)) (plantedSum h m) (plantedSum k m) :=
    (show m = 1+(m-1) by have := hm.positive;omega) ▸ hs
  have ht := he.twist_eq (by rwa [show 1+(m-1) = m by have := hm.positive;omega])
    (by rwa [show 1+(m-1) = m by have := hm.positive;omega]) (exactLetter H)
  rw [plantedSum,plantedSum,map_sum,map_sum] at ht
  exact (Finset.sum_congr rfl fun i hi => (hh.twist_arm hi).symm).trans
    (ht.trans (Finset.sum_congr rfl fun i hi => hk.twist_arm hi))

theorem height_le (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hh : HasHeight h m H) (hk : HasHeight k m G) : H ≤ G := by
  by_contra! he
  have ht := peakWord_sum hm hn hl hu hh.bound (fun y hy => (hk.bound y hy).trans he.le)
  have hx := congrArg mass ht
  rw [map_sum,map_sum] at hx
  obtain ⟨i,hi,hp⟩ := hh.witness
  have hz : 0 < ∑ i ∈ maximalArms h m, mass (peakWord h H i) := by
    apply Finset.sum_pos' _ ⟨i,hi,hp⟩
    intro j _
    rw [peakWord,mass_peak]
    positivity
  rw [hx,Finset.sum_eq_zero] at hz
  · exact lt_irrefl _ hz
  · intro j hj
    rw [peakWord,mass_peak,Finset.filter_eq_empty_iff.mpr]
    · simp
    · intro x hx
      exact ((hk.bound x (canopy_arm_mem hj (mem_labels.mp hx))).trans_lt he).ne

theorem height_eq (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hh : HasHeight h m H) (hk : HasHeight k m G) : H = G :=
  le_antisymm (height_le hm hn hl hu hh hk) (height_le hn hm hl hu.symm hk hh)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {I : Finset ↥(arms h)} {m H : ℕ} {x y : α}

omit [DecidableEq α] in
theorem center_pair_lt (h : ValidCuts o C) {i : ↥(arms h)} (hx : x ∈ armSet h i)
    (hy : y ∈ armSet h i) :
    cutSpan C {x,y} ≤ centerSpan h {x,y} ∧
      centerSpan h {x,y} < centerSpan h {x} + centerSpan h {y} := by
  let E := sideFamily h (armSet h i)
  have hi : (armSet h i,i.val.2) ∈ AllCuts C := (mem_arms.mp i.property).1
  have he : (↑({x,y} : Finset α) : Set α) = {x,y} := by simp
  have hs : (↑({x,y} : Finset α) : Set α) ⊆ armSet h i := by
    rw [he];exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  have hc := arm_cost hs
  have hu := sideFamily_active h hi _ hs
  rw [he] at hc hu
  constructor
  · rw [← hc,← hu,active,cost]
    apply Finset.sum_le_sum
    intro p _
    unfold activeTerm
    split_ifs <;> grind
  · have hh := (sideFamily_rooted h hi).leftOver_strict (mem_labels.mpr hx) (mem_labels.mpr hy)
    have hz := cost_after E x {y}
    unfold after E at hz
    rw [← hc,← arm_single hx,← arm_single hy,hz]
    omega

omit [DecidableEq α] in
theorem center_pair_eq (h : ValidCuts o C) {i : ↥(arms h)} (hx : x ∈ armSet h i)
    (hy : y ∉ armSet h i) :
    centerSpan h {x,y} = centerSpan h {x} + centerSpan h {y} := by
  have hs : Disjoint (armSet h i) {y} := Set.disjoint_singleton_right.mpr hy
  rw [← Set.singleton_union,centerSpan_insensitive h i (Set.singleton_subset_iff.mpr hx)
    Set.Subset.rfl hs,centerSpan_single_arm h i (Set.singleton_subset_iff.mpr hx)]

omit [DecidableEq α] in
theorem center_pair_span (h : ValidCuts o C) (hn : NoBalanced C) {i : ↥(arms h)}
    (hx : x ∈ armSet h i) (hy : y ∉ armSet h i)
    {A : Set α} (ha : x ∈ A) (hb : y ∈ A) : cutSpan C A = centerSpan h A := by
  symm
  apply centerSpan_eq_cutSpan h hn
  intro j hj
  by_cases hh : i = j
  · subst j;exact hy (hj hb)
  exact Set.disjoint_left.mp (armSet_disjoint h hh) hx (hj ha)

theorem UpperHeight.double_strip (hh : UpperHeight h I H) (hn : NoBalanced C) :
    strip (2*H) (strip 0 (uword C (canopy h I))) = strip H (strip H (canopyHist h I)) := by
  rw [uword,canopyHist,strip_hist,strip_hist,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := hh x hx
  obtain ⟨i,hi,hxi⟩ := (mem_forestSet h I x).mp (mem_labels.mp hx)
  simp only [Finset.coe_singleton,Finset.coe_empty,cutSpan_single,cutSpan_nil,
    show centerSpan h ∅ = 0 by simp [centerSpan],Nat.sub_zero,if_true]
  rw [strip_hist,apply_ite (strip H),map_zero,strip_hist,Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro y hy
  have hy' := hh y (Finset.mem_erase.mp hy).2
  simp only [Finset.coe_insert,Finset.coe_singleton,Finset.insert_empty,cutSpan_single,Nat.sub_zero]
  by_cases hyi : y ∈ armSet h i
  · obtain ⟨hc,ht⟩ := center_pair_lt h hxi hyi
    split_ifs <;> first | rfl | omega
  · have hc := center_pair_eq h hxi hyi
    have hg {A : Set α} (ha : x ∈ A) (hb : y ∈ A) := center_pair_span h hn hxi hyi ha hb
    rw [hg (by simp) (by simp),hc]
    have he : (fun T : Finset α => cutSpan C (insert x (insert y (T : Set α)))) =
        fun T : Finset α => centerSpan h (insert x (insert y (T : Set α))) := by
      funext T;exact hg (by simp) (by simp)
    rw [he]
    split_ifs <;> first | rfl | omega

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Inverse stem weighting of surviving arms -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m l p H : ℕ}

noncomputable def survivors (h : ValidCuts o C) (m : ℕ) (a : ↥(arms h) → ℚ) (l : ℕ) : W :=
  ∑ I ∈ (maximalArms h m).powersetCard l, (∏ i ∈ I,a i) •
    uword C (canopy h (residual h m ∪ I))

theorem survivors_mixture (h : ValidCuts o C) (a : ↥(arms h) → ℚ) (ha : ∀ i, a i ≠ 0)
    (hc : p+l = (maximalArms h m).card) :
    (∏ i ∈ maximalArms h m,a i) • survivors h m (fun i => (a i)⁻¹) l =
      mixture h (maximalArms h m) a p := by
  let E := maximalArms h m
  have hv {J : Finset ↥(arms h)} (hj : J ⊆ E) : E \ (E \ J) = J := by
    ext i;simp only [Finset.mem_sdiff];have : i ∈ J → i ∈ E := fun hi => hj hi;tauto
  rw [survivors,mixture,Finset.smul_sum]
  refine Finset.sum_nbij' (fun I => E \ I) (fun J => E \ J) ?_ ?_ ?_ ?_ ?_
  · intro I hi
    obtain ⟨hs,he⟩ := Finset.mem_powersetCard.mp hi
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,by
      unfold E;rw [Finset.card_sdiff_of_subset hs];omega⟩
  · intro I hi
    obtain ⟨hs,he⟩ := Finset.mem_powersetCard.mp hi
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,by
      unfold E;rw [Finset.card_sdiff_of_subset hs];omega⟩
  · exact fun _ hi => hv (Finset.mem_powersetCard.mp hi).1
  · exact fun _ hi => hv (Finset.mem_powersetCard.mp hi).1
  · intro I hi
    have hs := (Finset.mem_powersetCard.mp hi).1
    have he : residual h m ∪ I = (E \ I)ᶜ := by
      ext i;simp [residual,E];tauto
    have hz : ∏ i ∈ I,a i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha i
    rw [he,smul_smul,Finset.prod_inv_distrib,← Finset.prod_sdiff hs,mul_inv_cancel_right₀ hz]

omit [DecidableEq α] in
theorem LargestSmall.surviving_lt (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hlo : 2 ≤ l) (hhi : l ≤ (maximalArms h m).card) :
    ((maximalArms h m).card-l+1)*m < Fintype.card α :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show (maximalArms h m).card-l+1 <
      (maximalArms h m).card by omega) hm.positive) (by have := hm.residual_card hl;omega)

theorem inverse_survivors (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (hlo : 2 ≤ l) (hhi : l ≤ (maximalArms h m).card) :
    survivors h m (fun i => (armStem h i)⁻¹) l =
    survivors k m (fun i => (armStem k i)⁻¹) l := by
  have hc := maximal_count_eq hm hn hl hu
  have he := stemElementary_all hm hn hl hu (maximalArms h m).card
  rw [esp_full h rfl,esp_full k hc.symm] at he
  have hz : ∏ i ∈ maximalArms h m,armStem h i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (armStem_pos h i).ne'
  apply smul_right_injective W hz
  dsimp only
  rw [survivors_mixture h (armStem h) (fun i => (armStem_pos h i).ne') (Nat.sub_add_cancel hhi),
    he,survivors_mixture k (armStem k) (fun i => (armStem_pos k i).ne')
      ((Nat.sub_add_cancel hhi).trans hc)]
  exact deleted_eq hm hn hl hu (hm.surviving_lt hl hlo hhi)

theorem uniform_survivors (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    {s : ℚ} (hs : CommonStem h m s) (hlo : 2 ≤ l) (hhi : l ≤ (maximalArms h m).card) :
    survivors h m (fun _ => 1) l = survivors k m (fun _ => 1) l := by
  have hc := maximal_count_eq hm hn hl hu
  have ht := uniform_mixture hm hn hl hu hs (hm.surviving_lt hl hlo hhi)
  rw [← survivors_mixture h _ (fun _ => one_ne_zero) (Nat.sub_add_cancel hhi),
    ← survivors_mixture k _ (fun _ => one_ne_zero) ((Nat.sub_add_cancel hhi).trans hc)] at ht
  simpa using ht

theorem UpperHeight.double_survivors (hh : UpperHeight h (maximalArms h m) H)
    (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : (maximalArms h m).card*m = Fintype.card α) (a : ↥(arms h) → ℚ) (l : ℕ) :
    strip (2*H) (strip 0 (survivors h m a l)) =
      ∑ I ∈ (maximalArms h m).powersetCard l, (∏ i ∈ I,a i) •
        strip H (strip H (canopyHist h I)) := by
  have hr : residual h m = ∅ := by simp [residual,hm.maximal_univ hl he]
  rw [survivors,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro I hi
  rw [hr,Finset.empty_union,map_smul,map_smul,
    (hh.mono (Finset.mem_powersetCard.mp hi).1).double_strip (hm.noBalanced hl)]

theorem inverse_double (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (he : (maximalArms h m).card*m = Fintype.card α)
    (hh : UpperHeight h (maximalArms h m) H) (hk : UpperHeight k (maximalArms k m) H)
    (hlo : 2 ≤ l) (hhi : l ≤ (maximalArms h m).card) :
    ∑ I ∈ (maximalArms h m).powersetCard l, (∏ i ∈ I,(armStem h i)⁻¹) •
        strip H (strip H (canopyHist h I)) =
      ∑ I ∈ (maximalArms k m).powersetCard l, (∏ i ∈ I,(armStem k i)⁻¹) •
        strip H (strip H (canopyHist k I)) := by
  have he' : (maximalArms k m).card*m = Fintype.card α := by
    rw [← maximal_count_eq hm hn hl hu,he]
  rw [← hh.double_survivors hm hl he,← hk.double_survivors hn hl he',
    inverse_survivors hm hn hl hu hlo hhi]
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical

theorem sum_erase_point {ι M : Type} [DecidableEq ι] [AddCommMonoid M]
    (E : Finset ι) (p : ℕ) (f : Finset ι → ι → M) :
    (∑ J ∈ E.powersetCard p, ∑ i ∈ E \ J, f J i) =
      ∑ J ∈ E.powersetCard (p+1), ∑ i ∈ J, f (J.erase i) i := by
  rw [Finset.sum_sigma' _ (fun J => E \ J), Finset.sum_sigma' _ (fun J => J)]
  refine Finset.sum_nbij' (fun x => ⟨insert x.2 x.1,x.2⟩) (fun x => ⟨x.1.erase x.2,x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨Finset.insert_subset hx.2.1 hx.1.1,by rw [Finset.card_insert_of_notMem hx.2.2,hx.1.2]⟩,
      Finset.mem_insert_self i J⟩
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_powersetCard,Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨(Finset.erase_subset _ _).trans hx.1.1,by rw [Finset.card_erase_of_mem hx.2,hx.1.2];rfl⟩,
      hx.1.1 hx.2,Finset.notMem_erase i J⟩
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_sdiff] at hx
    simp [hx.2.2]
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma] at hx
    simp [hx.2]
  · rintro ⟨J,i⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_sdiff] at hx
    simp [hx.2.2]

variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m l p H s : ℕ} {I : Finset ↥(arms h)}

theorem LargestSmall.sample_general (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hc : 2*m < (canopy h I).card) (F : W →ₗ[ℚ] ℚ) (T : Test p)
    (hp : m+p ≤ (canopy h I).card) :
    sample m F (twist T.op (atom [])) (uword C (canopy h I)) =
      ∑ i ∈ bigArms h I m, F (armLaw h i) • twist T.op (atom []) (otherHist h I i) := by
  rw [uword,sample_hist (by omega)]
  symm
  refine Finset.sum_of_injOn _ (armLabels_injective h).injOn (fun _ hi => bigArm_mem hi) ?_ ?_
  · intro P hP hx
    have hh := Finset.mem_powersetCard.mp hP
    let n := (canopy h I).card - m
    have he : m+n = (canopy h I).card := by unfold n;omega
    have ht : (canopy h I \ P).card = n := by rw [Finset.card_sdiff_of_subset hh.1,hh.2]
    have hs : SameTest n (hist (canopy h I \ P) (fun A => cutSpan C ↑(P ∪ A))) 0 := by
      intro L
      rw [hm.prefix_kill hl (by omega) he L hP hx,map_zero]
    obtain ⟨d,hd⟩ : ∃ d, n = p+d := ⟨n-p,by omega⟩
    rw [hd] at hs ht
    have hz := hs.twist_eq (by rw [← ht];exact pure_hist _ _)
      (by intro v hv; simp at hv) T
    rw [hz,map_zero,smul_zero]
  · intro i hi
    rw [hm.prefix_arm hl (Finset.mem_coe.mp hi)]
    rfl

omit [Fintype α] [DecidableEq α] in
theorem bigArms_all (hi : I ⊆ maximalArms h m) : bigArms h I m = I := by
  exact Finset.filter_true_of_mem fun _ hx => (Finset.mem_filter.mp (hi hx)).2

omit [DecidableEq α] in
theorem canopy_max_card (hi : I ⊆ maximalArms h m) : (canopy h I).card = I.card*m := by
  have ht := forestSet_sdiff_card (show I ⊆ bigArms h I m by rw [bigArms_all hi])
  have he : forestSet h ∅ = ∅ := by ext;simp [mem_forestSet]
  rw [canopy_card]
  simpa [he] using ht.symm

theorem LargestSmall.triple (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hs : CommonStem h m s) (hh : UpperHeight h (maximalArms h m) H)
    (hi : I ∈ (maximalArms h m).powersetCard 3) :
    sample m mass (twist (exactLetter (s+H)).op (atom [])) (uword C (canopy h I)) =
      ∑ i ∈ I, strip H (canopyHist h (I.erase i)) := by
  obtain ⟨hi,hc⟩ := Finset.mem_powersetCard.mp hi
  have he := canopy_max_card hi
  rw [hc] at he
  have hm' := hm.positive
  rw [hm.sample_general hl (by omega) _ _ (by omega),bigArms_all hi]
  apply Finset.sum_congr rfl
  intro i hii
  have hs' : i.val.2 = s := by exact_mod_cast (show (i.val.2 : ℚ) = s from hs i (hi hii))
  have hz : 0 < i.val.2 := by exact_mod_cast (show (0 : ℚ) < i.val.2 from armStem_pos h i)
  rw [armLaw,uword,mass_hist,one_smul,otherHist,← hs',
    (hh.mono ((Finset.erase_subset _ _).trans hi)).twist_forest hz]


theorem LargestSmall.triples (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : (maximalArms h m).card*m = Fintype.card α)
    (hs : CommonStem h m s) (hh : UpperHeight h (maximalArms h m) H) :
    sample m mass (twist (exactLetter (s+H)).op (atom [])) (survivors h m (fun _ => 1) 3) =
      ((maximalArms h m).card - 2) •
        ∑ I ∈ (maximalArms h m).powersetCard 2, strip H (canopyHist h I) := by
  have hr : residual h m = ∅ := by simp [residual,hm.maximal_univ hl he]
  rw [survivors,map_sum,Finset.smul_sum]
  have hp := sum_erase_point (maximalArms h m) 2 (fun J _ => strip H (canopyHist h J))
  refine Eq.trans ?_ (hp.symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro I hi
    rw [hr,Finset.empty_union,Finset.prod_const_one,one_smul,hm.triple hl hs hh hi]
  · apply Finset.sum_congr rfl
    intro I hi
    obtain ⟨hi,hc⟩ := Finset.mem_powersetCard.mp hi
    rw [Finset.sum_const,Finset.card_sdiff_of_subset hi,hc]

theorem uniform_pair_strip (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (he : (maximalArms h m).card*m = Fintype.card α)
    (hh : UpperHeight h (maximalArms h m) H) (hk : UpperHeight k (maximalArms k m) H)
    {z : ℚ} (hs : CommonStem h m z) :
    ∑ I ∈ (maximalArms h m).powersetCard 2, strip H (canopyHist h I) =
    ∑ I ∈ (maximalArms k m).powersetCard 2, strip H (canopyHist k I) := by
  obtain ⟨i,hi⟩ := hm.maximal_nonempty hl
  have hz : z = (i.val.2 : ℚ) := (hs i hi).symm
  subst z
  have hc := maximal_count_eq hm hn hl hu
  have he' : (maximalArms k m).card*m = Fintype.card α := by rw [← hc,he]
  have hr : 2 < (maximalArms h m).card := Nat.lt_of_mul_lt_mul_right (he.symm ▸ hl)
  have ht := hm.triples (s := i.val.2) hl he hs hh
  rw [uniform_survivors hm hn hl hu hs (by decide) hr,
    hn.triples (s := i.val.2) hl he' (hs.transfer hm hn hl hu) hk,← hc,
    ← Nat.cast_smul_eq_nsmul ℚ,← Nat.cast_smul_eq_nsmul ℚ] at ht
  exact smul_right_injective W (show (((maximalArms h m).card - 2 : ℕ) : ℚ) ≠ 0 by
    exact_mod_cast (show (maximalArms h m).card - 2 ≠ 0 by omega)) ht.symm

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C : Set (Set α × ℕ)} {o : α}
    {h : ValidCuts o C} {m l p H : ℕ} {I : Finset ↥(arms h)}

theorem canopyHist_empty (h : ValidCuts o C) : canopyHist h ∅ = atom [] := by
  have he : labels (forestSet h ∅) = ∅ := by ext;simp [mem_forestSet]
  simp [canopyHist,canopy,he]

theorem canopyHist_insert (h : ValidCuts o C) {i : ↥(arms h)} (hi : i ∉ I) :
    canopyHist h (insert i I) = sh (plantedHist C (armSet h i)) (canopyHist h I) := by
  have hd := forestSet_disjoint h hi
  have hd' : Disjoint (labels (armSet h i)) (labels (forestSet h I)) := by
    rwa [← Finset.disjoint_coe,coe_labels,coe_labels]
  unfold canopyHist canopy
  rw [forestSet_insert,labels_union,plantedHist]
  apply hist_union hd'
  intro A ha B hb
  rw [Finset.coe_union]
  exact centerSpan_insensitive h i (fun _ hx => mem_labels.mp (ha hx))
    (fun _ hx => mem_labels.mp (hb hx)) hd

theorem canopyHist_singleton (h : ValidCuts o C) (i : ↥(arms h)) :
    canopyHist h {i} = plantedHist C (armSet h i) := by
  rw [show ({i} : Finset ↥(arms h)) = insert i ∅ from rfl,canopyHist_insert h (Finset.notMem_empty i),
    canopyHist_empty,sh_comm,sh_nil]

theorem strip_canopyHist (h : ValidCuts o C) (H : ℕ) (I : Finset ↥(arms h)) :
    strip H (canopyHist h I) =
      ∑ i ∈ I, sh (peakWord h H i) (canopyHist h (I.erase i)) := by
  induction I using Finset.induction_on with
  | empty => simp [canopyHist_empty]
  | @insert i I hi ih =>
    rw [canopyHist_insert h hi,strip_sh,ih,Finset.sum_insert hi,Finset.erase_insert hi,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hn : j ≠ i := by rintro rfl;contradiction
    rw [Finset.erase_insert_of_ne hn.symm,canopyHist_insert h
      (show i ∉ I.erase j from fun he => hi (Finset.mem_erase.mp he).2),← sh_assoc,← sh_assoc,
      sh_comm (plantedHist C (armSet h i))]

noncomputable def peakPoly (h : ValidCuts o C) (H : ℕ) (i : ↥(arms h)) :=
  moment (peakWord h H i)

def PeakLinear (h : ValidCuts o C) (I : Finset ↥(arms h)) (H : ℕ) (L : W →ₗ[ℚ] B) : Prop :=
  ∀ i ∈ I, ∀ x, L (sh (peakWord h H i) x) = peakPoly h H i * L x

theorem PeakLinear.strip_comp (hh : UpperHeight h I H) {L : W →ₗ[ℚ] B}
    (hl : PeakLinear h I H L) : PeakLinear h I H (L.comp (strip H)) := by
  intro i hi x
  have hz : strip H (peakWord h H i) = 0 := hh.twice_arm hi
  simp [strip_sh,hz,hl i hi]

theorem PeakLinear.differential (hh : UpperHeight h I H) {L : W →ₗ[ℚ] B}
    (hl : PeakLinear h I H L) (p : ℕ) :
    L (((strip H : Op) ^ p) (canopyHist h I)) =
      p.factorial • ∑ J ∈ I.powersetCard p,
        (∏ i ∈ J, peakPoly h H i) * L (canopyHist h (I \ J)) := by
  induction p generalizing L with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',Module.End.mul_apply,← LinearMap.comp_apply,ih (hl.strip_comp hh),
      Nat.factorial_succ,mul_comm,mul_smul,← sum_pointed I p
        (fun J => (∏ i ∈ J,peakPoly h H i) * L (canopyHist h (I \ J)))]
    congr 1
    apply Finset.sum_congr rfl
    intro J hJ
    rw [LinearMap.comp_apply,strip_canopyHist,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hl i (Finset.mem_sdiff.mp hi).1,Finset.prod_insert (Finset.mem_sdiff.mp hi).2,
      Finset.sdiff_insert,mul_assoc,mul_left_comm]

theorem peakLinear_moment (h : ValidCuts o C) (I : Finset ↥(arms h)) (H : ℕ) :
    PeakLinear h I H moment := fun _ _ _ => moment_sh _ _

theorem peakLinear_test (h : ValidCuts o C) (H : ℕ) (T : Test m) :
    PeakLinear h (maximalArms h m) H (moment.comp T.op) := by
  intro i hi x
  have hc := (Finset.mem_filter.mp hi).2
  have hx : Pure (m-1) (peakWord h H i) := by
    intro w hw
    rw [peakWord,strip_eval] at hw
    have ht := pure_plantedHist C (armSet h i) (H::w) hw
    simp only [List.length_cons] at ht
    omega
  have hm : 0 < m := hc ▸ (Set.ncard_pos (Set.toFinite _)).mpr
    (h.all_nonempty (S := armSet h i) (s := i.val.2) (mem_arms.mp i.property).1)
  rw [LinearMap.comp_apply,T.rule,T.reads.short hx (by omega)]
  simp [moment_sh,peakPoly]


theorem PeakLinear.mono {L : W →ₗ[ℚ] B} {J : Finset ↥(arms h)}
    (hl : PeakLinear h I H L) (hj : J ⊆ I) : PeakLinear h J H L :=
  fun i hi => hl i (hj hi)

theorem UpperHeight.moment_top (hh : UpperHeight h I H) (hc : I.card = p) :
    moment (((strip H : Op) ^ p) (canopyHist h I)) =
      p.factorial • ∏ i ∈ I,peakPoly h H i := by
  rw [(peakLinear_moment h I H).differential hh p,← hc,Finset.powersetCard_self,
    Finset.sum_singleton,Finset.sdiff_self,canopyHist_empty,moment_atom,momentWord,mul_one]

theorem PeakLinear.penultimate (hh : UpperHeight h I H) {L : W →ₗ[ℚ] B}
    (hl : PeakLinear h I H L) (he : I.card = p+1) :
    L (((strip H : Op) ^ p) (canopyHist h I)) =
      p.factorial • ∑ i ∈ I,
        (∏ j ∈ I.erase i, peakPoly h H j) * L (plantedHist C (armSet h i)) := by
  rw [hl.differential hh]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => I.erase i) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset _ _,
      by rw [Finset.card_erase_of_mem hi,he];rfl⟩
  · intro i hi j hj hE
    by_contra hn
    have hx := Finset.mem_erase.mpr ⟨hn,hi⟩
    rw [← hE] at hx
    exact Finset.notMem_erase i I hx
  · intro J hJ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    have hh : (I \ J).card = 1 := by rw [Finset.card_sdiff_of_subset hs,he,hc];omega
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hh
    have hi' : i ∈ I := (Finset.mem_sdiff.mp (hi.symm ▸ Finset.mem_singleton_self i : i ∈ I \ J)).1
    refine ⟨i,hi',?_⟩
    ext x
    have ht := Finset.ext_iff.mp hi x
    simp only [Finset.mem_erase,Finset.mem_sdiff,Finset.mem_singleton] at ht ⊢
    exact ⟨fun hx => Classical.byContradiction fun hn => hx.1 (ht.mp ⟨hx.2,hn⟩),
      fun hx => ⟨fun e => (ht.mpr e).2 hx,hs hx⟩⟩
  · intro i hi
    have he' : I \ I.erase i = {i} := by
      ext j
      by_cases hji : j = i <;> simp [hji,hi]
    rw [he',canopyHist_singleton]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m l p H : ℕ} {s : ℚ}

structure PeakPair {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    (h : ValidCuts o C) (k : ValidCuts b D) (m H : ℕ) (s : ℚ) : Prop where
  hm : LargestSmall h m
  hn : LargestSmall k m
  hl : 2*m < Fintype.card α
  hu : uword C Finset.univ = uword D Finset.univ
  he : (maximalArms h m).card*m = Fintype.card α
  hs : CommonStem h m s
  hh : HasHeight h m H
  hk : HasHeight k m H

theorem PeakPair.card (g : PeakPair h k m H s) :
    (maximalArms h m).card = (maximalArms k m).card :=
  maximal_count_eq g.hm g.hn g.hl g.hu

theorem PeakPair.flip (g : PeakPair h k m H s) : PeakPair k h m H s :=
  ⟨g.hn,g.hm,g.hl,g.hu.symm,by rw [← g.card,g.he],g.hs.transfer g.hm g.hn g.hl g.hu,g.hk,g.hh⟩

theorem PeakPair.double (g : PeakPair h k m H s) (hlo : 2 ≤ l)
    (hhi : l ≤ (maximalArms h m).card) :
    ∑ I ∈ (maximalArms h m).powersetCard l,strip H (strip H (canopyHist h I)) =
    ∑ I ∈ (maximalArms k m).powersetCard l,strip H (strip H (canopyHist k I)) := by
  have ht := g.hh.bound.double_survivors g.hm g.hl g.he (fun _ => 1) l
  rw [uniform_survivors g.hm g.hn g.hl g.hu g.hs hlo hhi,
    g.hk.bound.double_survivors g.hn g.hl g.flip.he] at ht
  simpa using ht.symm

theorem PeakPair.iter (g : PeakPair h k m H s) (hp : 2 ≤ p) (hlo : 2 ≤ l)
    (hhi : l ≤ (maximalArms h m).card) :
    ∑ I ∈ (maximalArms h m).powersetCard l,((strip H : Op)^p) (canopyHist h I) =
    ∑ I ∈ (maximalArms k m).powersetCard l,((strip H : Op)^p) (canopyHist k I) := by
  have ht := congrArg ((strip H : Op)^(p-2)) (g.double hlo hhi)
  rw [show p = p-2+2 by omega,pow_add,pow_two]
  simpa only [Module.End.mul_apply,map_sum] using ht

theorem PeakPair.last (g : PeakPair h k m H s) (hp : 1 ≤ p)
    (hhi : p+1 ≤ (maximalArms h m).card) :
    ∑ I ∈ (maximalArms h m).powersetCard (p+1),((strip H : Op)^p) (canopyHist h I) =
    ∑ I ∈ (maximalArms k m).powersetCard (p+1),((strip H : Op)^p) (canopyHist k I) := by
  by_cases he : p = 1
  · subst p
    simpa using uniform_pair_strip g.hm g.hn g.hl g.hu g.he g.hh.bound g.hk.bound g.hs
  exact g.iter (by omega) (by omega) hhi

noncomputable def peakEsp {ι R : Type} [CommRing R] (E : Finset ι) (a : ι → R) (p : ℕ) : R :=
  ∑ J ∈ E.powersetCard p, ∏ i ∈ J,a i

theorem peakEsp_one {ι : Type} (E : Finset ι) (a : ι → B) :
    peakEsp E a 1 = ∑ i ∈ E,a i := by
  simp [peakEsp,Finset.powersetCard_one]

theorem PeakPair.esp_eq (g : PeakPair h k m H s) (p : ℕ) :
    peakEsp (maximalArms h m) (peakPoly h H) p =
    peakEsp (maximalArms k m) (peakPoly k H) p := by
  by_cases hp : p ≤ (maximalArms h m).card
  · rcases p with _|_|p
    · simp [peakEsp]
    · rw [peakEsp_one,peakEsp_one]
      simpa only [map_sum,peakPoly] using congrArg moment
        (peakWord_sum g.hm g.hn g.hl g.hu g.hh.bound g.hk.bound)
    · have ht := congrArg moment (g.iter (p := p+2) (by omega) (by omega) hp)
      rw [map_sum,map_sum] at ht
      have hz : ((p+2).factorial : ℚ) ≠ 0 := by positivity
      apply smul_right_injective B hz
      dsimp only
      rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,peakEsp,peakEsp,
        Finset.smul_sum,Finset.smul_sum]
      refine Eq.trans ?_ (ht.trans ?_)
      · apply Finset.sum_congr rfl
        intro I hi
        obtain ⟨hi,hc⟩ := Finset.mem_powersetCard.mp hi
        exact ((g.hh.bound.mono hi).moment_top hc).symm
      · apply Finset.sum_congr rfl
        intro I hi
        obtain ⟨hi,hc⟩ := Finset.mem_powersetCard.mp hi
        exact (g.hk.bound.mono hi).moment_top hc
  · simp [peakEsp,Finset.powersetCard_eq_empty.mpr (show (maximalArms h m).card < p by omega),
      Finset.powersetCard_eq_empty.mpr (show (maximalArms k m).card < p by rw [← g.card];omega)]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Common normalized highest derivatives -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p H Z : ℕ} {x : W}
    {E I : Finset ↥(arms h)}

structure FlatPeak (h : ValidCuts o C) (E : Finset ↥(arms h)) (H : ℕ) (x : W) : Prop where
  bound : UpperHeight h E H
  val : ∀ i ∈ E, strip H (normArm h i) = x

theorem FlatPeak.mono (w : FlatPeak h E H x) (he : I ⊆ E) : FlatPeak h I H x :=
  ⟨w.bound.mono he,fun i hi => w.val i (he hi)⟩

theorem FlatPeak.kill (w : FlatPeak h E H x) (he : E.Nonempty) : strip H x = 0 := by
  obtain ⟨i,hi⟩ := he
  rw [← w.val i hi,normArm,map_smul,map_smul,w.bound.twice_arm hi,smul_zero]

theorem Compare.peak (v : Compare h k m Z) (ht : Proportional h k m)
    (hh : UpperHeight h (maximalArms h m) H) (hk : UpperHeight k (maximalArms k m) H) :
    ∃ x, FlatPeak h (maximalArms h m) H x ∧ FlatPeak k (maximalArms k m) H x := by
  have hm := v.west.positive
  have hn : 1+(m-1) = m := by omega
  have he (i : ↥(arms h)) (hi : i ∈ maximalArms h m)
      (j : ↥(arms k)) (hj : j ∈ maximalArms k m) :
      strip H (normArm h i) = strip H (normArm k j) := by
    have hs := ht i hi j hj
    rw [← hn] at hs
    have hu := hs.twist_eq (by rw [hn,← (Finset.mem_filter.mp hi).2]
                               exact (pure_plantedHist _ _).scale _)
      (by rw [hn,← (Finset.mem_filter.mp hj).2]; exact (pure_plantedHist _ _).scale _)
      (exactLetter H)
    rw [normArm,normArm,map_smul,map_smul,hh.twist_arm hi,hk.twist_arm hj] at hu
    rw [normArm,normArm,map_smul,map_smul]
    exact hu
  obtain ⟨i,hi⟩ := v.west.maximal_nonempty v.lt
  obtain ⟨j,hj⟩ := v.east.maximal_nonempty v.lt
  exact ⟨_,⟨hh,fun r hr => he r hr j hj⟩,hk,fun r hr => (he i hi r hr).symm.trans (he i hi j hj)⟩

theorem Bare.peak (v : Bare h k m Z) (hs : ∀ a, ¬ CommonStem h m a) :
    ∃ H x, FlatPeak h (maximalArms h m) H x ∧ FlatPeak k (maximalArms k m) H x ∧ x ≠ 0 := by
  obtain ⟨H,hh⟩ := v.west.height v.lt
  obtain ⟨G,hg⟩ := v.east.height v.lt
  obtain rfl := height_eq v.west v.east v.lt v.obs hh hg
  obtain ⟨x,hx,hy⟩ := v.toCompare.peak (v.proportional hs) hh.bound hg.bound
  obtain ⟨i,hi,hp⟩ := hh.witness
  refine ⟨H,x,hx,hy,?_⟩
  rw [← hx.val i hi,normArm,map_smul]
  exact smul_ne_zero (inv_ne_zero (armStem_pos h i).ne') (fun he => by simp [he] at hp)

noncomputable def pool (h : ValidCuts o C) (E : Finset ↥(arms h)) (p : ℕ) :=
  ∑ I ∈ E.powersetCard p, (∏ i ∈ I,(armStem h i)⁻¹) • canopyHist h I

theorem pool_zero (h : ValidCuts o C) (E : Finset ↥(arms h)) : pool h E 0 = atom [] := by
  simp [pool,canopyHist_empty]

theorem pool_one (h : ValidCuts o C) (E : Finset ↥(arms h)) :
    pool h E 1 = ∑ i ∈ E,normArm h i := by
  simp [pool,Finset.powersetCard_one,canopyHist_singleton,normArm]

theorem FlatPeak.deriv (w : FlatPeak h E H x) (p : ℕ) :
    strip H (pool h E (p+1)) = ((E.card-p : ℕ) : ℚ) • sh x (pool h E p) := by
  let a := fun i => (armStem h i)⁻¹
  trans ∑ I ∈ E.powersetCard (p+1), ∑ i ∈ I, (∏ j ∈ I.erase i,a j) • sh x (canopyHist h (I.erase i))
  · rw [pool,map_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [map_smul,strip_canopyHist,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← w.val i ((Finset.mem_powersetCard.mp hI).1 hi),normArm,map_smul,map_smul,
      LinearMap.smul_apply,smul_smul,← Finset.prod_erase_mul _ _ hi]
    rfl
  rw [← sum_erase_point E p (fun J _ => (∏ j ∈ J,a j) • sh x (canopyHist h J)),
    pool,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain ⟨hi,hc⟩ := Finset.mem_powersetCard.mp hI
  rw [Finset.sum_const,Finset.card_sdiff_of_subset hi,hc,Nat.cast_smul_eq_nsmul,map_smul]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Omitted-arm sums in the presence of a residual forest -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p H Z : ℕ} {x : W}
    {E I : Finset ↥(arms h)}

theorem canopyHist_union {J : Finset ↥(arms h)} (hd : Disjoint I J) :
    canopyHist h (I ∪ J) = sh (canopyHist h I) (canopyHist h J) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.empty_union,canopyHist_empty,sh_nil]
  | @insert i I hi ih =>
    obtain ⟨hj,hd⟩ := Finset.disjoint_insert_left.mp hd
    rw [Finset.insert_union,canopyHist_insert h (by simp [hi,hj] : i ∉ I ∪ J),
      canopyHist_insert h hi,ih hd,sh_assoc]

noncomputable def selectStem (Z d : ℕ) : W →ₗ[ℚ] ℚ :=
  mass.comp (scaleGain (fun n => if Z-n = d then (d:ℚ) else 0))

theorem CommonLength.select (hc : CommonLength h m Z) {i : ↥(arms h)}
    (hi : i ∈ maximalArms h m) (d : ℕ) :
    selectStem Z d (armLaw h i) = if i.val.2 = d then armStem h i else 0 := by
  have hx : Z - cutSpan C (labels (armSet h i)) = i.val.2 := by
    rw [coe_labels,← hc i hi,armLength,arm_total,Nat.add_sub_cancel_left]
  rw [selectStem,LinearMap.comp_apply,armLaw,(weight_uword h _).scaleGain,hx,map_smul,
    uword,mass_hist,smul_eq_mul,mul_one]
  split <;> simp_all only [armStem]

theorem spread_arms (hi : I ⊆ maximalArms h m) :
    bigArms h (residual h m ∪ I) m = I := by
  ext i
  simp only [bigArms,residual,maximalArms,Finset.mem_filter,Finset.mem_union,Finset.mem_compl,
    Finset.mem_univ,true_and]
  exact ⟨fun h => h.1.resolve_left (not_not.mpr h.2),fun h => ⟨Or.inr h,(Finset.mem_filter.mp (hi h)).2⟩⟩

theorem spread_disjoint (hi : I ⊆ maximalArms h m) : Disjoint (residual h m) I :=
  Finset.disjoint_left.mpr fun _ ha hb => Finset.mem_compl.mp ha (hi hb)

theorem spread_card (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hp : (maximalArms h m).card*m < Fintype.card α)
    (hi : I ⊆ maximalArms h m) (hr : 2 ≤ I.card) :
    2*m < (canopy h (residual h m ∪ I)).card := by
  have ht := forestSet_sdiff_card (I := residual h m ∪ I) (J := I) (m := m)
    (by rw [spread_arms hi])
  have hs : (residual h m ∪ I) \ I = residual h m := by
    ext i
    have hx : i ∈ residual h m → i ∉ I := fun ha => Finset.disjoint_left.mp (spread_disjoint hi) ha
    simp only [Finset.mem_sdiff,Finset.mem_union];tauto
  rw [hs,← canopy_card,← canopy_card] at ht
  have hc := hm.residual_card hl
  have := Nat.mul_le_mul_right m hr
  omega

theorem point_observation (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hp : (maximalArms h m).card*m < Fintype.card α)
    (hc : CommonLength h m Z) (hh : UpperHeight h Finset.univ H)
    (d : ℕ) (ht : 1 ≤ p) :
    sample m (selectStem Z d) (twist (exactLetter (d+H)).op (atom []))
      (survivors h m (fun i => (armStem h i)⁻¹) (p+1)) =
      ∑ i ∈ cohort h m d,
        strip H (sh (canopyHist h (residual h m)) (pool h ((maximalArms h m).erase i) p)) := by
  let a := fun i => (armStem h i)⁻¹
  let f := fun (J : Finset ↥(arms h)) (i : ↥(arms h)) =>
    if i.val.2 = d then (∏ j ∈ J,a j) • strip H (sh (canopyHist h (residual h m)) (canopyHist h J)) else 0
  trans ∑ J ∈ (maximalArms h m).powersetCard (p+1), ∑ i ∈ J, f (J.erase i) i
  · rw [survivors,map_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    obtain ⟨hj,hr⟩ := Finset.mem_powersetCard.mp hJ
    have hn := spread_card hm hl hp hj (by omega)
    rw [map_smul,hm.sample_general hl hn _ _ (by omega),spread_arms hj,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hc.select (hj hi) d]
    unfold f
    split
    next he =>
      have hz : 0 < i.val.2 := by exact_mod_cast (show (0 : ℚ) < i.val.2 from armStem_pos h i)
      have hs : (residual h m ∪ J).erase i = residual h m ∪ J.erase i := by
        have ha := not_residual (hj hi)
        ext j
        simp only [Finset.mem_erase,Finset.mem_union]
        by_cases hu : j = i
        · simp [hu,ha]
        tauto
      rw [otherHist,← he,(hh.mono (Finset.subset_univ _)).twist_forest hz,hs,
        canopyHist_union (spread_disjoint ((Finset.erase_subset _ _).trans hj)),
        smul_smul,← Finset.prod_erase_mul _ _ hi,mul_assoc,inv_mul_cancel₀ (armStem_pos h i).ne',mul_one]
    next => rw [zero_smul,smul_zero]
  rw [← sum_erase_point,sum_sdiff_swap,cohort,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : i.val.2 = d <;> simp [f,he,pool,map_sum,map_smul,a]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p H Z : ℕ} {x : W}
    {E I : Finset ↥(arms h)}

structure Spread (h : ValidCuts o C) (k : ValidCuts b D) (m Z : ℕ) : Prop extends Bare h k m Z where
  loose : (maximalArms h m).card*m < Fintype.card α
  varied : ∀ a, ¬ CommonStem h m a

theorem Spread.rev (v : Spread h k m Z) : Spread k h m Z :=
  ⟨v.toBare.rev,by rw [← v.card];exact v.loose,fun a hs => v.varied a
    (hs.transfer v.east v.west v.lt v.obs.symm)⟩

theorem Spread.hist (v : Spread h k m Z) :
    canopyHist h (residual h m) = canopyHist k (residual k m) :=
  residual_hist_eq v.west v.east v.lt v.obs (le_trans (by decide) v.many) v.loose

theorem forest_peaks (h : ValidCuts o C) (I : Finset ↥(arms h)) (H : ℕ) :
    mass (strip H (canopyHist h I)) =
      ((canopy h I).filter fun z => centerSpan h {z} = H).card := by
  rw [canopy_costHist,strip_hist,map_sum]
  trans ∑ z ∈ canopy h I, if centerSpan h {z} = H then (1 : ℚ) else 0
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [cost_empty,Nat.sub_zero,canopyEdges_cost h (I := I)
      (by rw [← canopy_coe];exact Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hz)),Finset.coe_singleton]
    split <;> simp [mass_hist]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem full_height (hm : LargestSmall h m) (hl : 2*m < Fintype.card α) :
    ∃ H, UpperHeight h Finset.univ H ∧ ∃ z ∈ canopy h Finset.univ, centerSpan h {z} = H := by
  obtain ⟨_,_,z,hz,_⟩ := hm.height hl
  obtain ⟨y,hy,hb⟩ := Finset.exists_max_image (canopy h Finset.univ)
    (fun x => centerSpan h {x}) ⟨z,canopy_mono (Finset.subset_univ _) hz⟩
  exact ⟨_,hb,y,hy,rfl⟩

theorem FlatPeak.attain (w : FlatPeak h (maximalArms h m) H x)
    (ht : ∃ z ∈ canopy h Finset.univ, centerSpan h {z} = H) :
    strip H (canopyHist h (residual h m)) ≠ 0 ∨ x ≠ 0 := by
  obtain ⟨z,hz,he⟩ := ht
  obtain ⟨i,_,hi⟩ := (mem_forestSet h _ z).mp (mem_labels.mp hz)
  by_cases hs : i ∈ maximalArms h m
  · right
    have hp : 0 < mass (strip H (plantedHist C (armSet h i))) := by
      rw [mass_peak,Nat.cast_pos]
      exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨mem_labels.mpr hi,he⟩⟩
    rw [← w.val i hs,normArm,map_smul]
    exact smul_ne_zero (inv_ne_zero (armStem_pos h i).ne') (fun eq => by simp [eq] at hp)
  left
  have hp : 0 < mass (strip H (canopyHist h (residual h m))) := by
    rw [forest_peaks,Nat.cast_pos]
    exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨canopy_arm_mem (Finset.mem_compl.mpr hs) hi,he⟩⟩
  intro eq
  simp [eq] at hp

theorem Spread.tall (v : Spread h k m Z) :
    ∃ H x, UpperHeight h Finset.univ H ∧ UpperHeight k Finset.univ H ∧
    FlatPeak h (maximalArms h m) H x ∧ FlatPeak k (maximalArms k m) H x ∧
    (strip H (canopyHist h (residual h m)) ≠ 0 ∨ x ≠ 0) := by
  obtain ⟨L,hl,ht⟩ := full_height v.west v.lt
  obtain ⟨G,hg,hu⟩ := full_height v.east v.lt
  have hh : UpperHeight h Finset.univ (max L G) := fun z hz => (hl z hz).trans (le_max_left _ _)
  have hk : UpperHeight k Finset.univ (max L G) := fun z hz => (hg z hz).trans (le_max_right _ _)
  obtain ⟨x,hx,hy⟩ := v.toCompare.peak (v.proportional v.varied)
    (hh.mono (Finset.subset_univ _)) (hk.mono (Finset.subset_univ _))
  refine ⟨_,x,hh,hk,hx,hy,?_⟩
  rcases max_choice L G with he|he
  · exact hx.attain (by rwa [he])
  rw [v.hist]
  exact hy.attain (by rwa [he])

noncomputable def omitted (h : ValidCuts o C) (m d p : ℕ) : W :=
  ∑ i ∈ cohort h m d, pool h ((maximalArms h m).erase i) p

theorem Spread.read (v : Spread h k m Z) (hh : UpperHeight h Finset.univ H)
    (hk : UpperHeight k Finset.univ H) (d : ℕ) (hp : 1 ≤ p) (ht : p ≤ 2) :
    strip H (sh (canopyHist h (residual h m)) (omitted h m d p)) =
    strip H (sh (canopyHist k (residual k m)) (omitted k m d p)) := by
  simp only [omitted,map_sum]
  rw [← point_observation v.west v.lt v.loose v.first hh d hp,
    ← point_observation v.east v.lt v.rev.loose v.second hk d hp,
    inverse_survivors v.west v.east v.lt v.obs (by omega) (by have := v.many;omega)]

theorem FlatPeak.omit_strip (w : FlatPeak h (maximalArms h m) H x) (d p : ℕ) :
    strip H (omitted h m d (p+1)) =
    (((maximalArms h m).card-1-p : ℕ) : ℚ) • sh x (omitted h m d p) := by
  rw [omitted,omitted,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(w.mono (Finset.erase_subset i _)).deriv,Finset.card_erase_of_mem (cohort_le h m d hi)]

theorem Spread.omit (v : Spread h k m Z) (d : ℕ) :
    omitted h m d 1 = omitted k m d 1 := by
  obtain ⟨H,x,hh,hk,hx,hy,ht⟩ := v.tall
  rcases eq_or_ne (strip H (canopyHist h (residual h m))) 0 with he|he
  · have hz : x ≠ 0 := ht.resolve_left (not_not.mpr he)
    have hm : canopyHist h (residual h m) ≠ 0 := by
      intro h0
      have ht := congrArg mass h0
      simp [canopyHist,mass_hist] at ht
    have ha := v.read hh hk d (p := 2) (by decide) (by decide)
    rw [← v.hist,strip_sh,strip_sh,he,hx.omit_strip d 1,hy.omit_strip d 1,← v.card] at ha
    simp only [map_zero,LinearMap.zero_apply,zero_add] at ha
    have hc : ((maximalArms h m).card-1-1 : ℕ) ≠ 0 := by have := v.many;omega
    exact sh_cancel hz (smul_right_injective W (Nat.cast_ne_zero.mpr hc) (sh_cancel hm ha))
  have ha := v.read hh hk d (p := 1) (by decide) (by decide)
  have hz : omitted h m d 0 = omitted k m d 0 := by simp [omitted,pool_zero,v.csize]
  rw [← v.hist,strip_sh,strip_sh,hx.omit_strip d 0,hy.omit_strip d 0,← v.card,hz] at ha
  exact sh_cancel he (add_right_cancel ha)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p H Z : ℕ} {x : W}
    {E I : Finset ↥(arms h)}

theorem CommonLength.partition (hc : CommonLength h m Z) (f : ↥(arms h) → W) :
    ∑ i ∈ maximalArms h m,f i = ∑ d ∈ Finset.range (Z+1),∑ i ∈ cohort h m d,f i := by
  simp only [cohort,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have ha : i.val.2 ≤ Z := by rw [← hc i hi,armLength,arm_total];omega
  simp [Finset.mem_range,Nat.lt_succ.mpr ha]

theorem omitted_eq (h : ValidCuts o C) (m d : ℕ) :
    omitted h m d 1 = (cohort h m d).card • pool h (maximalArms h m) 1 -
      ∑ i ∈ cohort h m d, normArm h i := by
  rw [omitted,← Finset.sum_const,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pool_one,pool_one,eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (cohort_le h m d hi)]

theorem CommonLength.all_omitted (hc : CommonLength h m Z) (hr : 3 ≤ (maximalArms h m).card) :
    ∑ d ∈ Finset.range (Z+1), omitted h m d 1 =
      ((maximalArms h m).card-1 : ℕ) • pool h (maximalArms h m) 1 := by
  rw [show (∑ d ∈ Finset.range (Z+1), omitted h m d 1) = ∑ i ∈ maximalArms h m,
    pool h ((maximalArms h m).erase i) 1 from (hc.partition _).symm]
  have ht : ∑ i ∈ maximalArms h m, pool h ((maximalArms h m).erase i) 1 =
      ∑ i ∈ maximalArms h m, (pool h (maximalArms h m) 1 - normArm h i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [pool_one,pool_one,eq_sub_iff_add_eq,Finset.sum_erase_add _ _ hi]
  rw [ht,Finset.sum_sub_distrib,Finset.sum_const,← pool_one,sub_eq_iff_eq_add,
    ← succ_nsmul,Nat.sub_add_cancel (show 1 ≤ (maximalArms h m).card by omega)]

theorem Spread.total (v : Spread h k m Z) :
    pool h (maximalArms h m) 1 = pool k (maximalArms k m) 1 := by
  have hh := v.first.all_omitted v.many
  simp only [v.omit] at hh
  rw [v.second.all_omitted v.rev.many,← v.card,← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at hh
  exact smul_right_injective W (Nat.cast_ne_zero.mpr
    (show (maximalArms h m).card - 1 ≠ 0 by have := v.many;omega)) hh.symm

theorem Spread.normal (v : Spread h k m Z) (d : ℕ) :
    ∑ i ∈ cohort h m d,normArm h i = ∑ i ∈ cohort k m d,normArm k i := by
  have hh := v.omit d
  rw [omitted_eq,omitted_eq,v.csize,v.total] at hh
  exact sub_right_inj.mp hh

theorem plant_normal (h : ValidCuts o C) (m d : ℕ) :
    ∑ i ∈ cohort h m d,plantedHist C (armSet h i) = (d : ℚ) • ∑ i ∈ cohort h m d,normArm h i := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : (d : ℚ) = armStem h i := by rw [armStem,(Finset.mem_filter.mp hi).2]
  rw [normArm,he,smul_smul,mul_inv_cancel₀ (armStem_pos h i).ne',one_smul]

theorem Spread.plant (v : Spread h k m Z) :
    mixedPlant h (maximalArms h m) (fun _ => 1) = mixedPlant k (maximalArms k m) (fun _ => 1) := by
  have he : ∑ i ∈ maximalArms h m, plantedHist C (armSet h i) =
      ∑ i ∈ maximalArms k m, plantedHist D (armSet k i) := by
    rw [v.first.partition,v.second.partition]
    simp only [plant_normal,v.normal]
  simp only [mixedPlant,one_smul,Finset.sum_sub_distrib,Finset.sum_const,v.card,
    plantedPoly,← map_sum,he]

theorem Compare.free (v : Compare h k m Z) :
    ∑ i ∈ maximalArms h m,armLaw h i = ∑ i ∈ maximalArms k m,armLaw k i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.west.positive.ne'
  simpa using class_power_sum v.west v.east v.lt v.obs v.first v.second (p := 0)
    v.lt (stemTest m) (fun _ => 1)

theorem Spread.impossible (v : Spread h k m Z) : False := by
  have he := residual_poly_eq v.west v.east v.lt v.obs (le_trans (by decide) v.many) v.loose
  have hf := residual_free_eq v.west v.east v.lt v.obs (le_trans (by decide) v.many) v.loose
  have hh := correction_split h (v.west.noBalanced v.lt) m
  rw [v.obs,he,hf,v.plant,mixedFree_one,v.free,v.card,
    ← mixedFree_one,← correction_split k (v.east.noBalanced v.lt)] at hh
  exact v.no (sameCuts_of_centerPoly h k (v.west.noBalanced v.lt)
    (v.east.noBalanced v.lt) (sub_left_inj.mp hh))

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Elementary symmetric functions when the residual is empty -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m p H Z : ℕ} {x : W}
    {E I : Finset ↥(arms h)}

structure Packed (h : ValidCuts o C) (k : ValidCuts b D) (m Z : ℕ) : Prop extends Bare h k m Z where
  full : (maximalArms h m).card*m = Fintype.card α
  varied : ∀ a, ¬ CommonStem h m a

theorem Packed.rev (v : Packed h k m Z) : Packed k h m Z :=
  ⟨v.toBare.rev,by rw [← v.card,v.full],fun a hs => v.varied a
    (hs.transfer v.east v.west v.lt v.obs.symm)⟩

theorem FlatPeak.twice (w : FlatPeak h E H x) (hE : E.Nonempty) (p : ℕ) :
    strip H (strip H (pool h E (p+2))) =
      ((E.card-(p+1) : ℕ) : ℚ) • ((E.card-p : ℕ) : ℚ) • sh x (sh x (pool h E p)) := by
  rw [w.deriv (p+1),map_smul,strip_sh,w.kill hE,w.deriv]
  simp

theorem Packed.low (v : Packed h k m Z) (hp : p+2 ≤ (maximalArms h m).card) :
    pool h (maximalArms h m) p = pool k (maximalArms k m) p := by
  obtain ⟨H,x,hh,hk,hx⟩ := v.peak v.varied
  have he : strip H (strip H (pool h (maximalArms h m) (p+2))) =
      strip H (strip H (pool k (maximalArms k m) (p+2))) := by
    simp only [pool,map_sum,map_smul]
    exact inverse_double v.west v.east v.lt v.obs v.full hh.bound hk.bound (by omega) hp
  rw [hh.twice (v.west.maximal_nonempty v.lt),hk.twice (v.east.maximal_nonempty v.lt),
    ← v.card] at he
  have h1 : ((maximalArms h m).card-(p+1) : ℕ) ≠ 0 := by omega
  have h2 : ((maximalArms h m).card-p : ℕ) ≠ 0 := by omega
  exact sh_cancel hx (sh_cancel hx (smul_right_injective W (Nat.cast_ne_zero.mpr h2)
    (smul_right_injective W (Nat.cast_ne_zero.mpr h1) he)))

noncomputable def scaledPlant (h : ValidCuts o C) (i : ↥(arms h)) : B :=
  (armStem h i)⁻¹ • plantedPoly C (armSet h i)

theorem pool_moment (h : ValidCuts o C) (E : Finset ↥(arms h)) (p : ℕ) :
    moment (pool h E p) = peakEsp E (scaledPlant h) p := by
  rw [pool,map_sum,peakEsp]
  refine Finset.sum_congr rfl fun I hi => ?_
  rw [map_smul,canopyHist,canopy,forest_product]
  simp only [scaledPlant,Algebra.smul_def,map_prod,Finset.prod_mul_distrib]

theorem pool_gap (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : (maximalArms h m).card*m = Fintype.card α) (p : ℕ) :
    Limited m (peakEsp (maximalArms h m) (scaledPlant h) p -
      moment (survivors h m (fun i => (armStem h i)⁻¹) p)) := by
  have hr : residual h m = ∅ := by simp [residual,hm.maximal_univ hl he]
  rw [← pool_moment,pool,survivors,map_sum,map_sum,← Finset.sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro I hi
  rw [hr,Finset.empty_union,map_smul,map_smul,← smul_sub]
  refine (natDegree_smul_le _ _).trans ?_
  rw [canopyHist,canopy,forest_product]
  exact hm.canopy_gap hl I

theorem Packed.high (v : Packed h k m Z) (hp : 2 ≤ p) (hp' : p ≤ (maximalArms h m).card) :
    Limited m (peakEsp (maximalArms h m) (scaledPlant h) p -
      peakEsp (maximalArms k m) (scaledPlant k) p) := by
  have hw := pool_gap v.west v.lt v.full p
  have he := pool_gap v.east v.lt v.rev.full p
  rw [inverse_survivors v.west v.east v.lt v.obs hp hp'] at hw
  simpa only [sub_sub_sub_cancel_right] using hw.sub he

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m Z : ℕ}
    {i : ↥(arms h)} {j : ↥(arms k)}

theorem esp_eval {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → B) (x : B) :
    ∏ i ∈ E, (a i - x) =
      ∑ j ∈ Finset.range (E.card+1), peakEsp E a j * (-x)^(E.card-j) := by
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add,Finset.sum_powerset]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [peakEsp,Finset.sum_mul]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
  rw [Finset.prod_const,Finset.card_sdiff_of_subset hs,hc]

theorem scaled_degree (h : ValidCuts o C) (hi : i ∈ maximalArms h m) :
    Limited m (scaledPlant h i) := by
  refine (natDegree_smul_le _ _).trans ?_
  rw [plantedPoly_eq h]
  exact (subsetPoly_degree _ _).trans_eq ((labels_card _).trans (Finset.mem_filter.mp hi).2)

theorem scaled_spec (h : ValidCuts o C) (hi : i ∈ maximalArms h m) :
    specZero (scaledPlant h i) = (armStem h i)⁻¹ • (X^m : ℚ[X]) := by
  rw [scaledPlant,specZero_smul]
  exact congrArg ((armStem h i)⁻¹ • ·)
    (planted_special h (s := i.val.2) (mem_arms.mp i.property).1 (Finset.mem_filter.mp hi).2)

theorem scaled_eval (h : ValidCuts o C) (i : ↥(arms h)) :
    eval 1 (scaledPlant h i) = (armStem h i)⁻¹ • (1:K) := by
  rw [scaledPlant,eval_one_smul,planted_eval h]

theorem scaled_far (h : ValidCuts o C) (k : ValidCuts b D)
    (hi : i ∈ maximalArms h m) (hj : j ∈ maximalArms k m) (he : j.val.2 ≠ i.val.2) :
    m ≤ (scaledPlant k j - scaledPlant h i).natDegree := by
  have hh : (specZero (scaledPlant k j - scaledPlant h i)).coeff m ≠ 0 := by
    rw [map_sub,scaled_spec k hj,scaled_spec h hi,coeff_sub,coeff_smul,coeff_smul,
      coeff_X_pow_self,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
    exact sub_ne_zero.mpr (mt (fun hz => inv_injective hz) (by unfold armStem; exact_mod_cast he))
  exact (le_natDegree_of_ne_zero hh).trans natDegree_map_le

variable (v : Packed h k m Z)
include v

theorem Packed.close (hi : i ∈ maximalArms h m) (hj : j ∈ maximalArms k m)
    (he : j.val.2 = i.val.2) : scaledPlant k j - scaledPlant h i ≠ 0 := by
  intro hx
  have ht := sub_eq_zero.mp hx
  have ha : armStem k j = armStem h i := by rw [armStem,armStem,he]
  rw [scaledPlant,scaledPlant,ha] at ht
  have hh := smul_right_injective B (inv_ne_zero (armStem_pos h i).ne') ht
  exact v.no (sameCuts_of_common_arm v.west v.east v.lt v.obs (s := i.val.2) (t := j.val.2)
    (S := armSet h i) (T := armSet k j) (mem_slices.mpr
      ⟨(mem_arms.mp i.property).1,(Finset.mem_filter.mp hi).2⟩)
    (mem_slices.mpr ⟨(mem_arms.mp j.property).1,(Finset.mem_filter.mp hj).2⟩) hh.symm)

theorem Packed.close_pos (hi : i ∈ maximalArms h m) (hj : j ∈ maximalArms k m)
    (he : j.val.2 = i.val.2) : 0 < (scaledPlant k j - scaledPlant h i).natDegree := by
  have ht : eval 1 (scaledPlant k j - scaledPlant h i) = 0 := by
    rw [eval_sub,scaled_eval,scaled_eval,armStem,armStem,he,sub_self]
  by_contra! hn
  have heq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
  rw [heq,eval_C] at ht
  exact v.close hi hj he (heq.trans (by rw [ht,map_zero]))

theorem Packed.upper (hi : i ∈ maximalArms h m) :
    Limited (m+m) (∏ j ∈ maximalArms k m, (scaledPlant k j - scaledPlant h i)) := by
  have hz : ∏ j ∈ maximalArms h m, (scaledPlant h j - scaledPlant h i) = 0 :=
    Finset.prod_eq_zero hi (sub_self _)
  rw [← sub_zero (∏ j ∈ maximalArms k m, (scaledPlant k j - scaledPlant h i)),
    ← hz,esp_eval,esp_eval,← v.card,← Finset.sum_sub_distrib]
  apply natDegree_sum_le_of_forall_le
  intro p hp
  rw [← sub_mul]
  by_cases hm : p+2 ≤ (maximalArms h m).card
  · have he := congrArg moment (v.low hm)
    rw [pool_moment,pool_moment] at he
    simp [he]
  have hc := v.many
  have hl := Finset.mem_range.mp hp
  apply (v.rev.high (by omega) (by rw [← v.card];omega)).mul
  rw [Limited,natDegree_pow,natDegree_neg]
  exact (Nat.mul_le_mul_left _ (scaled_degree h hi)).trans (by
    simpa only [one_mul] using Nat.mul_le_mul_right m
      (show (maximalArms h m).card-p ≤ 1 by omega))

theorem Packed.impossible : False := by
  obtain ⟨i,hi⟩ := v.west.maximal_nonempty v.lt
  have ht := v.upper hi
  unfold Limited at ht
  rw [natDegree_prod,← Finset.sum_sdiff (cohort_le k m i.val.2)] at ht
  · have hc := v.bound i.val.2 v.varied
    have hm := v.csize i.val.2
    have hj := v.card
    have he : 2 ≤ (maximalArms k m \ cohort k m i.val.2).card := by
      rw [Finset.card_sdiff_of_subset (cohort_le k m i.val.2)];omega
    have hh : 0 < (cohort k m i.val.2).card := by
      rw [← hm]
      exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
    have hx : 0 < ∑ j ∈ cohort k m i.val.2, (scaledPlant k j - scaledPlant h i).natDegree :=
      Finset.sum_pos (fun j hj => v.close_pos hi (Finset.mem_filter.mp hj).1
        (Finset.mem_filter.mp hj).2) (Finset.card_pos.mp hh)
    have hy : m+m ≤ ∑ j ∈ maximalArms k m \ cohort k m i.val.2,
        (scaledPlant k j - scaledPlant h i).natDegree := by
      calc
        m+m = 2*m := (two_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right m he
        _ = ∑ _j ∈ maximalArms k m \ cohort k m i.val.2,m := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => scaled_far h k hi (Finset.mem_sdiff.mp hj).1
          (fun hh => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,hh⟩))
    omega
  · intro j hj
    by_cases hh : j.val.2 = i.val.2
    · exact v.close hi hj hh
    · intro hz
      have hn := scaled_far h k hi hj hh
      rw [hz,natDegree_zero] at hn
      exact v.west.positive.not_ge hn

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## The strong induction with a single remaining case -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m Z : ℕ}

theorem LargestSmall.only (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hr : (maximalArms h m).card = 1) : ∃ S s, slices h m = {(S,s)} := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hr
  refine ⟨i.val.1,i.val.2,?_⟩
  rw [hm.slices_eq_arms hl]
  ext q
  rw [Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨ha,hb⟩
    have he : (⟨q,ha⟩ : ↥(arms h)) ∈ maximalArms h m :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    rw [hi,Finset.mem_singleton] at he
    exact congrArg Subtype.val he
  · rintro rfl
    have he : i ∈ maximalArms h m := by rw [hi];simp
    exact ⟨i.property,(Finset.mem_filter.mp he).2⟩

def UniformCase : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m : ℕ} {s : ℚ},
    LargestSmall h m → LargestSmall k m → 2*m < Fintype.card α →
    uword C Finset.univ = uword D Finset.univ →
    3 ≤ (maximalArms h m).card → (maximalArms h m).card*m = Fintype.card α →
    CommonStem h m s → (2 ≤ m → WordReconstruction m) → SameCuts C D

theorem word_induction (hu : UniformCase) (h : ValidCuts o C) (k : ValidCuts b D)
    (ih : ∀ i, 2 ≤ i → i < Fintype.card α → WordReconstruction i)
    (ho : uword C Finset.univ = uword D Finset.univ) : SameCuts C D := by
  obtain ⟨m,hm⟩ := largestSmall_exists h
  have hn := hm.transfer k ho
  rcases hm.2.1.eq_or_lt with he|hl
  · exact sameCuts_of_balance hm hn he ho ih
  have hp := hm.positive
  have hc := maximal_count_eq hm hn hl ho
  have hr : 0 < (maximalArms h m).card := Finset.card_pos.mpr (hm.maximal_nonempty hl)
  by_cases h1 : (maximalArms h m).card = 1
  · obtain ⟨S,s,hs⟩ := hm.only hl h1
    obtain ⟨T,t,ht⟩ := hn.only hl (hc.symm.trans h1)
    exact unique_reconstruction (k := Fintype.card α - m) (by omega) hp (by omega) hs ht ih ho
  by_cases h2 : (maximalArms h m).card = 2
  · exact sameCuts_of_two hm hn hl ho h2
  have h3 : 3 ≤ (maximalArms h m).card := by omega
  have hi : 2 ≤ m → WordReconstruction m := fun h => ih m h (by omega)
  by_cases hs : ∃ a, CommonStem h m a
  · obtain ⟨a,ha⟩ := hs
    rcases (hm.maximal_count hl).eq_or_lt with he|he
    · exact hu hm hn hl ho h3 he ha hi
    exact sameCuts_of_positive_equal hm hn hl ho (by omega) he ha
  by_contra hx
  obtain ⟨i,hii⟩ := hm.maximal_nonempty hl
  have hf : CommonLength h m (armLength h i) :=
    fun _ hj => Classical.byContradiction fun he => hx (sameCuts_of_unequal_lengths hm hn hl ho h3 hj hii he)
  have hg : CommonLength k m (armLength h i) := by
    intro j hj
    obtain ⟨a,ha⟩ := (lengthGroup_nonempty_iff hm hn hl ho (armLength k j)).mpr
      ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
    obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
    exact he.symm.trans (hf a ha)
  have v : Bare h k m (armLength h i) := ⟨⟨hm,hn,hl,ho,hf,hg,h3⟩,hx,hi⟩
  rcases (hm.maximal_count hl).eq_or_lt with he|he
  · exact Packed.impossible ⟨v,he,not_exists.mp hs⟩
  exact Spread.impossible ⟨v,he,not_exists.mp hs⟩

theorem all_words (hu : UniformCase) (n : ℕ) (hn : 2 ≤ n) : WordReconstruction n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro o b C D h k he
    apply word_induction hu h k _ he
    intro i hi hs
    exact ih i (by rwa [Fintype.card_fin] at hs) hi

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Prime factors of positive outer degree -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open Polynomial
variable {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

theorem exists_positive_prime (A : R[X]) (ha : 0 < A.natDegree) :
    ∃ p : R[X], Prime p ∧ 0 < p.natDegree ∧ p ∣ A := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at ha
  | h₂ x hx =>
    obtain ⟨r,_,rfl⟩ := Polynomial.isUnit_iff.mp hx
    simp at ha
  | h₃ a p ha' hp ih =>
    by_cases hn : 0 < p.natDegree
    · exact ⟨p,hp,hn,dvd_mul_right ..⟩
    rw [natDegree_mul hp.ne_zero ha'] at ha
    obtain ⟨q,hq,hpos,hd⟩ := ih (by omega)
    exact ⟨q,hq,hpos,dvd_mul_of_dvd_right hd _⟩

theorem poly_of_positive_prime {A B : R[X]} (ha : A ≠ 0) (hb : B ≠ 0)
    (hd : A.natDegree = B.natDegree) (hl : A.leadingCoeff = B.leadingCoeff)
    (hs : ∀ p : R[X], Prime p → 0 < p.natDegree → ¬ p*p ∣ A)
    (he : ∀ p : R[X], Prime p → 0 < p.natDegree → p ∣ A → p ∣ B) :
    A = B := by
  induction n : A.natDegree using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    rcases Nat.eq_zero_or_pos A.natDegree with hz|hz
    · have hz' := hd.symm.trans hz
      rw [leadingCoeff,leadingCoeff,hz,hz'] at hl
      rw [eq_C_of_natDegree_eq_zero hz,eq_C_of_natDegree_eq_zero hz',hl]
    obtain ⟨p,hp,hn,hpa⟩ := exists_positive_prime A hz
    obtain ⟨b,rfl⟩ := he p hp hn hpa
    obtain ⟨a,rfl⟩ := hpa
    have ha' := right_ne_zero_of_mul ha
    have hb' := right_ne_zero_of_mul hb
    rw [natDegree_mul hp.ne_zero ha'] at n hd
    rw [natDegree_mul hp.ne_zero hb'] at hd
    rw [leadingCoeff_mul,leadingCoeff_mul] at hl
    congr 1
    refine ih a.natDegree (by omega) ha' hb' (by omega)
      (mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hp.ne_zero) hl) ?_ ?_ rfl
    · intro q hq hpos hqa
      exact hs q hq hpos (dvd_mul_of_dvd_right hqa _)
    · intro q hq hpos hqa
      have ht := he q hq hpos (dvd_mul_of_dvd_right hqa _)
      exact (hq.dvd_or_dvd ht).resolve_left fun hqp =>
        hs q hq hpos (mul_dvd_mul hqp hqa)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Interpolation in the uniform-stem case -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m l p H : ℕ} {s : ℚ}

noncomputable def peakMixed {ι : Type} [DecidableEq ι] (E : Finset ι) (a f : ι → B)
    (p : ℕ) : B := ∑ i ∈ E, peakEsp (E.erase i) a p * f i

theorem peakMixed_eq {ι : Type} [DecidableEq ι] (E : Finset ι) (a f : ι → B)
    (p : ℕ) :
    peakMixed E a f p = ∑ I ∈ E.powersetCard (p+1), ∑ i ∈ I, (∏ j ∈ I.erase i,a j) * f i := by
  rw [← sum_erase_point E p (fun J i => (∏ j ∈ J,a j) * f i)]
  simp only [peakMixed,peakEsp,Finset.sum_mul]
  symm
  apply Finset.sum_comm'
  intro J i
  simp only [Finset.mem_powersetCard,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hj,hc⟩,hi,hn⟩
    exact ⟨⟨fun x hx => Finset.mem_erase.mpr ⟨by rintro rfl;contradiction,hj hx⟩,hc⟩,hi⟩
  · rintro ⟨⟨hj,hc⟩,hi⟩
    exact ⟨⟨hj.trans (Finset.erase_subset _ _),hc⟩,hi,fun hx => Finset.notMem_erase i E (hj hx)⟩

theorem PeakLinear.aggregate {E : Finset ↥(arms h)} {L : W →ₗ[ℚ] B}
    (hl : PeakLinear h E H L) (hh : UpperHeight h E H) (p : ℕ) :
    L (∑ I ∈ E.powersetCard (p+1),((strip H : Op)^p) (canopyHist h I)) =
      p.factorial • peakMixed E (peakPoly h H) (fun i => L (plantedHist C (armSet h i))) p := by
  rw [map_sum,peakMixed_eq,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro I hi
  obtain ⟨hi,hc⟩ := Finset.mem_powersetCard.mp hi
  exact (hl.mono hi).penultimate (hh.mono hi) hc

theorem PeakPair.mixed (g : PeakPair h k m H s) {L : W →ₗ[ℚ] B}
    (hx : PeakLinear h (maximalArms h m) H L) (hy : PeakLinear k (maximalArms k m) H L)
    (hp : 1 ≤ p) (hhi : p+1 ≤ (maximalArms h m).card) :
    peakMixed (maximalArms h m) (peakPoly h H) (fun i => L (plantedHist C (armSet h i))) p =
    peakMixed (maximalArms k m) (peakPoly k H) (fun i => L (plantedHist D (armSet k i))) p := by
  have ht := hx.aggregate g.hh.bound p
  rw [g.last hp hhi,hy.aggregate g.hk.bound,← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at ht
  exact smul_right_injective B (show (p.factorial : ℚ) ≠ 0 by positivity) ht.symm

theorem peakEsp_roots {ι R : Type} [CommRing R] [IsDomain R] [DecidableEq ι] (E : Finset ι) (a : ι → R) :
    (∑ j ∈ Finset.range (E.card+1),
      Polynomial.C (peakEsp E a j) * (-X : R[X])^(E.card-j)).roots = E.val.map a := by
  have he : (∏ i ∈ E, (Polynomial.C (a i) + (-X : R[X]))) =
      ∑ j ∈ Finset.range (E.card+1),
        Polynomial.C (peakEsp E a j) * (-X : R[X])^(E.card-j) := by
    rw [Finset.prod_add,Finset.sum_powerset]
    apply Finset.sum_congr rfl
    intro j _
    rw [peakEsp,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro J hJ
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
    rw [Finset.prod_const,Finset.card_sdiff_of_subset hs,hc,map_prod]
  rw [← he]
  have hh (i : ι) : Polynomial.C (a i) + (-X : R[X]) = -(X - Polynomial.C (a i)) := by ring
  simp_rw [hh]
  rw [Finset.prod_neg,roots_mul (by
    apply mul_ne_zero
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · exact (monic_prod_X_sub_C a E).ne_zero),roots_pow,roots_neg,roots_one]
  rw [show (∅ : Multiset R) = 0 by rfl,nsmul_zero,zero_add]
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod] using roots_multiset_prod_X_sub_C (E.val.map a)

theorem PeakPair.multiset_eq (g : PeakPair h k m H s) :
    (maximalArms h m).val.map (peakPoly h H) = (maximalArms k m).val.map (peakPoly k H) := by
  rw [← peakEsp_roots,← peakEsp_roots,g.card]
  simp_rw [g.esp_eq]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree
open scoped Classical
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {E : Finset ι} {F : Finset κ}
    {a f : ι → B} {b g : κ → B} {i : ι} {j : κ}

theorem peak_product {R : Type} [CommRing R] (E : Finset ι) (a : ι → R) (x : R) :
    ∏ i ∈ E, (a i + x) =
      ∑ p ∈ Finset.range (E.card+1), peakEsp E a p * x^(E.card-p) := by
  rw [Finset.prod_add,Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro p _
  rw [peakEsp,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J hJ
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hJ
  rw [Finset.prod_const,Finset.card_sdiff_of_subset hs,hc]

noncomputable def peakEval (E : Finset ι) (a f : ι → B) (x : B) :=
  ∑ i ∈ E, (∏ j ∈ E.erase i, (a j + x)) * f i

theorem peak_eval_expansion (E : Finset ι) (a f : ι → B) (x : B) :
    peakEval E a f x =
      ∑ p ∈ Finset.range E.card, peakMixed E a f p * x^(E.card-1-p) := by
  simp only [peakEval,peakMixed,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range E.card)]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : 0 < E.card := Finset.card_pos.mpr ⟨i,hi⟩
  rw [peak_product,Finset.card_erase_of_mem hi,Nat.sub_add_cancel hc,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem peak_eval_compare (hc : E.card = F.card) (hp : 0 < E.card)
    (hm : ∀ p, 1 ≤ p → p+1 ≤ E.card → peakMixed E a f p = peakMixed F b g p) (x : B) :
    peakEval E a f x - peakEval F b g x =
      ((∑ i ∈ E,f i) - ∑ j ∈ F,g j) * x^(E.card-1) := by
  rw [peak_eval_expansion,peak_eval_expansion,← hc,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp)]
  · simp [peakMixed,peakEsp,sub_mul]
  intro p hp hn
  have := Finset.mem_range.mp hp
  rw [hm p (by omega) (by omega),sub_self]

theorem peak_erase (hv : E.val.map a = F.val.map b) (hi : i ∈ E) (hj : j ∈ F)
    (he : a i = b j) : (E.erase i).val.map a = (F.erase j).val.map b := by
  have hx := congrArg (Multiset.map a) (Multiset.cons_erase (show i ∈ E.val from hi))
  have hy := congrArg (Multiset.map b) (Multiset.cons_erase (show j ∈ F.val from hj))
  rw [← hx,← hy,Multiset.map_cons,Multiset.map_cons,he] at hv
  have ht := congrArg (fun M : Multiset B => M.erase (b j)) hv
  simp only [Multiset.erase_cons_head] at ht
  exact ht

theorem peak_eval_single (hi : i ∈ E) (a f : ι → B) :
    peakEval E a f (-(a i)) = (∏ l ∈ E.erase i, (a l + -(a i))) * f i := by
  apply Finset.sum_eq_single_of_mem i hi
  intro j hj hn
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hn.symm,hi⟩) (by simp),zero_mul]

theorem peak_eval_cancel (hv : E.val.map a = F.val.map b) (hi : i ∈ E) (hj : j ∈ F)
    (he : a i = b j) :
    peakEval E a f (-(a i)) - peakEval F b g (-(a i)) =
      (∏ l ∈ E.erase i, (a l + -(a i))) * (f i - g j) := by
  have ht := congrArg (fun M : Multiset B => (M.map (fun y => y + -(a i))).prod)
    (peak_erase hv hi hj he)
  simp only [Multiset.map_map,Function.comp_def] at ht
  rw [peak_eval_single hi,he,peak_eval_single hj,← he,mul_sub]
  exact congrArg (fun z => (∏ l ∈ E.erase i, (a l + -(a i))) * f i - z * g j) ht.symm
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m H : ℕ} {s : ℚ} {i : ↥(arms h)} {j : ↥(arms k)}

theorem PeakPair.three (g : PeakPair h k m H s) : 2 < (maximalArms h m).card :=
  Nat.lt_of_mul_lt_mul_right (g.he.symm ▸ g.hl)

theorem PeakPair.exists_match (g : PeakPair h k m H s) (hi : i ∈ maximalArms h m) :
    ∃ j ∈ maximalArms k m, peakPoly h H i = peakPoly k H j := by
  have ht : peakPoly h H i ∈ (maximalArms h m).val.map (peakPoly h H) :=
    Multiset.mem_map.mpr ⟨i,hi,rfl⟩
  rw [g.multiset_eq] at ht
  obtain ⟨j,hj,he⟩ := Multiset.mem_map.mp ht
  exact ⟨j,hj,he.symm⟩

noncomputable def peakDen (h : ValidCuts o C) (m H : ℕ) (i : ↥(arms h)) : B :=
  ∏ l ∈ (maximalArms h m).erase i, (peakPoly h H l + -(peakPoly h H i))

theorem PeakPair.evaluate (g : PeakPair h k m H s) {L : W →ₗ[ℚ] B}
    (hx : PeakLinear h (maximalArms h m) H L) (hy : PeakLinear k (maximalArms k m) H L)
    (hi : i ∈ maximalArms h m) (hj : j ∈ maximalArms k m) (he : peakPoly h H i = peakPoly k H j) :
    peakDen h m H i * (L (plantedHist C (armSet h i)) - L (plantedHist D (armSet k j))) =
      (L (plantedSum h m) - L (plantedSum k m)) * (-peakPoly h H i)^((maximalArms h m).card-1) := by
  have ht := peak_eval_compare g.card (by have := g.three;omega)
    (fun _ hp hhi => g.mixed hx hy hp hhi) (-peakPoly h H i)
  rw [peak_eval_cancel g.multiset_eq hi hj he] at ht
  rw [plantedSum,plantedSum,map_sum,map_sum]
  exact ht

theorem PeakPair.same_of_sum (g : PeakPair h k m H s)
    (hp : moment (plantedSum h m) = moment (plantedSum k m)) : SameCuts C D := by
  have hx : residual h m = ∅ := by simp [residual,g.hm.maximal_univ g.hl g.he]
  have hy : residual k m = ∅ := by simp [residual,g.hn.maximal_univ g.hl g.flip.he]
  apply sameCuts_of_patch g.hm g.hn g.hl g.hu g.hs
  · simp [hx,hy,canopyPoly]
  · have he : forestSet h ∅ = ∅ := by ext;simp [mem_forestSet]
    have hf : forestSet k ∅ = ∅ := by ext;simp [mem_forestSet]
    simp [hx,hy,he,hf,unrootedPoly,uword,show labels (∅ : Set α) = ∅ by ext;simp]
  · rw [plantedSum,plantedSum,map_sum,map_sum] at hp
    simp only [mixedPlant,one_smul,Finset.sum_sub_distrib,Finset.sum_const,plantedPoly,hp,g.card]

theorem PeakPair.nonzero_den (g : PeakPair h k m H s) (hc : ¬SameCuts C D)
    (hi : i ∈ maximalArms h m) (hz : peakPoly h H i ≠ 0) : peakDen h m H i ≠ 0 := by
  obtain ⟨j,hj,he⟩ := g.exists_match hi
  have ht := g.evaluate (peakLinear_moment _ _ _) (peakLinear_moment _ _ _) hi hj he
  intro hd
  rw [hd,zero_mul] at ht
  exact hc (g.same_of_sum (sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_right
    (pow_ne_zero _ (neg_ne_zero.mpr hz)))))

theorem PeakPair.zero_den (g : PeakPair h k m H s) (hc : ¬SameCuts C D)
    (hi : i ∈ maximalArms h m) (hz : peakPoly h H i = 0) : peakDen h m H i = 0 := by
  obtain ⟨j,hj,he⟩ := g.exists_match hi
  have ht := g.evaluate (peakLinear_moment _ _ _) (peakLinear_moment _ _ _) hi hj he
  rw [hz,neg_zero,zero_pow (by have := g.three;omega),mul_zero] at ht
  refine (mul_eq_zero.mp ht).resolve_right fun hp => hc ?_
  apply sameCuts_of_common_arm g.hm g.hn g.hl g.hu (s := i.val.2) (t := j.val.2)
    (S := armSet h i) (T := armSet k j) _ _ (sub_eq_zero.mp hp)
  · rw [g.hm.slices_eq_arms g.hl]
    exact Finset.mem_filter.mpr ⟨i.property,(Finset.mem_filter.mp hi).2⟩
  · rw [g.hn.slices_eq_arms g.hl]
    exact Finset.mem_filter.mpr ⟨j.property,(Finset.mem_filter.mp hj).2⟩

theorem test_moment {T : Test m} {x : W} (hx : Pure m x) :
    (moment.comp T.op) x = score T x • (1 : B) := by
  have he : cat x (atom []) = x := by
    apply on_atoms (P := fun y => cat y (atom []) = y)
    · simp
    · intro y z hy hz;simp [hy,hz]
    · intro q y hy;simp [hy]
    · intro v;simp
  have ht := T.reads.apply_cat hx (atom [])
  rw [he] at ht
  rw [LinearMap.comp_apply,ht,map_smul,moment_atom,momentWord]
  rfl

theorem PeakPair.tests (g : PeakPair h k m H s) (hc : ¬SameCuts C D)
    (hi : i ∈ maximalArms h m) (hj : j ∈ maximalArms k m)
    (hz : peakPoly h H i ≠ 0) (he : peakPoly h H i = peakPoly k H j) :
    SameTest m (plantedHist C (armSet h i)) (plantedHist D (armSet k j)) := by
  intro T
  have ht := g.evaluate (peakLinear_test h H T) (peakLinear_test k H T) hi hj he
  have hx : Pure m (plantedHist C (armSet h i)) := by
    rw [← (Finset.mem_filter.mp hi).2];exact pure_plantedHist _ _
  have hy : Pure m (plantedHist D (armSet k j)) := by
    rw [← (Finset.mem_filter.mp hj).2];exact pure_plantedHist _ _
  rw [test_moment hx,test_moment hy,test_moment (pure_plantedSum h m),
    test_moment (pure_plantedSum k m),plantedSum_sameTest g.hm g.hn g.hl g.hu T,
    sub_self,zero_mul] at ht
  exact smul_left_injective ℚ (one_ne_zero : (1 : B) ≠ 0)
    (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (g.nonzero_den hc hi hz)))
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace EvansWord
open scoped Classical
variable {n d : ℕ}

theorem twist_score_word (T : Test n) (v : List ℕ) (hv : v.length = d) :
    ∃ L : Test (n+d), ∀ x, score L x = twist T.op (atom []) x v := by
  induction v generalizing n d with
  | nil =>
    subst d
    exact ⟨T,fun x => (twist_nil T.op x).symm⟩
  | cons a v ih =>
    subst d
    rw [List.length_cons,show n+(v.length+1) = n+1+v.length by omega]
    obtain ⟨L,hL⟩ := ih (bracket T (exactLetter a)) rfl
    refine ⟨L,fun x => ?_⟩
    rw [← strip_eval,strip_twist]
    exact hL x

theorem twist_score_sum (T : Test n) (E : Finset (List ℕ)) (he : ∀ v ∈ E,v.length = d)
    (L : Test (n+d)) :
    ∃ K : Test (n+d), ∀ x, score K x =
      ∑ v ∈ E, massWord v * twist T.op (atom []) x v := by
  induction E using Finset.induction_on with
  | empty => exact ⟨L.diff L 1,fun _ => by simp [score_diff]⟩
  | @insert v E hv ih =>
    obtain ⟨K,hK⟩ := ih (fun w hw => he w (Finset.mem_insert_of_mem hw))
    obtain ⟨M,hM⟩ := twist_score_word T v (he v (Finset.mem_insert_self _ _))
    refine ⟨K.diff M (-(massWord v)),fun x => ?_⟩
    rw [score_diff,hK,hM,Finset.sum_insert hv,neg_mul,sub_neg_eq_add,add_comm]

theorem twist_score_mass (T : Test n) (E : Finset W) (he : ∀ x ∈ E, Pure (n+d) x)
    (L : Test (n+d)) :
    ∃ K : Test (n+d), ∀ x ∈ E, score K x = mass (twist T.op (atom []) x) := by
  let F := E.biUnion (fun x => (twist T.op (atom []) x).support)
  have hf : ∀ v ∈ F,v.length = d := by
    intro v hv
    obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp hv
    exact T.reads.twist_pure (he x hx) v (Finsupp.mem_support_iff.mp hv)
  obtain ⟨K,hK⟩ := twist_score_sum T F hf L
  refine ⟨K,fun x hx => ?_⟩
  rw [hK]
  let y := twist T.op (atom []) x
  have hs : y.support ⊆ F := fun _ hv => Finset.mem_biUnion.mpr ⟨x,hx,hv⟩
  have hy : y = ∑ v ∈ F, y v • atom v := by
    ext v
    by_cases hv : v ∈ F
    · simp [atom,Finsupp.finsetSum_apply,Finsupp.single_apply,hv]
    · have hz := Finsupp.notMem_support_iff.mp (mt (@hs v) hv)
      simp [atom,Finsupp.finsetSum_apply,Finsupp.single_apply,hv,hz]
  change _ = mass y
  rw [hy,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul,mass_atom,smul_eq_mul,mul_comm]
end EvansWord

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m H : ℕ} {s : ℚ} {i : ↥(arms h)}

theorem peak_mass_zero (h : ValidCuts o C) (i : ↥(arms h)) (H : ℕ) :
    peakPoly h H i = 0 ↔ mass (peakWord h H i) = 0 := by
  constructor
  · intro he
    have hx := moment_one (peakWord h H i)
    rw [← peakPoly,he,eval_zero] at hx
    exact Polynomial.C_injective (hx.symm.trans (map_zero _).symm)
  intro hz
  rw [peakWord,mass_peak,Nat.cast_eq_zero,Finset.card_eq_zero] at hz
  rw [peakPoly,peakWord,← sideFamily_hist h,strip_hist,Finset.sum_eq_zero,map_zero]
  intro x hx
  rw [cost_empty,Nat.sub_zero,arm_single (mem_labels.mp hx),if_neg]
  intro he
  have ht : x ∈ (labels (armSet h i)).filter (fun x => centerSpan h {x} = H) := Finset.mem_filter.mpr ⟨hx,he⟩
  rw [hz] at ht
  exact Finset.notMem_empty _ ht

noncomputable def peakGroup (h : ValidCuts o C) (m H : ℕ) :=
  (maximalArms h m).filter fun i => peakPoly h H i ≠ 0

theorem peak_selects (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (L : Test m) (hs : ∀ i ∈ maximalArms h m,
      score L (plantedHist C (armSet h i)) = mass (peakWord h H i)) :
    Selects h m (EvansWord.terminal L) (peakGroup h m H) (armScore h L) := by
  constructor
  · have hx := (hm.selection hl L).trim (fun i => peakPoly h H i ≠ 0)
      fun i hi hn => (hs i hi).trans ((peak_mass_zero h i H).mp (not_not.mp hn))
    unfold armScore
    convert! hx using 1
    ext i;simp [peakGroup]
  · intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
    rw [armScore,hs i hi]
    exact lt_of_le_of_ne (by rw [peakWord,mass_peak];positivity)
      (Ne.symm (mt (peak_mass_zero h i H).mpr hn))

theorem PeakPair.selects (g : PeakPair h k m H s) :
    ∃ L : Test m, Selects h m (EvansWord.terminal L) (peakGroup h m H) (armScore h L) ∧
      Selects k m (EvansWord.terminal L) (peakGroup k m H) (armScore k L) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.hm.positive.ne'
  let A := (maximalArms h (m+1)).image (fun i => plantedHist C (armSet h i))
  let B' := (maximalArms k (m+1)).image (fun i => plantedHist D (armSet k i))
  have hx : ∀ x ∈ A ∪ B', Pure (1+m) x := by
    intro x hx
    rw [add_comm]
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      rw [← (Finset.mem_filter.mp hi).2];exact pure_plantedHist _ _
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      rw [← (Finset.mem_filter.mp hi).2];exact pure_plantedHist _ _
  have he : ∃ L : Test (1+m), ∀ x ∈ A ∪ B', score L x =
      mass (twist (exactLetter H).op (atom []) x) :=
    twist_score_mass (exactLetter H) _ hx (by rw [add_comm];exact stemTest m)
  rw [add_comm] at he
  obtain ⟨L,hL⟩ := he
  refine ⟨L,peak_selects g.hm g.hl L ?_,peak_selects g.hn g.hl L ?_⟩
  · intro i hi
    rw [hL _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)),g.hh.bound.twist_arm hi]
    rfl
  · intro i hi
    rw [hL _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)),g.hk.bound.twist_arm hi]
    rfl

theorem PeakPair.group_card (g : PeakPair h k m H s) :
    (peakGroup h m H).card = (peakGroup k m H).card := by
  have ht := congrArg (fun M : Multiset B => (M.filter (· ≠ 0)).card) g.multiset_eq
  simp only [Multiset.filter_map,Multiset.card_map] at ht
  exact ht

theorem PeakPair.nonzero (g : PeakPair h k m H s) (hc : ¬SameCuts C D)
    (hi : i ∈ maximalArms h m) : peakPoly h H i ≠ 0 := by
  intro hz
  have ht := g.zero_den hc hi hz
  rw [peakDen,Finset.prod_eq_zero_iff] at ht
  obtain ⟨j,hj,hjz⟩ := ht
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  rw [hz,neg_zero,add_zero] at hjz
  obtain ⟨L,hx,hy⟩ := g.selects
  apply hc
  apply sameCuts_of_selection g.hm g.hn g.hl g.hu hx hy _ g.group_card
  · have hs : peakGroup h m H ⊆ maximalArms h m := Finset.filter_subset .. 
    have ht : ({i,j} : Finset ↥(arms h)) ⊆ (maximalArms h m) \ peakGroup h m H := by
      simp [Finset.insert_subset_iff,hi,hj,peakGroup,hz,hjz]
    have hr := Finset.card_le_card ht
    rw [Finset.card_pair hne.symm,Finset.card_sdiff_of_subset hs] at hr
    rw [← g.he]
    exact Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨l,hl,ht⟩ := g.hh.witness
    exact ⟨l,Finset.mem_filter.mpr ⟨hl,mt (peak_mass_zero h l H).mp ht.ne'⟩⟩
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Products formed from the surviving arms -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m H n p : ℕ} {s : ℚ} {I : Finset ↥(arms h)}

theorem CommonStem.read_all (hs : CommonStem h m s)
    (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (hi : I ⊆ maximalArms h m) (he : m+n = (canopy h I).card) (hn : m ≤ n) :
    EvansWord.terminal (stemTest (n-1)) (uword C (canopy h I)) =
      ((n.factorial : ℚ) * (if m = n then 2*s else s)) • ∑ i ∈ I,armLaw h i := by
  rcases hn.eq_or_lt with rfl|hn
  · have hI : I.card = 2 := Nat.eq_of_mul_eq_mul_right hm.positive
      (by rw [← canopy_max_card hi,← he,two_mul])
    have ht : m+m = (forestSet h I).ncard := by rw [canopy_card] at he;exact he
    have hx := hm.final_pair hl (I := I) (by rw [← he,two_mul]) (by rw [bigArms_all hi,hI])
    have hu : traces h m (forestSet h I) = (2*s) • ∑ i ∈ I,armLaw h i := by
      ext v
      have hv := hx (Finsupp.lapply v)
      rw [bigArms_all hi,Finset.sum_congr (s₂ := I) rfl (fun i hi' => hs i (hi hi')),
        Finset.sum_const,hI,two_smul,← two_mul,← map_sum] at hv
      rw [Finsupp.smul_apply,smul_eq_mul]
      exact hv
    rw [canopy,terminal_traces h hm.positive hm.positive ht,hu,if_pos rfl,← mul_smul]
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_le _ |>.trans_lt hn).ne'
    rw [Nat.succ_sub_one,hm.complement_stem hl hn he,bigArms_all hi,if_neg hn.ne,
      mul_smul,Finset.smul_sum (s := I) (r := s)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hii
    rw [hs i (hi hii)]

noncomputable def crop {ι R : Type} [CommRing R] (a : ι → R) (E : Finset ι) :=
  (∏ i ∈ E, (a i + 1)) - 1 - ∑ i ∈ E,a i

theorem crop_eq (h : ValidCuts o C) (hn : NoBalanced C) (I : Finset ↥(arms h)) :
    crop (excess h) I = moment (uword C (canopy h I)) - 1 -
      (moment (∑ i ∈ I, armLaw h i) - I.card • (1 : B)) := by
  have ht := forest_correction h hn I
  rw [Finset.sum_sub_distrib] at ht
  simp only [crop,excess,sub_add_cancel,Finset.sum_sub_distrib,Finset.sum_const,map_sum,
    armLaw,canopy]
  unfold unrootedPoly at ht
  linear_combination ht

theorem crop_sparse {ι : Type} (a : ι → B) (E : Finset ι) (hc : E.card ≤ 1) :
    crop a E = 0 := by
  rcases hc.eq_or_lt with hc|hc
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    simp [crop]
  rw [Finset.card_eq_zero.mp (by omega : E.card = 0)]
  simp [crop]

noncomputable def mixedCrop {ι R : Type} [DecidableEq ι] [CommRing R] [Algebra ℚ R] (E : Finset ι) (a : ι → R)
    (z : ι → ℚ) (p : ℕ) :=
  ∑ J ∈ E.powersetCard p,(∏ j ∈ J,z j) • crop a (E \ J)

noncomputable def armMix (h : ValidCuts o C) (m : ℕ) (z : ↥(arms h) → ℚ) (p : ℕ) :=
  ∑ J ∈ (maximalArms h m).powersetCard p,(∏ j ∈ J,z j) • ∑ i ∈ maximalArms h m \ J,armLaw h i

theorem CommonStem.read_mix (hs : CommonStem h m s) (hm : LargestSmall h m)
    (hl : 2*m < Fintype.card α) (he : (maximalArms h m).card*m = Fintype.card α)
    (z : ↥(arms h) → ℚ) (hp : (p+1)*m+n = Fintype.card α) (hn : m ≤ n) :
    EvansWord.terminal (stemTest (n-1)) (mixture h (maximalArms h m) z p) =
      ((n.factorial : ℚ) * (if m = n then 2*s else s)) • armMix h m z p := by
  rw [mixture,map_sum,armMix,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro J hj
  obtain ⟨hs',hc⟩ := Finset.mem_powersetCard.mp hj
  have hi : Jᶜ ⊆ maximalArms h m := by rw [hm.maximal_univ hl he];exact Finset.subset_univ _
  have hh := forestSet_sdiff_card (I := Finset.univ) (m := m) hs'
  rw [forestSet_univ h (hm.noBalanced hl),Set.ncard_univ,Nat.card_eq_fintype_card,hc,
    ← Finset.compl_eq_univ_sdiff] at hh
  rw [Nat.add_mul,one_mul] at hp
  rw [map_smul,hs.read_all hm hl hi (by rw [canopy_card];omega) hn,
    hm.maximal_univ hl he,← Finset.compl_eq_univ_sdiff,smul_comm]


theorem crop_arith {R : Type} [AddCommGroup R] (x y z w : R) :
    x-y-(z-w) = x-z+(w-y) := by abel

theorem mixedCrop_aux {ι M : Type} [AddCommGroup M] [Module ℚ M] (L : W →ₗ[ℚ] M)
    (E : Finset ι) (z : ι → ℚ) (f : ι → M) (x y : ι → W) (b : M)
    (he : ∀ i ∈ E,f i = L (x i) - L (y i) + b) :
    ∑ i ∈ E,z i • f i = L (∑ i ∈ E,z i • x i) - L (∑ i ∈ E,z i • y i) + (∑ i ∈ E,z i) • b := by
  rw [map_sum,map_sum,Finset.sum_smul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i hi,smul_add,smul_sub,map_smul,map_smul]

theorem mixedCrop_eq (hm : LargestSmall h m) (hl : 2*m < Fintype.card α)
    (he : (maximalArms h m).card*m = Fintype.card α) (z : ↥(arms h) → ℚ) (p : ℕ) :
    mixedCrop (maximalArms h m) (excess h) z p =
      moment (mixture h (maximalArms h m) z p) - moment (armMix h m z p) +
        esp (maximalArms h m) z p • ((((maximalArms h m).card-p) • (1 : B))-1) := by
  unfold mixedCrop mixture armMix esp
  apply mixedCrop_aux
  intro J hj
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hj
  have ht : maximalArms h m \ J = Jᶜ := by rw [hm.maximal_univ hl he,Finset.compl_eq_univ_sdiff]
  rw [crop_eq h (hm.noBalanced hl),Finset.card_sdiff_of_subset hs,hc,ht]
  exact crop_arith _ _ _ _

theorem mixedCrop_zero {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → B) (z : ι → ℚ)
    (hp : E.card < p+2) : mixedCrop E a z p = 0 := by
  apply Finset.sum_eq_zero
  intro J hj
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hj
  rw [crop_sparse _ _ (by rw [Finset.card_sdiff_of_subset hs,hc];omega),smul_zero]

theorem PeakPair.crop (g : PeakPair h k m H s) (L : Test m) (p : ℕ) :
    mixedCrop (maximalArms h m) (excess h) (armScore h L) p =
    mixedCrop (maximalArms k m) (excess k) (armScore k L) p := by
  rcases lt_or_ge (maximalArms h m).card (p+2) with hp|hp
  · rw [mixedCrop_zero _ _ _ hp,mixedCrop_zero _ _ _ (by rwa [← g.card])]
  have ht := Nat.mul_le_mul_right m hp
  rw [g.he,show p+2=p+1+1 by omega,Nat.add_mul (p+1),one_mul] at ht
  have hm := g.hm.positive
  have hq : (p+1)*m < Fintype.card α := by omega
  let n := Fintype.card α - (p+1)*m
  have hn : m ≤ n := by unfold n;omega
  have hv : (p+1)*m+n = Fintype.card α := by unfold n;omega
  have hw := test_mixture_eq g.hm g.hn g.hl g.hu hq L
  have ha := g.hs.read_mix g.hm g.hl g.he (armScore h L) hv hn
  rw [hw,g.flip.hs.read_mix g.hn g.hl g.flip.he _ hv hn] at ha
  obtain ⟨i,hi⟩ := g.hm.maximal_nonempty g.hl
  have hpos : 0 < s := (g.hs i hi) ▸ armStem_pos h i
  have hz : ((n.factorial : ℚ) * (if m = n then 2*s else s)) ≠ 0 := by split <;> positivity
  have he := smul_right_injective W hz ha.symm
  rw [mixedCrop_eq g.hm g.hl g.he,mixedCrop_eq g.hn g.hl g.flip.he,hw,he,
    test_esp_eq g.hm g.hn g.hl g.hu hq L,g.card]

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree
open scoped Classical
variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem crop_expand {R : Type} [CommRing R] (a : ι → R) (E : Finset ι) :
    crop a E = ∑ J ∈ E.powerset, if 2 ≤ J.card then ∏ i ∈ J,a i else 0 := by
  rcases E.eq_empty_or_nonempty with rfl|he
  · simp [crop]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr he).ne'
  rw [crop,Finset.prod_add_one,Finset.sum_powerset,Finset.sum_powerset,hn,
    Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ',Finset.sum_range_succ']
  have hp (p : ℕ) :
      ∑ J ∈ E.powersetCard p, (if 2 ≤ J.card then ∏ i ∈ J,a i else 0) =
        if 2 ≤ p then peakEsp E a p else 0 := by
    rw [peakEsp,Finset.ite_sum_zero]
    apply Finset.sum_congr rfl
    intro J hj
    rw [(Finset.mem_powersetCard.mp hj).2]
  simp_rw [hp]
  simp [peakEsp,Finset.powersetCard_one]

theorem sum_powerset_disjoint {R : Type} [AddCommMonoid R] (E : Finset ι)
    (f : Finset ι → Finset ι → R) :
    ∑ J ∈ E.powerset,∑ K ∈ (E \ J).powerset,f J K =
    ∑ K ∈ E.powerset,∑ J ∈ (E \ K).powerset,f J K := by
  apply Finset.sum_comm'
  intro J K
  simp only [Finset.mem_powerset,Finset.subset_iff,Finset.mem_sdiff]
  grind

theorem sum_flip_sdiff {R : Type} [AddCommMonoid R] (E : Finset ι) (f : Finset ι → R) :
    ∑ J ∈ E.powerset,f J = ∑ K ∈ E.powerset,f (E \ K) := by
  have hs (J : Finset ι) (_ : J ∈ E.powerset) : E \ J ∈ E.powerset :=
    Finset.mem_powerset.mpr Finset.sdiff_subset
  have hh (J : Finset ι) (hj : J ∈ E.powerset) : E \ (E \ J) = J := by
    ext i
    have : i ∈ J → i ∈ E := fun hi => (Finset.mem_powerset.mp hj) hi
    simp only [Finset.mem_sdiff]
    tauto
  refine Finset.sum_nbij' (fun J => E \ J) (fun J => E \ J) hs hs hh hh ?_
  intro J hj
  rw [hh _ hj]

noncomputable def splitCoeff {R : Type} [CommRing R] (E : Finset ι) (a z : ι → R) (p : ℕ) : R :=
  ∑ J ∈ E.powersetCard p, (∏ i ∈ J,z i) * ∏ i ∈ E \ J,a i

theorem crop_collect {R : Type} [CommRing R] [Algebra ℚ R] (E : Finset ι) (a : ι → R) (z : ι → ℚ) :
    ∑ p ∈ Finset.range (E.card+1),mixedCrop E a z p =
      ∑ p ∈ Finset.range (E.card+1), if p+2 ≤ E.card then
        splitCoeff E a (fun i => algebraMap ℚ R (z i + 1)) p else 0 := by
  unfold mixedCrop
  rw [← Finset.sum_powerset]
  simp only [crop_expand,Finset.smul_sum]
  rw [sum_powerset_disjoint E (fun J K => (∏ j ∈ J,z j) •
    (if 2 ≤ K.card then ∏ i ∈ K,a i else (0 : R))),sum_flip_sdiff,Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro p hp
  rw [splitCoeff,Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro J hj
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hj
  have he : E \ (E \ J) = J := by
    ext i
    have : i ∈ J → i ∈ E := fun hi => hs hi
    simp only [Finset.mem_sdiff]
    tauto
  rw [he,← Finset.sum_smul,← Finset.prod_add_one,Algebra.smul_def,map_prod,
    Finset.card_sdiff_of_subset hs,hc]
  split_ifs <;> first | rfl | omega | simp

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {ι R : Type} [DecidableEq ι] [CommRing R]

theorem splitCoeff_congr {E : Finset ι} (a : ι → R) {z w : ι → R}
    (h : ∀ i ∈ E,z i = w i) (p : ℕ) : splitCoeff E a z p = splitCoeff E a w p := by
  apply Finset.sum_congr rfl
  intro J hj
  rw [Finset.prod_congr rfl (show ∀ i ∈ J,z i = w i from
    fun i hi => h i ((Finset.mem_powersetCard.mp hj).1 hi))]

theorem splitCoeff_scale (E : Finset ι) (a z : ι → R) (t : R) (p : ℕ) :
    splitCoeff E a (fun i => t*z i) p = splitCoeff E a z p * t^p := by
  rw [splitCoeff,splitCoeff,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J hj
  rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hj).2]
  ring

theorem splitCoeff_extract [IsDomain R] [Algebra ℚ R] (f g : ℕ → R) (n : ℕ)
    (he : ∀ x : ℚ, ∑ p ∈ Finset.range (n+1), f p * (algebraMap ℚ R x)^p =
      ∑ p ∈ Finset.range (n+1), g p * (algebraMap ℚ R x)^p)
    {p : ℕ} (hp : p ≤ n) : f p = g p := by
  let Q := fun h : ℕ → R => ∑ i ∈ Finset.range (n+1), Polynomial.C (h i) * X^i
  have hc (h : ℕ → R) : (Q h).coeff p = h p := by
    simp [Q,Finset.mem_range.mpr (Nat.lt_succ_of_le hp)]
  have ht : Q f = Q g := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (algebraMap ℚ R).injective).mono
    rintro _ ⟨x,rfl⟩
    simp only [Set.mem_ofPred_eq,Q,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    exact he x
  rw [← hc f,ht,hc]

variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m H p : ℕ} {s : ℚ}

noncomputable def mark (h : ValidCuts o C) (L : Test m) (i : ↥(arms h)) : B :=
  algebraMap ℚ B (armScore h L i)

noncomputable def offsetTest (L : Test (m+1)) (s t : ℚ) :=
  (L.diff L (1-t)).diff (stemTest m) (s * (↑(m+1).factorial : ℚ))⁻¹

theorem CommonStem.offset (hs : CommonStem h (m+1) s) (L : Test (m+1)) (t : ℚ)
    {i : ↥(arms h)} (hi : i ∈ maximalArms h (m+1)) :
    armScore h (offsetTest L s t) i = t * armScore h L i - 1 := by
  have hz := armStem_pos h i
  rw [hs i hi] at hz
  have ht : score (stemTest m) (plantedHist C (armSet h i)) = s * (↑(m+1).factorial : ℚ) := by
    rw [← hs i hi]
    exact h.stem_score (mem_arms.mp i.property).1 (Finset.mem_filter.mp hi).2
  rw [armScore,offsetTest,score_diff,score_diff,ht,inv_mul_cancel₀ (by positivity),armScore]
  ring

theorem CommonStem.collect (hs : CommonStem h (m+1) s) (L : Test (m+1)) (t : ℚ) :
    ∑ p ∈ Finset.range ((maximalArms h (m+1)).card+1),
      mixedCrop (maximalArms h (m+1)) (excess h) (armScore h (offsetTest L s t)) p =
    ∑ p ∈ Finset.range ((maximalArms h (m+1)).card+1),
      (if p+2 ≤ (maximalArms h (m+1)).card then
        splitCoeff (maximalArms h (m+1)) (excess h) (mark h L) p else 0) * (algebraMap ℚ B t)^p := by
  rw [crop_collect]
  apply Finset.sum_congr rfl
  intro p _
  split <;> [skip;exact (zero_mul _).symm]
  rw [← splitCoeff_scale]
  apply splitCoeff_congr
  intro i hi
  rw [hs.offset L t hi,sub_add_cancel,map_mul]
  rfl

theorem PeakPair.split (g : PeakPair h k m H s) (L : Test m) (hp : p+2 ≤ (maximalArms h m).card) :
    splitCoeff (maximalArms h m) (excess h) (mark h L) p =
    splitCoeff (maximalArms k m) (excess k) (mark k L) p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.hm.positive.ne'
  have hc := g.card
  have ht := splitCoeff_extract (R := B)
    (fun q => if q+2 ≤ (maximalArms h (m+1)).card then
      splitCoeff (maximalArms h (m+1)) (excess h) (mark h L) q else 0)
    (fun q => if q+2 ≤ (maximalArms k (m+1)).card then
      splitCoeff (maximalArms k (m+1)) (excess k) (mark k L) q else 0)
    (maximalArms h (m+1)).card (fun t => by
      rw [← g.hs.collect L t,hc,← g.flip.hs.collect L t]
      exact Finset.sum_congr rfl fun q _ => g.crop _ q)
    (show p ≤ (maximalArms h (m+1)).card from Nat.le_trans (Nat.le_add_right p 2) hp)
  rw [if_pos hp,if_pos (hp.trans_eq hc)] at ht
  exact ht
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m H : ℕ} {s : ℚ} {i : ↥(arms h)}

omit [Fintype α] [DecidableEq α] in
theorem subsetPoly_high (S : Finset α) (f : Finset α → ℕ) :
    (subsetPoly S f).coeff S.card = (1-X : K)^(f S) := by
  have hd (n : ℕ) : ((X-1 : B)^n).natDegree = n := by
    rw [natDegree_pow,show (X-1 : B).natDegree = 1 by simpa using natDegree_X_sub_C (R := K) 1,mul_one]
  rw [subsetPoly,finsetSum_coeff,Finset.sum_eq_single_of_mem S
    (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · have hm : Monic ((X-1 : B)^S.card) := by simpa using (monic_X_sub_C (1 : K)).pow S.card
    have ht := hm.coeff_natDegree
    rw [hd] at ht
    rw [pointTerm,coeff_C_mul,ht,mul_one]
  · intro T ht hn
    rw [pointTerm,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by
      rw [hd]
      exact Finset.card_lt_card ⟨Finset.mem_powerset.mp ht,fun hs =>
        hn (Finset.Subset.antisymm (Finset.mem_powerset.mp ht) hs)⟩),mul_zero]

theorem excess_degree (hi : i ∈ maximalArms h m) : (excess h i).natDegree = m := by
  obtain ⟨t,ht,hc⟩ := armPlant_poly h i
  rw [excess,ht,natDegree_sub_eq_left_of_natDegree_lt
    (by rw [natDegree_one,t.degree_eq];exact t.size_pos),t.degree_eq,hc,(Finset.mem_filter.mp hi).2]

theorem excess_high (hi : i ∈ maximalArms h m) :
    (excess h i).leadingCoeff = (1-X : K)^(armLength h i) := by
  have hm : 0 < m := by
    rw [← (Finset.mem_filter.mp hi).2]
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      (h.all_nonempty (S := armSet h i) (s := i.val.2) (mem_arms.mp i.property).1)
  rw [leadingCoeff,excess_degree hi,excess,coeff_sub,coeff_eq_zero_of_natDegree_lt
    (show (1 : B).natDegree < m by rwa [natDegree_one]),sub_zero,plantedPoly_eq h,
    ← (Finset.mem_filter.mp hi).2,← labels_card,subsetPoly_high,coe_labels]
  rfl

theorem excess_nonzero (hi : i ∈ maximalArms h m) : excess h i ≠ 0 := by
  intro he
  have ht := excess_high hi
  rw [he,leadingCoeff_zero] at ht
  have hne : (1-X : K) ≠ 0 := by intro hz; have := congrArg (evalRingHom (0 : ℚ)) hz; simp at this
  exact (pow_ne_zero _ hne) ht.symm

theorem spec_prime_nonunit {f : B} (hf : 0 < f.natDegree)
    (hi : i ∈ maximalArms h m) (hd : f ∣ excess h i) : ¬IsUnit (specZero f) := by
  obtain ⟨g,hg⟩ := hd
  have ht := excess_high hi
  rw [hg,leadingCoeff_mul] at ht
  have hp : evalRingHom (0 : ℚ) f.leadingCoeff ≠ 0 := by
    intro hz
    have hu := congrArg (evalRingHom (0 : ℚ)) ht
    rw [map_mul,hz,zero_mul] at hu
    simp at hu
  have hq : (specZero f).natDegree = f.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ hp
  intro hu
  obtain ⟨x,_,hx⟩ := Polynomial.isUnit_iff.mp hu
  rw [← hx,natDegree_C] at hq
  omega

theorem excess_sq (hi : i ∈ maximalArms h m) {f : B} (hf : 0 < f.natDegree) :
    ¬ f*f ∣ excess h i := by
  intro hd
  have hu := spec_prime_nonunit hf hi ((dvd_mul_right f f).trans hd)
  have hm : 0 < m := by
    rw [← (Finset.mem_filter.mp hi).2]
    exact (Set.ncard_pos (Set.toFinite _)).mpr
      (h.all_nonempty (S := armSet h i) (s := i.val.2) (mem_arms.mp i.property).1)
  have hs := (separable_X_pow_sub_C (1 : ℚ) (n := m) (by positivity) one_ne_zero).squarefree
  have hx := map_dvd specZero hd
  rw [map_mul,excess_spec hi] at hx
  rw [map_one] at hs
  exact hu (hs _ hx)
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Identifying the individual factors in the uniform-stem case -/

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open scoped Classical
variable {ι κ R : Type} [DecidableEq ι] [DecidableEq κ] [CommRing R] [IsDomain R]
  {E : Finset ι} {F : Finset κ} {a z : ι → R} {b w : κ → R} {f : R}

noncomputable def incident (E : Finset ι) (a : ι → R) (f : R) :=
  E.filter fun i => f ∣ a i

omit [DecidableEq ι] in
theorem incident_fact (hf : Prime f) (hs : ∀ i ∈ E, ¬f*f ∣ a i) :
    ∃ q, (∏ i ∈ E,a i) = f^(incident E a f).card * q ∧ ¬f ∣ q := by
  have hd : ∀ i ∈ incident E a f, ∃ q,a i = f*q := fun i hi => (Finset.mem_filter.mp hi).2
  choose! c hc using hd
  let N := E.filter fun i => ¬f ∣ a i
  refine ⟨(∏ i ∈ incident E a f,c i) * (∏ i ∈ N,a i),?_,?_⟩
  · unfold incident at hc ⊢
    rw [← Finset.prod_filter_mul_prod_filter_not E (fun i => f ∣ a i) a,
      Finset.prod_congr rfl hc,Finset.prod_mul_distrib,
      Finset.prod_const,mul_assoc]
  · intro hh
    rcases hf.dvd_or_dvd hh with hh|hh
    · obtain ⟨i,hi,hd⟩ := (hf.dvd_finsetProd_iff c).mp hh
      apply hs i (Finset.mem_filter.mp hi).1
      rw [hc i hi]
      exact mul_dvd_mul dvd_rfl hd
    · obtain ⟨i,hi,hd⟩ := (hf.dvd_finsetProd_iff a).mp hh
      exact (Finset.mem_filter.mp hi).2 hd

omit [DecidableEq ι] [DecidableEq κ] in
theorem incident_count_le (hf : Prime f)
    (hs : ∀ i ∈ E, ¬f*f ∣ a i) (ht : ∀ j ∈ F, ¬f*f ∣ b j)
    (he : ∏ i ∈ E,a i = ∏ j ∈ F,b j) :
    (incident F b f).card ≤ (incident E a f).card := by
  obtain ⟨q,hq,hqn⟩ := incident_fact hf hs
  obtain ⟨r,hr,_⟩ := incident_fact hf ht
  rw [hq,hr] at he
  by_contra! hh
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hh
  rw [hd,pow_add,pow_succ,mul_assoc,mul_assoc] at he
  exact hqn ⟨f^d*r,mul_left_cancel₀ (pow_ne_zero _ hf.ne_zero) he⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem incident_count (hf : Prime f)
    (hs : ∀ i ∈ E, ¬f*f ∣ a i) (ht : ∀ j ∈ F, ¬f*f ∣ b j)
    (he : ∏ i ∈ E,a i = ∏ j ∈ F,b j) :
    (incident E a f).card = (incident F b f).card :=
  le_antisymm (incident_count_le hf ht hs he.symm) (incident_count_le hf hs ht he)

omit [IsDomain R] in
theorem incident_dvd (hf : Prime f) (z : ι → R) :
    f ∣ splitCoeff E a z (incident E a f).card ↔ ∃ i ∈ incident E a f, f ∣ z i := by
  let I := incident E a f
  let A := fun J : Finset ι => (∏ i ∈ J,z i) * ∏ i ∈ E \ J,a i
  have hi : I ∈ E.powersetCard I.card := Finset.mem_powersetCard.mpr ⟨Finset.filter_subset ..,rfl⟩
  have hd : f ∣ ∑ J ∈ (E.powersetCard I.card).erase I,A J := by
    apply Finset.dvd_sum
    intro J hj
    obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨_,hc⟩ := Finset.mem_powersetCard.mp hj
    have hn' : ¬ I ⊆ J := fun h => hn (Finset.eq_of_subset_of_card_le h hc.le).symm
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hn'
    obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hi
    exact dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem a
      (Finset.mem_sdiff.mpr ⟨hi,hn⟩))) _
  have hn : ¬ f ∣ ∏ i ∈ E \ I,a i := by
    intro hh
    obtain ⟨i,hi,hf⟩ := (hf.dvd_finsetProd_iff a).mp hh
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    exact hn (Finset.mem_filter.mpr ⟨hi,hf⟩)
  change f ∣ ∑ J ∈ E.powersetCard I.card,A J ↔ _
  rw [← Finset.sum_erase_add _ A hi,dvd_add_right hd]
  exact ⟨fun h => (hf.dvd_finsetProd_iff z).mp ((hf.dvd_or_dvd h).resolve_right hn),
    fun h => dvd_mul_of_dvd_left ((hf.dvd_finsetProd_iff z).mpr h) _⟩
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open scoped Classical
variable {ι κ R S : Type} [DecidableEq ι] [DecidableEq κ] [CommRing R] [IsDomain R]
  [CommRing S] [IsDomain S] {E : Finset ι} {F : Finset κ} {a z : ι → R} {b w : κ → R}
  {f : R} {i : ι} {j : κ} {n : ℕ}

omit [IsDomain R] in
theorem splitCoeff_one (E : Finset ι) (a z : ι → R) :
    splitCoeff E a z 1 = ∑ i ∈ E,z i * ∏ j ∈ E.erase i,a j := by
  simp [splitCoeff,Finset.powersetCard_one,Finset.sdiff_singleton_eq_erase]

omit [DecidableEq ι] [IsDomain R] in
theorem factor_prod (E : Finset ι) {c : ι → R} (ha : ∀ i ∈ E,a i = f*c i) :
    ∏ i ∈ E,a i = f^E.card * ∏ i ∈ E,c i := by
  rw [Finset.prod_congr rfl ha,Finset.prod_mul_distrib,Finset.prod_const]

omit [IsDomain R] [IsDomain S] in
theorem exceptional_factor (hi : i ∈ E) (hc : E.card = n+2) (z : ι → R)
    {c : ι → R} (ha : ∀ l ∈ E.erase i, a l = f*c l)
    (φ : R →+* S) {u : S} (hu : ∀ l ∈ E.erase i, φ (c l) = u) :
    ∃ U V, (∏ l ∈ E,a l) = f^(n+1) * (a i*U) ∧
      splitCoeff E a z 1 = f^n * (z i*f*U + a i*V) ∧
      φ U = u^(n+1) ∧ φ V = (∑ l ∈ E.erase i, φ (z l)) * u^n := by
  have hn : (E.erase i).card = n+1 := by rw [Finset.card_erase_of_mem hi,hc];rfl
  refine ⟨∏ l ∈ E.erase i,c l, ∑ l ∈ E.erase i,z l * ∏ r ∈ (E.erase i).erase l,c r,
    ?_,?_,?_,?_⟩
  · rw [← Finset.mul_prod_erase _ _ hi,factor_prod _ ha,hn]
    ring
  · rw [splitCoeff_one,← Finset.add_sum_erase _ _ hi,factor_prod _ ha,hn,pow_succ,
      mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · ring
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1.symm,hi⟩
    rw [← Finset.mul_prod_erase (E.erase l) _ hl',Finset.erase_right_comm,
      factor_prod _ (fun r hr => ha r (Finset.mem_erase.mp hr).2),
      Finset.card_erase_of_mem hl,hn,Nat.add_sub_cancel]
    ring
  · rw [map_prod,Finset.prod_congr rfl hu,Finset.prod_const,hn]
  · rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    rw [map_mul,map_prod,Finset.prod_congr (s₂ := (E.erase i).erase l) rfl
      (fun r hr => hu r (Finset.mem_erase.mp hr).2),Finset.prod_const,
      Finset.card_erase_of_mem hl,hn,Nat.add_sub_cancel]

omit [IsDomain S] [IsDomain R] in
theorem exceptional_root [DecompositionMonoid S] (φ : R →+* S) {Q u : S} (hx : φ f * u = Q) (hQ : Squarefree Q)
    (hf : ¬IsUnit (φ f)) {A : S} (hd : φ f ∣ A*u^n) :
    ¬IsUnit A := by
  have hr : IsRelPrime (φ f) u := by
    intro d h₁ h₂
    apply hQ d
    rw [← hx]
    exact mul_dvd_mul h₁ h₂
  have ht := hr.pow_right.dvd_of_dvd_mul_right hd
  exact fun h => hf (isUnit_of_dvd_unit ht h)

theorem exceptional_compare {A B U V T W x y : R} (hf : Prime f) (ha : ¬f ∣ A)
    (he : f^(n+1)*(A*U) = f^(n+1)*(B*T))
    (hs : f^n*(x*f*U+A*V) = f^n*(y*f*T+B*W)) :
    f ∣ V*T - W*U := by
  have hp := mul_left_cancel₀ (pow_ne_zero _ hf.ne_zero) he
  have hq := mul_left_cancel₀ (pow_ne_zero _ hf.ne_zero) hs
  refine (hf.dvd_or_dvd (show f ∣ A*(V*T-W*U) from ?_)).resolve_left ha
  refine ⟨(y*T-x*U)*T,?_⟩
  linear_combination T*hq - W*hp


theorem exceptional_eq [Algebra ℚ R] [DecompositionMonoid S]
    (φ : R →+* S) {Q : S} (hQ : Squarefree Q)
    (hf : Prime f) (hu : ¬IsUnit (φ f)) (hf0 : φ f ≠ 0)
    (hi : i ∈ E) (hj : j ∈ F) (ha : ¬f ∣ a i)
    (hc : E.card = n+2) (hd : F.card = n+2)
    (hx : ∀ l ∈ E.erase i, f ∣ a l) (hy : ∀ l ∈ F.erase j,f ∣ b l)
    (ht : ∀ l ∈ E, φ (a l) = Q) (hv : ∀ l ∈ F, φ (b l) = Q)
    (z : ι → ℚ) (w : κ → ℚ)
    (he : ∏ l ∈ E,a l = ∏ l ∈ F,b l)
    (hs : splitCoeff E a (fun l => algebraMap ℚ R (z l)) 1 =
      splitCoeff F b (fun l => algebraMap ℚ R (w l)) 1) :
    ∑ l ∈ E.erase i,z l = ∑ l ∈ F.erase j,w l := by
  have hcx : ∀ l ∈ E.erase i, ∃ u,a l = f*u := hx
  have hcy : ∀ l ∈ F.erase j, ∃ u,b l = f*u := hy
  choose! c hc' using hcx
  choose! d hd' using hcy
  obtain ⟨l,hl⟩ := Finset.card_pos.mp (show 0 < (E.erase i).card by
    rw [Finset.card_erase_of_mem hi,hc];omega)
  let u := φ (c l)
  have hq : φ f*u = Q := by
    unfold u
    rw [← map_mul,← hc' l hl,ht _ (Finset.mem_erase.mp hl).2]
  have h₁ (x) (h : x ∈ E.erase i) : φ (c x) = u := by
    apply mul_left_cancel₀ hf0
    rw [hq,← map_mul,← hc' x h,ht _ (Finset.mem_erase.mp h).2]
  have h₂ (x) (h : x ∈ F.erase j) : φ (d x) = u := by
    apply mul_left_cancel₀ hf0
    rw [hq,← map_mul,← hd' x h,hv _ (Finset.mem_erase.mp h).2]
  obtain ⟨U,V,hU,hV,hU',hV'⟩ := exceptional_factor hi hc (fun l => algebraMap ℚ R (z l)) hc' φ h₁
  obtain ⟨T,W,hT,hW,hT',hW'⟩ := exceptional_factor hj hd (fun l => algebraMap ℚ R (w l)) hd' φ h₂
  rw [hU,hT] at he
  rw [hV,hW] at hs
  have hh := map_dvd φ (exceptional_compare hf ha he hs)
  rw [map_sub,map_mul,map_mul,hV',hW',hT',hU',mul_assoc,mul_assoc,← pow_add,← sub_mul,
    ← map_sum,← map_sum,← map_sum,← map_sum,← map_sub,← map_sub] at hh
  have hn := exceptional_root φ hq hQ hu hh
  by_contra he'
  exact hn (((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he')).map (algebraMap ℚ R)).map φ)

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open scoped Classical
variable {ι κ R S : Type} [DecidableEq ι] [DecidableEq κ] [CommRing R] [IsDomain R]
  [CommRing S] [IsDomain S] {E : Finset ι} {F : Finset κ} {a : ι → R} {b : κ → R}
  {f : R} {i : ι} {j : κ}

omit [IsDomain R] in
theorem all_except (hi : i ∈ E) (ha : ¬ f ∣ a i)
    (hc : E.card ≤ (incident E a f).card+1) : ∀ l ∈ E.erase i, f ∣ a l := by
  have hs : incident E a f ⊆ E.erase i := by
    intro l hl
    obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,hl⟩
  have he := Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_erase_of_mem hi];omega)
  intro l hl
  rw [← he] at hl
  exact (Finset.mem_filter.mp hl).2

theorem incident_transfer [Algebra ℚ R] [DecompositionMonoid S]
    (φ : R →+* S) {Q : S} (hQ : Squarefree Q) (h0 : Q ≠ 0)
    (hf : Prime f) (hu : ¬IsUnit (φ f))
    (hi : i ∈ E) (hj : j ∈ F) (hc : E.card = F.card) (hr : 3 ≤ E.card)
    (ha : ∀ l ∈ E, ¬f*f ∣ a l) (hb : ∀ l ∈ F, ¬f*f ∣ b l)
    (ht : ∀ l ∈ E, φ (a l) = Q) (hv : ∀ l ∈ F, φ (b l) = Q)
    (z : ι → ℚ) (w : κ → ℚ)
    (hz : ∀ l ∈ E, z l = 0 ↔ l = i) (hw : ∀ l ∈ F,w l = 0 ↔ l = j)
    (hsum : ∑ l ∈ E,z l = ∑ l ∈ F,w l)
    (hs : ∀ p, p+2 ≤ E.card → splitCoeff E a (fun l => algebraMap ℚ R (z l)) p =
      splitCoeff F b (fun l => algebraMap ℚ R (w l)) p)
    (hd : f ∣ a i) : f ∣ b j := by
  have he := hs 0 (by omega)
  simp only [splitCoeff,Finset.powersetCard_zero,Finset.sum_singleton,Finset.prod_empty,
    Finset.sdiff_empty,one_mul] at he
  have hn := incident_count hf ha hb he
  by_contra hnj
  by_cases hp : (incident E a f).card+2 ≤ E.card
  · have hh := (incident_dvd (E := E) (a := a) hf (fun l => algebraMap ℚ R (z l))).mpr
      ⟨i,Finset.mem_filter.mpr ⟨hi,hd⟩,by rw [(hz i hi).mpr rfl,map_zero];exact dvd_zero _⟩
    rw [hs _ hp,hn,incident_dvd hf] at hh
    obtain ⟨l,hl,hz⟩ := hh
    obtain ⟨hl,hf'⟩ := Finset.mem_filter.mp hl
    have hne : w l ≠ 0 := fun he => hnj (((hw l hl).mp he) ▸ hf')
    exact hf.not_isUnit (isUnit_of_dvd_unit hz ((isUnit_iff_ne_zero.mpr hne).map _))
  have ht' : incident F b f ⊆ F.erase j := by
    intro l hl
    obtain ⟨hl,hf'⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_erase.mpr ⟨by rintro rfl;contradiction,hl⟩
  have hl := Finset.card_le_card ht'
  rw [Finset.card_erase_of_mem hj] at hl
  have hn' : ¬ E ⊆ incident E a f := fun h => by have := Finset.card_le_card h;omega
  obtain ⟨l,hl,hne⟩ := Finset.not_subset.mp hn'
  have hn₁ : ¬ f ∣ a l := fun hd => hne (Finset.mem_filter.mpr ⟨hl,hd⟩)
  have hφ : φ f ≠ 0 := by
    intro h
    have hh := map_dvd φ hd
    rw [ht i hi,h,zero_dvd_iff] at hh
    exact h0 hh
  have hh := exceptional_eq φ hQ hf hu hφ hl hj hn₁
    (n := E.card-2) (by omega) (by omega)
    (all_except hl hn₁ (by omega)) (all_except hj hnj (by omega))
    ht hv z w he (hs 1 hr)
  have hw' := (hw _ hj).mpr rfl
  rw [← Finset.sum_erase_add _ _ hl,← Finset.sum_erase_add _ _ hj,hh,hw',add_zero] at hsum
  have ht'' := (hz _ hl).mp (add_eq_left.mp hsum)
  exact hn₁ (ht''.symm ▸ hd)
end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m H : ℕ} {s : ℚ} {i : ↥(arms h)} {j : ↥(arms k)}

theorem PeakPair.distinct (g : PeakPair h k m H s) (hc : ¬SameCuts C D)
    (hi : i ∈ maximalArms h m) {l : ↥(arms h)} (hl : l ∈ maximalArms h m)
    (he : SameTest m (plantedHist C (armSet h l)) (plantedHist C (armSet h i))) : l = i := by
  have hm : 1+(m-1) = m := by have := g.hm.positive;omega
  have hx : Pure (1+(m-1)) (plantedHist C (armSet h l)) := by
    rw [hm,← (Finset.mem_filter.mp hl).2];exact pure_plantedHist _ _
  have hy : Pure (1+(m-1)) (plantedHist C (armSet h i)) := by
    rw [hm,← (Finset.mem_filter.mp hi).2];exact pure_plantedHist _ _
  have hh : SameTest (1+(m-1)) (plantedHist C (armSet h l)) (plantedHist C (armSet h i)) :=
    hm.symm ▸ he
  have ht := hh.twist_eq hx hy (exactLetter H)
  rw [g.hh.bound.twist_arm hl,g.hh.bound.twist_arm hi] at ht
  have hp : peakPoly h H l = peakPoly h H i := congrArg moment ht
  by_contra hn
  apply g.nonzero_den hc hi (g.nonzero hc hi)
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hn,hl⟩) (by rw [hp,add_neg_cancel])

noncomputable def markedTest (L : Test (m+1)) (s u : ℚ) :=
  L.diff (stemTest m) (u/(s * (↑(m+1).factorial : ℚ)))

theorem CommonStem.marked (hs : CommonStem h (m+1) s) (L : Test (m+1)) (u : ℚ)
    (hi : i ∈ maximalArms h (m+1)) :
    armScore h (markedTest L s u) i = armScore h L i - u := by
  have hz := armStem_pos h i
  rw [hs i hi] at hz
  have ht : score (stemTest m) (plantedHist C (armSet h i)) = s * (↑(m+1).factorial : ℚ) := by
    rw [← hs i hi]
    exact h.stem_score (mem_arms.mp i.property).1 (Finset.mem_filter.mp hi).2
  rw [armScore,markedTest,score_diff,ht,div_mul_cancel₀ _ (by positivity)]
  rfl

theorem PeakPair.single_mark (g : PeakPair h k m H s) (hc : ¬SameCuts C D)
    (hi : i ∈ maximalArms h m) (hj : j ∈ maximalArms k m)
    (hp : peakPoly h H i = peakPoly k H j) :
    ∃ T : Test m, (∀ l ∈ maximalArms h m,armScore h T l = 0 ↔ l = i) ∧
      (∀ l ∈ maximalArms k m,armScore k T l = 0 ↔ l = j) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.hm.positive.ne'
  let A := (maximalArms h (m+1)).image (fun i => plantedHist C (armSet h i))
  let B' := (maximalArms k (m+1)).image (fun i => plantedHist D (armSet k i))
  obtain ⟨L,hL⟩ := generic_test (A ∪ B') (stemTest m)
  have ht : armScore h L i = armScore k L j := g.tests hc hi hj (g.nonzero hc hi) hp L
  refine ⟨markedTest L s (armScore h L i),?_,?_⟩
  · intro l hl
    rw [g.hs.marked L _ hl,sub_eq_zero]
    exact ⟨fun he => g.distinct hc hi hl (hL _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl)) _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) he),fun he => by rw [he]⟩
  · intro l hl
    rw [ht,g.flip.hs.marked L _ hl,sub_eq_zero]
    exact ⟨fun he => g.flip.distinct (fun h => hc (sameCuts_flip h)) hj hl (hL _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl)) _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)) he),fun he => by rw [he]⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths

namespace OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open EvansWord EvansTree Polynomial
open scoped Classical
variable {α : Type} [Fintype α] [DecidableEq α] {C D : Set (Set α × ℕ)} {o b : α}
    {h : ValidCuts o C} {k : ValidCuts b D} {m H : ℕ} {s : ℚ} {i : ↥(arms h)} {j : ↥(arms k)}

theorem PeakPair.prime_transfer (g : PeakPair h k m H s) (hc : ¬SameCuts C D)
    (hi : i ∈ maximalArms h m) (hj : j ∈ maximalArms k m)
    (hp : peakPoly h H i = peakPoly k H j)
    (f : B) (hf : Prime f) (hn : 0 < f.natDegree) (hd : f ∣ excess h i) :
    f ∣ excess k j := by
  obtain ⟨T,hz,hw⟩ := g.single_mark hc hi hj hp
  have ht := test_esp_eq g.hm g.hn g.hl g.hu (p := 1) g.hl T
  rw [esp_one,esp_one] at ht
  have hm := g.hm.positive
  have hs := (separable_X_pow_sub_C (1 : ℚ) (n := m) (by positivity) one_ne_zero).squarefree
  rw [map_one] at hs
  have h0 : (X^m-1 : ℚ[X]) ≠ 0 := by
    intro he
    have hx : (X^m-1 : ℚ[X]).natDegree = m := by
      simpa using (natDegree_X_pow_sub_C (n := m) (r := (1 : ℚ)))
    rw [he,natDegree_zero] at hx
    omega
  exact incident_transfer (a := excess h) (b := excess k) specZero hs h0 hf
    (spec_prime_nonunit hn hi hd) hi hj g.card g.three
    (fun _ hl => excess_sq hl hn) (fun _ hl => excess_sq hl hn)
    (fun _ hl => excess_spec hl) (fun _ hl => excess_spec hl)
    (armScore h T) (armScore k T) hz hw ht (fun _ hq => g.split T hq) hd

theorem PeakPair.reconstruct (g : PeakPair h k m H s) : SameCuts C D := by
  by_contra hc
  obtain ⟨i,hi⟩ := g.hm.maximal_nonempty g.hl
  obtain ⟨j,hj,hp⟩ := g.exists_match hi
  have ht : (lengthGroup k m (armLength k j)).Nonempty :=
    ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
  obtain ⟨l,hl⟩ := (lengthGroup_nonempty_iff g.hm g.hn g.hl g.hu _).mpr ht
  obtain ⟨hl,he⟩ := Finset.mem_filter.mp hl
  have hz : armLength h i = armLength k j := by
    rw [← he]
    exact by_contradiction fun hn =>
      hc (sameCuts_of_unequal_lengths g.hm g.hn g.hl g.hu g.three hi hl hn)
  have hh := poly_of_positive_prime (excess_nonzero hi) (excess_nonzero hj)
    ((excess_degree hi).trans (excess_degree hj).symm)
    (by rw [excess_high hi,excess_high hj,hz])
    (fun _ _ hn => excess_sq hi hn) (g.prime_transfer hc hi hj hp)
  rw [excess,excess,sub_left_inj] at hh
  apply hc
  exact sameCuts_of_common_arm g.hm g.hn g.hl g.hu
    (S := armSet h i) (T := armSet k j) (s := i.val.2) (t := j.val.2)
    (by rw [g.hm.slices_eq_arms g.hl];exact Finset.mem_filter.mpr ⟨i.property,(Finset.mem_filter.mp hi).2⟩)
    (by rw [g.hn.slices_eq_arms g.hl];exact Finset.mem_filter.mpr ⟨j.property,(Finset.mem_filter.mp hj).2⟩)
    hh

theorem sameCuts_of_uniform (hm : LargestSmall h m) (hn : LargestSmall k m)
    (hl : 2*m < Fintype.card α) (hu : uword C Finset.univ = uword D Finset.univ)
    (_hr : 3 ≤ (maximalArms h m).card) (he : (maximalArms h m).card*m = Fintype.card α)
    (hs : CommonStem h m s) (_ih : 2 ≤ m → WordReconstruction m) : SameCuts C D := by
  obtain ⟨H,hh⟩ := hm.height hl
  obtain ⟨G,hk⟩ := hn.height hl
  obtain rfl := height_eq hm hn hl hu hh hk
  exact PeakPair.reconstruct (h := h) (k := k) (m := m) (H := H) (s := s)
    ⟨hm,hn,hl,hu,he,hs,hh,hk⟩

end OMA.S_evans_lanoue_tree_from_random_subtree_lengths


/-! ## Passage to positive real lengths -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/evans-lanoue-tree-from-random-subtree-lengths.R1.lean
-- Reduction evans-lanoue-tree-from-random-subtree-lengths.R1 of Does the law of random spanning-subtree lengths determine a tree with edge lengths?
-- Credit: @JasonZhu314
-- Source: F. Lin, https://arxiv.org/pdf/2612.02091, Lemma 2.2 and Appendix E.
-- Transfer of the joint law to integer lengths by a single additive map.

namespace OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1

open OMA.S_evans_lanoue_tree_from_random_subtree_lengths

-- Finite rational approximation in an additive coordinate system, followed by
-- clearing denominators. No global positivity or integrality is required.
def H1 : Prop :=
  ∀ S : Finset ℝ, ∃ f : ℝ →+ ℝ,
    ∀ x ∈ S, 0 < x → 0 < f x ∧ ∃ n : ℕ, f x = (n : ℝ)

-- Only integer edge lengths. The values on non-edges remain arbitrary.
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) {V' : Type} [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
    [DecidableRel G'.Adj] (ℓ' : Sym2 V' → ℝ),
    IsReducedTree G ℓ → IsReducedTree G' ℓ' →
    (∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) →
    (∀ e ∈ G'.edgeSet, ∃ n : ℕ, ℓ' e = (n : ℝ)) →
    lengthLaw G ℓ = lengthLaw G' ℓ' →
    ∃ φ : G ≃g G', ∀ e ∈ G.edgeSet, ℓ' (Sym2.map φ e) = ℓ e

lemma map_span {V : Type} [Fintype V] (G : SimpleGraph V) (ℓ : Sym2 V → ℝ)
    (f : ℝ →+ ℝ) (A : Set V) :
    spanLength G (fun e => f (ℓ e)) A = f (spanLength G ℓ A) := by
  classical
  exact (f.map_finsum_mem ℓ (smallestSubtree G A).edgeSet.toFinite).symm

lemma map_law {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : Sym2 V → ℝ) (f : ℝ →+ ℝ) :
    lengthLaw G (fun e => f (ℓ e)) = (lengthLaw G ℓ).map (List.map f) := by
  classical
  have hr : record G (fun e => f (ℓ e)) = List.map f ∘ record G ℓ := by
    funext σ
    simp only [record, Function.comp_apply, List.map_map, Function.comp_def, map_span]
  unfold lengthLaw
  simp only [hr, PMF.map_comp]

-- Closing the two finite alphabets under differences also separates lengths
-- belonging to different trees. No assertion of global injectivity is needed.
lemma separate (h : H1) (S : Finset ℝ) :
    ∃ f : ℝ →+ ℝ, (∀ x ∈ S, 0 < x → 0 < f x ∧ ∃ n : ℕ, f x = (n : ℝ)) ∧
      Set.InjOn f (S : Set ℝ) := by
  classical
  obtain ⟨f, hf⟩ := h (S ∪ (S ×ˢ S).image (fun p => p.1 - p.2))
  have strict : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y := by
    intro x hx y hy hxy
    have ht := (hf (y - x) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, rfl⟩))
      (sub_pos.mpr hxy)).1
    rw [map_sub] at ht
    exact sub_pos.mp ht
  refine ⟨f, fun x hx => hf x (Finset.mem_union_left _ hx), ?_⟩
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun hlt => (strict y hy x hx hlt).ne he.symm)
    (le_of_not_gt fun hlt => (strict x hx y hy hlt).ne he)

theorem transfer : H1 → H2 →
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (ℓ : Sym2 V → ℝ) {V' : Type} [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
      [DecidableRel G'.Adj] (ℓ' : Sym2 V' → ℝ),
      IsReducedTree G ℓ → IsReducedTree G' ℓ' → lengthLaw G ℓ = lengthLaw G' ℓ' →
        ∃ φ : G ≃g G', ∀ e ∈ G.edgeSet, ℓ' (Sym2.map φ e) = ℓ e := by
  classical
  intro h1 h2 V _ _ G _ ℓ V' _ _ G' _ ℓ' hg hg' hl
  let S := Finset.univ.image ℓ ∪ Finset.univ.image ℓ'
  have left (e : Sym2 V) : ℓ e ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have right (e : Sym2 V') : ℓ' e ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  obtain ⟨f, hf, hinj⟩ := separate h1 S
  have hleft := fun e he => hf _ (left e) (hg.2.2.2 e he)
  have hright := fun e he => hf _ (right e) (hg'.2.2.2 e he)
  have law : lengthLaw G (fun e => f (ℓ e)) = lengthLaw G' (fun e => f (ℓ' e)) := by
    rw [map_law, map_law, hl]
  obtain ⟨φ, hφ⟩ := h2 G (fun e => f (ℓ e)) G' (fun e => f (ℓ' e))
    ⟨hg.1, hg.2.1, hg.2.2.1, fun e he => (hleft e he).1⟩
    ⟨hg'.1, hg'.2.1, hg'.2.2.1, fun e he => (hright e he).1⟩
    (fun e he => (hleft e he).2) (fun e he => (hright e he).2) law
  exact ⟨φ, fun e he => hinj (right (Sym2.map φ e)) (left e) (hφ e he)⟩

end OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1

namespace OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1
open OMA.S_evans_lanoue_tree_from_random_subtree_lengths

-- Credit: @JasonZhu314
-- Source: F. Lin, https://arxiv.org/pdf/2612.02091, Lemma 2.2 and Appendix E.

open Finset

private lemma mul_rat_eq_nat_of_den_dvd {q : ℚ} {D : ℕ} (hq : 0 < q) (hdvd : q.den ∣ D) :
    ∃ n : ℕ, (D : ℚ) * q = (n : ℚ) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  refine ⟨q.num.toNat * k, ?_⟩
  have hnum_cast : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
  calc
    ((q.den * k : ℕ) : ℚ) * q
        = (q.den : ℚ) * (k : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
          rw [Nat.cast_mul, Rat.num_div_den]
    _ = (q.num : ℚ) * (k : ℚ) := by field_simp [hden_ne]
    _ = (q.num.toNat : ℚ) * (k : ℚ) := by rw [hnum_cast]
    _ = ((q.num.toNat * k : ℕ) : ℚ) := by rw [Nat.cast_mul]

set_option maxHeartbeats 2000000 in
theorem exists_addMonoidHom_pos_nat_on_finset :
    ∀ S : Finset ℝ, ∃ f : ℝ →+ ℝ, ∀ x ∈ S, 0 < x → 0 < f x ∧ ∃ n : ℕ, f x = (n : ℝ) := by
  intro S
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (S : Set ℝ)
  haveI : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ S.finite_toSet
  let b := Module.finBasis ℚ V
  have hrepr : ∀ v : V, (v : ℝ) = ∑ i, (b.repr v i : ℝ) * (b i : ℝ) := by
    intro v
    calc
      (v : ℝ) = ((∑ i, b.repr v i • b i : V) : ℝ) :=
        congrArg (fun w : V => (w : ℝ)) (b.sum_repr v).symm
      _ = _ := by
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Rat.smul_def]
  let Spos : Finset ℝ := S.filter (fun x => 0 < x)
  let bound : ℝ → ℝ := fun x =>
    if hx : x ∈ V then x / (1 + ∑ i, |(b.repr ⟨x, hx⟩ i : ℝ)|) else 1
  let T : Finset ℝ := Spos.image bound
  let ε : ℝ := if hT : T.Nonempty then T.min' hT else 1
  have hbound_pos : ∀ x ∈ Spos, 0 < bound x := by
    intro x hx
    have hxpos : 0 < x := (Finset.mem_filter.mp hx).2
    have hxV : x ∈ V := Submodule.subset_span (Finset.mem_filter.mp hx).1
    simp only [bound, dif_pos hxV]
    have hdenom_pos : 0 < 1 + ∑ i, |(b.repr ⟨x, hxV⟩ i : ℝ)| := by
      have hs : 0 ≤ ∑ i, |(b.repr ⟨x, hxV⟩ i : ℝ)| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    exact div_pos hxpos hdenom_pos
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with hT
    · obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem T hT)
      rw [← hEq]
      exact hbound_pos x hx
    · exact zero_lt_one
  have hε_le : ∀ x ∈ Spos, ε ≤ bound x := by
    intro x hx
    have hmem : bound x ∈ T := Finset.mem_image_of_mem bound hx
    have hT : T.Nonempty := ⟨bound x, hmem⟩
    dsimp [ε]
    rw [dif_pos hT]
    exact Finset.min'_le T (bound x) hmem
  have happrox_exists : ∀ i, ∃ q : ℚ, |(q : ℝ) - (b i : ℝ)| < ε := by
    intro i
    obtain ⟨q, hlt1, hlt2⟩ := exists_rat_btwn (show (b i : ℝ) - ε < (b i : ℝ) + ε by linarith)
    refine ⟨q, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith
  choose q hq using happrox_exists
  let g : V →ₗ[ℚ] ℚ := b.constr ℚ q
  have hg_apply : ∀ v : V, g v = ∑ i, b.repr v i * q i := by
    intro v
    conv_lhs => rw [← b.sum_repr v]
    simp [g, map_sum, map_smul, b.constr_basis]
  have hg_pos : ∀ x ∈ Spos, ∀ hxV : x ∈ V, 0 < g ⟨x, hxV⟩ := by
    intro x hx hxV
    let v : V := ⟨x, hxV⟩
    have hdiff : |(g v : ℝ) - x| < x := by
      have hgv_real : (g v : ℝ) = ∑ i, (b.repr v i : ℝ) * (q i : ℝ) := by
        rw [hg_apply v]
        push_cast
        rfl
      have h1 : (g v : ℝ) - x = ∑ i, (b.repr v i : ℝ) * ((q i : ℝ) - (b i : ℝ)) := by
        rw [hgv_real, show x = (v : ℝ) from rfl, hrepr v, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      have h2 : |(g v : ℝ) - x| ≤ (∑ i, |(b.repr v i : ℝ)|) * ε := by
        rw [h1, Finset.sum_mul]
        calc
          |∑ i, (b.repr v i : ℝ) * ((q i : ℝ) - (b i : ℝ))|
              ≤ ∑ i, |(b.repr v i : ℝ) * ((q i : ℝ) - (b i : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i, |(b.repr v i : ℝ)| * |(q i : ℝ) - (b i : ℝ)| := by
                refine Finset.sum_congr rfl (fun i _ => abs_mul _ _)
          _ ≤ ∑ i, |(b.repr v i : ℝ)| * ε := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                exact mul_le_mul_of_nonneg_left (hq i).le (abs_nonneg _)
      have h3 : (∑ i, |(b.repr v i : ℝ)|) * ε < (1 + ∑ i, |(b.repr v i : ℝ)|) * ε := by
        nlinarith
      have h4 : (1 + ∑ i, |(b.repr v i : ℝ)|) * ε ≤ x := by
        have hle := hε_le x hx
        simp only [bound, dif_pos hxV] at hle
        have hdenom_pos : 0 < 1 + ∑ i, |(b.repr v i : ℝ)| := by
          have hs : 0 ≤ ∑ i, |(b.repr v i : ℝ)| :=
            Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          linarith
        have hh := (le_div_iff₀ hdenom_pos).mp hle
        exact (mul_comm _ _).le.trans hh
      linarith
    have hreal_pos : 0 < (g v : ℝ) := by
      have := (abs_sub_lt_iff.mp hdiff).2
      linarith
    exact Rat.cast_pos.mp hreal_pos
  let D : ℕ := ∏ x ∈ Spos, if hx : x ∈ V then (g ⟨x, hx⟩).den else 1
  have hD_pos : 0 < D := by
    refine Finset.prod_pos (fun x _ => ?_)
    split_ifs
    · exact Rat.den_pos _
    · exact zero_lt_one
  let h : V →ₗ[ℚ] ℚ := (D : ℚ) • g
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let proj : ℝ →ₗ[ℚ] V := V.linearProjOfIsCompl W hVW
  let F : ℝ →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ).comp (h.comp proj)
  refine ⟨F.toAddMonoidHom, ?_⟩
  intro x hxS hxpos
  have hxV : x ∈ V := Submodule.subset_span hxS
  have hxSpos : x ∈ Spos := Finset.mem_filter.mpr ⟨hxS, hxpos⟩
  have hproj : proj x = ⟨x, hxV⟩ :=
    Submodule.linearProjOfIsCompl_apply_left hVW ⟨x, hxV⟩
  have hFx : F.toAddMonoidHom x = ((h ⟨x, hxV⟩ : ℚ) : ℝ) := by
    change (h (proj x) : ℝ) = (h ⟨x, hxV⟩ : ℝ)
    rw [hproj]
  have hg_x_pos : 0 < g ⟨x, hxV⟩ := hg_pos x hxSpos hxV
  have hh_x_pos : 0 < h ⟨x, hxV⟩ := by
    change 0 < (D : ℚ) * g ⟨x, hxV⟩
    exact mul_pos (Nat.cast_pos.mpr hD_pos) hg_x_pos
  have hdvd : (g ⟨x, hxV⟩).den ∣ D := by
    have hmem := Finset.dvd_prod_of_mem
      (fun y => if hy : y ∈ V then (g ⟨y, hy⟩).den else 1) hxSpos
    simpa [dif_pos hxV] using hmem
  rw [hFx]
  refine ⟨Rat.cast_pos.mpr hh_x_pos, ?_⟩
  obtain ⟨n, hn⟩ := mul_rat_eq_nat_of_den_dvd hg_x_pos hdvd
  refine ⟨n, ?_⟩
  change (((D : ℚ) * g ⟨x, hxV⟩ : ℚ) : ℝ) = (n : ℝ)
  rw [hn, Rat.cast_natCast]

theorem integer_case (hu : UniformCase) : H2 := by
  classical
  intro V _ _ G _ ℓ V' _ _ G' _ ℓ' hg hg' hw hw' hl
  choose! w hw using hw
  choose! w' hw' using hw'
  exact iso_of_cutReconstruction (cutReconstruction_of_word (all_words hu)) hg hg' w w' hw hw' hl

end OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1

open OMA.S_evans_lanoue_tree_from_random_subtree_lengths
open OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1

theorem OMA.solution : type_of% @OMA.S_evans_lanoue_tree_from_random_subtree_lengths.main := by
  apply transfer exists_addMonoidHom_pos_nat_on_finset
  apply integer_case
  exact @sameCuts_of_uniform
