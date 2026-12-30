import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.ABC.Decoder.Block ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
section
open Finsupp
variable {ι σ M N : Type*}
section
variable [Finite ι] [AddCommMonoid M]
public def joinAddEquiv : (ι → σ →₀ M) ≃+ ((ι × σ) →₀ M) :=
  addEquivFunOnFinite.symm.trans curryAddEquiv.symm
@[simp] theorem joinAddEquiv_apply (f : ι → σ →₀ M) (x : ι × σ) :
    joinAddEquiv f x = f x.1 x.2 := rfl
@[simp] theorem curry_joinAddEquiv (f : ι → σ →₀ M) (i : ι) :
    (joinAddEquiv f).curry i = f i := by
  ext; rfl
@[simp] theorem joinAddEquiv_curry (f : (ι × σ) →₀ M) :
    joinAddEquiv f.curry = f := by
  ext; rfl
end
variable [Fintype ι]
theorem sum_mapDomain_mk [AddCommMonoid M] (f : ι → σ →₀ M) :
    ∑ i, mapDomain (Prod.mk i) (f i) = joinAddEquiv f := by
  ext ⟨i, j⟩
  rw [finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mapDomain_apply (Prod.mk_right_injective i) _ _
  · rintro k _ h
    apply mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact h (congrArg Prod.fst he)
theorem weight_eq_sum_curry [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : (ι × σ) →₀ M) :
    weight w f = ∑ i, weight (fun x => w (i, x)) (f.curry i) := by
  have h := f.sum_curry_index (fun i x c => c • w (i, x))
  rw [sum_fintype _ _ (by simp)] at h
  simpa only [Prod.mk.eta, weight_apply] using h.symm
theorem weight_joinAddEquiv [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : ι → σ →₀ M) :
    weight w (joinAddEquiv f) = ∑ i, weight (fun x => w (i, x)) (f i) := by
  rw [weight_eq_sum_curry]
  simp
end
open MvPolynomial
variable {ι σ R : Type*} [CommSemiring R]
variable [Fintype ι]
theorem prod_rename_monomial (d : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i, rename (Prod.mk i) (monomial (d i) (a i)) =
      monomial (joinAddEquiv d) (∏ i, a i) := by
  simp only [rename_monomial, ← monomial_sum_prod, sum_mapDomain_mk]
theorem coeff_prod_rename (f : ι → MvPolynomial σ R) (d : ι → σ →₀ ℕ) :
    (∏ i, rename (Prod.mk i) (f i)).coeff (joinAddEquiv d) = ∏ i, (f i).coeff (d i) := by
  classical
  have expand (i : ι) : rename (Prod.mk i) (f i) =
      ∑ m ∈ (f i).support, rename (Prod.mk i) (monomial m ((f i).coeff m)) := by
    conv_lhs => rw [(f i).as_sum, map_sum]
  simp only [expand, Finset.prod_univ_sum, prod_rename_monomial, coeff_sum,
    coeff_monomial, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.SlotDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
variable {s : ℕ}
 public structure Slot (s : ℕ) where
  root : Root s
  idx : Fin s
  lt : idx.val < root.step
  deriving DecidableEq
theorem Slot.ext {x y : Slot s} (h1 : x.root = y.root) (h2 : x.idx = y.idx) : x = y := by cases x; cases y; cases h1; cases h2; rfl
public instance : Fintype (Slot s) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
public def Slot.central [NeZero s] (j : Fin s) : Slot s :=
  ⟨Root.top s, j, by simp [Root.step, Root.top]⟩
public def smallWt (p : ℕ) (v : Slot s) : ℝ :=
  (p : ℝ)^v.idx.val
public def carnot (p : ℕ) (v : Slot s) : ℝ :=
  v.root.step * smallWt p v
public abbrev Ambient (p s q : ℕ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (s:ℝ)^2 * q * (p:ℝ)^(s-1)}
public abbrev Aperture (p s q : ℕ) (a : ℝ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Root ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
namespace Root
variable {s : ℕ}
@[simp] theorem simple_i (i : Fin s) : (simple i).i = i.castSucc := rfl
@[simp] theorem simple_j (i : Fin s) : (simple i).j = i.succ := rfl
@[simp] theorem step_simple (i : Fin s) : (simple i).step = 1 := by
  simp [step]
@[simp] theorem top_i [NeZero s] : (top s).i = 0 := rfl
@[simp] theorem top_j [NeZero s] : (top s).j = Fin.last s := rfl
@[simp] theorem step_top [NeZero s] : (top s).step = s := by
  simp [step]
theorem step_pos (r : Root s) : 0 < r.step := Nat.sub_pos_of_lt r.lt
theorem step_le (r : Root s) : r.step ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ r.j.isLt)
theorem card_le (s : ℕ) : Fintype.card (Root s) ≤ s^2 := by
  let f (r : Root s) : Fin s × Fin s :=
    (⟨r.i, by have := r.lt; omega⟩, ⟨r.j.val - 1, by have := r.lt; omega⟩)
  have hf : Function.Injective f := by
    intro r t h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Root.ext (Fin.ext h.1) (Fin.ext (by have := r.lt; have := t.lt; omega))
  simpa [pow_two] using Fintype.card_le_of_injective _ hf
public abbrev Mid (r : Root s) := {k // r.i < k ∧ k < r.j}
public def left (r : Root s) (k : r.Mid) : Root s := ⟨r.i, k, k.property.1⟩
public def right (r : Root s) (k : r.Mid) : Root s := ⟨k, r.j, k.property.2⟩
theorem card_mid_le (r : Root s) : Fintype.card r.Mid ≤ s + 1 := by
  simpa using Fintype.card_le_of_injective (fun k : r.Mid => k.val) Subtype.val_injective
@[simp] theorem left_i (r : Root s) (k : r.Mid) : (r.left k).i = r.i := rfl
@[simp] theorem left_j (r : Root s) (k : r.Mid) : (r.left k).j = k.val := rfl
@[simp] theorem right_i (r : Root s) (k : r.Mid) : (r.right k).i = k.val := rfl
@[simp] theorem right_j (r : Root s) (k : r.Mid) : (r.right k).j = r.j := rfl
theorem step_add (r : Root s) (k : r.Mid) :
    (r.left k).step + (r.right k).step = r.step := by
  simp only [step, left_i, left_j, right_i, right_j]
  have := k.property
  omega
theorem step_left_lt (r : Root s) (k : r.Mid) : (r.left k).step < r.step := by
  have := r.step_add k
  have := (r.right k).step_pos
  omega
theorem step_right_lt (r : Root s) (k : r.Mid) : (r.right k).step < r.step := by
  have := r.step_add k
  have := (r.left k).step_pos
  omega
end Root
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsSupport ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
section
open Finsupp
variable {σ τ M : Type*}
section
variable [AddCommMonoid M]
theorem weight_mapDomain (v : τ → M) (φ : σ → τ) (m : σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply, sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]
theorem weight_zero (m : σ →₀ ℕ) : weight (0 : σ → M) m = 0 := by
  simp [weight_apply]
theorem weight_add (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w + v) m = weight w m + weight v m := by
  simp only [weight_apply, Pi.add_apply, smul_add, sum_add]
variable [Preorder M] [IsOrderedAddMonoid M] {w v : σ → M}
theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _
theorem weight_mono (h : ∀ i, w i ≤ v i) (m : σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _
theorem weight_monotone (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun m : σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)
theorem nsmul_le_weight (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) (i : σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)
end
theorem weight_neg [AddCommGroup M] (w : σ → M) (m : σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply, Pi.neg_apply, smul_neg, sum_neg]
theorem weight_sub [AddCommGroup M] (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w - v) m = weight w m - weight v m := by
  rw [sub_eq_add_neg, weight_add, weight_neg, sub_eq_add_neg]
theorem weight_natCast [Semiring M] (w : σ → ℕ) (m : σ →₀ ℕ) :
    weight (fun i => (w i : M)) m = (weight w m : M) := by
  simp [weight_apply, sum, nsmul_eq_mul]
theorem weight_smul [Semiring M] (c : M) (w : σ → M) (m : σ →₀ ℕ) :
    weight (c • w) m = c * weight w m := by
  simp only [weight_apply, sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]
theorem weight_one [Semiring M] (m : σ →₀ ℕ) :
    weight (1 : σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply, sum, degree_apply]
end
open MvPolynomial
variable {σ R S K ι : Type*}
theorem finite_weight_le [Finite σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i) (d : ℝ) :
    Finite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d} := by
  let φ (m : {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}) (i : σ) : Fin (⌊d / w i⌋₊ + 1) :=
    ⟨m.val i, Nat.lt_succ_of_le (Nat.le_floor <| (le_div_iff₀ (hw i)).mpr <| by
      rw [← nsmul_eq_mul]
      exact (nsmul_le_weight (fun j => (hw j).le) _ i).trans m.property)⟩
  refine Finite.of_injective φ fun m n h => Subtype.ext ?_
  ext i
  exact congrArg Fin.val (congrFun h i)
variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}
theorem coeff_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) (m : σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  classical
  have hfl := Finsupp.filter_apply P (AddMonoidAlgebra.coeffLinearEquiv R f) m
  change (Finsupp.filter P (AddMonoidAlgebra.coeffLinearEquiv R f)) m = _
  rw [hfl]
  by_cases h : P m <;> simp only [h, if_true, if_false]; rfl
@[simp] theorem mem_support_keep {m : σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff, coeff_keep, and_comm]
theorem onSupp_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2
theorem onSupp_sub_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ K) :
    OnSupp (fun m => ¬P m) (f - keep P f) := by
  classical
  intro m h hm
  exact mem_support_iff.mp h (by rw [coeff_sub, coeff_keep, if_pos hm, sub_self])
theorem OnSupp.iff_mem :
    OnSupp P f ↔ f ∈ restrictSupport R {m | P m} := Iff.rfl
@[simp] theorem OnSupp.zero : OnSupp P (0 : MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem
theorem OnSupp.add (hf : OnSupp P f) (hg : OnSupp P g) : OnSupp P (f + g) :=
  (restrictSupport R {m | P m}).add_mem hf hg
theorem OnSupp.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s, p i) :=
  (restrictSupport R {m | P m}).sum_mem h
theorem OnSupp.neg {f : MvPolynomial σ K} (hf : OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf
theorem OnSupp.sub {f g : MvPolynomial σ K} (hf : OnSupp P f) (hg : OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg
theorem OnSupp.smul {M : Type*} [SMulZeroClass M R] (hf : OnSupp P f) (r : M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (support_smul h)
theorem OnSupp.C_mul (hf : OnSupp P f) (r : R) : OnSupp P (C r * f) :=
  by rw [C_mul']; exact hf.smul r
theorem OnSupp.map (hf : OnSupp P f) (φ : R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)
theorem OnSupp.keep (hf : OnSupp P f) (Q : (σ →₀ ℕ) → Prop) : OnSupp P (keep Q f) :=
  fun _ h => hf _ (mem_support_keep.mp h).1
theorem OnSupp.monomial {m : σ →₀ ℕ} {r : R} (h : P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h
theorem OnSupp.mul {U : (σ →₀ ℕ) → Prop} (hf : OnSupp P f) (hg : OnSupp Q g)
    (h : ∀ m n, P m → Q n → U (m + n)) :
    OnSupp U (f * g) := by
  classical
  intro i hi
  obtain ⟨m, hm, n, hn, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)
theorem OnSupp.coeff_eq_zero {m : σ →₀ ℕ} (hf : OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => h (hf _ hm))
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Slot ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {s : ℕ} (p : ℕ)
@[simp] theorem Slot.central_root [NeZero s] (i : Fin s) :
    (Slot.central i).root = Root.top s := rfl
@[simp] theorem Slot.central_idx [NeZero s] (i : Fin s) :
    (Slot.central i).idx = i := rfl
theorem Slot.card_le (s : ℕ) : Fintype.card (Slot s) ≤ s^3 := by
  calc
    _ ≤ Fintype.card (Root s × Fin s) := Fintype.card_le_of_injective
      (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ ≤ _ := by
      rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
      exact Nat.mul_le_mul_right _ (Root.card_le s)
theorem smallWt_nonneg (v : Slot s) : 0 ≤ smallWt p v := by unfold smallWt; positivity
theorem smallWt_le_carnot (v : Slot s) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)
theorem carnot_le (v : Slot s) : carnot p v ≤ s * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)
theorem weight_smallWt_le (m : Slot s →₀ ℕ) :
    weight (smallWt p) m ≤ weight (carnot p) m :=
  Witt.weight_mono (smallWt_le_carnot p) m
theorem weight_carnot_le (m : Slot s →₀ ℕ) :
    weight (carnot p) m ≤ s * weight (smallWt p) m := by
  rw [← Witt.weight_smul]
  exact Witt.weight_mono (fun v => carnot_le p v) m
variable {p} {q : ℕ} {a : ℝ}
theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p s q a) :
    weight (carnot p) m.val ≤ (s:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg s)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (s:ℝ) ≤ s^2 := by exact_mod_cast show s ≤ s^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs
public def Aperture.embed (ha : a ≤ 1) : Aperture p s q a ↪ Ambient p s q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p s q => v.val) h)
@[simp] theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p s q a) :
    (Aperture.embed ha m).val = m.val := rfl
public instance : Nonempty (Ambient p s q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
theorem Aperture.nonempty (ha : 0 ≤ a) : Nonempty (Aperture p s q a) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
variable (p) [Fact p.Prime]
theorem one_le_smallWt (v : Slot s) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
theorem smallWt_le (v : Slot s) : smallWt p v ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_pred_of_lt v.idx.isLt)
theorem one_le_carnot (v : Slot s) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)
public noncomputable def degreeBox {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (d : ℝ) :
    {m : ι →₀ ℕ // weight w m ≤ d} ↪ (ι → Fin (⌊d⌋₊ + 1)) where
  toFun m i := ⟨m.val i, by
    apply Nat.lt_succ_of_le
    refine (le_degree _ _).trans ?_
    apply Nat.le_floor
    rw [← Witt.weight_one]
    exact (Witt.weight_mono (v := w) hw m.val).trans m.property⟩
  inj' _ _ h := Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
public instance : Fintype (Ambient p s q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective
public instance : Fintype (Aperture p s q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective
theorem Ambient.card_le :
    Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^(s-1) + 1)^(s^3) := by
  refine le_trans (Fintype.card_le_of_injective _
    (degreeBox (one_le_carnot p) _).injective) ?_
  rw [Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.floor_natCast]
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Slot.card_le s)
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Ratio ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {ι X : Type*} [Fintype ι] {w : ι → ℝ} {f : X → ι →₀ ℕ} {a : ℝ}
private theorem subdivide
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    {m n : ℕ} [NeZero m] [NeZero n]
    (h : ∀ x, (weight w (f x) + ∑ i, w i) * n ≤ a * m) :
    Nonempty ((X × (ι → Fin n)) ↪ ({t : ι →₀ ℕ // weight w t ≤ a} × (ι → Fin m))) := by
  let e : (ℕ × Fin n) ≃ (ℕ × Fin m) :=
    (Nat.divModEquiv n).symm.trans (Nat.divModEquiv m)
  let g (p : X × (ι → Fin n)) : ι →₀ ℕ :=
    equivFunOnFinite.symm fun i => (e (f p.1 i, p.2 i)).1
  have hval (p : X × (ι → Fin n)) (i) :
      g p i * m ≤ (f p.1 i + 1) * n := by
    exact (Nat.div_mul_le_self (f p.1 i * n + (p.2 i).val) m).trans (by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (p.2 i).isLt.le _)
  have hg (p : X × (ι → Fin n)) : weight w (g p) ≤ a := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (m:ℝ) by exact_mod_cast NeZero.pos m)
    refine le_trans ?_ (h p.1)
    rw [weight_apply, weight_apply, sum_fintype _ _ (by simp), sum_fintype _ _ (by simp),
      ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [nsmul_eq_mul, ← add_one_mul]
    rw [mul_right_comm, mul_right_comm _ (w i) (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hval p i) (hw i)
  refine ⟨⟨fun p => (⟨g p, hg p⟩, fun i => (e (f p.1 i, p.2 i)).2), ?_⟩⟩
  intro p q hpq
  have hp (i) : (f p.1 i, p.2 i) = (f q.1 i, q.2 i) :=
    e.injective (Prod.ext
      (congrArg (fun t => t.1.val i) hpq)
      (congrArg (fun t => t.2 i) hpq))
  exact Prod.ext (hf (Finsupp.ext fun i => congrArg Prod.fst (hp i)))
    (funext fun i => congrArg Prod.snd (hp i))
open Filter in
theorem count_ratio [Fintype X] [Fintype {t : ι →₀ ℕ // weight w t ≤ a}]
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    (ha : 0 ≤ a) {C : ℝ} (hC : 0 < C)
    (h : ∀ x, weight w (f x) + ∑ i, w i ≤ a * C) :
    (Fintype.card X : ℝ) ≤ C ^ Fintype.card ι * Fintype.card {t : ι →₀ ℕ // weight w t ≤ a} := by
  classical
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((((tendsto_nat_ceil_mul_div_atTop hC.le).comp tendsto_natCast_atTop_atTop).pow _).mul_const _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let m := ⌈C * (n:ℝ)⌉₊
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(Nat.ceil_pos.mpr (by positivity)).ne'⟩
  obtain ⟨e⟩ := subdivide hw hf (a := a) (m := m) (n := n) fun x =>
    (mul_le_mul_of_nonneg_right (h x) (Nat.cast_nonneg n)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha)
  simp only [Function.comp_apply]
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((m:ℝ)^_)]
  norm_cast
  simpa using Fintype.card_le_of_embedding e
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Count ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {s q : ℕ} (p : ℕ) [Fact p.Prime] {a : ℝ}
theorem Ambient.pop :
    Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^s + 1)^(s^3) := by
  apply (Ambient.card_le _).trans
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  gcongr
  omega
private theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot s →₀ ℕ)} (hf : Function.Injective f)
    {d : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ d * (p:ℝ)^(s-1))
    (hcost : d + (s:ℝ)^3 ≤ a * q * C) :
    (Fintype.card I : ℝ) ≤ C^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  apply le_trans (b := C^Fintype.card (Slot s) * Fintype.card (Aperture p s q a)) _ (by
    gcongr
    exact Slot.card_le s)
  refine count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
  intro i
  calc
    _ ≤ d * (p:ℝ)^(s-1) + Fintype.card (Slot s) * (p:ℝ)^(s-1) :=
      add_le_add (hd i) (by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot s) _ => smallWt_le p v)
    _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
      exact_mod_cast Slot.card_le s
    _ = _ := mul_right_comm _ _ _
variable [NeZero s]
theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : s^3 ≤ q) :
    (Fintype.card (Ambient p s q) : ℝ) ≤
      (8 * (s:ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  have h1 : 1 ≤ (s:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos s)
  refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
    (f := Subtype.val) Subtype.val_injective (d := 4 * (s:ℝ)^2 * q)
    (fun m => (weight_smallWt_le ..).trans m.property) ?_
  calc
    _ ≤ 4 * (s:ℝ)^2 * q + 4 * s^2 * q :=
      add_le_add le_rfl ((show (s:ℝ)^3 ≤ q by exact_mod_cast hq).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by field_simp; ring
private theorem pow_small {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : n * x ≤ 1) :
    (1+x)^n ≤ 1 + 2 * (n * x) := by
  have h0 : 0 ≤ n * x := by positivity
  calc
    _ ≤ Real.exp x ^ n := pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]
      exact Real.add_one_le_exp x) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := (Real.exp_le_two_add_div_two_sub h0 (by linarith)).trans (by
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (s:ℝ)^3)) (hq : (s:ℝ)^3 ≤ σ * q) :
    (Fintype.card (Aperture p s q (a + σ)) : ℝ) ≤
      (1 + 4 * (s:ℝ)^3 * σ / a) * Fintype.card (Aperture p s q a) := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  rw [le_div_iff₀ (by positivity)] at hσ'
  have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
  have hcost : (a + σ) * q + (s:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
    exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
  refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
    (fun (m : Aperture p s q (a + σ)) => m.property) hcost).trans ?_
  refine mul_le_mul_of_nonneg_right ((pow_small (by positivity) ?_).trans_eq ?_) (by positivity)
  · push_cast
    rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
      mul_comm _ σ, mul_comm _ 2]
  · push_cast
    ring
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Group ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.LinearAlgebra
variable {s : ℕ} {R S : Type*} [CommRing R] [CommRing S]
theorem entry_ext {g h : G s R} (hgh : ∀ r, entry g r = entry h r) : g = h :=
  Unitriangular.ext_lt fun i j hij => hgh ⟨i,j,hij⟩
@[simp] theorem entry_ofEntry (f : Root s → R) (r : Root s) :
    entry (G.ofEntry f) r = f r :=
  Unitriangular.ofUpper_apply _ r.lt
@[simp] theorem ofEntry_entry (g : G s R) : G.ofEntry (entry g) = g :=
  entry_ext fun _ => entry_ofEntry ..
@[simp] theorem entry_map (f : R →+* S) (g : G s R) (r : Root s) :
    entry (Unitriangular.map f g) r = f (entry g r) := rfl
@[simp] theorem entry_one (r : Root s) : entry (1 : G s R) r = 0 :=
  Unitriangular.one_apply_ne r.lt.ne
theorem entry_mul (g h : G s R) (r : Root s) :
    entry (g * h) r = entry g r + entry h r +
      ∑ k, entry g (r.left k) * entry h (r.right k) := by
  let f (k : Fin (s+1)) := g r.i k * h k r.j
  change ∑ k, f k = g r.i r.j + h r.i r.j + ∑ k : r.Mid, f k.val
  have heq (k) : f k =
      (if r.j = k then g r.i r.j else 0) + (if r.i = k then h r.i r.j else 0) +
      (if r.i < k ∧ k < r.j then f k else 0) := by
    by_cases hkj : r.j = k
    · subst k
      simp [f, r.lt.ne]
    by_cases hik : r.i = k
    · subst k
      simp [f, r.lt.ne']
    rw [if_neg hkj, if_neg hik, add_zero, zero_add]
    split
    · rfl
    · rcases lt_or_gt_of_ne hik with hi|hi
      · have hj : r.j < k := by omega
        simp only [f, h.below_diag_zero hj, mul_zero]
      · simp only [f, g.below_diag_zero hi, zero_mul]
  rw [Fintype.sum_congr _ _ heq, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _
namespace Root
theorem mat_elem (r : Root s) (x : R) :
    (r.elem x).toMatrix = Matrix.transvection r.i r.j x := rfl
theorem entry_elem (r : Root s) (x : R) (t : Root s) :
    entry (r.elem x) t = if r = t then x else 0 := by
  rw [entry, mat_elem, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne t.lt.ne, zero_add, Matrix.single_apply]
  simp only [Root.ext_iff]
@[simp] theorem elem_zero (r : Root s) : r.elem (0:R) = 1 := by
  apply Unitriangular.toMatrix_injective
  rw [mat_elem, Unitriangular.toMatrix_one, Matrix.transvection_zero]
theorem elem_add (r : Root s) (x y : R) : r.elem (x+y) = r.elem x * r.elem y :=
  Unitriangular.toMatrix_injective (Matrix.transvection_mul_transvection_same _ _ r.lt.ne x y).symm
@[simp] theorem elem_neg (r : Root s) (x : R) : r.elem (-x) = (r.elem x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← elem_add, neg_add_cancel, elem_zero]
@[simp] theorem map_elem (f : R →+* S) (r : Root s) (x : R) :
    Unitriangular.map f (r.elem x) = r.elem (f x) :=
  entry_ext fun t => by simp [entry_elem, apply_ite f]
end Root
theorem entry_simple (i : Fin s) (x : R) (r : Root s) :
    entry (simple i x) r = if Root.simple i = r then x else 0 :=
  Root.entry_elem ..
@[simp] theorem simple_zero (i : Fin s) : simple i (0:R) = 1 := Root.elem_zero ..
theorem simple_add (i : Fin s) (x y : R) :
    simple i (x+y) = simple i x * simple i y :=
  Root.elem_add ..
@[simp] theorem simple_neg (i : Fin s) (x : R) : simple i (-x) = (simple i x)⁻¹ :=
  Root.elem_neg ..
@[simp] theorem map_simple (f : R →+* S) (i : Fin s) (x : R) :
    Unitriangular.map f (simple i x) = simple i (f x) :=
  Root.map_elem ..
variable (s) [NeZero s]
theorem entry_central (x : R) (r : Root s) :
    entry (central s x) r = if Root.top s = r then x else 0 :=
  Root.entry_elem ..
@[simp] theorem central_zero : central s (0:R) = 1 := Root.elem_zero ..
theorem central_add (x y : R) : central s (x+y) = central s x * central s y :=
  Root.elem_add ..
@[simp] theorem central_neg (x : R) : central s (-x) = (central s x)⁻¹ := Root.elem_neg ..
@[simp] theorem map_central (f : R →+* S) (x : R) :
    Unitriangular.map f (central s x) = central s (f x) :=
  Root.map_elem ..
theorem entry_central_mul (x : R) (g : G s R) (r : Root s) :
    entry (central s x * g) r = (if Root.top s = r then x else 0) + entry g r := by
  rw [entry_mul, entry_central, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : Root.top s ≠ r.left k := by
    have hlt : (r.left k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_left_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central, if_neg h, zero_mul]
theorem entry_mul_central (g : G s R) (x : R) (r : Root s) :
    entry (g * central s x) r = entry g r + if Root.top s = r then x else 0 := by
  rw [entry_mul, entry_central, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : Root.top s ≠ r.right k := by
    have hlt : (r.right k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_right_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central, if_neg h, mul_zero]
theorem central_comm (x : R) (g : G s R) :
    central s x * g = g * central s x :=
  entry_ext fun r => by rw [entry_central_mul, entry_mul_central, add_comm]
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Inflate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Matrix Kronecker
variable {ι V σ k : Type*} [CommRing k]
public def inBlocks (f : ι → σ → MvPolynomial σ k) :
    MvPolynomial (ι × σ) k →ₐ[k] MvPolynomial (ι × σ) k :=
  aeval fun x => rename (Prod.mk x.1) (f x.1 x.2)
theorem inBlocks_rename (f : ι → σ → MvPolynomial σ k) (i : ι) (g : MvPolynomial σ k) :
    inBlocks f (rename (Prod.mk i) g) = rename (Prod.mk i) (aeval (f i) g) := by
  rw [inBlocks, aeval_rename, ← AlgHom.comp_apply, comp_aeval]
  rfl
public def substMatrix (addr : V → σ →₀ ℕ) (f : σ → MvPolynomial σ k) : Matrix V V k :=
  Matrix.of fun v w => (aeval f (monomial (addr v) (1 : k))).coeff (addr w)
variable [Fintype ι]
public def joint (addr : V → σ →₀ ℕ) (v : ι → V) : (ι × σ) →₀ ℕ :=
  joinAddEquiv (addr ∘ v)
theorem joint_injective {addr : V → σ →₀ ℕ} (ha : Function.Injective addr) :
    Function.Injective (joint (ι := ι) addr) :=
  joinAddEquiv.injective.comp (Function.Injective.comp_left ha)
theorem jointAction (addr : V → σ →₀ ℕ) (f : ι → σ → MvPolynomial σ k)
    (v w : ι → V) :
    (inBlocks f (monomial (joint addr v) 1)).coeff (joint addr w) =
      piKronecker (fun i => substMatrix addr (f i)) v w := by
  have h := prod_rename_monomial (addr ∘ v) (fun _ => (1:k))
  rw [Finset.prod_const_one] at h
  simp only [joint, ← h, map_prod, inBlocks_rename, coeff_prod_rename]
  rfl
public def coeffRow (addr : V → σ →₀ ℕ) (g : MvPolynomial (ι × σ) k) (v : ι → V) : k :=
  g.coeff (joint addr v)
private theorem coeffRow_sub (addr : V → σ →₀ ℕ) (g h : MvPolynomial (ι × σ) k) :
    coeffRow addr (g - h) = coeffRow addr g - coeffRow addr h := by
  funext v
  simp [coeffRow]
variable [DecidableEq ι] [Fintype V]
private theorem sum_joint {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr)) :
    g = ∑ v, C (coeffRow addr g v) * monomial (joint addr v) 1 := by
  classical
  conv_lhs => rw [g.as_sum]
  have sub : g.support ⊆ Finset.univ.image (joint addr) := by
    intro m hm
    obtain ⟨v, rfl⟩ := hg m hm
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_subset sub, Finset.sum_image (joint_injective ha).injOn]
  · simp only [coeffRow, C_mul_monomial, mul_one]
  · intro m _ hm
    simp [MvPolynomial.notMem_support_iff.mp hm]
theorem coeffRow_translate {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (f : ι → σ → MvPolynomial σ k)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr)) :
    coeffRow addr (inBlocks f g) =
      coeffRow addr g ᵥ* piKronecker (fun i => substMatrix addr (f i)) := by
  conv_lhs => rw [sum_joint ha g hg]
  funext w
  simp only [coeffRow, map_sum, map_mul, algHom_C, MvPolynomial.algebraMap_eq,
    coeff_sum, coeff_C_mul, jointAction]
  rfl
variable {B R D : Type*}
private theorem pairing_zero {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (f : ι → σ → MvPolynomial σ k) (P Q : ι → Matrix V B k)
    (hP : ∀ i, P i = substMatrix addr (f i) * Q i)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr))
    (hzero : ∀ v b, piKronecker Q v b ≠ 0 →
      (inBlocks f g).coeff (joint addr v) = 0) :
    coeffRow addr g ᵥ* piKronecker P = 0 := by
  rw [funext hP, piKronecker_mul, ← Matrix.vecMul_vecMul, ← coeffRow_translate ha f g hg]
  funext b
  refine Finset.sum_eq_zero fun v _ => ?_
  change coeff _ _ * piKronecker Q v b = 0
  by_cases h : piKronecker Q v b = 0
  · rw [h, mul_zero]
  · rw [hzero v b h, zero_mul]
public def testMonomial (addr : V → σ →₀ ℕ) (incl : B → V) (b : ι → B) :
    MvPolynomial (ι × σ) k :=
  monomial (joint addr (incl ∘ b)) 1
public def inflate (addr : V → σ →₀ ℕ) (incl : B → V)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) :
    Matrix ((ι → B) × D) ((ι → V) × R) k :=
  Matrix.of fun x y => coeffRow addr (testMonomial addr incl x.1 * F x.2 y.2) y.1
private theorem pairing_test [DecidableEq V] {addr : V → σ →₀ ℕ}
    (ha : Function.Injective addr) (incl : B → V) (proj : Matrix B V k)
    (hp : ∀ b v, proj b v = if incl b = v then 1 else 0)
    (P : ι → Matrix V B k) (b c : ι → B) (t : k) :
    (coeffRow addr (testMonomial addr incl b * C t) ᵥ* piKronecker P) c =
      piKronecker (fun i => proj * P i) b c * t := by
  classical
  rw [mul_comm _ (C t), testMonomial, C_mul_monomial, mul_one]
  simp [Matrix.vecMul, dotProduct, coeffRow, coeff_monomial, (joint_injective (ι := ι) ha).eq_iff,
    piKronecker_apply, Matrix.mul_apply, hp, mul_comm t]
variable [Fintype R]
private theorem pairing_product (addr : V → σ →₀ ℕ) (incl : B → V)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) (S : Matrix R D k) (P : ι → Matrix V B k)
    (b c : ι → B) (d d' : D) :
    (coeffRow addr (testMonomial addr incl b * (F * S.map (C (σ := ι × σ))) d d')
      ᵥ* piKronecker P) c =
      (inflate addr incl F * (piKronecker P ⊗ₖ S)) (b, d) (c, d') := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, Fintype.sum_prod_type,
    Matrix.vecMul, dotProduct, inflate, Matrix.of_apply, coeffRow, coeff_sum, Finset.sum_mul,
    Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, mul_comm _ (C (S r d')), coeff_C_mul]
  ac_rfl
theorem inflate_correct [DecidableEq V] {addr : V → σ →₀ ℕ}
    (ha : Function.Injective addr) (incl : B → V) (proj : Matrix B V k)
    (hp : ∀ b v, proj b v = if incl b = v then 1 else 0)
    (f : ι → σ → MvPolynomial σ k)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) (S : Matrix R D k) (target : Matrix D D k)
    (P Q : ι → Matrix V B k)
    (hP : ∀ i, P i = substMatrix addr (f i) * Q i)
    (h : ∀ (b : ι → B) (d d' : D),
      let g := testMonomial addr incl b *
        ((F * S.map (C (σ := ι × σ))) d d' - C (target d d'))
      (∀ m ∈ g.support, m ∈ Set.range (joint addr)) ∧
      ∀ v c, piKronecker Q v c ≠ 0 → (inBlocks f g).coeff (joint addr v) = 0) :
    inflate addr incl F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun i => proj * P i) ⊗ₖ target := by
  ext ⟨b, d⟩ ⟨c, d'⟩
  rw [← pairing_product, Matrix.kronecker_apply, ← pairing_test ha incl proj hp]
  obtain ⟨hs, hz⟩ := h b d d'
  have H := pairing_zero ha f P Q hP _ hs hz
  rw [mul_sub, coeffRow_sub, Matrix.sub_vecMul, sub_eq_zero] at H
  exact congrFun H c
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient ===
section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]
@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]
theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]
theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m
theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Orbit ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.ABC.Witt
public def centerVar (p s : ℕ) [NeZero s] :
    W p s (MvPolynomial (Slot s) (ZMod p)) :=
  W.mk fun j => X (Slot.central j)
public structure Orbit (p s : ℕ) [Fact p.Prime] [NeZero s] where
  point : G s ℤ → Slot s → MvPolynomial (Slot s) (ZMod p)
  deg g v : Deg (carnot p) (carnot p v) (point g v)
  tri g (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      coeff m (aeval (point g) (monomial n (1 : ZMod p))) = if n = m then 1 else 0
  center (g : G s ℤ) : ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point (g * central s y))) θ = y + centerVar p s
  line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (g * simple i x) v)
public def OrbitStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s], Nonempty (Orbit p s)
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketFrame ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
public def Orbit.pointMat (o : Orbit p s) (q : ℕ) (g : G s ℤ) :
    Matrix (Ambient p s q) (Ambient p s q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val
public def testProj (p s q : ℕ) (a : ℝ) :
    Matrix (Aperture p s q a) (Ambient p s q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0
omit [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p s q a) (v : Ambient p s q) :
    testProj p s q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl
public structure FrameData (o : Orbit p s) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p s q a)
  frame : G s ℤ → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)
  left_inv (g : G s ℤ) : testProj p s q a * frame g = 1
  liftAmbient (g : G s ℤ)
      (P : Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p s q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)
public def FrameData.packet {o : Orbit p s} {q : ℕ} {a : ℝ}
    (d : FrameData o q a) : Packet (G s ℤ) p where
  V := Ambient p s q
  B := Aperture p s q a
  inhB := d.nonempty
  π := testProj p s q a
  F := d.frame
  left_inv := d.left_inv
public def FrameStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s] (o : Orbit p s)
    (q : ℕ) (a : ℝ), 2 ≤ s → s^3 ≤ q → 0 < a → a ≤ 1/4 →
    ∃ d : FrameData o q a, d.packet.Strong a q
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsBasic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
@[simp] theorem Deg.zero : Deg w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem Deg.add (hf : Deg w d f) (hg : Deg w d g) : Deg w d (f + g) :=
  OnSupp.add hf hg
theorem Deg.neg {f : MvPolynomial σ K} (hf : Deg w d f) : Deg w d (-f) :=
  OnSupp.neg hf
theorem Deg.sub {f g : MvPolynomial σ K} (hf : Deg w d f) (hg : Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg
theorem Deg.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Deg w d (p i)) :
    Deg w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem Deg.smul {M : Type*} [SMulZeroClass M R] (hf : Deg w d f) (c : M) :
    Deg w d (c • f) := OnSupp.smul hf c
theorem Deg.C_mul (hf : Deg w d f) (r : R) : Deg w d (C r * f) := OnSupp.C_mul hf r
theorem Deg.map (hf : Deg w d f) (φ : R →+* S) : Deg w d (map φ f) := OnSupp.map hf φ
theorem Deg.keep (hf : Deg w d f) (P : (σ →₀ ℕ) → Prop) : Deg w d (keep P f) :=
  OnSupp.keep hf P
theorem Deg.monomial {r : R} (h : Finsupp.weight w m ≤ d) :
    Deg w d (monomial m r) := OnSupp.monomial h
theorem Deg.C {r : R} (h : 0 ≤ d) : Deg w d (C r) :=
  Deg.monomial (by rw [map_zero]; exact h)
theorem Deg.one (h : 0 ≤ d) : Deg w d (1 : MvPolynomial σ R) := Deg.C h
theorem Deg.X {i : σ} (h : w i ≤ d) : Deg w d (X i : MvPolynomial σ R) :=
  Deg.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem Deg.coeff_eq_zero (hf : Deg w d f) (h : d < Finsupp.weight w m) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
theorem Deg.constantCoeff_eq_zero (hf : Deg w d f) (h : d < 0) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem Deg.mul (hf : Deg w d f) (hg : Deg w e g) : Deg w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
theorem Deg.add_weight (hf : Deg w d f) (hg : Deg v e f) : Deg (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)
theorem Deg.scaled (hf : Deg w d f) {c : ℝ} (hc : 0 ≤ c) :
    Deg (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
theorem Deg.pow (hf : Deg w d f) (n : ℕ) : Deg w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Deg.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
theorem Deg.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Deg w (d i) (p i)) : Deg w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Deg.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem Deg.mono (hf : Deg w d f) (h : d ≤ e) : Deg w e f :=
  fun m hm => (hf m hm).trans h
theorem Deg.mono_weight (hf : Deg w d f) (h : ∀ i, v i ≤ w i) : Deg v d f :=
  fun m hm => (weight_mono h m).trans (hf m hm)
@[simp] theorem Low.zero : Low w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem Low.add (hf : Low w d f) (hg : Low w d g) : Low w d (f + g) :=
  OnSupp.add hf hg
theorem Low.neg {f : MvPolynomial σ K} (hf : Low w d f) : Low w d (-f) :=
  OnSupp.neg hf
theorem Low.sub {f g : MvPolynomial σ K} (hf : Low w d f) (hg : Low w d g) :
    Low w d (f - g) := OnSupp.sub hf hg
theorem Low.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Low w d (p i)) :
    Low w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem Low.smul {M : Type*} [SMulZeroClass M R] (hf : Low w d f) (c : M) :
    Low w d (c • f) := OnSupp.smul hf c
theorem Low.C_mul (hf : Low w d f) (r : R) : Low w d (C r * f) := OnSupp.C_mul hf r
theorem Low.map (hf : Low w d f) (φ : R →+* S) : Low w d (map φ f) := OnSupp.map hf φ
theorem Low.keep (hf : Low w d f) (P : (σ →₀ ℕ) → Prop) : Low w d (keep P f) :=
  OnSupp.keep hf P
theorem Low.monomial {r : R} (h : d ≤ Finsupp.weight w m) :
    Low w d (monomial m r) := OnSupp.monomial h
theorem Low.C {r : R} (h : d ≤ 0) : Low w d (C r) :=
  Low.monomial (by rw [map_zero]; exact h)
theorem Low.one (h : d ≤ 0) : Low w d (1 : MvPolynomial σ R) := Low.C h
theorem Low.X {i : σ} (h : d ≤ w i) : Low w d (X i : MvPolynomial σ R) :=
  Low.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem Low.coeff_eq_zero (hf : Low w d f) (h : Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
theorem Low.constantCoeff_eq_zero (hf : Low w d f) (h : 0 < d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem Low.mul (hf : Low w d f) (hg : Low w e g) : Low w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
theorem Low.add_weight (hf : Low w d f) (hg : Low v e f) : Low (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)
theorem Low.scaled (hf : Low w d f) {c : ℝ} (hc : 0 ≤ c) :
    Low (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
theorem Low.pow (hf : Low w d f) (n : ℕ) : Low w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Low.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
theorem Low.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Low w (d i) (p i)) : Low w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Low.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem Low.mono (hf : Low w d f) (h : e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)
theorem Low.mono_weight (hf : Low w d f) (h : ∀ i, w i ≤ v i) : Low v d f :=
  fun m hm => (hf m hm).trans (weight_mono h m)
@[simp] theorem High.zero : High w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem High.add (hf : High w d f) (hg : High w d g) : High w d (f + g) :=
  OnSupp.add hf hg
theorem High.neg {f : MvPolynomial σ K} (hf : High w d f) : High w d (-f) :=
  OnSupp.neg hf
theorem High.sub {f g : MvPolynomial σ K} (hf : High w d f) (hg : High w d g) :
    High w d (f - g) := OnSupp.sub hf hg
theorem High.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, High w d (p i)) :
    High w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem High.smul {M : Type*} [SMulZeroClass M R] (hf : High w d f) (c : M) :
    High w d (c • f) := OnSupp.smul hf c
theorem High.C_mul (hf : High w d f) (r : R) : High w d (C r * f) := OnSupp.C_mul hf r
theorem High.map (hf : High w d f) (φ : R →+* S) : High w d (map φ f) := OnSupp.map hf φ
theorem High.keep (hf : High w d f) (P : (σ →₀ ℕ) → Prop) : High w d (keep P f) :=
  OnSupp.keep hf P
theorem High.monomial {r : R} (h : d < Finsupp.weight w m) :
    High w d (monomial m r) := OnSupp.monomial h
theorem High.C {r : R} (h : d < 0) : High w d (C r) :=
  High.monomial (by rw [map_zero]; exact h)
theorem High.one (h : d < 0) : High w d (1 : MvPolynomial σ R) := High.C h
theorem High.X {i : σ} (h : d < w i) : High w d (X i : MvPolynomial σ R) :=
  High.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem High.coeff_eq_zero (hf : High w d f) (h : Finsupp.weight w m ≤ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_lt.mpr h)
theorem High.constantCoeff_eq_zero (hf : High w d f) (h : 0 ≤ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem High.mul (hf : High w d f) (hg : High w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add hm hn
theorem High.add_weight (hf : High w d f) (hg : High v e f) : High (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_lt_add (hf m hm) (hg m hm)
theorem High.scaled (hf : High w d f) {c : ℝ} (hc : 0 < c) :
    High (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
theorem High.mono (hf : High w d f) (h : e ≤ d) : High w e f :=
  fun m hm => h.trans_lt (hf m hm)
theorem High.mono_weight (hf : High w d f) (h : ∀ i, w i ≤ v i) : High v d f :=
  fun m hm => (hf m hm).trans_le (weight_mono h m)
@[simp] theorem Homog.zero : Homog w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem Homog.add (hf : Homog w d f) (hg : Homog w d g) : Homog w d (f + g) :=
  OnSupp.add hf hg
theorem Homog.neg {f : MvPolynomial σ K} (hf : Homog w d f) : Homog w d (-f) :=
  OnSupp.neg hf
theorem Homog.sub {f g : MvPolynomial σ K} (hf : Homog w d f) (hg : Homog w d g) :
    Homog w d (f - g) := OnSupp.sub hf hg
theorem Homog.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Homog w d (p i)) :
    Homog w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem Homog.smul {M : Type*} [SMulZeroClass M R] (hf : Homog w d f) (c : M) :
    Homog w d (c • f) := OnSupp.smul hf c
theorem Homog.C_mul (hf : Homog w d f) (r : R) : Homog w d (C r * f) := OnSupp.C_mul hf r
theorem Homog.map (hf : Homog w d f) (φ : R →+* S) : Homog w d (map φ f) := OnSupp.map hf φ
theorem Homog.keep (hf : Homog w d f) (P : (σ →₀ ℕ) → Prop) : Homog w d (keep P f) :=
  OnSupp.keep hf P
theorem Homog.monomial {r : R} (h : Finsupp.weight w m = d) :
    Homog w d (monomial m r) := OnSupp.monomial h
theorem Homog.C {r : R} (h : 0 = d) : Homog w d (C r) :=
  Homog.monomial (by rw [map_zero]; exact h)
theorem Homog.one (h : 0 = d) : Homog w d (1 : MvPolynomial σ R) := Homog.C h
theorem Homog.X {i : σ} (h : w i = d) : Homog w d (X i : MvPolynomial σ R) :=
  Homog.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem Homog.coeff_eq_zero (hf : Homog w d f) (h : Finsupp.weight w m ≠ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf h
theorem Homog.constantCoeff_eq_zero (hf : Homog w d f) (h : 0 ≠ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem Homog.mul (hf : Homog w d f) (hg : Homog w e g) : Homog w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact congrArg₂ (· + ·) hm hn
theorem Homog.add_weight (hf : Homog w d f) (hg : Homog v e f) : Homog (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact congrArg₂ (· + ·) (hf m hm) (hg m hm)
theorem Homog.scaled (hf : Homog w d f) (c : ℝ) :
    Homog (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  rw [hf m hm]
theorem Homog.pow (hf : Homog w d f) (n : ℕ) : Homog w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Homog.one rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
theorem Homog.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Homog w (d i) (p i)) : Homog w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Homog.one rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem Homog.deg (hf : Homog w d f) : Deg w d f :=
  fun m hm => (hf m hm).le
theorem Homog.low (hf : Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge
theorem Homog.of (hg : Deg w d f) (hl : Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)
theorem High.low (hf : High w d f) : Low w d f :=
  fun m hm => (hf m hm).le
theorem Low.high (hf : Low w d f) (h : e < d) : High w e f :=
  fun m hm => h.trans_le (hf m hm)
theorem High.eq_zero (hf : High w d f) (hd : Deg w d f) : f = 0 := by
  by_contra h
  obtain ⟨m, hm⟩ := support_nonempty.mpr h
  exact (hf m hm).not_ge (hd m hm)
theorem Low.any (hw : ∀ i, 0 ≤ w i) : Low w 0 f :=
  fun m _ => weight_nonneg hw m
theorem High.mul_low (hf : High w d f) (hg : Low w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add_of_lt_of_le hm hn
theorem Low.mul_high (hf : Low w d f) (hg : High w e g) : High w (d + e) (f * g) := by
  rw [mul_comm, add_comm]
  exact hg.mul_low hf
theorem High.mul_right (hf : High w d f) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul_low (Low.any hw)
theorem High.mul_left (hg : High w d g) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw
theorem Low.mul_right (hf : Low w d f) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul (Low.any hw)
theorem Low.mul_left (hg : Low w d g) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw
theorem Deg.sub_weight (hf : Deg w d f) (hg : Low v e f) : Deg (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)
theorem Low.sub_weight (hf : Low w d f) (hg : Deg v e f) : Low (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)
theorem High.pow (hf : High w d f) {n : ℕ} (hn : 0 < n) : High w (n * d) (f ^ n) := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (hf.low.pow n).mul_high hf
theorem deg_one_nat_iff (n : ℕ) : Deg 1 n f ↔ f.totalDegree ≤ n := by
  simp only [Deg, OnSupp, weight_one, Nat.cast_le, totalDegree, Finset.sup_le_iff]
  rfl
theorem Deg.total (f : MvPolynomial σ R) : Deg 1 f.totalDegree f :=
  (deg_one_nat_iff _).mpr le_rfl
theorem deg_one_iff (hd : 0 ≤ d) : Deg 1 d f ↔ (f.totalDegree : ℝ) ≤ d := by
  refine ⟨fun h => ?_, fun h => (Deg.total f).mono h⟩
  rw [← Nat.le_floor_iff hd, ← deg_one_nat_iff]
  intro m hm
  have hm' := h m hm
  rwa [weight_one, Nat.cast_le, Nat.le_floor_iff hd, ← weight_one]
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.JetDecode ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {s p q n : ℕ} {a : ℝ}
public def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot s) : ℝ :=
  if x.1 = i then carnot p x.2 else 0
theorem weight_channelWt (i : Fin n) (m : (Fin n × Slot s) →₀ ℕ) :
    weight (channelWt p i) m = weight (carnot p) (m.curry i) := by
  rw [weight_eq_sum_curry, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channelWt]
  · intro j _ hj
    simp [channelWt, hj, weight_apply]
private theorem test_deg (ha : a ≤ 1) (b : Fin n → Aperture p s q a) (i : Fin n) :
    Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1))
      (testMonomial (k := ZMod p) Subtype.val (Aperture.embed ha) b) := by
  apply Deg.monomial
  rw [weight_channelWt, joint, curry_joinAddEquiv]
  exact (b i).carnot_le ha
private theorem support_tested (ha : a ≤ 1) (b : Fin n → Aperture p s q a)
    {f : MvPolynomial (Fin n × Slot s) (ZMod p)}
    (hf : ∀ i, Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1)) f) :
    ∀ m ∈ (testMonomial Subtype.val (Aperture.embed ha) b * f).support,
      m ∈ Set.range (joint (Subtype.val : Ambient p s q → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i, ?_⟩, joinAddEquiv_curry _⟩
  rw [← weight_channelWt i m]
  refine ((test_deg ha b i).mul (hf i) m hm).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num
private theorem joint_budget (ha : 0 ≤ a) {β : ℝ}
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (v : Fin n → Ambient p s q)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ a * q * (p : ℝ)^(s-1)) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ)^(s-1) := by
  let aperture := a * q * (p : ℝ)^(s-1)
  let cutoff := 4 * (s : ℝ)^2 * q * (p : ℝ)^(s-1)
  have ha' : 0 ≤ aperture := by dsimp [aperture]; positivity
  rw [joint, weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (aperture + if j ∈ J then cutoff else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact (weight_smallWt_le p (v j).val).trans
          ((v j).property.trans (le_add_of_nonneg_left ha'))
      · rw [add_zero]
        exact hv j ‹_›
    _ = n * aperture + J.card * cutoff := by
      simp [Finset.sum_add_distrib]
    _ ≤ n * aperture + β * n * cutoff := by
      have : 0 ≤ cutoff := by dsimp [cutoff]; positivity
      gcongr
    _ = _ := by dsimp [aperture, cutoff]; ring
variable [Fact p.Prime] [NeZero s] {o : Orbit p s}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}
public def Residual (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot s) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)
theorem readJets (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (g : Fin n → G s ℤ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)))
    (S : Matrix Row Col (ZMod p)) (target : Matrix Col Col (ZMod p))
    (P : Fin n → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p))
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (hP : ∀ j ∉ J, P j = fr.frame (g j))
    (h : ∀ d d', Residual q o g radius
      ((F * S.map (C (σ := Fin n × Slot s))) d d' - C (target d d'))) :
    inflate Subtype.val (Aperture.embed (p := p) (s := s) (q := q) ha') F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun j => testProj p s q a * P j) ⊗ₖ target := by
  choose Q hQ hgood using fun j => fr.liftAmbient (g j) (P j)
  refine inflate_correct Subtype.val_injective _ _ (testProj_apply ha')
    (fun j => o.point (g j)) F S target P Q ?_ ?_
  · exact hQ
  intro b d d'
  refine ⟨support_tested ha' b (h d d').1, ?_⟩
  intro v c nz
  change ∏ j, Q j (v j) (c j) ≠ 0 at nz
  rw [Finset.prod_ne_zero_iff] at nz
  rw [map_mul]
  apply ((h d d').2.mul_left (fun x => smallWt_nonneg ..)).coeff_eq_zero
  refine (joint_budget ha J hJ v ?_).trans hr
  intro j hj
  exact le_of_not_gt fun hx =>
    nz j (Finset.mem_univ j) (hgood j (hP j hj) (v j) hx (c j))
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt.W
variable {p s : ℕ} {R : Type*} [CommRing R]
public def single (i : ℕ) (r : R) : W p s R :=
  mk fun j => if j.val = i then r else 0
@[simp] theorem slot_single (i : ℕ) (r : R) (j : Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl
variable [Fact p.Prime]
section
open WittVector MvPolynomial
private theorem teich_pow_isPoly (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp
private theorem frob_teich (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this
private theorem iterate_frob_teich (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_teich, pow_succ, pow_mul]
private theorem single_eq_full (i : ℕ) (r : R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  apply W.ext; intro j
  rw [slot_single, slot_ofFull]
  generalize j.val = n
  by_cases h : n < i
  · rw [if_neg (ne_of_lt h), iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [if_neg (by omega), teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]
end
private theorem ofFull_full (x : W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  apply W.ext; intro _; rw [slot_ofFull, TruncatedWittVector.coeff_out]; rfl
theorem slot_add_of_disjoint (x y : W p s R)
    (h : ∀ j, x.slot j = 0 ∨ y.slot j = 0) (i : Fin s) :
    (x + y).slot i = x.slot i + y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl
private theorem slot_sum_single (t : Finset (Fin s)) (f : Fin s → R) (i : Fin s) :
    (∑ j ∈ t, single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, slot_add_of_disjoint]
    · by_cases h : i = j
      · subst i; simp [ih, hj]
      · simp [ih, h, (mt Fin.ext h)]
    intro k
    rw [slot_single, ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (if_neg hj)
    · exact Or.inl rfl
theorem sum_single (x : W p s R) :
    (∑ j : Fin s, single j.val (x.slot j)) = x := by
  apply W.ext; intro _; simp [slot_sum_single]
@[simp] theorem single_zero (i : ℕ) :
    single (p := p) (s := s) i (0 : R) = 0 := by apply W.ext; intro _; simp
theorem teich_mul_single (r : R) (i : ℕ) (t : R) :
    teich (p := p) (s := s) r * single i t = single i (r^(p^i) * t) := by
  change ofFull (WittVector.teichmuller p r) * _ = _
  rw [mul_comm, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left, iterate_frob_teich, ← map_mul,
    mul_comm t]
theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  conv_lhs => rw [← sum_single x, Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single, if_pos (Finset.mem_univ _)]
theorem single_mul_single [CharP R p] (i j : ℕ) (r t : R) :
    single (p := p) (s := s) i r * single j t =
      single (i+j) (r^(p^j) * t^(p^i)) := by
  rw [single_eq_full, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul, iterate_frob_teich, iterate_frob_teich, ← map_mul]
variable {m n : ℕ} {x y : W p s R}
public def ideal (n : ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))
theorem mem_ideal : x ∈ ideal n ↔ Starts n x := by
  rw [ideal, RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val, lt_min hj j.isLt⟩) h
    rw [slot_trunc, slot_zero] at this
    exact this
  · intro h
    apply W.ext; intro j
    rw [slot_trunc, slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))
theorem starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have : j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h
omit [Fact p.Prime] in
theorem starts_zero : Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)
namespace Starts
theorem zero : Starts n (0 : W p s R) :=
  mem_ideal.mp (Ideal.zero_mem _)
omit [Fact p.Prime] in
theorem mono (hx : Starts n x) (h : m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)
theorem eq_zero (hx : Starts n x) (h : s ≤ n) : x = 0 := by
  apply W.ext; intro j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)
theorem add (hx : Starts n x) (hy : Starts n y) : Starts n (x + y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
theorem neg (hx : Starts n x) : Starts n (-x) :=
  mem_ideal.mp (neg_mem (mem_ideal.mpr hx))
theorem sub (hx : Starts n x) (hy : Starts n y) : Starts n (x - y) :=
  mem_ideal.mp (sub_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
theorem sum {ι : Type*} {t : Finset ι} {f : ι → W p s R}
    (h : ∀ i ∈ t, Starts n (f i)) : Starts n (∑ i ∈ t, f i) :=
  mem_ideal.mp (sum_mem fun i hi => mem_ideal.mpr (h i hi))
theorem mul_right (hx : Starts n x) (y : W p s R) : Starts n (x * y) :=
  mem_ideal.mp (Ideal.mul_mem_right y _ (mem_ideal.mpr hx))
open WittVector in
private theorem iff_v : Starts n x ↔
    ∃ z, x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨⟨fun k => (mathEquiv x).out.coeff (k+n)⟩, ?_⟩
    apply W.ext; intro ⟨j, hj⟩
    rw [slot_ofFull]
    by_cases hj' : j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk, iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull, iterate_verschiebung_coeff_eq_zero _ hi]
theorem mul [CharP R p] (hx : Starts m x) (hy : Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul, WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩
theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx
open WittVector in
private theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h,
    add_coeff_zero]
end Starts
theorem ideal_mul [CharP R p] (m n : ℕ) :
    (ideal m : Ideal (W p s R)) * ideal n ≤ ideal (m + n) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  exact mem_ideal.mpr ((mem_ideal.mp ha).mul (mem_ideal.mp hb))
theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    apply W.ext; intro j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]
section
variable [CharP R p]
theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)
theorem ideal_one_pow : (ideal 1 : Ideal (W p s R)) ^ s = 0 := by
  have h (n : ℕ) : (ideal 1 : Ideal (W p s R)) ^ n ≤ ideal n := by
    induction n with
    | zero => intro x _; exact mem_ideal.mpr starts_zero
    | succ n ih => rw [pow_succ]; exact le_trans (Ideal.mul_mono_left ih) (ideal_mul n 1)
  exact bot_unique fun x hx => (mem_ideal.mp (h _ hx)).eq_zero le_rfl
omit [CharP R p] in
@[simp] theorem base_teich [NeZero s] (r : R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]
theorem isUnit_iff [NeZero s] (x : W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base, fun h => ?_⟩
  have ht : IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn : IsNilpotent (x - teich (base x)) :=
    ⟨s, pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)
theorem slot_p_mul (x : W p s R) (i : Fin s) :
    ((p : W p s R) * x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1, by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [if_pos (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i
theorem p_dvd_iff [NeZero s] [PerfectRing R p] (x : W p s R) :
    (p : W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply, slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h : i.val + 1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  apply W.ext; intro ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [if_neg (lt_irrefl _)]; exact hx
  | succ i =>
    rw [if_pos (Nat.zero_lt_succ _)]
    simp [hi]
end
end OAI.NumberTheory.ABC.Witt.W
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.OrbitNormal ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.NormalForm
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
variable {p s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
variable {l h : G s (W p s R)}
section
public def IsL (l : G s (W p s R)) : Prop :=
  ∀ (r : Root s) (j : Fin s), r.step ≤ j.val → (entry l r).slot j = 0
public def IsH (h : G s (W p s R)) : Prop :=
  ∀ r : Root s, W.Starts r.step (entry h r)
theorem IsL.one : IsL (1 : G s (W p s R)) := by
  intro r j _
  rw [entry_one, W.slot_zero]
theorem IsH.one : IsH (1 : G s (W p s R)) := by
  intro r
  rw [entry_one]
  exact W.Starts.zero
theorem IsL.map (hl : IsL l) (f : F) : IsL (Unitriangular.map (W.map f) l) := by
  intro r j hj
  rw [entry_map, W.slot_map, hl r j hj, map_zero]
theorem IsH.map (hh : IsH h) (f : F) : IsH (Unitriangular.map (W.map f) h) := by
  intro r j hj
  rw [entry_map, W.slot_map, hh r j hj, map_zero]
theorem IsL.central_mul [NeZero s] (hl : IsL l) (y : W p s R) :
    IsL (central s y * l) := by
  intro r j hj
  have h : Root.top s ≠ r := by
    rintro rfl
    rw [Root.step_top] at hj
    exact j.isLt.not_ge hj
  rw [entry_central_mul, if_neg h, zero_add, hl r j hj]
theorem isH_simple [NeZero s] (i : Fin s) {x : W p s R} (hx : W.base x = 0) :
    IsH (simple i x) := by
  intro r
  rw [entry_simple]
  split
  · next e => rw [← e, Root.step_simple, W.starts_one_iff, hx]
  · exact W.Starts.zero
theorem IsH.mul [CharP R p] {h₁ h₂ : G s (W p s R)}
    (hh₁ : IsH h₁) (hh₂ : IsH h₂) : IsH (h₁ * h₂) := by
  intro r
  rw [entry_mul]
  refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
  rw [← r.step_add k]
  exact (hh₁ _).mul (hh₂ _)
public def lo (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then x.slot j else 0
public def hi (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then 0 else x.slot j
omit [Fact p.Prime] in
@[simp] theorem slot_lo (n : ℕ) (x : W p s R) (j : Fin s) :
    (lo n x).slot j = if j.val < n then x.slot j else 0 := rfl
omit [Fact p.Prime] in
@[simp] theorem slot_hi (n : ℕ) (x : W p s R) (j : Fin s) :
    (hi n x).slot j = if j.val < n then 0 else x.slot j := rfl
theorem lo_add_hi (n : ℕ) (x : W p s R) : lo n x + hi n x = x := by
  apply W.ext; intro j
  rw [W.slot_add_of_disjoint, slot_lo, slot_hi]
  · split
    · exact add_zero _
    · exact zero_add _
  · intro j
    rw [slot_lo, slot_hi]
    split
    · exact .inr rfl
    · exact .inl rfl
theorem lo_hi_add {n : ℕ} {x y : W p s R}
    (hx : ∀ j : Fin s, n ≤ j.val → x.slot j = 0)
    (hy : W.Starts n y) :
    lo n (x + y) = x ∧ hi n (x + y) = y := by
  have hd : ∀ j, x.slot j = 0 ∨ y.slot j = 0 := by
    intro j
    rcases lt_or_ge j.val n with h | h
    · exact .inr (hy j h)
    · exact .inl (hx j h)
  constructor
  · apply W.ext; intro j
    rw [slot_lo, W.slot_add_of_disjoint _ _ hd]
    split
    · next h => rw [hy j h, add_zero]
    · next h => rw [hx j (not_lt.mp h)]
  · apply W.ext; intro j
    rw [slot_hi, W.slot_add_of_disjoint _ _ hd]
    split
    · next h => rw [hy j h]
    · next h => rw [hx j (not_lt.mp h), zero_add]
end
public def splice (g : G s (W p s R)) (r : Root s) : W p s R :=
  entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
    hi (r.right k).step (splice g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k
theorem splice_eq (g : G s (W p s R)) (r : Root s) :
    splice g r = entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
      hi (r.right k).step (splice g (r.right k)) := by
  rw [splice]
public def N (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => lo r.step (splice g r)
public def tail (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => hi r.step (splice g r)
theorem entry_N (g : G s (W p s R)) (r : Root s) :
    entry (N g) r = lo r.step (splice g r) :=
  entry_ofEntry _ _
theorem entry_tail (g : G s (W p s R)) (r : Root s) :
    entry (tail g) r = hi r.step (splice g r) :=
  entry_ofEntry _ _
theorem isL_N (g : G s (W p s R)) : IsL (N g) := by
  intro r j hj
  rw [entry_N, slot_lo, if_neg hj.not_gt]
theorem isH_tail (g : G s (W p s R)) : IsH (tail g) := by
  intro r j hj
  rw [entry_tail, slot_hi, if_pos hj]
theorem factor (g : G s (W p s R)) : N g * tail g = g := by
  apply entry_ext
  intro r
  rw [entry_mul]
  simp only [entry_N, entry_tail]
  rw [lo_add_hi, splice_eq, sub_add_cancel]
theorem splice_mul (hl : IsL l) (hh : IsH h) (r : Root s) :
    splice (l * h) r = entry l r + entry h r := by
  induction r using (measure Root.step).wf.induction with
  | h r ih =>
    rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
      (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]
theorem N_unique (hl : IsL l) (hh : IsH h) : N (l * h) = l := by
  apply entry_ext
  intro r
  rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]
theorem tail_unique (hl : IsL l) (hh : IsH h) : tail (l * h) = h := by
  have hf := factor (l * h)
  rw [N_unique hl hh] at hf
  exact mul_left_cancel hf
theorem map_N (f : F) (g : G s (W p s R)) :
    Unitriangular.map (W.map f) (N g) = N (Unitriangular.map (W.map f) g) := by
  have hf := N_unique ((isL_N g).map f) ((isH_tail g).map f)
  rw [← map_mul, factor] at hf
  exact hf.symm
theorem IsL.N_eq_self (hl : IsL l) : N l = l := by
  simpa only [mul_one] using N_unique hl .one
@[simp] theorem N_one : N (1 : G s (W p s R)) = 1 :=
  IsL.one.N_eq_self
theorem isH_of_N_eq_one {g : G s (W p s R)} (h : N g = 1) : IsH g := by
  rw [← factor g, h, one_mul]
  exact isH_tail g
section
variable [CharP R p]
theorem N_mul_right (g : G s (W p s R)) (hh : IsH h) : N (g * h) = N g := by
  have hf := N_unique (isL_N g) ((isH_tail g).mul hh)
  rw [← mul_assoc, factor] at hf
  exact hf
@[simp] theorem N_mul_N (g g' : G s (W p s R)) : N (g * N g') = N (g * g') := by
  rw [← N_mul_right _ (isH_tail g'), mul_assoc, factor]
theorem IsH.inv (hh : IsH h) : IsH h⁻¹ := by
  apply isH_of_N_eq_one
  rw [← N_mul_right _ hh, inv_mul_cancel, N_one]
end
public def coords (g : G s (W p s R)) (v : Slot s) : R :=
  (entry g v.root).slot v.idx
public def cell (p : ℕ) [Fact p.Prime] (x : Slot s → R) : G s (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < r.step then x ⟨r, j, h⟩ else 0
theorem slot_cell (x : Slot s → R) (r : Root s) (j : Fin s) :
    (entry (cell p x) r).slot j = if h : j.val < r.step then x ⟨r, j, h⟩ else 0 := by
  rw [cell, entry_ofEntry]
theorem isL_cell (x : Slot s → R) : IsL (cell p x) := by
  intro r j hj
  rw [slot_cell, dif_neg hj.not_gt]
@[simp] theorem coords_cell (x : Slot s → R) : coords (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dif_pos v.lt]
theorem IsL.cell_coords (hl : IsL l) : cell p (coords l) = l := by
  apply entry_ext
  intro r
  apply W.ext; intro j
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm
@[simp] theorem N_cell (x : Slot s → R) : N (cell p x) = cell p x :=
  (isL_cell x).N_eq_self
@[simp] theorem cell_coords_N (g : G s (W p s R)) :
    cell p (coords (N g)) = N g :=
  (isL_N _).cell_coords
theorem map_coords (f : F) (g : G s (W p s R)) (v : Slot s) :
    f (coords g v) = coords (Unitriangular.map (W.map f) g) v := rfl
theorem map_cell (f : F) (x : Slot s → R) :
    Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) := by
  apply entry_ext
  intro r
  apply W.ext; intro j
  rw [entry_map, W.slot_map, slot_cell, slot_cell]
  split
  · rfl
  · rw [map_zero]
end OAI.NumberTheory.ABC.Decoder.NormalForm
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Eval ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R A B : Type*}
variable [CommRing R] [CommRing A] [CommRing B]
@[simp] theorem slot_wx (i : σ) (j : Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i, j) := rfl
@[simp] theorem waeval_wx (f : WP σ s R) :
    waeval (p := p) wx f = f := aeval_X_left_apply f
section
variable [Algebra R A]
@[simp] theorem waeval_X (x : σ → W p s A) (i : σ × Fin s) :
    waeval (R := R) x (X i) = (x i.1).slot i.2 :=
  aeval_X ..
@[simp] theorem waeval_C (x : σ → W p s A) (a : R) :
    waeval x (C a) = algebraMap R A a :=
  aeval_C ..
theorem waeval_monomial (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (a : R) :
    waeval x (monomial m a) =
      algebraMap R A a * m.prod fun i k => (x i.1).slot i.2 ^ k :=
  aeval_monomial ..
theorem waeval_congr {x y : σ → W p s A} (h : ∀ i, x i = y i) (f : WP σ s R) :
    waeval x f = waeval y f := by rw [funext h]
end
variable [Fact p.Prime]
@[simp] theorem waeval_zero [Algebra R A] (f : WP σ s R) :
    waeval (0 : σ → W p s A) f = algebraMap R A (constantCoeff f) := by
  simp [waeval]
@[simp] theorem waeval_zero' [Algebra R A] (f : WP σ s R) :
    waeval (fun _ => (0 : W p s A)) f = algebraMap R A (constantCoeff f) :=
  waeval_zero f
namespace W
@[simp] theorem map_id (x : W p s R) : map (RingHom.id R) x = x := rfl
theorem map_map {F G : Type*} [FunLike F R A] [RingHomClass F R A]
    [FunLike G A B] [RingHomClass G A B] (g : G) (f : F) (x : W p s R) :
    map g (map f x) = map ((g : A →+* B).comp (f : R →+* A)) x := rfl
theorem map_injective {F : Type*} [FunLike F R A] [RingHomClass F R A] {f : F}
    (h : Function.Injective f) :
    Function.Injective (map (p := p) (s := s) f) := by
  intro _ _ he
  apply ext
  intro j
  apply h
  rw [← slot_map, ← slot_map, he]
@[simp] theorem base_map [NeZero s] {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : W p s R) :
    base (map f x) = f (base x) := rfl
@[simp] theorem map_teich {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  apply W.ext; intro j; simp only [slot_map, slot_teich]; split
  · rfl
  · exact map_zero _
@[simp] theorem algHom_map_C [Algebra R A] (g : MvPolynomial τ R →ₐ[R] A)
    (x : W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  apply W.ext; intro j
  simp only [slot_map]
  exact g.commutes _
end W
@[simp] theorem map_waeval_wx [Algebra R A] (x : σ → W p s A) (i : σ) :
    W.map (waeval (R := R) x) (wx i) = x i := by apply W.ext; intro _; simp
@[simp] theorem map_map_wx (g : R →+* A) (i : σ) :
    W.map (p := p) (s := s) (map g) (wx i) = wx i := by apply W.ext; intro _; simp
@[simp] theorem map_map_map_C (g : R →+* A) (x : W p s R) :
    W.map (map (σ := σ) g) (W.map C x) = W.map C (W.map g x) := by apply W.ext; intro _; simp
theorem algHom_waeval [Algebra R A] [Algebra R B] (g : A →ₐ[R] B)
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) f :=
  comp_aeval_apply ..
theorem ringHom_waeval [Algebra R A] {S : Type*} [CommRing S] [Algebra S B]
    (g : A →+* B) (g₀ : R →+* S)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval, aeval_eq_eval₂Hom, map_eval₂Hom, W.slot_map, eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]
theorem ringHom_waeval_self (g : R →+* A) (x : σ → W p s R) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g f) :=
  ringHom_waeval g g (fun _ => rfl) x f
theorem map_waeval (g : R →+* A) (x : σ → W p s (MvPolynomial τ R)) (f : WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f
variable (p) in
theorem algHom_eq_waeval [Algebra R A] (g : WP σ s R →ₐ[R] A) (f : WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval, waeval_wx]
variable (p) in
theorem algHom_ext_wx [Algebra R A] {g h : WP σ s R →ₐ[R] A}
    (he : ∀ i, W.map g (wx (p := p) i) = W.map h (wx i)) :
    g = h :=
  AlgHom.ext fun f => by rw [algHom_eq_waeval p g, algHom_eq_waeval p h, waeval_congr he]
@[simp] theorem shift_C (z : σ → W p s R) (a : R) :
    shift z (C a) = C a := waeval_C ..
theorem shift_X (z : σ → W p s R) (i : σ × Fin s) :
    shift z (X i) = (W.map C (z i.1) + wx i.1).slot i.2 := waeval_X ..
@[simp] theorem map_shift_wx (z : σ → W p s R) (i : σ) :
    W.map (shift z) (wx i) = W.map C (z i) + wx i := map_waeval_wx ..
@[simp] theorem shift_zero (f : WP σ s R) : shift (p := p) 0 f = f := by
  simp [shift]
theorem algHom_shift [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (z : σ → W p s R) (f : WP σ s R) :
    g (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + W.map g (wx i)) f := by
  simp [shift, algHom_waeval]
theorem waeval_shift [Algebra R A] (x : σ → W p s A)
    (z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + x i) f := by
  simp [algHom_shift]
theorem waeval_shift_self (x z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) = waeval (z + x) f :=
  waeval_shift x z f
theorem shift_shift (y z : σ → W p s R) (f : WP σ s R) :
    shift y (shift z f) = shift (z + y) f := by
  rw [algHom_shift]
  conv_rhs => rw [shift]
  simp only [map_shift_wx, Pi.add_apply, map_add, add_assoc, algebraMap_eq]
@[simp] theorem shift_neg_shift (z : σ → W p s R) (f : WP σ s R) :
    shift (-z) (shift z f) = f := by rw [shift_shift, add_neg_cancel, shift_zero]
@[simp] theorem shift_shift_neg (z : σ → W p s R) (f : WP σ s R) :
    shift z (shift (-z) f) = f := by rw [shift_shift, neg_add_cancel, shift_zero]
theorem shift_injective (z : σ → W p s R) : Function.Injective (shift z) :=
  Function.LeftInverse.injective (shift_neg_shift z)
@[simp] theorem constantCoeff_shift (z : σ → W p s R) (f : WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  simpa using waeval_shift_self 0 z f
theorem map_shift (g : R →+* A) (z : σ → W p s R) (f : WP σ s R) :
    map g (shift z f) = shift (fun i => W.map g (z i)) (map g f) := by
  simp [shift, map_waeval]
@[simp] theorem expandW_C (a : W p s R) :
    expandW (σ := σ) (C a) = W.map C a := eval₂Hom_C ..
@[simp] theorem expandW_X (i : σ) :
    expandW (p := p) (s := s) (R := R) (X i) = wx i := eval₂Hom_X' ..
theorem map_algHom_expandW [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (f : MvPolynomial σ (W p s R)) :
    W.map g (expandW f) =
      eval₂Hom (W.map (algebraMap R A)) (fun i => W.map g (wx i)) f := by
  rw [expandW, map_eval₂Hom]
  rw [show (W.map g).comp (W.map C) = W.map (algebraMap R A)
        from RingHom.ext (W.algHom_map_C g)]
theorem map_waeval_expandW [Algebra R A] (x : σ → W p s A)
    (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval₂Hom (W.map (algebraMap R A)) x f := by
  simp [map_algHom_expandW]
theorem map_waeval_expandW_self (x : σ → W p s R) (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval x f := by
  rw [map_waeval_expandW]
  rw [show W.map (algebraMap R R) = RingHom.id (W p s R) from RingHom.ext fun _ => rfl]
  rfl
theorem map_map_expandW (g : R →+* A) (f : MvPolynomial σ (W p s R)) :
    W.map (map g) (expandW f) = expandW (map (W.map g) f) := by
  rw [expandW, expandW, map_eval₂Hom, eval₂Hom_map_hom]
  rw [show (W.map (map g)).comp (W.map C) = (W.map C).comp (W.map g)
        from RingHom.ext (map_map_map_C (σ := σ × Fin s) g)]
  simp only [map_map_wx]
@[simp] theorem base_wx [NeZero s] (i : σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i, 0) := rfl
theorem base_expandW [NeZero s] (f : MvPolynomial σ (W p s R)) :
    W.base (expandW f) = rename (fun i => (i, (0 : Fin s))) (map W.base f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsSubst ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
variable {v : τ → ℝ}
variable {c : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S} {j : σ → τ}
section
variable {F : Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ : F}
private theorem Deg.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Deg.prod fun i _ => (hx i).pow _
theorem Deg.subst_of_coeff
    (hc : ∀ m ∈ f.support, Deg v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Deg.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Deg.finsuppPow m hx)
theorem Deg.subst (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  refine Deg.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonneg.mpr (hf m hm))
private theorem Low.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Low.prod fun i _ => (hx i).pow _
theorem Low.subst_of_coeff
    (hc : ∀ m ∈ f.support, Low v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Low.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Low.finsuppPow m hx)
theorem Low.subst (hf : Low w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))
theorem High.subst_of_coeff
    (hc : ∀ m ∈ f.support, High v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  rw [as_sum f, map_sum]
  refine High.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul_low (Low.finsuppPow m hx)
theorem High.subst (hf : High w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  refine High.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).high (sub_neg.mpr (hf m hm))
theorem Homog.subst_of_coeff
    (hc : ∀ m ∈ f.support, Homog v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) :=
  Homog.of (Deg.subst_of_coeff (fun m hm => (hc m hm).deg) (fun i => (hx i).deg))
    (Low.subst_of_coeff (fun m hm => (hc m hm).low) (fun i => (hx i).low))
theorem Homog.subst (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) := by
  refine Homog.subst_of_coeff (fun m hm => ?_) hx
  rw [hf m hm, sub_self]
  exact hc _
end
theorem Deg.eval₂Hom (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (c r)) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem Deg.aeval [Algebra R S] (hf : Deg w d f) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Deg.C le_rfl
  · simpa only [aeval_X]
theorem Deg.rename (hf : Deg w d f) (hj : ∀ i, v (j i) ≤ w i) :
    Deg v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Deg.C le_rfl
  · intro i; rw [rename_X]; exact Deg.X (hj i)
theorem Low.eval₂Hom (hf : Low w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem Low.aeval [Algebra R S] (hf : Low w d f) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
theorem Low.rename (hf : Low w d f) (hj : ∀ i, w i ≤ v (j i)) :
    Low v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)
theorem High.eval₂Hom (hf : High w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem High.aeval [Algebra R S] (hf : High w d f) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
theorem High.rename (hf : High w d f) (hj : ∀ i, w i ≤ v (j i)) :
    High v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)
theorem Homog.eval₂Hom (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (c r)) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem Homog.aeval [Algebra R S] (hf : Homog w d f) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Homog.C rfl
  · simpa only [aeval_X]
theorem Homog.rename (hf : Homog w d f) (hj : ∀ i, v (j i) = w i) :
    Homog v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Homog.C rfl
  · intro i; rw [rename_X]; exact Homog.X (hj i)
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Ops ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}
section
open AddMonoidAlgebra
private theorem single_rees (f : MvPolynomial τ R) :
    (∀ a, Deg w a ((single d f).coeff a)) ↔ Deg w d f := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact Deg.zero
private def rees (w : τ → ℝ) :
    Subring (AddMonoidAlgebra (MvPolynomial τ R) ℝ) where
  carrier := {F | ∀ a, Deg w a (F.coeff a)}
  zero_mem' := fun _ => Deg.zero
  one_mem' := (single_rees (d := 0) 1).mpr (Deg.one le_rfl)
  add_mem' hx hy a := (hx a).add (hy a)
  neg_mem' hx a := (hx a).neg
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine Deg.sum fun b _ => ?_
    simpa using (hx b).mul (hy (-b+a))
variable [Fact p.Prime]
private theorem mem_witt_subring {A : Type*} [CommRing A] (S : Subring A) (z : W p s A) :
    z ∈ (W.map S.subtype).range ↔ ∀ j, z.slot j ∈ S := by
  constructor
  · rintro ⟨x,rfl⟩ j; exact (x.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨z.slot j, h j⟩, rfl⟩
private theorem wdeg_iff_rees : WDeg w d x ↔
    W.teich (single d (1 : MvPolynomial τ R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) (rees (R := R) w).subtype).range := by
  rw [mem_witt_subring]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (single_rees _).symm
theorem WDeg.add (hx : WDeg w d x) (hy : WDeg w d y) :
    WDeg w d (x + y) := by
  simp only [wdeg_iff_rees] at *
  rw [map_add, mul_add]
  exact add_mem hx hy
theorem WDeg.neg (hx : WDeg w d x) : WDeg w d (-x) := by
  simp only [wdeg_iff_rees] at *
  rw [map_neg, mul_neg _ (W.map (singleZeroRingHom (M := ℝ)) x)]
  exact neg_mem hx
theorem WDeg.mul (hx : WDeg w d x) (hy : WDeg w e y) :
    WDeg w (d+e) (x * y) := by
  simp only [wdeg_iff_rees] at *
  have h : single (d+e) (1 : MvPolynomial τ R) = single d 1 * single e 1 := by
    rw [single_mul_single, one_mul]
  rw [map_mul, h, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy
end
theorem wlow_iff_wdeg_neg : WLow w d x ↔ WDeg (-w) (-d) x := by
  simp only [WLow, Low, WDeg, Deg, OnSupp, weight_neg, neg_mul, neg_le_neg_iff]
theorem WHomog.deg (hx : WHomog w d x) : WDeg w d x := fun j => (hx j).deg
theorem WHomog.low (hx : WHomog w d x) : WLow w d x := fun j => (hx j).low
theorem WHomog.of (hx : WDeg w d x) (hl : WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)
theorem WDeg.mono (hx : WDeg w d x) (h : d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
theorem WLow.mono (hx : WLow w d x) (h : e ≤ d) : WLow w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
theorem WLow.any (hw : ∀ i, 0 ≤ w i) : WLow w 0 x := by
  intro j
  rw [zero_mul]
  exact Low.any hw
variable [Fact p.Prime]
theorem WLow.add (hx : WLow w d x) (hy : WLow w d y) : WLow w d (x + y) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.add hy
theorem WLow.neg (hx : WLow w d x) : WLow w d (-x) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.neg
theorem WLow.mul (hx : WLow w d x) (hy : WLow w e y) : WLow w (d+e) (x * y) := by
  simp only [wlow_iff_wdeg_neg] at *
  rw [neg_add]
  exact hx.mul hy
theorem WHomog.add (hx : WHomog w d x) (hy : WHomog w d y) : WHomog w d (x + y) :=
  .of (hx.deg.add hy.deg) (hx.low.add hy.low)
theorem WHomog.neg (hx : WHomog w d x) : WHomog w d (-x) :=
  .of hx.deg.neg hx.low.neg
theorem WHomog.mul (hx : WHomog w d x) (hy : WHomog w e y) : WHomog w (d+e) (x * y) :=
  .of (hx.deg.mul hy.deg) (hx.low.mul hy.low)
variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}
private theorem prod_aux {M : Type*} [CommMonoid M] {f : ι → M} {c : ι → ℝ}
    {B : ℝ → M → Prop} (hmul : ∀ {x y d e}, B d x → B e y → B (d+e) (x * y))
    (hone : B 0 1) (h : ∀ i ∈ t, B (c i) (f i)) :
    B (∑ i ∈ t, c i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hmul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
@[simp] theorem WDeg.zero : WDeg w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Deg.zero
theorem WDeg.sub (hx : WDeg w d x) (hy : WDeg w d y) : WDeg w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem WDeg.sum (h : ∀ i ∈ t, WDeg w d (z i)) : WDeg w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WDeg.add) WDeg.zero h
theorem WDeg.map_C {x : W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Deg.C le_rfl
theorem WDeg.one : WDeg w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WDeg.map_C
theorem WDeg.prod {c : ι → ℝ} (h : ∀ i ∈ t, WDeg w (c i) (z i)) :
    WDeg w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WDeg.mul WDeg.one h
theorem WDeg.pow (hx : WDeg w d x) (n : ℕ) : WDeg w (n * d) (x ^ n) := by
  simpa using WDeg.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
@[simp] theorem WLow.zero : WLow w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Low.zero
theorem WLow.sub (hx : WLow w d x) (hy : WLow w d y) : WLow w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem WLow.sum (h : ∀ i ∈ t, WLow w d (z i)) : WLow w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WLow.add) WLow.zero h
theorem WLow.map_C {x : W p s R} : WLow w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Low.C le_rfl
theorem WLow.one : WLow w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WLow.map_C
theorem WLow.prod {c : ι → ℝ} (h : ∀ i ∈ t, WLow w (c i) (z i)) :
    WLow w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WLow.mul WLow.one h
theorem WLow.pow (hx : WLow w d x) (n : ℕ) : WLow w (n * d) (x ^ n) := by
  simpa using WLow.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
@[simp] theorem WHomog.zero : WHomog w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Homog.zero
theorem WHomog.sub (hx : WHomog w d x) (hy : WHomog w d y) : WHomog w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem WHomog.sum (h : ∀ i ∈ t, WHomog w d (z i)) : WHomog w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h
theorem WHomog.map_C {x : W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Homog.C rfl
theorem WHomog.one : WHomog w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WHomog.map_C
theorem WHomog.prod {c : ι → ℝ} (h : ∀ i ∈ t, WHomog w (c i) (z i)) :
    WHomog w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WHomog.mul WHomog.one h
theorem WHomog.pow (hx : WHomog w d x) (n : ℕ) : WHomog w (n * d) (x ^ n) := by
  simpa using WHomog.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
theorem WDeg.teich {f : MvPolynomial τ R} (hf : Deg w d f) :
    WDeg w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Deg.zero
omit [Fact p.Prime] in
theorem WDeg.slot_zero [NeZero s] (hx : WDeg w d x) :
    Deg w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
theorem WDeg.add_weight {w' : τ → ℝ} (hx : WDeg w d x) (hx' : WDeg w' e x) :
    WDeg (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
theorem WDeg.scaled (hx : WDeg w d x) {c : ℝ} (hc : 0 ≤ c) :
    WDeg (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc
theorem WLow.teich {f : MvPolynomial τ R} (hf : Low w d f) :
    WLow w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Low.zero
omit [Fact p.Prime] in
theorem WLow.slot_zero [NeZero s] (hx : WLow w d x) :
    Low w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
theorem WLow.add_weight {w' : τ → ℝ} (hx : WLow w d x) (hx' : WLow w' e x) :
    WLow (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
theorem WLow.scaled (hx : WLow w d x) {c : ℝ} (hc : 0 ≤ c) :
    WLow (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc
theorem WHomog.teich {f : MvPolynomial τ R} (hf : Homog w d f) :
    WHomog w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Homog.zero
omit [Fact p.Prime] in
theorem WHomog.slot_zero [NeZero s] (hx : WHomog w d x) :
    Homog w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
theorem WHomog.add_weight {w' : τ → ℝ} (hx : WHomog w d x) (hx' : WHomog w' e x) :
    WHomog (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
theorem WHomog.scaled (hx : WHomog w d x) (c : ℝ) :
    WHomog (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled c
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.OrbitWeights ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R : Type*} [CommRing R]
variable {p s : ℕ} [Fact p.Prime]
public def HasDegree (w : σ → ℝ) (g : G s (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root s, WDeg w r.step (entry g r)
public def IsSmall (w : σ → ℝ) (g : G s (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root s, WLow w 1 (entry g r)
variable {w : σ → ℝ} {g h : G s (W p s (MvPolynomial σ R))}
theorem degree_N {d : Root s → ℝ}
    (hg : ∀ r, WDeg w (d r) (entry g r))
    (hd : ∀ (r : Root s) k, d (r.left k) + d (r.right k) ≤ d r) :
    ∀ r, WDeg w (d r) (entry (N g) r) := by
  have hlo {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (lo n x) := by
    intro j; rw [slot_lo]
    split
    · exact hx j
    · exact Deg.zero
  have hhi {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (hi n x) := by
    intro j; rw [slot_hi]
    split
    · exact Deg.zero
    · exact hx j
  have bound (r) : WDeg w (d r) (splice g r) := by
    induction r using (measure Root.step).wf.induction with
    | h r ih =>
      rw [splice_eq]
      refine (hg r).sub (WDeg.sum fun k _ => ?_)
      exact ((hlo (ih _ (r.step_left_lt k)) _).mul
        (hhi (ih _ (r.step_right_lt k)) _)).mono (hd r k)
  intro r
  rw [entry_N]
  exact hlo (bound r) _
theorem HasDegree.normal (hg : HasDegree w g) : HasDegree w (N g) := by
  apply degree_N hg
  intro r k
  rw [← Nat.cast_add, r.step_add]
theorem IsSmall.normal (hg : IsSmall w g) : IsSmall w (N g) := by
  simp only [IsSmall, wlow_iff_wdeg_neg] at *
  apply degree_N hg
  intros
  norm_num
variable {x : Slot s → MvPolynomial σ R}
theorem HasDegree.mul (hg : HasDegree w g) (hh : HasDegree w h) :
    HasDegree w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WDeg.sum fun k _ => ?_)
  rw [← r.step_add k, Nat.cast_add]
  exact (hg _).mul (hh _)
theorem HasDegree.onSlot (hg : HasDegree w g) (v : Slot s) :
    Deg w (carnot p v) (coords g v) :=
  hg v.root v.idx
theorem hasDegree_cell (hx : ∀ v, Deg w (carnot p v) (x v)) :
    HasDegree w (cell p x) := by
  intro r j
  rw [slot_cell]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Deg.zero
theorem hasDegree_simple (i : Fin s) {y : W p s (MvPolynomial σ R)}
    (hy : WDeg w 1 y) : HasDegree w (simple i y) := by
  intro r
  rw [entry_simple]
  split
  next e => rwa [← e, Root.step_simple, Nat.cast_one]
  · exact WDeg.zero
theorem IsSmall.mul (hg : IsSmall w g) (hh : IsSmall w h) :
    IsSmall w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WLow.sum fun k _ => ?_)
  exact ((hg _).mul (hh _)).mono (by norm_num)
theorem IsSmall.onSlot (hg : IsSmall w g) (v : Slot s) :
    Low w (smallWt p v) (coords g v) := by
  simpa only [one_mul, smallWt, coords] using hg v.root v.idx
theorem isSmall_cell (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p x) := by
  intro r j
  rw [slot_cell, one_mul]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Low.zero
theorem isSmall_simple (i : Fin s) {y : W p s (MvPolynomial σ R)}
    (hy : WLow w 1 y) : IsSmall w (simple i y) := by
  intro r
  rw [entry_simple]
  split
  · exact hy
  · exact WLow.zero
theorem IsSmall.conj (hg : IsSmall w g) (hw : ∀ i, 0 ≤ w i)
    (h : G s (W p s (MvPolynomial σ R))) :
    IsSmall w (h * g * h⁻¹) := by
  let I : Ideal (W p s (MvPolynomial σ R)) := {
    carrier := {y | WLow w 1 y}
    add_mem' := WLow.add
    zero_mem' := WLow.zero
    smul_mem' := by
      intro x y hy
      change WLow w 1 (x * y)
      rw [← zero_add (1 : ℝ)]
      exact (WLow.any hw).mul hy
  }
  have criterion (a) : IsSmall w a ↔ Unitriangular.map (Ideal.Quotient.mk I) a = 1 := by
    constructor
    · intro ha
      apply entry_ext
      intro r
      rw [entry_map, entry_one, Ideal.Quotient.eq_zero_iff_mem]
      exact ha r
    · intro ha r
      change entry a r ∈ I
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← entry_map, ha, entry_one]
  rw [criterion, map_mul, map_mul, map_inv, (criterion g).mp hg, mul_one, mul_inv_cancel]
end OAI.NumberTheory.ABC.Decoder.NormalForm
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketOption ===
section
section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem optionEquivRight_monomial (m : Option σ →₀ ℕ) (a : R) :
    optionEquivRight R σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]
theorem optionEquivRight_coeff_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight R σ f).coeff m).coeff n = f.coeff (Finsupp.optionElim n m) := by
  classical
  rw [← optionEquivLeft_coeff_coeff]
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [optionEquivRight_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add f g hf hg =>
    simp only [map_add, coeff_add, Polynomial.coeff_add, hf, hg]
theorem optionEquivRight_eval_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    ((optionEquivRight R σ f).coeff m).eval x =
      (aeval (fun i => Option.elim i (C x) X) f).coeff m := by
  have e : (mapAlgHom (Polynomial.aeval x)).comp (optionEquivRight R σ).toAlgHom =
      aeval (fun i => Option.elim i (C x) X) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply]
  rw [← e, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  simp
theorem optionEquivRight_taylor_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    Polynomial.taylor x ((optionEquivRight R σ f).coeff m) =
      (optionEquivRight R σ
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j))) f)).coeff m := by
  have e : (mapAlgHom (Polynomial.taylorAlgHom x)).comp (optionEquivRight R σ).toAlgHom =
      (optionEquivRight R σ).toAlgHom.comp
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j)))) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply, add_comm]
  apply_fun fun g => (g f).coeff m at e
  rw [AlgHom.comp_apply, mapAlgHom_apply, coeff_map] at e
  exact e
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Parameter ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R : Type*} [CommSemiring R]
theorem weight_option (w : σ → ℝ) (m : σ →₀ ℕ) (n : ℕ) :
    Finsupp.weight (fun i => Option.elim i 1 w) (Finsupp.optionElim n m) =
      n + Finsupp.weight w m := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index, Finsupp.weight_apply]
  · simp
  · simp
  · intros; exact add_smul _ _ _
variable {w : σ → ℝ} {f : MvPolynomial (Option σ) R}
theorem option_degree_le {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} {k : ℕ} (h : d ≤ k + Finsupp.weight w m) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [optionEquivRight_coeff_coeff]
  apply hf.coeff_eq_zero
  rw [weight_option]
  refine h.trans_lt ?_
  gcongr
theorem option_degree_coarse {d : ℕ} (hw : ∀ i, 0 ≤ w i)
    (hf : Deg (fun i => Option.elim i 1 w) (d : ℝ) f) (m : σ →₀ ℕ) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ d :=
  option_degree_le hf (le_add_of_nonneg_right (Witt.weight_nonneg hw m))
theorem option_leading {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} (hm : d ≤ Finsupp.weight w m) (x y : R) :
    (aeval (fun i => Option.elim i (C x) X) f).coeff m =
      (aeval (fun i => Option.elim i (C y) X) f).coeff m := by
  have h := option_degree_le hf (k := 0) (m := m) (by simpa)
  rw [← optionEquivRight_eval_coeff, ← optionEquivRight_eval_coeff,
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),
    Polynomial.eval_C, Polynomial.eval_C]
theorem option_tri [DecidableEq σ]
    {y : σ → MvPolynomial σ R} (z : σ → MvPolynomial (Option σ) R)
    (hz : ∀ i, Deg (fun j => Option.elim j 1 w) (w i) (z i))
    (h0 : ∀ i, aeval (fun j => Option.elim j (0 : MvPolynomial σ R) X) (z i) = X i)
    (h1 : ∀ i, aeval (fun j => Option.elim j 1 X) (z i) = y i)
    (n m : σ →₀ ℕ) (h : Finsupp.weight w n ≤ Finsupp.weight w m) :
    (aeval y (monomial n (1 : R))).coeff m = if n = m then 1 else 0 := by
  have hf : Deg w (Finsupp.weight w n) (monomial n (1 : R)) := Deg.monomial le_rfl
  have he := option_leading (hf.aeval hz) h 1 0
  simpa only [map_one, map_zero, ← AlgHom.comp_apply, comp_aeval, h1, h0,
    aeval_X_left_apply, coeff_monomial] using he
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.OrbitProof ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
namespace NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
variable (p : ℕ) {s : ℕ} [Fact p.Prime]
private def liftZ {R : Type*} [CommRing R] :
    G s ℤ →* G s (W p s R) :=
  Unitriangular.map (Int.castRingHom (W p s R))
section
variable {R S σ : Type*} [CommRing R] [CommRing S]
private theorem entry_liftZ (g : G s ℤ) (r : Root s) :
    (entry (liftZ p g) r : W p s R) = (entry g r : ℤ) := rfl
private theorem liftZ_simple (i : Fin s) (x : ℤ) :
    liftZ p (simple i x) = simple i (x : W p s R) :=
  map_simple (Int.castRingHom (W p s R)) i x
private theorem liftZ_central [NeZero s] (x : ℤ) :
    liftZ p (central s x) = central s (x : W p s R) :=
  map_central s (Int.castRingHom (W p s R)) x
private theorem map_liftZ (f : W p s R →+* W p s S) (g : G s ℤ) :
    Unitriangular.map f (liftZ p g) = liftZ p g := by
  apply entry_ext
  intro r
  rw [entry_map, entry_liftZ, entry_liftZ, map_intCast]
variable {w : σ → ℝ}
private theorem degree_int (z : ℤ) :
    WDeg w 0 (z : W p s (MvPolynomial σ R)) := by
  rw [← map_intCast (W.map (p := p) (s := s) (C (σ := σ) (R := R)))]
  exact WDeg.map_C
private theorem hasDegree_liftZ (g : G s ℤ) :
    HasDegree w (liftZ p g : G s (W p s (MvPolynomial σ R))) := by
  intro r
  rw [entry_liftZ]
  exact (degree_int p _).mono (Nat.cast_nonneg _)
private theorem hasDegree_scaled (g : G s ℤ)
    {z : W p s (MvPolynomial σ R)} (hz : WDeg w 1 z) :
    HasDegree w (Unitriangular.scale z (liftZ p g)) := by
  intro r
  change WDeg _ _ (z ^ r.step * entry (liftZ p g) r)
  rw [entry_liftZ]
  simpa only [mul_one, add_zero] using (hz.pow r.step).mul (degree_int p (entry g r))
end
private def translate (g : G s ℤ) : G s (W p s (MvPolynomial (Slot s) (ZMod p))) :=
  N (liftZ p g * cell p X)
private def point (g : G s ℤ) : Slot s → MvPolynomial (Slot s) (ZMod p) :=
  coords (translate p g)
private theorem hasDegree_translate (g : G s ℤ) :
    HasDegree (carnot p) (translate p g) :=
  ((hasDegree_liftZ p g).mul (hasDegree_cell (fun _ => Deg.X le_rfl))).normal
private theorem aeval_translate {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (g : G s ℤ) (x : Slot s → R) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (translate p g) =
      N (liftZ p g * cell p x) := by
  simp only [translate, map_N, map_mul, map_liftZ, map_cell, aeval_X]
private theorem center [NeZero s] (g : G s ℤ) :
    ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
      WDeg (carnot p) s θ ∧ ∀ y : ℤ,
        W.map (aeval (point p (g * central s y))) θ = y + centerVar p s := by
  refine ⟨entry (translate p g⁻¹) (Root.top s), ?_, ?_⟩
  · simpa only [Root.step_top] using hasDegree_translate p g⁻¹ (Root.top s)
  intro y
  rw [← entry_map, aeval_translate, point, translate, cell_coords_N, N_mul_N,
    map_inv, map_mul, liftZ_central, mul_assoc, inv_mul_cancel_left,
    ((isL_cell _).central_mul _).N_eq_self, entry_central_mul, if_pos rfl]
  congr 1
  apply W.ext
  intro j
  have hj : j.val < (Root.top s).step := by rw [Root.step_top]; exact j.isLt
  rw [slot_cell, dif_pos hj]
  rfl
private theorem tri (g : G s ℤ) (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point p g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0 := by
  apply option_tri (coords (N (Unitriangular.scale (W.teich (X none)) (liftZ p g) *
    cell p (fun v => X (some v)))))
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · exact hasDegree_scaled p g (WDeg.teich (Deg.X le_rfl))
    · exact hasDegree_cell fun _ => Deg.X le_rfl
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_zero, Unitriangular.scale_zero, one_mul,
      map_cell, Option.elim_some, N_cell, coords_cell]
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_one, Unitriangular.scale_one, map_liftZ,
      map_cell, Option.elim_some, point, translate]
variable [NeZero s]
private theorem exists_change (g : G s ℤ) (i : Fin s) (x : ℤ)
    {σ : Type*} {w : σ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {Δ : G s (W p s (MvPolynomial σ (ZMod p)))} (hΔ : IsSmall w Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))}
    (hu : WLow w 1 u) (hz : W.base z = x + W.base u) :
    ∃ change : Slot s → MvPolynomial σ (ZMod p),
      (∀ v, Low w (smallWt p v) (change v)) ∧
      ∀ v, coords (N (liftZ p g * simple i z * Δ)) v =
        aeval change (point p (g * simple i x) v) := by
  let h := simple i (z - (x + u))
  have hh : IsH h := isH_simple i (by rw [map_sub, map_add, map_intCast, hz, sub_self])
  have hz' : simple i z = simple i (x : W p s _) * simple i u * h := by
    unfold h
    rw [← simple_add, ← simple_add, add_sub_cancel]
  let δ := simple i u * (h * Δ * h⁻¹)
  have hδ : IsSmall w δ := (isSmall_simple i hu).mul (hΔ.conj hw h)
  have he : liftZ p g * simple i z * Δ = liftZ p (g * simple i x) * δ * h := by
    rw [hz', map_mul, liftZ_simple]
    simp only [δ, ← mul_assoc, inv_mul_cancel_right]
  refine ⟨coords (N δ), hδ.normal.onSlot, ?_⟩
  intro v
  rw [he, N_mul_right _ hh, point, map_coords, aeval_translate, cell_coords_N, N_mul_N]
private theorem line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point p (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point p (g * simple i x) v) := by
  let z : W p s (MvPolynomial (Option (Slot s)) (ZMod p)) :=
    (t : W p s _) + W.teich (X none - C (t : ZMod p))
  refine ⟨coords (N (liftZ p g * simple i z *
    cell p (fun v => X (some v)))), ?_, ?_, ?_⟩
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · refine (hasDegree_liftZ p g).mul (hasDegree_simple i ?_)
      exact ((degree_int p t).mono zero_le_one).add
        (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
    · exact hasDegree_cell fun _ => Deg.X le_rfl
  · intro v
    simp only [z, map_coords, map_N, map_mul, map_liftZ, map_simple, map_add, map_intCast,
      W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some,
      sub_self, map_zero, add_zero, point, translate, liftZ_simple]
  · intro x
    simp only [z, map_coords, map_N, map_mul, map_liftZ, map_simple, map_add, map_intCast,
      W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some]
    refine exists_change p g i x (u := W.teich (X none)) ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact zero_le_one
      · exact pow_nonneg (Nat.cast_nonneg p) _
    · exact isSmall_cell fun _ => Low.X le_rfl
    · exact WLow.teich (Low.X le_rfl)
    · rw [map_add, map_intCast, W.base_teich, add_sub_cancel, W.base_teich]
end NormalForm
theorem orbitStatement : OrbitStatement := by
  intro p s _ _
  exact ⟨{
    point := NormalForm.point p
    deg g := (NormalForm.hasDegree_translate p g).onSlot
    tri := NormalForm.tri p
    center := NormalForm.center p
    line := NormalForm.line p
  }⟩
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Matrix.BlockUnitriangular ===
section
section
namespace Matrix
variable {m n α β R S : Type*}
public def BlockStrictTriangular [Zero R] [Preorder α] (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0
public def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1 : Matrix m m R) i j
section Depth
variable [Preorder α]
open scoped Classical in
public noncomputable def blockDepth [Fintype m] (b : m → α) (i : m) : ℕ :=
  Finset.card {j | b j < b i}
theorem blockDepth_lt_card [Fintype m] (b : m → α) (i : m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
theorem blockDepth_lt [Fintype m] {b : m → α} {i j : m} (h : b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2
end Depth
section Strict
variable {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockStrictTriangular_zero [Preorder α] [Zero R] :
    BlockStrictTriangular (0 : Matrix m m R) b := fun _ _ _ => rfl
namespace BlockStrictTriangular
section
variable [Preorder α] [Zero R]
theorem lt (h : M.BlockStrictTriangular b) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)
theorem blockTriangular (h : M.BlockStrictTriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockStrictTriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockStrictTriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockStrictTriangular b) :
    M.transpose.BlockStrictTriangular (OrderDual.toDual ∘ b) := fun _ _ hij => h hij
protected theorem submatrix (h : M.BlockStrictTriangular b) (f : n → m) :
    (M.submatrix f f).BlockStrictTriangular (b ∘ f) := fun _ _ hij => h hij
protected theorem map [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S]
    (h : M.BlockStrictTriangular b) (f : F) : (M.map f).BlockStrictTriangular b :=
  fun _ _ hij => by rw [map_apply, h hij, map_zero]
protected theorem smul [SMulZeroClass S R] (h : M.BlockStrictTriangular b) (a : S) :
    (a • M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [smul_apply, h hij, smul_zero]
end
protected theorem add [Preorder α] [AddZeroClass R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
protected theorem neg [Preorder α] [NegZeroClass R] (h : M.BlockStrictTriangular b) :
    (-M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [neg_apply, h hij, neg_zero]
protected theorem sub [Preorder α] [SubNegZeroMonoid R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M - N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [sub_apply, h hij, k hij, sub_eq_add_neg, neg_zero, add_zero]
protected theorem sum {ι : Type*} [Preorder α] [AddCommMonoid R] {s : Finset ι}
    {f : ι → Matrix m m R} (h : ∀ i ∈ s, (f i).BlockStrictTriangular b) :
    (∑ i ∈ s, f i).BlockStrictTriangular b := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij
section
variable [Fintype m] [NonUnitalNonAssocSemiring R]
theorem mul_of_le [Preorder α] (h : M.BlockStrictTriangular b)
    (k : ∀ ⦃i j⦄, N i j ≠ 0 → b i ≤ b j) :
    (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  exact hij ((h.lt (left_ne_zero_of_mul hne)).trans_le (k (right_ne_zero_of_mul hne)))
protected theorem mul [Preorder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => (k.lt hn).le
theorem mul_blockTriangular [LinearOrder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => le_of_not_gt fun hij => hn (k hij)
theorem blockTriangular_mul [LinearOrder α] (h : N.BlockStrictTriangular b)
    (k : M.BlockTriangular b) : (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  have hm : b i ≤ b l := le_of_not_gt fun hi => left_ne_zero_of_mul hne (k hi)
  exact hij (hm.trans_lt (h.lt (right_ne_zero_of_mul hne)))
end
variable [DecidableEq m] [Preorder α] [Fintype m] [Semiring R]
protected theorem pow (h : M.BlockStrictTriangular b) (k : ℕ) :
    (M ^ (k+1)).BlockStrictTriangular b := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem depth_add_length_le {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hne : l.prod i j ≠ 0) :
    blockDepth b i + l.length ≤ blockDepth b j := by
  induction l generalizing i with
  | nil =>
    simp [one_apply] at hne
    obtain ⟨rfl, _⟩ := hne
    simp
  | cons M l ih =>
    rw [List.prod_cons, mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi := blockDepth_lt ((h M List.mem_cons_self).lt (left_ne_zero_of_mul hk))
    have hj := ih (fun N hn => h _ (List.mem_cons_of_mem _ hn)) (right_ne_zero_of_mul hk)
    rw [List.length_cons]
    omega
theorem prod_eq_zero {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hlen : Fintype.card m ≤ l.length) : l.prod = 0 := by
  ext i j
  rw [zero_apply]
  by_contra hne
  exact (blockDepth_lt_card b j).not_ge
    (hlen.trans (le_add_self.trans (depth_add_length_le h hne)))
theorem pow_card_eq_zero (h : M.BlockStrictTriangular b) :
    M ^ Fintype.card m = 0 := by
  rw [← List.prod_replicate]
  exact prod_eq_zero (b := b) (by simpa using fun _ => h) (by simp)
theorem isNilpotent (h : M.BlockStrictTriangular b) : IsNilpotent M :=
  ⟨_, h.pow_card_eq_zero⟩
end BlockStrictTriangular
end Strict
section Unit
variable [DecidableEq m] [Preorder α] {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockUnitriangular_one [Zero R] [One R] :
    BlockUnitriangular (1 : Matrix m m R) b := fun _ _ _ => rfl
theorem blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular, BlockStrictTriangular, sub_apply, sub_eq_zero]
namespace BlockUnitriangular
theorem sub_one [AddGroup R] [One R] (h : M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h
section
variable [Zero R] [One R]
protected theorem diag (h : M.BlockUnitriangular b) (i : m) : M i i = 1 := by
  rw [h (lt_irrefl _), one_apply_eq]
theorem eq_zero (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : ¬ b i < b j) : M i j = 0 := by
  rw [h hij, one_apply_ne hne]
theorem lt (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h.eq_zero hne hb)
theorem le (h : M.BlockUnitriangular b) (hij : M i j ≠ 0) : b i ≤ b j := by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h.lt hne hij).le
theorem mk (hd : ∀ i, M i i = 1) (hlt : ∀ ⦃i j⦄, i ≠ j → M i j ≠ 0 → b i < b j) :
    M.BlockUnitriangular b := by
  intro i j hij
  rw [one_apply]
  split_ifs with hij'
  · subst j; exact hd _
  · exact of_not_not fun h => hij (hlt hij' h)
theorem blockTriangular (h : M.BlockUnitriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h.eq_zero (fun e => hij.ne' (congrArg b e)) hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockUnitriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockUnitriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockUnitriangular b) :
    M.transpose.BlockUnitriangular (OrderDual.toDual ∘ b) :=
  mk h.diag fun _ _ hne hij => h.lt hne.symm hij
protected theorem submatrix [DecidableEq n] (h : M.BlockUnitriangular b)
    {f : n → m} (hf : Function.Injective f) :
    (M.submatrix f f).BlockUnitriangular (b ∘ f) :=
  mk (fun _ => h.diag _) fun _ _ hne hij => h.lt (hf.ne hne) hij
protected theorem map [Zero S] [One S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S]
    (h : M.BlockUnitriangular b) (f : F) : (M.map f).BlockUnitriangular b := by
  intro i j hij
  rw [map_apply, h hij, one_apply, one_apply]
  split <;> simp
protected theorem fromBlocks [DecidableEq n] {c : n → α} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M.fromBlocks 0 0 P).BlockUnitriangular (Sum.elim b c) := by
  rintro (i|i) (j|j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
  · simp [h hij, one_apply]
  · simp
  · simp
  · simp [k hij, one_apply]
end
open scoped Kronecker in
protected theorem kronecker [DecidableEq n] [Preorder β] [MulZeroOneClass R]
    {c : n → β} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M ⊗ₖ P).BlockUnitriangular (Prod.map b c) := by
  refine mk (by simp [kroneckerMap_apply, h.diag, k.diag]) ?_
  rintro ⟨i,j⟩ ⟨l,p⟩ hne hij
  have hM : M i l ≠ 0 := left_ne_zero_of_mul hij
  have hP : P j p ≠ 0 := right_ne_zero_of_mul hij
  refine lt_of_le_not_ge ⟨h.le hM, k.le hP⟩ fun hle => hne (Prod.ext ?_ ?_)
  · exact of_not_not fun hn => (h.lt hn hM).not_ge hle.1
  · exact of_not_not fun hn => (k.lt hn hP).not_ge hle.2
theorem add [AddZeroClass R] [One R] (h : M.BlockUnitriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockUnitriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
variable [Fintype m]
protected theorem mul [NonAssocSemiring R] (h : M.BlockUnitriangular b)
    (k : N.BlockUnitriangular b) : (M * N).BlockUnitriangular b := by
  intro i j hij
  rw [mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag, k hij, one_mul]
  intro l _ hne
  by_contra hn
  exact hij ((h.lt hne.symm (left_ne_zero_of_mul hn)).trans_le (k.le (right_ne_zero_of_mul hn)))
protected theorem pow [Semiring R] (h : M.BlockUnitriangular b) (k : ℕ) :
    (M ^ k).BlockUnitriangular b := by
  induction k with
  | zero => rw [pow_zero]; exact blockUnitriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul h
protected theorem list_prod [Semiring R] {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockUnitriangular b) : l.prod.BlockUnitriangular b := by
  induction l with
  | nil => exact blockUnitriangular_one
  | cons M l ih =>
    simp only [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)
section
variable [Ring R]
theorem isUnit (h : M.BlockUnitriangular b) : IsUnit M := by
  simpa using h.sub_one.isNilpotent.isUnit_one_add
theorem left_inverse_eq (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N = ∑ i ∈ Finset.range (Fintype.card m + 1), (1 - M) ^ i := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  have he := mul_neg_geom_sum (1 - M) (Fintype.card m + 1)
  rw [sub_sub_cancel, pow_succ, hw.pow_card_eq_zero, zero_mul, sub_zero] at he
  exact left_inv_eq_right_inv k he
theorem left_inverse (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N.BlockUnitriangular b := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  rw [h.left_inverse_eq k, Finset.sum_range_succ', pow_zero, add_comm]
  exact blockUnitriangular_one.add (.sum fun i _ => hw.pow i)
end
variable [CommRing R]
protected theorem det (h : M.BlockUnitriangular b) : M.det = 1 := by
  have h' := h.mono (@blockDepth_lt _ _ _ _ b)
  rw [h'.blockTriangular.det]
  apply Finset.prod_eq_one
  intro a _
  have he : M.toSquareBlock (blockDepth b) a = 1 := by
    ext i j
    have hb : blockDepth b i = blockDepth b j := i.prop.trans j.prop.symm
    change M i j = _
    simp only [h' (not_lt_of_ge hb.ge), one_apply, Subtype.val_inj]
  rw [he, det_one]
theorem inv_mul (h : M.BlockUnitriangular b) : M⁻¹ * M = 1 := nonsing_inv_mul _ (by simp [h.det])
theorem mul_inv (h : M.BlockUnitriangular b) : M * M⁻¹ = 1 := mul_nonsing_inv _ (by simp [h.det])
protected theorem inv (h : M.BlockUnitriangular b) : M⁻¹.BlockUnitriangular b :=
  h.left_inverse h.inv_mul
protected theorem conj [LinearOrder β] {c : m → β} (h : M.BlockUnitriangular c)
    (k : N.BlockTriangular c) (hu : IsUnit N) :
    (N * M * N⁻¹).BlockUnitriangular c := by
  let := hu.invertible
  have hinv := blockTriangular_inv_of_blockTriangular k
  rw [blockUnitriangular_iff]
  simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, mul_inv_of_invertible] using
    (h.sub_one.blockTriangular_mul k).mul_blockTriangular hinv
end BlockUnitriangular
end Unit
end Matrix
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketConstruct ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit
open Matrix (BlockUnitriangular)
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)
  (q : ℕ) (a : ℝ) (g : G s ℤ)
public def gen (m : Slot s →₀ ℕ) (v : Ambient p s q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m
public def packetSpan : Submodule (ZMod p) (Ambient p s q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p s q a => o.gen q g b.val)
theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p s q a) :=
  finrank_range_le_card (R := ZMod p) _
theorem gen_mem (m : Slot s →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))
theorem frame_col_mem (d : FrameData o q a) (b : Aperture p s q a) :
    (d.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := d.liftAmbient g (d.frame g)
  have : (d.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply, Finset.sum_apply]; change ∑ v, (o.pointMat q g) u v * Q v b = _
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _
private theorem triangular :
    BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl
open Matrix
private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p s q a * o.pointMat q g * (testProj p s q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv
theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p s q a
  let C (g : G s ℤ) := S * M g * Sᵀ
  let L (g : G s ℤ) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p s q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, if_neg this]
      simp only [L, mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      have hinv : o.pointMat q g * (o.pointMat q g)⁻¹ = 1 := (triangular o q g).mul_inv
      calc
        P = 1 * P := (Matrix.one_mul P).symm
        _ = (o.pointMat q g * (o.pointMat q g)⁻¹) * P := congrArg (· * P) hinv.symm
        _ = o.pointMat q g * ((o.pointMat q g)⁻¹ * P) := by
          ext i j
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
end OAI.NumberTheory.ABC.Decoder.Orbit
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketCartier ===
section
section
namespace OAI.NumberTheory.ABC.Decoder.Cartier
noncomputable section
open Polynomial
section
variable {R : Type*} [CommSemiring R] {P : ℕ}
public def top (P : ℕ) (f : R[X]) : R[X] := (contract P (X * f)).divX
theorem coeff_top (hP : 0 < P) (f : R[X]) (h : ℕ) :
    (top P f).coeff h = f.coeff (h * P + (P - 1)) := by
  rw [top, coeff_divX, coeff_contract hP.ne', Nat.add_mul, Nat.one_mul,
      show h * P + P = h * P + (P - 1) + 1 by omega, coeff_X_mul]
theorem top_add (hP : 0 < P) (f g : R[X]) : top P (f + g) = top P f + top P g := by
  ext
  simp only [coeff_top hP, coeff_add]
theorem top_mul_C (hP : 0 < P) (f : R[X]) (a : R) : top P (f * C a) = top P f * C a := by
  ext
  simp only [coeff_top hP, coeff_mul_C]
theorem top_mul_X_pow (hP : 0 < P) (f : R[X]) :
    top P (f * X ^ P) = top P f * X := by
  ext n
  cases n with
  | zero =>
    rw [coeff_top hP, coeff_mul_X_pow', Nat.zero_mul, Nat.zero_add,
      if_neg (by omega : ¬ P ≤ P - 1)]
    simp
  | succ n =>
    rw [coeff_top hP, coeff_mul_X, coeff_top hP, Nat.succ_mul, Nat.add_right_comm,
      coeff_mul_X_pow]
theorem top_eq_C (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) :
    top P f = C (f.coeff (P - 1)) := by
  ext n
  rw [coeff_top hP]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_mul, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
private theorem top_taylor_small (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) (x y : R) :
    top P (taylor x f) = taylor y (top P f) := by
  rw [top_eq_C hP (show (taylor x f).natDegree < P by simpa),
    top_eq_C hP hf, taylor_C]
  rcases (show f.natDegree ≤ P - 1 by omega).eq_or_lt with he | he
  · rw [← he, coeff_taylor_natDegree, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt he, coeff_eq_zero_of_natDegree_lt (by simpa)]
theorem top_taylor (hP : 0 < P) {x y : R}
    (hxy : (X + C x)^P = X^P + C y) (f : R[X]) :
    top P (taylor x f) = taylor y (top P f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, top_add hP, hf, hg, top_add hP, map_add]
  | monomial n a =>
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_or_ge n P with hn|hn
      · exact top_taylor_small hP ((natDegree_monomial_le a).trans_lt hn) x y
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [← C_mul_X_pow_eq_monomial, pow_add, ← mul_assoc,
        C_mul_X_pow_eq_monomial, taylor_mul, taylor_pow, taylor_X, hxy,
        mul_add, top_add hP, top_mul_X_pow hP, top_mul_C hP,
        ih m (by omega), top_mul_X_pow hP, taylor_mul, taylor_X, mul_add]
end
section
variable {R : Type*} [CommRing R] {P : ℕ}
public def lower (P : ℕ) (t : R) (f : R[X]) : R[X] := top P ((X - C t)^(P - 1) * f)
theorem natDegree_lower_le (hP : 0 < P) (t : R) {f : R[X]} {d : ℕ}
    (hd : f.natDegree ≤ d * P) : (lower P t f).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [lower, coeff_top hP]
  apply coeff_eq_zero_of_natDegree_lt
  have h : ((X - C t)^(P-1)).natDegree ≤ P-1 :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (P-1) (natDegree_X_sub_C_le t))
  have := Nat.mul_lt_mul_of_pos_right hn hP
  exact lt_of_le_of_lt natDegree_mul_le (by omega)
variable (p : ℕ) [Fact p.Prime] [CharP R p]
theorem top_taylor_int (s : ℕ) (x : ℤ) (f : R[X]) :
    top (p^s) (taylor (x : R) f) = taylor (x : R) (top (p^s) f) := by
  apply top_taylor (pow_pos (Fact.out : p.Prime).pos _)
  rw [add_pow_char_pow, ← map_pow]
  have : (x : R)^(p^s) = (x : R) := by
    simpa only [iterateFrobenius_def] using map_intCast (iterateFrobenius R p s) x
  rw [this]
theorem eval_lower (s : ℕ) (t : ℤ) (f : R[X]) :
    (lower (p^s) (t : R) f).eval (t : R) = f.eval (t : R) := by
  rw [← taylor_coeff_zero, lower, ← top_taylor_int,
    coeff_top (pow_pos (Fact.out : p.Prime).pos _), taylor_mul, taylor_pow,
    map_sub, taylor_X, taylor_C, add_sub_cancel_right, Nat.zero_mul,
    mul_comm, coeff_mul_X_pow, taylor_coeff_zero]
theorem taylor_coeff_lower_mem {V : Type*} (s : ℕ) (t : R) (x : ℤ) (h : ℕ)
    (B : Submodule R (V → R)) (f : V → R[X])
    (hf : ∀ d < (h+1) * p^s, (fun v => (taylor (x : R) (f v)).coeff d) ∈ B) :
    (fun v => (taylor (x : R) (lower (p^s) t (f v))).coeff h) ∈ B := by
  have hP := pow_pos (Fact.out : p.Prime).pos s
  suffices (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (h * p^s + (p^s - 1)),
      (taylor (x : R) ((X - C t) ^ (p^s - 1))).coeff ij.1 •
        (fun v => (taylor (x : R) (f v)).coeff ij.2)) ∈ B by
    refine Set.mem_of_eq_of_mem ?_ this
    funext v
    simp only [lower, ← top_taylor_int, coeff_top hP, taylor_mul, coeff_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine B.sum_mem fun ij hij => B.smul_mem _ (hf _ ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [Nat.succ_mul]
  omega
end
end
end OAI.NumberTheory.ABC.Decoder.Cartier
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketLine ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit
open MvPolynomial OAI.NumberTheory.ABC.Witt
private theorem combine_mem {ι σ R : Type*} [Fintype ι] [CommSemiring R]
    (f : ι → MvPolynomial σ R) (ψ : MvPolynomial σ R →ₗ[R] R)
    (B : Submodule R (ι → R))
    (h : ∀ n, ψ (monomial n 1) ≠ 0 → (fun i => (f i).coeff n) ∈ B) :
    (fun i => ψ (f i)) ∈ B := by
  classical
  let S := Finset.univ.biUnion fun i => (f i).support
  have hf i : f i = ∑ n ∈ S, (f i).coeff n • monomial n (1 : R) := by
    simp only [← map_smul, smul_eq_mul, mul_one]
    refine (as_sum (f i)).trans (Finset.sum_subset ?_ ?_)
    · intro n hn
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hn⟩
    · intro n _ hn
      rw [notMem_support_iff.mp hn, map_zero]
  have he : (fun i => ψ (f i)) =
      ∑ n ∈ S, ψ (monomial n 1) • (fun i => (f i).coeff n) := by
    funext i
    calc
      _ = ψ (∑ n ∈ S, (f i).coeff n • monomial n 1) := congrArg ψ (hf i)
      _ = _ := by simp [Finset.sum_apply, mul_comm]
  rw [he]
  refine B.sum_mem fun n _ => ?_
  by_cases hz : ψ (monomial n 1) = 0
  · rw [hz, zero_smul]; exact B.zero_mem
  · exact B.smul_mem _ (h _ hz)
variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)
private theorem change_mem (q : ℕ) (a : ℝ) (g : G s ℤ)
    (change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot s) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p s q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine combine_mem (fun v : Ambient p s q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)
variable (q : ℕ) (a σ : ℝ) (g : G s ℤ) (i : Fin s) (t : ℤ)
private def Interpolates (z : Ambient p s q → ZMod p) : Prop :=
  ∃ w : Ambient p s q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
    (∀ v, (w v).eval (t : ZMod p) = z v) ∧
    ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (g * simple i x)
private theorem gen_interpolates (m : Aperture p s q a) :
    o.Interpolates q a σ g i t (o.gen q (g * simple i t) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.line g i t
  let M (v : Ambient p s q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p s q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Cartier.lower (p^(s-1)) (t : ZMod p) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*s^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    exact option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot _ i)) (hMv.aeval hd) _
  · intro v
    rw [Cartier.eval_lower]
    unfold f
    rw [optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    apply Cartier.taylor_coeff_lower_mem
    intro d hd
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, optionEquivRight_taylor_coeff, optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot s) (ZMod p)) :
        aeval (fun j => Option.elim j (C (x : ZMod p) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (g * simple i x)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (d : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
theorem packetSpan_interpolate (z : Ambient p s q → ZMod p)
    (hz : z ∈ o.packetSpan q a (g * simple i t)) :
    ∃ w : Ambient p s q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
      (∀ v, (w v).eval (t : ZMod p) = z v) ∧
      ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (g * simple i x) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g i t m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)
end OAI.NumberTheory.ABC.Decoder.Orbit
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketRealize ===
section
namespace OAI.NumberTheory.ABC.Decoder
theorem frame_realize : FrameStatement := by
  intro p s _ _ o q a _ hq ha ha'
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  obtain ⟨d⟩ := o.exists_frameData q a ha.le ha1
  refine ⟨d, {
    dim := Ambient.dim p ha ha1 hq
    pop := Ambient.pop p
    line := ?_
  }⟩
  intro σ hσ hσ' hq'
  refine ⟨o.packetSpan q (a + σ), ?_, ?_, ?_⟩
  · intro g
    change LinearMap.range (d.frame g).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact o.packetSpan_mono q g (le_add_of_nonneg_right hσ.le)
      (o.frame_col_mem q a g d b)
  · intro g
    exact (Nat.cast_le.mpr (o.finrank_packetSpan_le q (a + σ) g)).trans
      (Aperture.grow p ha hσ hσ' hq')
  · intro g i t b
    exact o.packetSpan_interpolate q a σ g i t _ (o.frame_col_mem q a _ d b)
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt MvPolynomial Polar
variable {n p s q : ℕ} [Fact p.Prime]
private def combine (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (i : Fin n) : W p s (MvPolynomial (Fin n × Slot s) (ZMod p)) :=
  W.map (rename (Prod.mk i)) (θ i)
private theorem combine_deg (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (hθ : ∀ i, WDeg (carnot p) s (θ i))
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {d : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) d f) :
    Deg (channelWt p i) (s * d) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg s)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channelWt])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channelWt, h])
private theorem combine_subst (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p))))
    (c : Fin n → Slot s → MvPolynomial (Slot s) (ZMod p)) (i : Fin n) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]
variable [NeZero s]
private theorem combine_high (o : Orbit p s) (g : Fin n → G s ℤ)
    (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (y : Fin n → ℤ)
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = y i + centerVar p s)
    (f : WP (Fin n) s (ZMod p)) {r : ℝ}
    (hf : Jet (fun i => (y i : W p s (ZMod p))) r f 0) :
    High (fun x => smallWt p x.2) r
      (inBlocks (fun i => o.point (g i)) (waeval (combine θ) f)) := by
  let center := combine (fun _ : Fin n => centerVar p s)
  have eq : inBlocks (fun i => o.point (g i)) (waeval (combine θ) f) =
      waeval center (shift (fun i => (y i : W p s (ZMod p))) f) := by
    rw [algHom_waeval, waeval_shift]
    apply waeval_congr
    intro i
    rw [combine_subst]
    simp only [center, combine, hθ, map_add, map_intCast]
  rw [eq]
  rw [Jet, sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i, j⟩
  simp only [center, combine, W.slot_map, centerVar, rename_X]
  exact Low.X le_rfl
variable {σ : Type} [Fintype σ] {D : ℝ}
theorem exists_transfer
    (o : Orbit p s) (mask : Fin n → G s ℤ)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (s * q * (p : ℝ)^(s-1))) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] (MvPolynomial (Fin n × Slot s) (ZMod p)), T 1 = 1 ∧
      ∀ (z : σ → ℤ) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet (fun i => (z i : W p s (ZMod p))) r f 0 →
        Residual q o (fun i => mask i * central s (∑ x, A i x * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ (waeval (combine θ) (pol.T f))
  constructor
  · intro i
    exact (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono (le_of_eq (by ring))
  · refine combine_high _ _ θ (fun i => ∑ x, A i x * z x) (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Robust ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt MvPolynomial Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {Row Col : Type} [Fintype Row]
section
variable {α β k : Type} [CommRing k]
  {T : MvPolynomial α k →ₗ[k] MvPolynomial β k}
private theorem transfer_C (hT : T 1 = 1) (c : k) : T (C c) = C c := by
  have : C c = c • (1 : MvPolynomial α k) := by
    rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
  rw [this, map_smul, hT, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
private theorem transfer_mul_C (f : MvPolynomial α k) (c : k) :
    T (f * C c) = T f * C c := by
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm (C c)] using map_smul T c f
private theorem transfer_entry (hT : T 1 = 1)
    (F : Matrix Col Row (MvPolynomial α k)) (S : Matrix Row Col k) (d e : Col) (t : k) :
    T ((F * S.map (C (σ := α))) d e - C t) =
      (F.map T * S.map (C (σ := β))) d e - C t := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sub, transfer_C hT, map_sum, transfer_mul_C]
private theorem deg_entry {w : α → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (F : Matrix Col Row (MvPolynomial α k)) (hF : ∀ d r, Deg w D (F d r))
    (S : Matrix Row Col k) (d e : Col) (t : k) :
    Deg w D ((F * S.map (C (σ := α))) d e - C t) := by
  rw [Matrix.mul_apply]
  refine Deg.sub (Deg.sum fun r _ => ?_) (Deg.C hD)
  rw [Matrix.map_apply, mul_comm]
  exact (hF d r).C_mul _
private theorem sub_probe (F : Matrix Col Row (MvPolynomial α k)) (S S' : Matrix Row Col k) :
    F * (S - S').map (C (σ := α)) =
      F * S.map (C (σ := α)) - F * S'.map (C (σ := α)) := by
  rw [← Matrix.mul_sub]
  congr 1
  ext; simp
end
variable {s p n q : ℕ} [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → ℤ}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}
private def Reads (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p))) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ d e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot s))) d e - C (Y d e))
private def centers (s : ℕ) [NeZero s] (A : Fin n → σ → ℤ) (z : L → σ → ℤ)
    (mask : Fin n → G s ℤ) (i : L) (j : Fin n) : G s ℤ :=
  mask j * central s (∑ x, A j x * z i x)
private theorem reads_certificate
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (o : Orbit p s) (mask : Fin n → G s ℤ) :
    ∃ F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)),
      (∀ i alt, Reads q o (centers s A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q o (centers s A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun d r => (hdeg d r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt d e
    rw [← transfer_entry hT]
    refine ht (z i) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, sub_probe, Matrix.sub_apply, Jet, sub_zero]
    exact hdiff i alt d e
  · intro d e
    rw [← transfer_entry hT]
    refine ht (z target) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid d e
variable {o : Orbit p s}
private theorem hasDecode_frame
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hcert : ∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius) :
    HasDecode β S first (testProj p s q a)
      (fun i j mask => fr.frame (mask * central s (∑ x, A j x * z i x))) := by
  intro target mask
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol hD hd target (hcert target) o mask
  refine ⟨inflate Subtype.val (Aperture.embed ha') F, ?_⟩
  intro i P J hJ hP
  constructor
  · intro alt
    rw [readJets fr ha ha' hr (centers s A z mask i) F _ 0 P J hJ hP (hdiff i alt)]
    simp
  · rintro rfl
    exact readJets fr ha ha' hr _ F _ _ P J hJ hP hid
theorem FrameData.robust
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    fr.packet.Robust a q := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pol hcert hD hd _ hr
  exact hasDecode_frame fr ha ha' pol hcert hD hd hr
theorem spec_of_orbit_frame (ho : OrbitStatement) (hf : FrameStatement) : Spec := by
  intro s _ hs a ha ha' q hq
  have both (p : ℕ) [Fact p.Prime] :
      ∃ P : Packet (G s ℤ) p, P.Strong a q ∧ P.Robust a q := by
    obtain ⟨o⟩ := ho p s
    obtain ⟨fr, hfr⟩ := hf p s o q a hs hq ha ha'
    exact ⟨fr.packet, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  choose P hP hd using both
  exact ⟨P, hP, hd⟩
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Main ===
section
namespace OAI.NumberTheory.ABC.Decoder
theorem decoder : Spec :=
  spec_of_orbit_frame orbitStatement frame_realize
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Homogeneous ===
section
section
namespace OAI.NumberTheory.ABC.Homogeneous
open MvPolynomial
variable {R S M σ τ : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
variable {w : σ → M} {v : τ → M} {m : M} {f : MvPolynomial σ R}
lemma induction_on_C_add_X
    {motive : (m : M) → (p : MvPolynomial σ R) → IsWeightedHomogeneous w p m → Prop}
    (hf : IsWeightedHomogeneous w f m)
    (zero : ∀ n, motive n 0 (isWeightedHomogeneous_zero R w n))
    (C : ∀ a : R, motive 0 (C a) (isWeightedHomogeneous_C w a))
    (add : ∀ n p q hp hq, motive n p hp → motive n q hq → motive n (p + q) (hp.add hq))
    (mul_X : ∀ n p i hp, motive n p hp →
      motive (n + w i) (p * X i) (hp.mul (isWeightedHomogeneous_X R w i))) :
    motive m f hf := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact zero _
  | add p q hp hq ihp ihq => exact add _ _ _ _ _ ihp ihq
  | monomial d r hr =>
    have hm := isWeightedHomogeneous_monomial w d r hr
    obtain ⟨n, hn, ih⟩ : ∃ n hn, motive n (monomial d r) hn := by
      refine induction_on_monomial (motive := fun p => ∃ n hn, motive n p hn) ?_ ?_ d r
      · exact fun a => ⟨_, _, C a⟩
      · rintro p i ⟨n, hp, H⟩
        exact ⟨_, _, mul_X n p i hp H⟩
    change motive _ _ hm
    generalize monomial d r = p at *
    by_cases hp : p = 0
    · subst p; exact zero _
    obtain rfl := IsWeightedHomogeneous.inj_right hp hm hn
    exact ih
lemma smul (hf : IsWeightedHomogeneous w f m) (r : R) :
    IsWeightedHomogeneous w (r • f) m :=
  (weightedHomogeneousSubmodule R w m).smul_mem _ hf
lemma aeval [Algebra R S] (hf : IsWeightedHomogeneous w f m)
    {g : σ → MvPolynomial τ S}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (aeval g f) m := by
  induction hf using induction_on_C_add_X with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | C => rw [aeval_C, MvPolynomial.algebraMap_apply]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ _ i _ hp => rw [map_mul, aeval_X]; exact hp.mul (hg i)
lemma bind₁ (hf : IsWeightedHomogeneous w f m)
    {g : σ → MvPolynomial τ R}
    (hg : ∀ i, IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (bind₁ g f) m :=
  Homogeneous.aeval hf hg
lemma rename (hf : IsWeightedHomogeneous w f m) {g : σ → τ}
    (hg : ∀ i, v (g i) = w i) :
    IsWeightedHomogeneous v (rename g f) m := by
  rw [rename_eq_aeval]
  exact Homogeneous.aeval hf (g := fun i => X (g i)) (fun i =>
    (hg i) ▸ isWeightedHomogeneous_X R v (g i))
lemma map (hf : IsWeightedHomogeneous w f m) (g : R →+* S) :
    IsWeightedHomogeneous w (map g f) m := by
  intro d hd
  rw [coeff_map] at hd
  exact hf (fun h => hd (by rw [h, map_zero]))
lemma reweight {N : Type*} [AddCommMonoid N] (hf : IsWeightedHomogeneous w f m)
    (φ : M →+ N) {w' : σ → N} (hw : ∀ i, w' i = φ (w i)) :
    IsWeightedHomogeneous w' f (φ m) := by
  induction hf using induction_on_C_add_X with
  | zero => exact isWeightedHomogeneous_zero ..
  | C => rw [map_zero]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => exact hp.add hq
  | mul_X _ _ i _ hp =>
    rw [map_add, ← hw i]
    exact hp.mul (isWeightedHomogeneous_X ..)
lemma neg {T : Type*} [CommRing T] {p : MvPolynomial σ T}
    (hp : IsWeightedHomogeneous w p m) :
    IsWeightedHomogeneous w (-p) m :=
  (weightedHomogeneousSubmodule T w m).neg_mem hp
lemma sub {T : Type*} [CommRing T] {p q : MvPolynomial σ T}
    (hp : IsWeightedHomogeneous w p m) (hq : IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (p - q) m :=
  (weightedHomogeneousSubmodule T w m).sub_mem hp hq
end OAI.NumberTheory.ABC.Homogeneous
end

-- === MOD: OAI.NumberTheory.ABC.Polar.Repeat ===
section
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T] {A : I → J → ℤ}
lemma Moments.reindex (h : Moments A) (e : T ≃ I) : Moments (fun t ↦ A (e t)) where
  second v := by
    rw [card_congr e, ← h.second]
    exact e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 2)
  fourth v := by
    rw [card_congr e]
    exact (e.sum_comp (fun i ↦ (∑ j, (A i j : ℝ) * v j) ^ 4)).le.trans (h.fourth v)
lemma Moments.replicate (h : Moments A) : Moments (fun i : T × I ↦ A i.2) where
  second v := by
    rw [sum_prod_type]
    simp only [h.second, Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  fourth v := by
    rw [sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, card_prod, nsmul_eq_mul, Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (h.fourth v) (Nat.cast_nonneg (card T))).trans_eq ?_
    ring
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.Signs ===
section
namespace OAI.NumberTheory.ABC.Polar
namespace Signs
open Fintype
section Criterion
variable {I J : Type*} [Fintype I]
theorem criterion (a : I → J → ℝ) (ha : ∀ i j, a i j ^ 2 = 1)
    (hz : ∀ r j k l, r ≠ j → r ≠ k → r ≠ l →
      ∑ i, a i r * a i j * a i k * a i l = 0)
    (v : J → ℝ) (s : Finset J) :
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 2 = card I * ∑ j ∈ s, v j ^ 2 ∧
    ∑ i, (∑ j ∈ s, a i j * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j ∈ s, v j ^ 2) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert r s hr ih =>
    let x i := ∑ j ∈ s, a i j * v j
    have nr {j} (hj : j ∈ s) : r ≠ j := fun h ↦ hr (h.symm ▸ hj)
    have step (b : I → ℝ) (hb : ∀ j ∈ s, ∑ i, b i * a i j = 0) :
        ∑ i, b i * x i = 0 := by
      simp only [x, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul, hb j hj, zero_mul]
    have sum_zero : ∑ i, a i r * x i = 0 := by
      refine step _ (fun j hj ↦ ?_)
      rw [← hz r j j j (nr hj) (nr hj) (nr hj)]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [mul_assoc (a i r * _), ← pow_two, ha, mul_one]
    have cube_zero : ∑ i, a i r * x i ^ 3 = 0 := by
      simp only [pow_succ, pow_zero, one_mul, ← mul_assoc]
      refine step _ (fun j hj ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ j)]
      refine step _ (fun k hk ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ k)]
      exact step _ (fun l hl ↦ hz r j k l (nr hj) (nr hk) (nr hl))
    simp only [Finset.sum_insert hr]
    obtain ⟨h2, h4⟩ := ih
    change (∑ i, x i ^ 2) = _ at h2
    change (∑ i, x i ^ 4) ≤ _ at h4
    change (∑ i, (a i r * v r + x i) ^ 2) = _ ∧
      (∑ i, (a i r * v r + x i) ^ 4) ≤ _
    constructor
    · have id (i : I) : (a i r * v r + x i) ^ 2 =
          v r ^ 2 + 2 * v r * (a i r * x i) + x i ^ 2 := by
        linear_combination (v r ^ 2) * ha i r
      simp only [id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_zero, h2]
      ring
    · have id (i : I) : (a i r * v r + x i) ^ 4 =
          v r ^ 4 +
          4 * v r ^ 3 * (a i r * x i) +
          6 * v r ^ 2 * x i ^ 2 +
          4 * v r * (a i r * x i ^ 3) +
          x i ^ 4 := by
        linear_combination ((a i r ^ 2 + 1) * v r ^ 4 + 4 * a i r * v r ^ 3 * x i +
          6 * v r ^ 2 * x i ^ 2) * ha i r
      simp only [id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sum_zero, cube_zero, h2]
      have hp : 0 ≤ 2 * (card I : ℝ) * v r ^ 4 := by positivity
      linear_combination h4 + hp
end Criterion
section BCH
variable {F : Type*} [Field F] [CharP F 2]
lemma sidon (a b c d : F) (hb : a ≠ b) (hc : a ≠ c) (hd : a ≠ d)
    (hs : a + b + c + d = 0) :
    a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 ≠ 0 := by
  have h : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = (a + b) * (a + c) * (a + d) := by
    rw [← CharTwo.add_eq_zero.mp hs]
    clear hb hc hd hs
    grind only
  rw [h]
  exact mul_ne_zero (mul_ne_zero (CharTwo.add_eq_zero.not.mpr hb)
    (CharTwo.add_eq_zero.not.mpr hc)) (CharTwo.add_eq_zero.not.mpr hd)
lemma exists_char [Finite F] : ∃ χ : AddChar F ℤ, χ.IsPrimitive := by
  let : Algebra (ZMod 2) F := ZMod.algebra _ _
  let ψ := AddChar.zmodChar 2 (show (-1 : ℤ) ^ 2 = 1 by norm_num)
  let f := Algebra.trace (ZMod 2) F
  refine ⟨ψ.compAddMonoidHom f.toAddMonoidHom,
    AddChar.IsPrimitive.of_ne_one (AddChar.ne_one_iff.mpr ?_)⟩
  obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod 2) F 1
  refine ⟨x, ?_⟩
  change ψ ((Algebra.trace (ZMod 2) F) x) ≠ 1
  rw [hx]
  rw [AddChar.zmodChar_apply]
  decide
lemma bch [Fintype F] {J : Type*} [Fintype J] (x : J ↪ F) :
    ∃ A : F × F → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A := by
  classical
  obtain ⟨χ, hχ⟩ := exists_char (F := F)
  let A (i : F × F) (j : J) := χ (i.1 * x j + i.2 * x j ^ 3)
  have hsq (i : F × F) (j : J) : A i j ^ 2 = 1 := by
    rw [pow_two]
    unfold A
    rw [← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]
  refine ⟨A, fun i j ↦ ?_, ?_⟩
  · rcases sq_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
  have hcrit := criterion (fun i j ↦ (A i j : ℝ))
    (fun i j ↦ by exact_mod_cast hsq i j)
  suffices hz : ∀ r j k l, r ≠ j → r ≠ k → r ≠ l →
      ∑ i, (A i r : ℝ) * A i j * A i k * A i l = 0 from
    ⟨fun v ↦ (hcrit hz v Finset.univ).1, fun v ↦ (hcrit hz v Finset.univ).2⟩
  intro r j k l hj hk hl
  norm_cast
  let a := x r + x j + x k + x l
  let b := x r ^ 3 + x j ^ 3 + x k ^ 3 + x l ^ 3
  have hprod (i : F × F) : A i r * A i j * A i k * A i l = χ (i.1 * a) * χ (i.2 * b) := by
    simp only [A, ← AddChar.map_add_eq_mul]
    congr 1
    dsimp [a, b]
    ring
  simp_rw [hprod]
  rw [sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [AddChar.sum_mulShift a hχ, AddChar.sum_mulShift b hχ]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := sidon _ _ _ _ (x.injective.ne hj)
      (x.injective.ne hk) (x.injective.ne hl) ha
    simp [hb]
  · simp [ha]
end BCH
end Signs
open Fintype
theorem signs : SignsStatement := by
  rintro Q hQ ⟨b, rfl⟩ J _ n hJ ⟨t, ht⟩
  let F := GaloisField 2 b
  let : Fintype F := Fintype.ofFinite _
  have hF : card F = 2 ^ b := card_eq_nat_card.trans
    (GaloisField.card 2 b (by rintro rfl; simp at hQ))
  obtain ⟨x⟩ : Nonempty (J ↪ F) :=
    Function.Embedding.nonempty_of_card_le (hJ.trans_eq hF.symm)
  obtain ⟨A, ha, hm⟩ := Signs.bch x
  let e : Fin n ≃ Fin t × F × F := Fintype.equivOfCardEq (by
    simp only [card_prod, Fintype.card_fin, ht, hF]
    ring)
  exact ⟨fun i ↦ A (e i).2, fun _ _ ↦ ha _ _, hm.replicate.reindex e⟩
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring ===
section
section
noncomputable section
namespace MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
public def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) where
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp
  add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)
variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}
lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl
@[simp]
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]
@[simp]
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)
@[simp]
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem
lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)
lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset
lemma range_map_subtype (s : Subring R) :
    (map (σ := σ) s.subtype).range = coeffsSubring σ s := by
  rw [range_map_eq_coeffsSubring, Subring.range_subtype]
lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm
lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)
lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx
lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm ===
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
public def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
public def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
public def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support ===
section
section
namespace MvPolynomial
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h
lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)
lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩
lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h
lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    rw [monomial_zero', eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}
lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h
end Weight
lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff
lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]
lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum ===
section
section
noncomputable section
open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ τ : Type*}
namespace Finsupp
lemma induction_sumElim {γ : Type*} [Zero γ] {motive : (σ ⊕ τ →₀ γ) → Prop}
    (d : σ ⊕ τ →₀ γ) (sumElim : ∀ a b, motive (sumElim a b)) : motive d := by
  rw [← comapDomain_sumElim_comapDomain d]
  exact sumElim ..
@[simp]
lemma degree_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    (a.sumElim b).degree = a.degree + b.degree :=
  sum_sumElim a b (fun _ n => n)
end Finsupp
namespace MvPolynomial
variable {R S : Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)
lemma coeff_sumAlgEquiv_symm :
    coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) = coeff b (coeff a q) := by
  rw [← coeff_coeff_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b, a)
lemma sumAlgEquiv_monomial_sumElim (x : R) :
    sumAlgEquiv R σ τ (monomial (a.sumElim b) x) = monomial a (monomial b x) := by
  classical
  ext i j
  change coeff j (coeff i (sumAlgEquiv R σ τ (monomial (a.sumElim b) x))) =
    coeff j (coeff i (monomial a (monomial b x)))
  rw [coeff_coeff_sumAlgEquiv, coeff_monomial_apply, coeff_monomial_apply]
  have : a.sumElim b = i.sumElim j ↔ a = i ∧ b = j :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff.trans
      (iff_of_eq (Prod.mk.injEq a b i j))
  simp only [this]
  by_cases h : a = i <;> simp [h]
lemma sumAlgEquiv_symm_monomial_monomial (x : R) :
    (sumAlgEquiv R σ τ).symm (monomial a (monomial b x)) = monomial (a.sumElim b) x := by
  rw [← sumAlgEquiv_monomial_sumElim, AlgEquiv.symm_apply_apply]
lemma sumAlgEquiv_map (f : R →+* S) :
    sumAlgEquiv S σ τ (map f p) = map (map f) (sumAlgEquiv R σ τ p) := by
  ext i j
  change coeff j (coeff i (sumAlgEquiv S σ τ (map f p))) =
    coeff j (coeff i (map (map f) (sumAlgEquiv R σ τ p)))
  rw [coeff_coeff_sumAlgEquiv, coeff_map_apply, coeff_map_apply, coeff_map_apply, coeff_coeff_sumAlgEquiv]
lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp
lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b, a.sumElim b ∈ p.support := by
  simp only [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
  simp [Ne, MvPolynomial.ext_iff]
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]
lemma mem_support_sumAlgEquiv_symm :
    a.sumElim b ∈ ((sumAlgEquiv R σ τ).symm q).support ↔ b ∈ (coeff a q).support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff (a.sumElim b) ((sumAlgEquiv R σ τ).symm q) ≠ 0 ↔ coeff b (coeff a q) ≠ 0
  rw [coeff_sumAlgEquiv_symm]
lemma totalDegree_sumAlgEquiv_le :
    (sumAlgEquiv R σ τ p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree_le_iff]
  intro a ha
  obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  exact (Nat.le_add_right ..).trans h
lemma totalDegree_coeff_sumAlgEquiv_le_sub :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree - a.degree := by
  rw [totalDegree_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  have h := degree_le_totalDegree hb
  rw [Finsupp.degree_sumElim] at h
  omega
lemma totalDegree_coeff_sumAlgEquiv_le :
    (coeff a (sumAlgEquiv R σ τ p)).totalDegree ≤ p.totalDegree :=
  (totalDegree_coeff_sumAlgEquiv_le_sub ..).trans (Nat.sub_le ..)
lemma totalDegree_sumAlgEquiv_symm_le {d : ℕ}
    (h : ∀ a ∈ q.support, (coeff a q).totalDegree ≤ d) :
    ((sumAlgEquiv R σ τ).symm q).totalDegree ≤ q.totalDegree + d := by
  rw [totalDegree_le_iff]
  intro e
  induction e using Finsupp.induction_sumElim with
  | sumElim a b =>
    rw [mem_support_sumAlgEquiv_symm, Finsupp.degree_sumElim]
    intro hb
    have ha : a ∈ q.support := by
      apply mem_support_iff.mpr
      intro hz
      simp [hz] at hb
    exact Nat.add_le_add (degree_le_totalDegree ha) ((degree_le_totalDegree hb).trans (h _ ha))
lemma degreeOf_sumAlgEquiv (i : σ) :
    degreeOf i (sumAlgEquiv R σ τ p) = degreeOf (.inl i) p := by
  refine le_antisymm (degreeOf_le_iff.mpr ?_) (degreeOf_le_iff.mpr ?_)
  · intro a ha
    obtain ⟨b, hb⟩ := (mem_support_sumAlgEquiv ..).mp ha
    exact (degreeOf_le_iff (n := .inl i)).mp le_rfl _ hb
  · intro e
    induction e using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hb
      exact degreeOf_le_iff.mp le_rfl _ ((mem_support_sumAlgEquiv ..).mpr ⟨b, hb⟩)
lemma degreeOf_coeff_sumAlgEquiv_le (j : τ) :
    degreeOf j (coeff a (sumAlgEquiv R σ τ p)) ≤ degreeOf (.inr j) p := by
  rw [degreeOf_le_iff]
  intro b hb
  rw [mem_support_coeff_sumAlgEquiv] at hb
  exact (degreeOf_le_iff (n := .inr j)).mp le_rfl _ hb
lemma sumAlgEquiv_rename_inl (p : MvPolynomial σ R) :
    sumAlgEquiv R σ τ (rename Sum.inl p) = map C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ..) p
lemma sumAlgEquiv_rename_inr (p : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add, h, g]
  | mul_X _ i h => cases i <;> simp [h]
end
section Subring
variable [CommRing R] (s : Subring R)
lemma sumAlgEquiv_mem_coeffsSubring (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s := by
  simp only [mem_coeffsSubring, coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => Finsupp.induction_sumElim (motive := fun d => coeff d p ∈ s) d h, fun h _ _ => h _⟩
lemma sumAlgEquiv_symm_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  rw [← sumAlgEquiv_mem_coeffsSubring, AlgEquiv.apply_symm_apply]
lemma commAlgEquiv_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    commAlgEquiv R σ τ q ∈ coeffsSubring τ (coeffsSubring σ s) ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  simp only [mem_coeffsSubring, coeff_coeff_commAlgEquiv]
  exact forall_comm
end Subring
lemma sum_support_split [CommSemiring R] {M : Type*} [AddCommMonoid M]
    (p : MvPolynomial (σ ⊕ τ) R) (f : (σ ⊕ τ →₀ ℕ) → M) :
    ∑ d ∈ p.support, f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support, f (a.sumElim b) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a, b⟩ _ ⟨i, j⟩ _ h
    have : (a, b) = (i, j) := Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b, hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl
section
lemma radiusWeight_sumElim (r : σ → ℝ≥0) (s : τ → ℝ≥0)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b := by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0) (s : τ → ℝ≥0)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))
lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p := by
  simp only [l1_apply, Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv, radiusWeight_sumElim, mul_assoc, mul_comm (radiusWeight s b)]
lemma l1_sumAlgEquiv_symm :
    l1 v (Sum.elim r s) ((sumAlgEquiv R σ τ).symm q) = l1 (l1 v s) r q := by
  rw [← l1_sumAlgEquiv, AlgEquiv.apply_symm_apply]
lemma l1_commAlgEquiv :
    l1 (l1 v r) s (commAlgEquiv R σ τ q) = l1 (l1 v s) r q := by
  obtain ⟨p, rfl⟩ := (sumAlgEquiv R σ τ).surjective q
  have : Sum.elim s r ∘ Sum.swap = Sum.elim r s := by ext (_ | _) <;> rfl
  have hi : Function.Injective (Sum.swap : σ ⊕ τ → _) := (Equiv.sumComm σ τ).injective
  rw [commAlgEquiv_sumAlgEquiv, l1_sumAlgEquiv, l1_sumAlgEquiv,
    l1_rename _ _ hi, this]
end
variable [SeminormedCommRing R]
@[simp]
lemma norm_sumAlgEquiv (p : MvPolynomial (σ ⊕ τ) R) :
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖ := by
  have h := l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have : Sum.elim (1 : σ → ℝ≥0) (1 : τ → ℝ≥0) = 1 := by ext (_ | _) <;> rfl
  rw [this] at h
  exact h
@[simp]
lemma norm_sumAlgEquiv_symm (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖ := by
  rw [← norm_sumAlgEquiv, AlgEquiv.apply_symm_apply]
@[simp]
lemma norm_commAlgEquiv (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖commAlgEquiv R σ τ q‖ = ‖q‖ :=
  l1_commAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 q
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Translate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]
section
variable (p)
public def invSupport (f : WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support
variable {p} in
@[simp] theorem mem_invSupport_iff {m : σ × Fin s →₀ ℕ} {f : WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff
theorem invDeriv_apply (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl
theorem invDeriv_mul [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (f g : WP σ s R) :
    invDeriv p m (f * g) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, invDeriv p i.1 f * invDeriv p i.2 g := by
  rw [invDeriv_apply, map_mul, map_mul, coeff_mul_apply]; rfl
theorem coeff_invDeriv (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _
theorem swap_coadd (f : WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, add_comm]
  congr 1 <;> exact W.ext fun _ => by simp
theorem coeff_invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply, invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv, swap_coadd]
theorem map_coadd (g : R →+* A) (f : WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  rw [coadd, coadd, map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> exact W.ext fun _ => by simp
theorem map_invDeriv (g : R →+* A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  change coeff i (map g (invDeriv p m f)) = coeff i (invDeriv p m (map g f))
  rw [coeff_map_apply, coeff_invDeriv, coeff_invDeriv, ← map_coadd, coeff_map_apply]
theorem invDeriv_C [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (r : R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply, coadd, coeff_C]
end
section Evaluation
variable [Algebra R A]
theorem aeval_coadd (x y : σ → W p s A) (f : WP σ s R) :
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x + y) f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, Pi.add_apply]
  congr 1 <;> exact W.ext fun _ => by simp
theorem waeval_add (x y : σ → W p s A) (f : WP σ s R) :
    waeval (x + y) f =
      ∑ m ∈ invSupport p f, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [← aeval_coadd, aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial, map_one, one_mul]
  exact eval₂_eq ..
theorem waeval_add_of_subset (x y : σ → W p s A) (f : WP σ s R)
    {t : Finset (σ × Fin s →₀ ℕ)} (h : invSupport p f ⊆ t) :
    waeval (x + y) f =
      ∑ m ∈ t, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff, not_not] at hm
  rw [hm, map_zero, zero_mul]
theorem waeval_invDeriv_self (x : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  classical
  have h (g : WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift, show (fun i => W.map C (x i) + wx i) = (fun i => W.map C (x i)) + wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _), coeff_sum_apply]
  simp [h]
theorem waeval_invDeriv (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i) + wx i) f) := by
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv, waeval, aeval_map_algebraMap, shift,
    waeval, aeval_map_algebraMap] at h
theorem algHom_invDeriv (p : ℕ) [Fact p.Prime] (g : WP σ s R →ₐ[R] A)
    (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i)) + wx i) f) := by
  rw [algHom_eq_waeval p, waeval_invDeriv]
end Evaluation
variable (p)
@[simp] theorem constantCoeff_invDeriv (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  simpa using waeval_invDeriv_self (p := p) 0 m f
@[simp] theorem invDeriv_zero (f : WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)
variable {p} in
theorem shift_invDeriv (z : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)), waeval_invDeriv, waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx, map_add, add_assoc]
  rfl
theorem invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h : waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self, waeval_invDeriv_self, shift_invDeriv, shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv, waeval, aeval_map_algebraMap, slot_wx, Prod.mk.eta,
    aeval_X_left_apply] using h
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Energy ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}
namespace WEnergy
variable [Fact p.Prime]
theorem trunc (hx : WEnergy w x) (j : Fin s) :
    WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x) := by
  intro i
  rw [W.slot_trunc]
  refine (hx _).mono ?_
  rw [Fin.val_castLE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (Nat.cast_nonneg _) _)
theorem of_trunc (h : ∀ j : Fin s, WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x)) :
    WEnergy w x :=
  fun j => h j (Fin.last _)
theorem add (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x + y) := by
  refine of_trunc fun j => ?_
  rw [map_add]; exact (hx.trunc j).add (hy.trunc j)
theorem neg (hx : WEnergy w x) : WEnergy w (-x) := by
  refine of_trunc fun j => ?_
  rw [map_neg]; exact (hx.trunc j).neg
theorem sub (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
omit [Fact p.Prime] in
theorem of_deg_zero (h : WDeg w 0 x) : WEnergy w x :=
  fun j => h.mono (Nat.cast_nonneg j.val) j
@[simp] theorem zero : WEnergy w (0 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.zero
theorem map_C {x : W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C
theorem one : WEnergy w (1 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.one
variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}
theorem sum (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
omit [Fact p.Prime] in
theorem single {i : ℕ} {f : MvPolynomial τ R} (hf : Deg w (i * (p:ℝ)^i) f) :
    WEnergy w (W.single (p := p) (s := s) i f) := by
  intro j; rw [W.slot_single]
  split
  · subst i; exact hf
  · exact Deg.zero
variable [CharP R p]
theorem mul (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x * y) := by
  rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [W.single_mul_single]
  apply single
  rw [Nat.cast_add, pow_add, add_mul]
  refine Deg.mul ?_ ?_
  · convert (hx i).pow (p^j.val) using 1
    rw [Nat.cast_pow]
    ring
  · convert (hy j).pow (p^i.val) using 1
    rw [Nat.cast_pow]
    ring
theorem prod (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∏ i ∈ t, z i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h
theorem pow (hx : WEnergy w x) (n : ℕ) : WEnergy w (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx
end WEnergy
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R S : Type*} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}
theorem wt_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _
theorem wt_pos (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 0 < wt p i :=
  pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _
theorem one_le_wt (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)
theorem energy_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ energy p i :=
  mul_nonneg (Nat.cast_nonneg _) (wt_nonneg p i)
theorem scaledWt_nonneg (p : ℕ) (hv : ∀ i, 0 ≤ v i) (i : σ × Fin s) :
    0 ≤ scaledWt p v i :=
  mul_nonneg (hv _) (wt_nonneg p i)
section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}
theorem WDeg.wx_scaled :
    WDeg (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
protected theorem WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl
protected theorem Deg.waeval (hf : Deg v' d f)
    (hx : ∀ i j, Deg w (v' (i, j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem Deg.waeval_scaled (hf : Deg (scaledWt p v) d f)
    (hx : ∀ i, WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
theorem Deg.waeval_wt (hf : Deg (wt p) d f)
    (hx : ∀ i, WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
theorem WLow.wx_scaled :
    WLow (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Low.X le_rfl
protected theorem WLow.wx :
    WLow (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Low.X le_rfl
protected theorem Low.waeval (hf : Low v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem Low.waeval_scaled (hf : Low (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx
theorem Low.waeval_wt (hf : Low (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
protected theorem High.waeval (hf : High v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    High w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem High.waeval_scaled (hf : High (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval hx
theorem High.waeval_wt (hf : High (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
theorem WHomog.wx_scaled :
    WHomog (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Homog.X rfl
protected theorem WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl
protected theorem Homog.waeval (hf : Homog v' d f)
    (hx : ∀ i j, Homog w (v' (i, j)) ((x i).slot j)) :
    Homog w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem Homog.waeval_scaled (hf : Homog (scaledWt p v) d f)
    (hx : ∀ i, WHomog w (v i) (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval hx
theorem Homog.waeval_wt (hf : Homog (wt p) d f)
    (hx : ∀ i, WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
protected theorem WEnergy.wx :
    WEnergy (energy p) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
theorem Deg.waeval_energy (hf : Deg (energy p) d f)
    (hx : ∀ i, WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
end
variable [Fact p.Prime] {f : WP σ s R}
protected theorem Deg.shift (hf : Deg (wt p) d f) (z : σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) :=
  hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx
theorem Deg.shift_scaled (hf : Deg (scaledWt p v) d f)
    (hv : ∀ i, 0 ≤ v i) (z : σ → W p s R) :
    Deg (scaledWt p v) d (Witt.shift z f) :=
  hf.waeval_scaled fun _ => (WDeg.map_C.mono (hv _)).add WDeg.wx_scaled
theorem Deg.shift_energy (hf : Deg (energy p) d f) (z : σ → W p s R) :
    Deg (energy p) d (Witt.shift z f) :=
  hf.waeval_energy fun _ => WEnergy.map_C.add WEnergy.wx
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualPull ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {I J : Type*} [Fintype J] {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
public def encode (A : I → J → ℤ) : (J → K) →+ (I → K) where
  toFun x i := ∑ j, (A i j : K) * x j
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
variable (A : I → J → ℤ)
lemma encode_apply (x : J → K) (i : I) : encode A x i = ∑ j, (A i j : K) * x j := rfl
lemma map_encode {L : Type*} [CommRing L] (g : K →+* L) (x : J → K) (i : I) :
    g (encode A x i) = encode A (fun j => g (x j)) i := by simp [encode_apply]
variable (p) in
public def pull : WP I s K →ₐ[K] WP J s K :=
  waeval (encode A (wx (p := p)))
lemma waeval_pull {L : Type*} [CommRing L] [Algebra K L]
    (x : J → W p s L) (f : WP I s K) :
    waeval x (pull p A f) = waeval (encode A x) f := by
  rw [pull, algHom_waeval]
  exact waeval_congr (fun _ => by simp [map_encode]) f
variable (p)
lemma constantCoeff_pull (f : WP I s K) : constantCoeff (pull p A f) = constantCoeff f := by
  simpa using waeval_pull A (0 : J → W p s K) f
lemma invDeriv_pull (m : J × Fin s →₀ ℕ) (f : WP I s K) :
    invDeriv p m (pull p A f) =
      pull p A (∑ n ∈ invSupport p f, monomial n ((pull p A (invDeriv p n f)).coeff m)) := by
  let x : J → W p s (WP J s (WP J s K)) := wx
  let y : J → W p s (WP J s (WP J s K)) := fun i => W.map C (wx i)
  have ex (g : WP J s K) : waeval x g = map C g := by
    rw [waeval, ← aeval_map_algebraMap (WP J s K)]
    exact waeval_wx (p := p) _
  have ey (g : WP J s K) : waeval y g = C g :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom K _ _) g).symm
  have e0 : invDeriv p m (pull p A f) = (waeval (y + x) (pull p A f)).coeff m := by
    rw [← waeval_wx (p := p) (invDeriv p m _), waeval_invDeriv]
    rfl
  rw [e0, add_comm y x, waeval_pull, map_add, waeval_add, coeff_sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← waeval_pull, ← waeval_pull, ex, ey, mul_comm, coeff_C_mul_apply, coeff_map_apply]
  rw [mul_comm, C_mul', ← map_smul, smul_monomial, smul_eq_mul, mul_one]
lemma homog_encode (i : I) :
    WHomog (wt p) 1 (encode A (wx (p := p) (s := s) (R := K)) i) := by
  rw [encode_apply]
  refine WHomog.sum fun j _ => ?_
  simpa using WHomog.mul
    (WHomog.map_C (x := (A i j : W p s K))) (WHomog.wx (i := j))
variable {p}
lemma pull_homog {d : ℝ} {f : WP I s K}
    (hf : Homog (wt p) d f) : Homog (wt p) d (pull p A f) :=
  hf.waeval_wt (homog_encode p A)
lemma pull_deg {d : ℝ} {f : WP I s K}
    (hf : Deg (wt p) d f) : Deg (wt p) d (pull p A f) :=
  hf.waeval_wt (fun i => (homog_encode p A i).deg)
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualPairing ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open MvPolynomial
variable {K V σ : Type*} [Field K] [AddCommGroup V] [Module K V]
public def PerfectOn (b : V →ₗ[K] V →ₗ[K] K) (S : Submodule K V) : Prop :=
  (b.compl₁₂ S.subtype S.subtype).IsPerfPair
namespace PerfectOn
variable {b : V →ₗ[K] V →ₗ[K] K} {S : Submodule K V}
lemma flip (h : PerfectOn b S) : PerfectOn b.flip S :=
  LinearMap.IsPerfPair.flip h
lemma of_right [FiniteDimensional K S]
    (h : ∀ x ∈ S, (∀ y ∈ S, b y x = 0) → x = 0) : PerfectOn b S := by
  let f := (b.compl₁₂ S.subtype S.subtype).flip
  suffices f.IsPerfPair from this.flip
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => Subtype.ext ?_
    exact h x x.property fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩
  exact LinearMap.IsPerfPair.of_bijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩
lemma ext_right (h : PerfectOn b S) {x x' : V} (hx : x ∈ S) (hx' : x' ∈ S)
    (e : ∀ y ∈ S, b y x = b y x') : x = x' := by
  let f := b.compl₁₂ S.subtype S.subtype
  let : f.IsPerfPair := h
  have he : (⟨x, hx⟩ : S) = ⟨x', hx'⟩ :=
    (LinearMap.IsPerfPair.bijective_right f).injective (LinearMap.ext fun y => e y y.property)
  exact congrArg Subtype.val he
public def response (h : PerfectOn b S) : Module.Dual K V →ₗ[K] V :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  S.subtype.comp (f.flip.toPerfPair.symm.toLinearMap.comp S.dualRestrict)
lemma mem_response (h : PerfectOn b S) (l : Module.Dual K V) :
    h.response l ∈ S := (show ∀ x : S, (x : V) ∈ S from Subtype.property) _
lemma apply_response (h : PerfectOn b S) (l : Module.Dual K V) {y : V} (hy : y ∈ S) :
    b y (h.response l) = l y :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI : f.IsPerfPair := h
  f.apply_toPerfPair_flip (S.dualRestrict l) ⟨y, hy⟩
end PerfectOn
lemma detect_monomial (f : MvPolynomial σ K →ₗ[K] V) {x : MvPolynomial σ K} (h : f x ≠ 0) :
    ∃ m ∈ x.support, f (monomial m 1) ≠ 0 := by
  contrapose! h
  rw [x.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  simpa only [← map_smul, smul_zero, smul_monomial, smul_eq_mul, mul_one] using
    congrArg ((x.coeff m) • ·) (h m hm)
variable {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
variable {M : Type*} [AddCommMonoid M]
public def GradedPair (b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K)
    (w : σ → M) : Prop :=
  ∀ ⦃m n : σ →₀ ℕ⦄, b (monomial m 1) (monomial n 1) ≠ 0 →
    Finsupp.weight w m = Finsupp.weight w n
namespace GradedPair
variable {w : σ → M}
lemma flip (h : GradedPair b w) : GradedPair b.flip w := fun _ _ h' => (h h').symm
lemma detect_overlap (h : GradedPair b w) {x y : MvPolynomial σ K} (hxy : b x y ≠ 0) :
    ∃ m ∈ x.support, ∃ n ∈ y.support, Finsupp.weight w m = Finsupp.weight w n := by
  obtain ⟨m, hm, h'⟩ := detect_monomial (b.flip y) hxy
  obtain ⟨n, hn, h''⟩ := detect_monomial (b (monomial m 1)) h'
  exact ⟨m, hm, n, hn, h h''⟩
lemma detect_support (h : GradedPair b w) {S : Set (σ →₀ ℕ)}
    (hp : PerfectOn b (restrictSupport K S))
    {x : MvPolynomial σ K} (hx : x ∈ restrictSupport K S) {m : σ →₀ ℕ}
    (hm : m ∈ x.support) :
    ∃ n ∈ S, Finsupp.weight w n = Finsupp.weight w m ∧ b (monomial n 1) x ≠ 0 := by
  classical
  let x' := weightedHomogeneousComponent w (Finsupp.weight w m) x
  have hx' : x' ∈ restrictSupport K S := by
    rw [mem_restrictSupport_iff, support_weightedHomogeneousComponent]
    exact Set.Subset.trans (Finset.coe_subset.mpr (Finset.filter_subset ..)) hx
  have hex : ∃ y ∈ restrictSupport K S, b y x' ≠ 0 := by
    by_contra! hc
    have e : x' = 0 := hp.ext_right hx' (Submodule.zero_mem _) fun y hy =>
      (hc y hy).trans (map_zero _).symm
    exact mem_support_iff.mp hm (by
      have := congrArg (fun q => MvPolynomial.coeff m q) e
      simpa [x', coeff_weightedHomogeneousComponent] using this)
  obtain ⟨y, hy, h'⟩ := hex
  obtain ⟨n, hn, hn'⟩ := detect_monomial (b.flip x') h'
  change b (monomial n 1) x' ≠ 0 at hn'
  obtain ⟨a, ha, hna⟩ := detect_monomial _ hn'
  rw [support_weightedHomogeneousComponent] at ha
  have e := (h hna).trans (Finset.mem_filter.mp ha).2
  refine ⟨n, hy hn, e, fun hc => ?_⟩
  obtain ⟨a', ha', hna'⟩ := detect_monomial (b (monomial n 1)) (x := x' - x)
    (by rw [map_sub, hc, sub_zero]; exact hn')
  exact mem_support_iff.mp ha' (by simp [x', coeff_weightedHomogeneousComponent, ← h hna', e])
end GradedPair
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualAction ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
public abbrev Action (σ K : Type*) [Field K] :=
  MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K)
namespace Action
variable {σ K : Type*} [Field K]
open scoped IsMulCommutative in
lemma exists_of_commute (op : σ → Module.End K (MvPolynomial σ K))
    (h : ∀ i j, Commute (op i) (op j)) : ∃ a : Action σ K, ∀ i, a (X i) = op i := by
  let S := Algebra.adjoin K (Set.range op)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  let f : σ → S := fun i => ⟨op i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨S.val.comp (aeval f), fun i => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl
variable (a : Action σ K)
theorem C_apply (r : K) (x : MvPolynomial σ K) : a (C r) x = r • x := by
  rw [← algebraMap_eq, a.commutes]; rfl
public def pair : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  a.toLinearMap.compr₂ (lcoeff K 0)
lemma pair_apply (u x : MvPolynomial σ K) : a.pair u x = constantCoeff (a u x) := by rfl
lemma pair_mul (u v x : MvPolynomial σ K) : a.pair (u * v) x = a.pair u (a v x) := by
  rw [pair_apply, map_mul]; rfl
lemma pair_one (x : MvPolynomial σ K) : a.pair 1 x = constantCoeff x := by
  rw [pair_apply, map_one]; rfl
public def Lowers (w : σ → ℝ) : Prop :=
  ∀ (i : σ) {g : MvPolynomial σ K} {d : ℝ}, Homog w d g → Homog w (d - w i) (a (X i) g)
namespace Lowers
variable {a} {w : σ → ℝ}
lemma homog (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Homog w e u) (hg : Homog w d g) : Homog w (d - e) (a u g) := by
  have hu' : IsWeightedHomogeneous w u e := fun _ h => hu _ (mem_support_iff.mpr h)
  clear hu
  induction hu' using Homogeneous.induction_on_C_add_X generalizing g d with
  | zero => simp
  | C => rw [C_apply, sub_zero]; exact hg.smul _
  | add _ _ _ _ _ hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact (hp hg).add (hq hg)
  | mul_X _ _ i _ ih =>
    rw [mul_comm, map_mul, ← sub_sub]
    exact ha i (ih hg)
lemma graded (ha : a.Lowers w) : GradedPair a.pair w := by
  intro m n h
  apply (sub_eq_zero.mp ?_).symm
  by_contra hn
  exact h (by
    rw [pair_apply]
    exact (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).constantCoeff_eq_zero (Ne.symm hn))
lemma deg (ha : a.Lowers w) {u g : MvPolynomial σ K} {e d : ℝ}
    (hu : Low w e u) (hg : Deg w d g) : Deg w (d - e) (a u g) := by
  rw [u.as_sum, map_sum, LinearMap.sum_apply]
  refine Deg.sum fun m hm => ?_
  rw [g.as_sum, map_sum]
  exact Deg.sum fun n hn =>
    (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).deg.mono
      (sub_le_sub (hg n hn) (hu m hm))
end Lowers
end Action
 lemma weight_induction {P : ℝ → Prop} (d : ℝ)
    (neg : ∀ e, e < 0 → P e)
    (step : ∀ e, 0 ≤ e → (∀ t, t ≤ e - 1 → P t) → P e) : P d := by
  obtain ⟨n, hn⟩ := exists_nat_gt d
  induction n generalizing d with
  | zero => exact neg d (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge d 0 with h | h
    · exact neg d h
    rw [Nat.cast_succ, ← sub_lt_iff_lt_add] at hn
    exact step d h fun t ht => ih t (ht.trans_lt hn)
variable {σ K : Type*} [Field K]
public abbrev through (K : Type*) [Field K] (w : σ → ℝ) (d : ℝ) :=
  restrictSupport K {m | Finsupp.weight w m ≤ d}
lemma Action.Lowers.perfect [Finite σ] {a : Action σ K} {w : σ → ℝ}
    (ha : a.Lowers w) (hw : ∀ i, 1 ≤ w i) {d : ℝ}
    (kernel : ∀ g, Deg w d g → constantCoeff g = 0 → (∀ i, a (X i) g = 0) → g = 0) :
    PerfectOn a.pair (through K w d) := by
  have hw' (i : σ) := lt_of_lt_of_le zero_lt_one (hw i)
  have : Finite ↥({m | Finsupp.weight w m ≤ d} : Set _) := finite_weight_le hw' d
  have : FiniteDimensional K (through K w d) := Module.Finite.of_basis (basisRestrictSupport ..)
  suffices ∀ e ≤ d, ∀ g, Deg w e g → (∀ u, Deg w e u → a.pair u g = 0) → g = 0 from
    PerfectOn.of_right (this d le_rfl)
  intro e
  induction e using weight_induction with
  | neg e he =>
    exact fun _ _ hg _ => ((Low.any fun i => (hw' i).le).high he).eq_zero hg
  | step e he ih =>
    intro hed g hg h
    apply kernel _ (hg.mono hed)
    · rw [← a.pair_one]
      exact h _ (Deg.one he)
    intro i
    refine ih (e - w i) (sub_le_sub_left (hw i) _)
      ((sub_le_self _ (hw' i).le).trans hed) _ (ha.deg (Low.X le_rfl) hg) ?_
    intro u hu
    rw [← a.pair_mul]
    exact h _ (by simpa using hu.mul (Deg.X (le_refl (w i))))
lemma intertwine {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (a : MvPolynomial σ K →ₐ[K] Module.End K V) (b : MvPolynomial σ K →ₐ[K] Module.End K W)
    (f : V →ₗ[K] W) (hf : ∀ i v, f (a (X i) v) = b (X i) (f v)) (u) (v) :
    f (a u v) = b u (f v) := by
  induction u using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [← algebraMap_eq, a.commutes, b.commutes]
    exact map_smul f r v
  | add _ _ hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, Module.End.mul_apply, ih, hf]
    rfl
lemma Action.commutes_with (a : Action σ K) (f : Module.End K (MvPolynomial σ K))
    (h : ∀ i x, f (a (X i) x) = a (X i) (f x)) (u x : MvPolynomial σ K) :
    f (a u x) = a u (f x) :=
  intertwine a a f h u x
lemma GradedPair.apply_response_all {w : σ → ℝ} {d : ℝ}
    {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    (h : GradedPair b w)
    (hp : PerfectOn b (through K w d)) (l : Module.Dual K (MvPolynomial σ K))
    (hvanish : ∀ m, d < Finsupp.weight w m → l (monomial m 1) = 0)
    (y : MvPolynomial σ K) : b y (hp.response l) = l y := by
  by_contra hc
  obtain ⟨m, _, hm⟩ := detect_monomial (b.flip (hp.response l) - l) (x := y) (sub_ne_zero.mpr hc)
  have hm' : b (monomial m 1) (hp.response l) ≠ l (monomial m 1) := sub_ne_zero.mp hm
  rcases le_or_gt (Finsupp.weight w m) d with e | e
  · exact hm' (hp.apply_response _ (Deg.monomial e))
  rw [hvanish m e] at hm'
  obtain ⟨n, hn, h'⟩ := detect_monomial _ hm'
  rw [h h'] at e
  exact e.not_ge (hp.mem_response l hn)
lemma PerfectOn.ext_monomial {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d : ℝ} (hp : PerfectOn b (through K w d))
    {g f : MvPolynomial σ K} (hg : Deg w d g) (hf : Deg w d f)
    (h : ∀ m, Finsupp.weight w m ≤ d → b (monomial m 1) g = b (monomial m 1) f) :
    g = f := by
  refine hp.ext_right hg hf fun y hy => ?_
  by_contra hc
  obtain ⟨m, hm, e⟩ := detect_monomial (b.flip g - b.flip f) (x := y) (sub_ne_zero.mpr hc)
  exact sub_ne_zero.mp e (h m (hy hm))
lemma GradedPair.zero_of_deg_lt {b : MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w : σ → ℝ} {d e : ℝ} (hb : GradedPair b w)
    {u f : MvPolynomial σ K} (hu : Homog w e u) (hf : Deg w d f) (h : d < e) : b u f = 0 := by
  by_contra hc
  obtain ⟨m, hm, n, hn, e'⟩ := hb.detect_overlap hc
  exact h.not_ge (((hu m hm).symm.trans e').le.trans (hf n hn))
lemma Action.Lowers.deg' {a : Action σ K} {w : σ → ℝ} (ha : a.Lowers w) (hw : ∀ i, 0 ≤ w i)
    (u) {d : ℝ} {g} (hg : Deg w d g) : Deg w d (a u g) := by
  simpa using ha.deg (u := u) (Low.any hw) hg
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsCoeffL ===
section
section
noncomputable section
variable {σ τ υ R S : Type*}
namespace OAI.NumberTheory.ABC.Witt
open Finsupp in
theorem weight_sumElim {M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m + weight v n := by
  rw [weight_apply, sum_sumElim]
  rfl
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)
theorem coeffL_apply : coeffL m f = (sumAlgEquiv R σ τ f).coeff m := rfl
theorem coeffL_ne_zero : coeffL m f ≠ 0 ↔ m ∈ (sumAlgEquiv R σ τ f).support := by
  rw [coeffL_apply, mem_support_iff]
@[simp] theorem coeff_coeffL :
    (coeffL m f).coeff n = f.coeff (m.sumElim n) :=
  coeff_coeff_sumAlgEquiv m n f
theorem mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f
theorem coeffL_mul [DecidableEq σ] :
    coeffL m (f * g) =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal m, coeffL k.1 f * coeffL k.2 g := by
  simp only [coeffL_apply, map_mul, coeff_mul]
@[simp] theorem coeffL_map (φ : R →+* S) :
    coeffL m (map φ f) = map φ (coeffL m f) := by
  simp only [coeffL_apply, sumAlgEquiv_map, coeff_map]
theorem coeffL_rename_inl (p : MvPolynomial σ R) :
    coeffL m (rename Sum.inl p) = (C (p.coeff m) : MvPolynomial τ R) := by
  rw [coeffL_apply, sumAlgEquiv_rename_inl, coeff_map]
theorem coeffL_rename_inr [DecidableEq σ] (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p) = if m = 0 then p else 0 := by
  rw [coeffL_apply, sumAlgEquiv_rename_inr, coeff_C]
  simp only [@eq_comm _ 0 m]
theorem coeffL_rename_inr_mul (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p * f) = p * coeffL m f := by
  rw [coeffL_apply, map_mul, sumAlgEquiv_rename_inr, coeff_C_mul]
  rfl
theorem as_sum_coeffL :
    f = ∑ m ∈ (sumAlgEquiv R σ τ f).support,
      rename Sum.inr (coeffL m f) * rename Sum.inl (monomial m (1 : R)) := by
  apply (sumAlgEquiv R σ τ).injective
  simp only [map_sum, map_mul, sumAlgEquiv_rename_inr, sumAlgEquiv_rename_inl, map_monomial,
    map_one, C_mul_monomial, mul_one]
  exact as_sum _
variable {m n f g}
theorem ext_coeffL (h : ∀ m, coeffL m f = coeffL m g) : f = g :=
  (sumAlgEquiv R σ τ).injective (MvPolynomial.ext _ _ h)
variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}
theorem Deg.coeffL (hf : Deg (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Deg.of_coeffL (hf : ∀ m, Deg v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Deg (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← le_sub_iff_add_le', ← mem_support_coeffL]
    exact hf m n
theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Low.of_coeffL (hf : ∀ m, Low v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Low (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_le_iff_le_add', ← mem_support_coeffL]
    exact hf m n
theorem High.coeffL (hf : High (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    High v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_lt_iff_lt_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem High.of_coeffL (hf : ∀ m, High v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    High (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_lt_iff_lt_add', ← mem_support_coeffL]
    exact hf m n
theorem Homog.coeffL (hf : Homog (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Homog.of_coeffL (hf : ∀ m, Homog v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Homog (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← eq_sub_iff_add_eq', ← mem_support_coeffL]
    exact hf m n
theorem hom_coeffL_coeff {F G : Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = C (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i, ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ : MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this, coeff_map]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    cases i with
    | inl => rw [hl, sumAlgEquiv_X_inl, map_X]
    | inr => rw [hr, sumAlgEquiv_X_inr, map_C]; rfl
theorem hom_coeffL {F G : Type*}
    [FunLike F (MvPolynomial τ R) (MvPolynomial υ S)]
    [RingHomClass F (MvPolynomial τ R) (MvPolynomial υ S)]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = rename Sum.inr (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X (Sum.inl i))
    (hr : ∀ i, ψ (X (Sum.inr i)) = rename Sum.inr (φ (X i))) :
    φ (coeffL m f) = coeffL m (ψ f) := by
  refine hom_coeffL_coeff
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp
      (ψ : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ υ) S)) ?_ ?_ ?_
  · intro r; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hc, sumAlgEquiv_rename_inr]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hl, sumAlgEquiv_X_inl]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hr, sumAlgEquiv_rename_inr]
variable [Algebra R S]
theorem algHom_coeffL (g : MvPolynomial τ R →ₐ[R] S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    g (coeffL m f) = (aeval (Sum.elim X (fun i => C (g (X i)))) f).coeff m := by
  apply hom_coeffL_coeff
  · intro r
    have hc : g (C r) = algebraMap R S r := g.commutes r
    rw [aeval_C, MvPolynomial.algebraMap_apply, hc]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X]; rfl
theorem aeval_coeffL_coeff (x : τ → S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) = (aeval (Sum.elim X (fun i => C (x i))) f).coeff m := by
  rw [algHom_coeffL]
  simp only [aeval_X]
theorem aeval_coeffL (x : τ → MvPolynomial υ S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  apply hom_coeffL
  · intro r
    rw [aeval_C, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, rename_C]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X, aeval_X]; rfl
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.TranslateBounds ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f g : WP σ s R} {d : ℝ}
omit [Fact p.Prime] in
private theorem scaledWt_one_tb : scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]
section
variable {v : σ → ℝ}
private theorem coadd_aux (i : σ) :
    WHomog (Sum.elim (scaledWt p v) (scaledWt p v)) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  apply WHomog.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Homog.X rfl
theorem Deg.coadd_scaled (hf : Deg (scaledWt p v) d f) :
    Deg (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).deg
theorem Low.coadd_scaled (hf : Low (scaledWt p v) d f) :
    Low (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
theorem High.coadd_scaled (hf : High (scaledWt p v) d f) :
    High (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
theorem Homog.coadd_scaled (hf : Homog (scaledWt p v) d f) :
    Homog (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => coadd_aux i
theorem Deg.invDeriv_scaled (hf : Deg (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem Low.invDeriv_scaled (hf : Low (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Low (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem High.invDeriv_scaled (hf : High (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    High (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem Homog.invDeriv_scaled (hf : Homog (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
end
protected theorem Deg.invDeriv (hf : Deg (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Low.invDeriv (hf : Low (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem High.invDeriv (hf : High (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    High (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Homog.invDeriv (hf : Homog (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Jet.invDeriv {z : σ → W p s R} (h : Jet z d f g)
    (m : σ × Fin s →₀ ℕ) :
    Jet z (d - Finsupp.weight (wt p) m) (invDeriv p m f) (invDeriv p m g) := by
  rw [Jet, ← map_sub, shift_invDeriv]
  exact High.invDeriv h m
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.RingTheory.AdditivePolynomial ===
section
section
namespace OAI.RingTheory
open Polynomial
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S] {f g : R[X]} {h : S[X]}
public def IsAdditivePolynomial (p : ℕ) (f : R[X]) : Prop :=
  ∀ i, f.coeff i ≠ 0 → ∃ n : ℕ, i = p ^ n
theorem IsAdditivePolynomial.zero : IsAdditivePolynomial p (0 : R[X]) := by
  simp [IsAdditivePolynomial]
theorem IsAdditivePolynomial.coeff_eq_zero (hf : IsAdditivePolynomial p f) {i : ℕ}
    (hi : ¬ ∃ n : ℕ, i = p ^ n) : f.coeff i = 0 :=
  not_ne_iff.mp (mt (hf i) hi)
theorem IsAdditivePolynomial.of_support_subset (hf : IsAdditivePolynomial p f)
    (hs : h.support ⊆ f.support) : IsAdditivePolynomial p h :=
  fun _ hi => hf _ (mem_support_iff.mp (hs (mem_support_iff.mpr hi)))
theorem IsAdditivePolynomial.map (hf : IsAdditivePolynomial p f) (φ : R →+* S) :
    IsAdditivePolynomial p (f.map φ) :=
  hf.of_support_subset (support_map_subset ..)
theorem IsAdditivePolynomial.add (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f + g) := by
  intro i hi
  by_contra h
  exact hi (by rw [coeff_add, hf.coeff_eq_zero h, hg.coeff_eq_zero h, add_zero])
theorem IsAdditivePolynomial.neg (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (-f) :=
  hf.of_support_subset (by simp)
theorem IsAdditivePolynomial.sub (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
theorem IsAdditivePolynomial.C_mul (hf : IsAdditivePolynomial p f) (a : R) :
    IsAdditivePolynomial p (C a * f) := by
  intro i hi
  exact hf _ fun h => hi (by rw [coeff_C_mul, h, mul_zero])
theorem IsAdditivePolynomial.sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, IsAdditivePolynomial p (f i)) :
    IsAdditivePolynomial p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => IsAdditivePolynomial.add) .zero hf
theorem IsAdditivePolynomial.X_pow (p n : ℕ) : IsAdditivePolynomial p ((X : R[X]) ^ p ^ n) := by
  intro i hi
  rw [coeff_X_pow] at hi
  exact ⟨n, by_contra fun h => hi (if_neg h)⟩
theorem IsAdditivePolynomial.X : IsAdditivePolynomial p (X : R[X]) := by
  simpa using IsAdditivePolynomial.X_pow (R := R) p 0
theorem IsAdditivePolynomial.natDegree (hf : IsAdditivePolynomial p f) (hf0 : f ≠ 0) :
    ∃ n : ℕ, f.natDegree = p ^ n :=
  hf _ (leadingCoeff_ne_zero.mpr hf0)
theorem IsAdditivePolynomial.coeff_zero [NeZero p] (hf : IsAdditivePolynomial p f) :
    f.coeff 0 = 0 :=
  hf.coeff_eq_zero (by rintro ⟨_, h⟩; exact pow_ne_zero _ (NeZero.ne p) h.symm)
theorem IsAdditivePolynomial.eval_zero [NeZero p] (hf : IsAdditivePolynomial p f) : f.eval 0 = 0 :=
  (coeff_zero_eq_eval_zero f).symm.trans hf.coeff_zero
theorem IsAdditivePolynomial.induction {P : R[X] → Prop} (hf : IsAdditivePolynomial p f)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (monomial : ∀ a (n : ℕ), P (C a * Polynomial.X ^ p ^ n)) : P f := by
  rw [f.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ _ add zero fun i hi => ?_
  obtain ⟨_, rfl⟩ := hf i (mem_support_iff.mp hi)
  exact monomial ..
variable [Fact p.Prime]
section
variable [CharP R p]
theorem IsAdditivePolynomial.pow (hf : IsAdditivePolynomial p f) (n : ℕ) :
    IsAdditivePolynomial p (f ^ p ^ n) := by
  refine IsAdditivePolynomial.induction (P := fun h => IsAdditivePolynomial p (h ^ p ^ n)) hf ?_ ?_ ?_
  · rw [zero_pow (pow_ne_zero _ (NeZero.ne p))]
    exact .zero
  · intro _ _ hi hj
    rw [add_pow_char_pow]
    exact hi.add hj
  · intro a i
    rw [mul_pow, ← pow_mul, ← pow_add, ← map_pow]
    exact (IsAdditivePolynomial.X_pow _ _).C_mul _
theorem IsAdditivePolynomial.comp (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f.comp g) := by
  refine IsAdditivePolynomial.induction (P := fun h => IsAdditivePolynomial p (h.comp g)) hf ?_ ?_ ?_
  · rw [zero_comp]
    exact .zero
  · intro _ _ hi hj
    rw [add_comp]
    exact hi.add hj
  · intro a i
    rw [mul_comp, C_comp, X_pow_comp]
    exact (hg.pow i).C_mul _
omit [Fact p.Prime] in
theorem IsAdditivePolynomial.derivative (hf : IsAdditivePolynomial p f) :
    derivative f = C (f.coeff 1) := by
  ext i
  rw [coeff_derivative, coeff_C]
  cases i with
  | zero => simp
  | succ i =>
    rw [if_neg (Nat.succ_ne_zero i)]
    by_cases hi : f.coeff (i + 1 + 1) = 0
    · rw [hi, zero_mul]
    obtain ⟨n, hn⟩ := hf _ hi
    rw [← Nat.cast_add_one, hn, (CharP.cast_eq_zero_iff R p _).mpr ?_, mul_zero]
    exact dvd_pow_self p (by rintro rfl; rw [pow_zero] at hn; omega)
omit [Fact p.Prime] in
theorem IsAdditivePolynomial.coeff_one_comp (hf : IsAdditivePolynomial p f) (g : R[X]) :
    (f.comp g).coeff 1 = f.coeff 1 * g.coeff 1 := by
  have h := congrArg (fun f : R[X] => f.coeff 0) (derivative_comp f g)
  rw [mul_comm]
  simpa only [coeff_derivative, hf.derivative, C_comp, coeff_mul_C, Nat.cast_zero,
    zero_add, mul_one] using h
theorem IsAdditivePolynomial.eval_add (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x + y) = f.eval x + f.eval y := by
  refine IsAdditivePolynomial.induction (P := fun h => h.eval (x + y) = h.eval x + h.eval y) hf ?_ ?_ ?_
  · simp
  · intro _ _ hi hj
    rw [Polynomial.eval_add, hi, hj, add_add_add_comm, Polynomial.eval_add, Polynomial.eval_add]
  · intro a i
    simp only [eval_mul, eval_C, eval_pow, eval_X, add_pow_char_pow, mul_add]
theorem IsAdditivePolynomial.eval_neg (hf : IsAdditivePolynomial p f) (x : R) :
    f.eval (-x) = -f.eval x :=
  eq_neg_of_add_eq_zero_left (by rw [← hf.eval_add, neg_add_cancel, hf.eval_zero])
theorem IsAdditivePolynomial.eval_sub (hf : IsAdditivePolynomial p f) (x y : R) :
    f.eval (x - y) = f.eval x - f.eval y :=
  eq_sub_of_add_eq (by rw [← hf.eval_add, sub_add_cancel])
theorem IsAdditivePolynomial.eval_sum (hf : IsAdditivePolynomial p f) {ι : Type*} (s : Finset ι) (x : ι → R) :
    f.eval (∑ i ∈ s, x i) = ∑ i ∈ s, f.eval (x i) :=
  map_sum (⟨⟨fun x => f.eval x, hf.eval_zero⟩, hf.eval_add⟩ : R →+ R) x s
end
theorem IsAdditivePolynomial.eval₂_add [CharP S p] (hf : IsAdditivePolynomial p f)
    (φ : R →+* S) (x y : S) :
    f.eval₂ φ (x + y) = f.eval₂ φ x + f.eval₂ φ y := by
  simpa only [eval_map] using (hf.map φ).eval_add x y
theorem IsAdditivePolynomial.aeval_add [Algebra R S] [CharP S p]
    (hf : IsAdditivePolynomial p f) (x y : S) :
    aeval (x + y) f = aeval x f + aeval y f :=
  hf.eval₂_add _ x y
variable [CharP R p] [IsDomain R] [Infinite R]
theorem IsAdditivePolynomial.of_eval_add
    (h : ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x : R) : taylor x f = f + C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply, eval_comp, Polynomial.eval_add, eval_X, eval_C,
      Polynomial.eval_add, eval_C, h]
  have hd (i : ℕ) (hi : i ≠ 0) : hasseDeriv i f = C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff, ht, eval_C, coeff_add, coeff_C, if_neg hi, add_zero]
  intro n hn
  have hpos : n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega), coeff_C, if_neg (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))
theorem isAdditivePolynomial_iff :
    IsAdditivePolynomial p f ↔ ∀ x y : R, f.eval (x + y) = f.eval x + f.eval y :=
  ⟨IsAdditivePolynomial.eval_add, IsAdditivePolynomial.of_eval_add⟩
theorem IsAdditivePolynomial.aeval_zero {p : ℕ} [NeZero p] {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] {f : R[X]} (hf : IsAdditivePolynomial p f) :
    aeval (0 : S) f = 0 := by
  simpa [aeval_def,eval_map] using (hf.map (algebraMap R S)).eval_zero
theorem IsAdditivePolynomial.natDegree_pos {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] {f : Polynomial R} (hf : IsAdditivePolynomial p f) (hne : f ≠ 0) :
    0 < f.natDegree := by
  obtain ⟨n,hn⟩ := hf.natDegree hne
  rw [hn]
  exact pow_pos (Fact.out : p.Prime).pos _
end OAI.RingTheory
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualPrimitives ===
section
namespace OAI.NumberTheory.ABC.Polar
open MvPolynomial OAI.RingTheory
variable {K σ : Type*} [Field K] [Infinite K] [Finite σ]
lemma single_of_eval_add (p : ℕ) [Fact p.Prime] [CharP K p]
    {base : Set σ} {f : MvPolynomial σ K}
    (h : ∀ x y z : σ → K, (∀ i ∈ base, z i = x i + y i) → eval z f = eval x f + eval y f)
    {m : σ →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i ∈ base, ∃ e : ℕ, m = Finsupp.single i (p ^ e) := by
  classical
  let := Fintype.ofFinite σ
  let F : (σ → K) →+ K := .mk' (fun x => eval x f) fun x y => h _ _ _ (fun _ _ => rfl)
  let g (i : σ) : Polynomial K := aeval (Pi.single i Polynomial.X) f
  have axis i t : Polynomial.aeval t (g i) = F (Pi.single i t) := by
    unfold g; rw [← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    refine congrArg (fun x => eval x f) (_root_.funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj]
  have add (i) : IsAdditivePolynomial p (g i) := by
    refine .of_eval_add fun x y => ?_
    change Polynomial.aeval (x + y) (g i) = Polynomial.aeval x (g i) + Polynomial.aeval y (g i)
    rw [axis, axis, axis, Pi.single_add, map_add]
  have repr : f = ∑ i ∈ base.toFinset, Polynomial.aeval (X i) (g i) := by
    apply MvPolynomial.funext
    intro x
    simp_rw [map_sum, ← aeval_eq_eval x, ← Polynomial.aeval_algHom_apply, aeval_X, axis]
    rw [← map_sum, ← add_zero (F _), ← map_zero F]
    exact h _ _ _ fun i hi => by simp [Pi.single_apply, hi]
  rw [repr, mem_support_iff, coeff_sum] at hm
  obtain ⟨i, hi, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.aeval_eq_sum_range, coeff_sum] at hm
  obtain ⟨n, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul, smul_eq_mul, coeff_X_pow] at hm
  obtain ⟨e, rfl⟩ := add i n (left_ne_zero_of_mul hm)
  exact ⟨i, Set.mem_toFinset.mp hi, e, by symm; simpa using right_ne_zero_of_mul hm⟩
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualWittAction ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {I : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
variable (p) in
public def tests (i : I × Fin s) : I × Fin s →₀ ℕ :=
  Finsupp.single (i.1, 0) (p ^ i.2.val)
lemma tests_ne_zero (i : I × Fin s) : tests p i ≠ 0 := by
  simp [tests, (Fact.out (p := p.Prime)).ne_zero]
private lemma additive_monomials [Finite I] [CharP K p] (f : WP I s K)
    (h : ∀ x y : I → W p s (AlgebraicClosure K),
      waeval (x + y) f = waeval x f + waeval y f)
    {m : I × Fin s →₀ ℕ} (hm : m ∈ f.support) :
    ∃ i : I, ∃ e : ℕ, m = Finsupp.single (i, 0) (p ^ e) := by
  let L := AlgebraicClosure K
  let F : (I → W p s L) →+ L := AddMonoidHom.mk' (fun x => waeval x f) h
  have hF (x y : I → W p s L) (hx : ∀ i, W.base (x i) = W.base (y i)) : F x = F y := by
    have hex (i) : (p : W p s L) ∣ (x - y) i :=
      (W.p_dvd_iff _).mpr (by simp [hx])
    choose z hz using hex
    have : x - y = p • z := funext fun i => by rw [hz, Pi.smul_apply, nsmul_eq_mul]
    rw [← sub_eq_zero, ← map_sub, this, map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let g := map (algebraMap K L) f
  let pack (x : I × Fin s → L) (i : I) : W p s L := W.mk fun j => x (i, j)
  have he x : eval x g = F (pack x) := by unfold g; rw [eval_map]; rfl
  have h' (x y z : I × Fin s → L) (hz : ∀ i ∈ {i | i.2 = 0}, z i = x i + y i) :
      eval z g = eval x g + eval y g := by
    rw [he, he, he, ← map_add]
    exact hF _ _ fun i => by rw [Pi.add_apply, map_add]; exact hz (i, 0) rfl
  have hm' : m ∈ g.support := by
    rw [mem_support_iff, coeff_map]
    exact (map_ne_zero _).mpr (mem_support_iff.mp hm)
  obtain ⟨⟨i, j⟩, hj, e, he⟩ := single_of_eval_add p h' hm'
  exact ⟨i, e, (show j = 0 from hj) ▸ he⟩
omit [NeZero s] in
private lemma additive_of_invDeriv_constant (f : WP I s K)
    (h : ∀ m ≠ 0, invDeriv p m f = C (f.coeff m))
    {L : Type} [Field L] [Algebra K L] (x y : I → W p s L) :
    let g := f - C (constantCoeff f)
    waeval (x + y) g = waeval x g + waeval y g := by
  suffices waeval (x + y) f - waeval (x + 0) f =
      waeval (0 + y) f - waeval (0 + 0 : I → W p s L) f by
    rw [add_zero, zero_add, zero_add, waeval_zero] at this
    simp only [map_sub, waeval_C]
    rw [sub_eq_iff_eq_add.mp this, add_comm]
    abel
  simp only [waeval_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : m = 0
  · subst m
    simp
  · rw [h m hm, waeval_C, waeval_C]
private lemma exists_wlower :
    ∃ a : Action (I × Fin s) K, ∀ i, a (X i) = invDeriv p (tests p i) := by
  refine Action.exists_of_commute _ fun i j => LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, invDeriv_comm]
variable (p) in
public def wlower : Action (I × Fin s) K := (exists_wlower (p := p)).choose
variable (p) in
lemma wlower_X (i : I × Fin s) :
    wlower (K := K) p (X i) = invDeriv p (tests p i) :=
  (exists_wlower (p := p)).choose_spec i
lemma shift_wlower (z : I → W p s K) (u f : WP I s K) :
    shift z (wlower p u f) = wlower p u (shift z f) := by
  apply Action.commutes_with _ (shift z).toLinearMap _ u f
  intro i g; rw [wlower_X]; exact shift_invDeriv ..
variable (p) in
lemma invDeriv_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    invDeriv p m (wlower p u f) = wlower p u (invDeriv p m f) := by
  apply Action.commutes_with
  intro i g; rw [wlower_X]; exact invDeriv_comm ..
variable (p) in
lemma coeff_wlower (m : I × Fin s →₀ ℕ) (u f : WP I s K) :
    (wlower p u f).coeff m = (wlower p).pair u (invDeriv p m f) := by
  rw [← constantCoeff_invDeriv p, invDeriv_wlower, Action.pair_apply]
variable (p)
omit [NeZero s] in
lemma slot_weight_ge_one {m : I × Fin s →₀ ℕ} (hm : m ≠ 0) :
    1 ≤ Finsupp.weight (wt p) m := by
  refine le_trans (b := Finsupp.weight (1 : I × Fin s → ℝ) m) ?_
    (Witt.weight_mono (one_le_wt p) m)
  rw [Witt.weight_one]
  have : 1 ≤ m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hm)
  exact_mod_cast this
omit [Fact p.Prime] in
lemma wt_tests (i : I × Fin s) : Finsupp.weight (wt p) (tests p i) = wt p i := by
  simp [tests, wt, Finsupp.weight_single]
lemma wlower_scaled (v : I → ℝ) :
    (wlower (s := s) (K := K) p).Lowers (scaledWt p v) := by
  intro i g d hg
  rw [wlower_X]
  simpa [tests, Finsupp.weight_single, scaledWt, wt, mul_comm] using
    Homog.invDeriv_scaled hg (tests p i)
lemma wlower_lowers :
    (wlower (I := I) (s := s) (K := K) p).Lowers (wt p) := by
  have e : scaledWt p (1 : I → ℝ) (s := s) = wt p := funext fun i => one_mul _
  rw [← e]
  exact wlower_scaled p 1
variable [CharP K p]
lemma wlower_kernel [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s)
    (g : WP I s K) (hg : Deg (wt p) d g)
    (h : ∀ i, wlower p (X i) g = 0) : g = C (constantCoeff g) := by
  classical
  induction d using weight_induction generalizing g with
  | neg e he =>
    rw [((Low.any (wt_nonneg p)).high he).eq_zero hg]
    simp
  | step e _ ih =>
    have hi (m : I × Fin s →₀ ℕ) (hm : m ≠ 0) : invDeriv p m g = C (g.coeff m) := by
      rw [← constantCoeff_invDeriv p]
      refine ih (e - Finsupp.weight (wt p) m) (sub_le_sub_left (slot_weight_ge_one p hm) e)
        ((sub_le_self e (Witt.weight_nonneg (wt_nonneg p) m)).trans_lt hd) _
        (Deg.invDeriv hg m) (fun i => ?_)
      rw [← invDeriv_wlower, h i, map_zero]
    ext m
    by_cases hm : m = 0
    · simp [hm, ← constantCoeff_eq]
    rw [coeff_C, if_neg (Ne.symm hm)]
    by_contra h0
    have hm' : m ∈ (g - C (constantCoeff g)).support := by
      simpa [mem_support_iff, coeff_C, Ne.symm hm] using h0
    obtain ⟨i, n, rfl⟩ := additive_monomials (p := p) _ (additive_of_invDeriv_constant g hi) hm'
    have hn : n < s := (pow_lt_pow_iff_right₀ (show 1 < (p : ℝ) from by
      exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).mp (by
        simpa [wt, Finsupp.weight_single] using (hg _ (mem_support_iff.mpr h0)).trans_lt hd)
    apply h0
    change g.coeff (tests p (i, ⟨n, hn⟩)) = _
    rw [← constantCoeff_invDeriv p, ← wlower_X, h, map_zero]
lemma wlower_perfect [Finite I] {d : ℝ} (hd : d < (p : ℝ) ^ s) :
    PerfectOn (wlower (I := I) (s := s) (K := K) p).pair (through K (wt p) d) :=
  (wlower_lowers p).perfect (one_le_wt p) fun g hg h0 h => by
    rw [wlower_kernel p hd g hg h, h0, map_zero]
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualPush ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {I J : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K]
variable (p)
public def additive (i : I × Fin s) : WP I s K :=
  X (i.1, 0) ^ (p ^ i.2.val)
lemma tests_injective : Function.Injective (tests (I := I) (s := s) p) := by
  intro i j h
  have hw : wt p i = wt p j := by rw [← wt_tests, ← wt_tests, h]
  have e : i.2.val = j.2.val := (pow_right_strictMono₀ (show 1 < (p : ℝ) from by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).injective hw
  refine Prod.ext (by_contradiction fun he => ?_) (Fin.ext e)
  have := DFunLike.congr_fun h (i.1, 0)
  simp [tests, ne_comm.mp he, (Fact.out (p := p.Prime)).ne_zero] at this
lemma coeff_tests_additive (i j : I × Fin s) [Decidable (i = j)] :
    (additive (K := K) p i).coeff (tests p j) = if i = j then 1 else 0 := by
  classical
  rw [additive, coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl
lemma pair_unit (u : WP I s K) : (wlower p).pair u 1 = constantCoeff u := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => rw [Action.pair_apply, Action.C_apply, ← C_mul', mul_one]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | mul_X u i _ =>
    have : wlower p (X i) (1 : WP I s K) = 0 := by
      rw [wlower_X, ← C_1, invDeriv_C, if_neg (Ne.symm (tests_ne_zero i))]
    rw [Action.pair_mul, this]
    simp
variable [CharP K p]
lemma wlower_X_additive (i j : I × Fin s) [Decidable (i = j)] :
    wlower p (X j) (additive (K := K) p i) = if i = j then 1 else 0 := by
  classical
  rw [wlower_X, ← waeval_wx (p := p) (invDeriv p _ _), waeval_invDeriv, additive]
  rw [map_pow, waeval_X, ← W.base_apply, map_add, W.base_map, base_wx, base_wx,
      add_pow_char_pow, ← C_pow, coeff_add_apply, coeff_C_apply,
      if_neg (Ne.symm (tests_ne_zero j)), zero_add,
      coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl
lemma pair_additive (u : WP I s K) (i : I × Fin s) :
    (wlower p).pair u (additive p i) = u.coeff (Finsupp.single i 1) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r =>
    rw [Action.pair_apply, Action.C_apply, ← C_mul']
    simp [additive, (Fact.out (p := p.Prime)).ne_zero]
    simp [eq_comm]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, coeff_add_apply, h₁, h₂]
  | mul_X u j _ =>
    rw [Action.pair_mul, wlower_X_additive, coeff_mul_X']
    by_cases h : i = j
    · subst j; simp [pair_unit, ← constantCoeff_eq]
    · simp [h, Ne.symm h]
variable [Fintype I] [Fintype J]
omit [Fintype I] in
lemma pull_additive (A : I → J → ℤ) (i : I × Fin s) :
    pull p A (additive (K := K) p i) =
      ∑ j, C (A i.1 j : K) * additive p (j, i.2) := by
  rw [additive, pull, map_pow, waeval_X, ← W.base_apply, map_encode, encode_apply, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, base_wx, map_intCast, ← iterateFrobenius_def, map_intCast]
  rfl
variable (A : I → J → ℤ)
public def image (j : J × Fin s) : WP I s K :=
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  (wlower_perfect p h).flip.response ((lcoeff K (tests p j)).comp (pull p A).toLinearMap)
lemma pair_image (j : J × Fin s) (f : WP I s K) :
    (wlower p).pair (image p A j) f = (pull p A f).coeff (tests p j) := by
  refine (wlower_lowers p).graded.flip.apply_response_all _ _ (fun m hm => ?_) f
  change (pull p A _).coeff _ = 0
  exact (pull_homog A (Homog.monomial rfl)).coeff_eq_zero (by rw [wt_tests]; exact hm.ne)
lemma image_homog (j : J × Fin s) :
    Homog (wt p) (wt p j) (image (K := K) p A j) := by
  have h : wt p j < (p : ℝ) ^ s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  intro m hm
  obtain ⟨n, -, e, hn⟩ :=
    (wlower_lowers p).graded.flip.detect_support (wlower_perfect p h).flip
      ((wlower_perfect p h).flip.mem_response _) hm
  change (wlower p).pair (image (K := K) p A j) (monomial n 1) ≠ 0 at hn
  rw [pair_image] at hn
  rw [← e, ← wt_tests]
  exact (pull_homog A (Homog.monomial rfl) _ (mem_support_iff.mpr hn)).symm
lemma image_coeff (i : I) (j : J) (h : Fin s) :
    (image p A (j, h)).coeff (Finsupp.single (i, h) 1) = (A i j : K) := by
  classical
  rw [← pair_additive p, pair_image, pull_additive, coeff_sum_apply]
  simp only [coeff_C_mul_apply, coeff_tests_additive]
  simp
lemma chain_image (j : J × Fin s) (f : WP I s K) :
    pull p A (wlower p (image p A j) f) = wlower p (X j) (pull p A f) := by
  classical
  rw [wlower_X, invDeriv_pull]
  apply congrArg
  ext m
  change coeff m _ = coeff m _
  rw [coeff_wlower, pair_image, coeff_sum_apply]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq', mem_invSupport_iff]
  split <;> rename_i hm
  · rfl
  simp [not_not.mp hm]
lemma chain_poly (u : WP J s K) (f : WP I s K) :
    pull p A (wlower p (aeval (image p A) u) f) = wlower p u (pull p A f) := by
  refine intertwine ((wlower p).comp (aeval (image p A))) (wlower p)
    (pull p A).toLinearMap ?_ u f
  intro i g
  rw [AlgHom.comp_apply, aeval_X]
  exact chain_image ..
lemma pair_pull (u : WP J s K) (f : WP I s K) :
    (wlower p).pair u (pull p A f) = (wlower p).pair (aeval (image p A) u) f := by
  rw [Action.pair_apply, ← chain_poly, constantCoeff_pull, Action.pair_apply]
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.Retraction ===
section
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
public structure Retraction {I J K : Type*} [CommSemiring K]
    (wI : I → ℕ) (wJ : J → ℕ) (E : J → MvPolynomial I K) (D : ℕ) (cap : I → ℕ) where
  L : MvPolynomial I K →ₗ[K] MvPolynomial J K
  one : L 1 = 1
  homog {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d) :
    IsWeightedHomogeneous wJ (L g) d
  intertwines (j : J) {g : MvPolynomial I K} {d : ℕ} (hg : IsWeightedHomogeneous wI g d)
      (hD : wJ j + d ≤ D) :
    L (E j * g) = X j * L g
  kill (i : I) (g : MvPolynomial I K) : L (X i ^ cap i * g) = 0
public def linForm {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (j : J) : MvPolynomial I K :=
  ∑ i, A i j • X i
public abbrev LineRetraction {I J K : Type*} [Fintype I] [CommSemiring K]
    (A : I → J → K) (d q : ℕ) :=
  Retraction (fun _ => 1) (fun _ => 1) (linForm A) d (fun _ => q)
public def genWeight {I : Type*} {s : ℕ} (p : ℕ) (x : I × Fin s) : ℕ := p ^ x.2.val
public def genCap {I : Type*} {s : ℕ} (p q : ℕ) (x : I × Fin s) : ℕ :=
  q * p ^ (s - 1 - x.2.val)
public abbrev TriRetraction {I J : Type*} {p s : ℕ}
    (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)) (D q : ℕ) :=
  Retraction (genWeight p) (genWeight p) E D (genCap p q)
public def TriRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {p s d q D : ℕ} [Fact p.Prime]
    {A : I → J → ZMod p} {b : J → I → ZMod p}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)},
  (∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0) →
  (∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x)) →
  (∀ i j h, (E (j, h)).coeff (Finsupp.single (i, h) 1) = A i j) →
  LineRetraction A d q →
  D / (p ^ (s - 1)) ≤ d →
  Nonempty (TriRetraction E D q)
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionAPI ===
section
section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
variable {I J : Type*}
namespace Retraction
variable {K : Type*} [CommSemiring K]
  {wI : I → ℕ} {wJ : J → ℕ} {E : J → MvPolynomial I K}
  {D : ℕ} {cap : I → ℕ} (r : Retraction wI wJ E D cap)
lemma aeval_mul (hE : ∀ j, IsWeightedHomogeneous wI (E j) (wJ j))
    {f : MvPolynomial J K} {g : MvPolynomial I K} {m n : ℕ}
    (hf : IsWeightedHomogeneous wJ f m) (hg : IsWeightedHomogeneous wI g n)
    (hD : m + n ≤ D) :
    r.L (aeval E f * g) = f * r.L g := by
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => simp
  | C => rw [aeval_C, algebraMap_eq, C_mul', C_mul', map_smul]
  | add _ _ _ _ _ hp hq => rw [map_add, add_mul, add_mul, map_add, hp hD, hq hD]
  | mul_X _ _ i hp ih =>
    rw [mul_comm _ (X i), map_mul (aeval E), aeval_X, mul_assoc,
      r.intertwines i ((Homogeneous.aeval hp hE).mul hg) (by omega), ih (by omega), mul_assoc]
lemma kill_support {g : MvPolynomial I K}
    (hg : ∀ d ∈ g.support, ∃ i, cap i ≤ d i) :
    r.L g = 0 := by
  rw [g.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i, hi⟩ := hg d hd
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi), monomial_add_single,
    mul_comm, r.kill]
end Retraction
lemma TriRetraction.kill_channel {p s D q : ℕ}
    {E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r : TriRetraction E D q) (i : I)
    {g : MvPolynomial (I × Fin s) (ZMod p)}
    (hg : ∀ d ∈ g.support, s * q * p ^ (s - 1) < ∑ h : Fin s, d (i, h) * p ^ h.val) :
    r.L g = 0 := by
  apply r.kill_support
  intro d hd
  by_contra! h
  apply (hg d hd).not_ge
  calc
    _ ≤ ∑ _ : Fin s, q * p ^ (s - 1) := Finset.sum_le_sum fun a _ => by
        calc
          _ ≤ genCap p q (i, a) * p ^ a.val := Nat.mul_le_mul_right _ (h _).le
          _ = q * p ^ (s - 1) := by
            unfold genCap
            rw [mul_assoc, ← pow_add]
            exact congrArg (fun k => q * p ^ k) (Nat.sub_add_cancel (by omega))
    _ = _ := by simp [mul_assoc]
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.DualTransfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {I J : Type}
lemma weight_wt (m : I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m : ℝ) := by
  have : wt (σ := I) (s := s) p = fun i => (genWeight p i : ℝ) := by
    ext; simp [wt, genWeight]
  rw [this, Witt.weight_natCast]
lemma homog_wt_iff {K : Type*} [Field K] {g : WP I s K} {n : ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog, OnSupp, weight_wt, mem_support_iff, IsWeightedHomogeneous]
variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]
lemma image_isWeightedHomogeneous (A : I → J → ℤ) (j : J × Fin s) :
    IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A j) (genWeight p j) := by
  apply homog_wt_iff.mp; simpa [genWeight, wt] using image_homog p A j
variable {A : I → J → ℤ} {D q : ℕ}
    (r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD : (D : ℝ) < (p : ℝ) ^ s)
public def transfer : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p) :=
  (wlower_perfect p hD).response.comp
    (r.L.dualMap.comp (wlower p).pair.flip)
lemma transfer_deg (g : WP J s (ZMod p)) : Deg (wt p) D (transfer r hD g) :=
  (wlower_perfect p hD).mem_response _
lemma pair_transfer (g : WP J s (ZMod p)) {u : WP I s (ZMod p)} (hu : Deg (wt p) D u) :
    (wlower p).pair u (transfer r hD g) = (wlower p).pair (r.L u) g :=
  (wlower_perfect p hD).apply_response _ hu
lemma ret_monomial_homog (m : I × Fin s →₀ ℕ) :
    Homog (wt p) (Finsupp.weight (wt p) m) (r.L (monomial m 1)) := by
  rw [weight_wt, homog_wt_iff]
  exact r.homog (isWeightedHomogeneous_monomial _ _ _ rfl)
lemma support_transfer (g : WP J s (ZMod p)) {m}
    (hm : m ∈ (transfer r hD g).support) :
    ∃ n ∈ g.support, Finsupp.weight (wt p) n = Finsupp.weight (wt p) m := by
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_lowers p).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  obtain ⟨k, hk, n, hn', e'⟩ := (wlower_lowers p).graded.detect_overlap hn
  exact ⟨n, hn', by rw [← e', ret_monomial_homog r m' _ hk, e]⟩
lemma transfer_one : transfer r hD 1 = 1 := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    rw [← constantCoeff_eq, ← (wlower p).pair_one,
      pair_transfer r hD _ (Deg.one (Nat.cast_nonneg D)), r.one, Action.pair_one]
    simp
  rw [coeff_one, if_neg (Ne.symm hm)]
  by_contra h
  obtain ⟨n, hn, e⟩ := support_transfer r hD 1 (mem_support_iff.mpr h)
  simp only [support_one, Finset.mem_singleton] at hn
  exact (slot_weight_ge_one p hm).not_gt (by rw [← e, hn, map_zero]; exact zero_lt_one)
lemma transfer_axis [DecidableEq I] (g : WP J s (ZMod p)) (i : I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      ((s : ℝ) * q * (p : ℝ) ^ (s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j : I) : ℝ := if j = i then 1 else 0
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec : Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h : Fin s, m' (i, h) * p ^ h.val) : ℝ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt, v, wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x : I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt, v], ← e, ec]
  suffices (∑ h : Fin s, m' (i, h) * p ^ h.val) ≤ s * q * p ^ (s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [r.kill_channel i]
    · simp
    · simpa using h)
lemma pull_wlower_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    {m : ℕ} {u : WP I s (ZMod p)} (hu : IsWeightedHomogeneous (genWeight p) u m) :
    pull p A (wlower p u (transfer r hD g)) = wlower p (r.L u) g := by
  refine (wlower_perfect p hD).ext_monomial
    (pull_deg A ((wlower_lowers p).deg' (wt_nonneg p) _ (transfer_deg r hD g)))
    ((wlower_lowers p).deg' (wt_nonneg p) _ hg) ?_
  intro d _
  rw [pair_pull, ← Action.pair_mul, ← Action.pair_mul]
  let n := Finsupp.weight (genWeight p) d
  have hv : IsWeightedHomogeneous (genWeight p) (monomial d (1 : ZMod p)) n :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h₁ := homog_wt_iff.mpr ((Homogeneous.aeval hv (image_isWeightedHomogeneous A)).mul hu)
  rcases le_or_gt (n + m) D with h | h
  · rw [pair_transfer r hD _ (h₁.deg.mono (by exact_mod_cast h)),
        r.aeval_mul (image_isWeightedHomogeneous A) hv hu h]
  · have h₂ := homog_wt_iff.mpr (hv.mul (r.homog hu))
    rw [(wlower_lowers p).graded.zero_of_deg_lt h₁ (transfer_deg r hD g) (by exact_mod_cast h),
        (wlower_lowers p).graded.zero_of_deg_lt h₂ hg (by exact_mod_cast h)]
lemma pull_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g) :
    pull p A (transfer r hD g) = g := by
  simpa [r.one] using pull_wlower_transfer r hD hg (isWeightedHomogeneous_one _ _)
lemma shift_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    (z : J → W p s (ZMod p)) :
    shift (encode A z) (transfer r hD g) = transfer r hD (shift z g) := by
  refine (wlower_perfect p hD).ext_monomial (Deg.shift (transfer_deg r hD g) _)
    (transfer_deg r hD _) ?_
  intro m hm
  rw [pair_transfer r hD _ (Deg.monomial hm), Action.pair_apply, Action.pair_apply,
    ← shift_wlower, ← shift_wlower, constantCoeff_shift, constantCoeff_shift,
    ← waeval_pull, pull_wlower_transfer r hD hg (isWeightedHomogeneous_monomial _ _ _ rfl)]
lemma jet_transfer {f g : WP J s (ZMod p)} (hf : Deg (wt p) D f) (hg : Deg (wt p) D g)
    {z : J → W p s (ZMod p)} {b : ℝ}
    (h : Jet z b f g) :
    Jet (encode A z) b (transfer r hD f) (transfer r hD g) := by
  rw [Jet, ← map_sub, shift_transfer r hD (hf.sub hg)]
  intro m hm
  obtain ⟨n, hn, e⟩ := support_transfer r hD _ hm
  exact (h _ hn).trans_eq e
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionExtend ===
section
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar.OpExtension
variable {I Ω K : Type*} [CommSemiring K]
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
variable (ι : I → Ω) (L : MvPolynomial I K →ₗ[K] MvPolynomial Ω K)
private def separate : (MvPolynomial Ω K) →ₐ[K] (MvPolynomial I K) ⊗[K] (MvPolynomial Ω K) :=
  aeval (Function.extend ι (fun i => (includeLeft : MvPolynomial I K →ₐ[K] MvPolynomial I K ⊗[K] MvPolynomial Ω K) (X i)) (fun j => (includeRight : MvPolynomial Ω K →ₐ[K] MvPolynomial I K ⊗[K] MvPolynomial Ω K) (X j)))
private lemma separate_rename (hι : Function.Injective ι) (g : (MvPolynomial I K)) :
    separate (K := K) ι (rename ι g) = g ⊗ₜ[K] (1 : (MvPolynomial Ω K)) := by
  have : (separate (K := K) ι).comp (rename ι) = includeLeft := by
    ext i : 1
    rw [AlgHom.comp_apply, rename_X, separate, aeval_X, hι.extend_apply]
  exact DFunLike.congr_fun this g
private lemma separate_outside {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    separate (K := K) ι h = (1 : (MvPolynomial I K)) ⊗ₜ[K] h := by
  let e := rename (R := K) (Subtype.val : ↥((Set.range ι)ᶜ) → Ω)
  have : (separate ι).comp e = includeRight.comp e := by
    ext j : 1
    dsimp [e]
    rw [rename_X, separate, aeval_X, Function.extend_apply' _ _ _ j.property]
    rfl
  rw [supported_eq_range_rename] at hh
  obtain ⟨g, rfl⟩ := hh
  exact DFunLike.congr_fun this g
public def extend (ι : I → Ω) (L : (MvPolynomial I K) →ₗ[K] (MvPolynomial Ω K)) : (MvPolynomial Ω K) →ₗ[K] (MvPolynomial Ω K) :=
  TensorProduct.lift ((LinearMap.mul K (MvPolynomial Ω K)).comp L) ∘ₗ (separate ι).toLinearMap
lemma extend_rename_mul (hι : Function.Injective ι) (g : (MvPolynomial I K))
    {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) :
    extend ι L (rename ι g * h) = L g * h := by
  rw [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι, separate_outside ι hh,
    tmul_mul_tmul, mul_one, one_mul, TensorProduct.lift.tmul]
  rfl
lemma extend_one (hι : Function.Injective ι) (hL : L 1 = 1) :
    extend ι L 1 = 1 := by
  simpa only [map_one, hL, mul_one] using extend_rename_mul ι L hι 1 (one_mem _)
lemma extend_mul_outside {h : (MvPolynomial Ω K)} (hh : h ∈ supported K (Set.range ι)ᶜ) (f : (MvPolynomial Ω K)) :
    extend ι L (h * f) = h * extend ι L f := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_outside ι hh]
  induction separate (K := K) ι f with
  | zero => simp
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | tmul g q =>
    rw [tmul_mul_tmul, one_mul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact mul_left_comm (L g) h q
lemma extend_kill (hι : Function.Injective ι) {x : (MvPolynomial I K)}
    (hL : ∀ g, L (x * g) = 0) (f : (MvPolynomial Ω K)) :
    extend ι L (rename ι x * f) = 0 := by
  simp only [extend, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_mul (separate ι), separate_rename ι hι]
  induction separate (K := K) ι f with
  | zero => simp
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | tmul g q =>
    rw [tmul_mul_tmul, TensorProduct.lift.tmul]
    change L (x * g) * _ = _
    rw [hL, zero_mul]
variable {w : Ω → ℕ} {wi : I → ℕ} {s : ℕ}
private lemma separate_induction (hscale : ∀ i, w (ι i) = s * wi i)
    (P : (MvPolynomial Ω K) → ℕ → Prop)
    (zero : ∀ n, P 0 n)
    (add : ∀ f g n, P f n → P g n → P (f + g) n)
    (mul : ∀ (g : (MvPolynomial I K)) a (h : (MvPolynomial Ω K)) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (rename ι g * h) (s * a + b))
    {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    P f n := by
  suffices ∀ (g : (MvPolynomial I K)) a (h : (MvPolynomial Ω K)) b, IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (f * (rename ι g * h)) (n + (s * a + b)) from by
    simpa using this 1 0 1 0 (isWeightedHomogeneous_one K wi)
      (isWeightedHomogeneous_one K w) (one_mem _)
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => intros; rw [zero_mul]; exact zero _
  | add _ _ _ _ _ hp hq =>
    intro g a h b hg hh hs
    rw [add_mul]
    exact add _ _ _ (hp _ _ _ _ hg hh hs) (hq _ _ _ _ hg hh hs)
  | C k =>
    intro g a h b hg hh hs
    simpa only [map_mul, rename_C, mul_assoc, zero_add] using
      mul _ _ _ _ (hg.C_mul k) hh hs
  | mul_X _ _ x _ hp =>
    intro g a h b hg hh hs
    rw [mul_assoc, add_assoc]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨i, rfl⟩ := hx
      rw [hscale, ← add_assoc (s * _), ← mul_add, ← rename_X (f := ι) i,
        ← mul_assoc (rename ι (X i)), ← map_mul]
      exact hp _ _ _ _ ((isWeightedHomogeneous_X ..).mul hg) hh hs
    · have hm : X x ∈ supported K (Set.range ι)ᶜ :=
        Algebra.subset_adjoin ⟨_, hx, rfl⟩
      rw [mul_left_comm (X x), add_left_comm (w x)]
      exact hp _ _ _ _ hg ((isWeightedHomogeneous_X ..).mul hh) (mul_mem hm hs)
lemma extend_homog (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → IsWeightedHomogeneous w (L g) (s * a))
    {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n) :
    IsWeightedHomogeneous w (extend ι L f) n := by
  refine separate_induction ι hscale
    (fun f n => IsWeightedHomogeneous w (extend ι L f) n) ?_ ?_ ?_ hf
  · intro; rw [map_zero]; exact isWeightedHomogeneous_zero ..
  · intro _ _ _ hp hq; rw [map_add]; exact hp.add hq
  · intro _ _ _ _ hg hh hs
    rw [extend_rename_mul ι L hι _ hs]
    exact (hL hg).mul hh
lemma extend_intertwines (hι : Function.Injective ι)
    (hscale : ∀ i, w (ι i) = s * wi i)
    {x : (MvPolynomial I K)} {y : (MvPolynomial Ω K)} {f : (MvPolynomial Ω K)} {n : ℕ} (hf : IsWeightedHomogeneous w f n)
    (hL : ∀ {g a}, IsWeightedHomogeneous wi g a → s * a ≤ n → L (x * g) = y * L g) :
    extend ι L (rename ι x * f) = y * extend ι L f := by
  refine separate_induction ι hscale
    (fun f m => m ≤ n → extend ι L (rename ι x * f) = y * extend ι L f)
    ?_ ?_ ?_ hf le_rfl
  · simp
  · intro _ _ _ hp hq hm
    rw [mul_add, map_add, hp hm, hq hm, map_add, mul_add]
  · intro _ _ _ _ hg _ hs hm
    rw [← mul_assoc, ← map_mul, extend_rename_mul ι L hι _ hs,
      extend_rename_mul ι L hι _ hs, hL hg (by omega), mul_assoc]
end OAI.NumberTheory.ABC.Polar.OpExtension
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionDigit ===
section
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar.Digit
variable {I J K : Type*} [CommSemiring K]
private def lo (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· % t) (Nat.zero_mod t)
private def hi (t : ℕ) (d : I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· / t) (Nat.zero_div t)
private lemma split {t : ℕ} (ht : 0 < t) (d : I →₀ ℕ) :
    ∃ l h, (∀ i, l i < t) ∧ d = l + t • h :=
  ⟨lo t d, hi t d, fun _ => Nat.mod_lt _ ht, by
    ext i; simp [lo, hi, Nat.mod_add_div]⟩
variable (t : ℕ) (u : I → MvPolynomial J K)
  (L : MvPolynomial I K →ₗ[K] MvPolynomial J K)
public def splice : MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K fun d =>
    aeval u (monomial (lo t d) (1 : K)) * expand t (L (monomial (hi t d) 1))
variable {t}
private lemma splice_monomial_one (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t) (h : I →₀ ℕ) :
    splice t u L (monomial (l + t • h) 1) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h 1)) := by
  have hlo : lo t (l + t • h) = l := by
    ext; simp [lo, Nat.mod_eq_of_lt (hl _)]
  have hhi : hi t (l + t • h) = h := by
    ext; simp [hi, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hl _)]
  rw [show monomial (l + t • h) (1 : K) = basisMonomials I K (l + t • h)
    by rw [coe_basisMonomials]]
  rw [splice, Module.Basis.constr_basis, hlo, hhi]
private lemma splice_monomial (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (h : I →₀ ℕ) (c : K) :
    splice t u L (monomial (l + t • h) c) =
      aeval u (monomial l (1 : K)) * expand t (L (monomial h c)) := by
  have hscale (d : I →₀ ℕ) : monomial d c = c • monomial d (1 : K) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hscale, map_smul, splice_monomial_one u L ht hl,
    hscale h, map_smul, map_smul, mul_smul_comm]
lemma splice_mul_expand (ht : 0 < t) {l : I →₀ ℕ} (hl : ∀ i, l i < t)
    (g : MvPolynomial I K) :
    splice t u L (monomial l 1 * expand t g) =
      aeval u (monomial l (1 : K)) * expand t (L g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial h c =>
    rw [expand_monomial, monomial_mul, one_mul, splice_monomial u L ht hl]
  | add _ _ ha hb => simp only [map_add, mul_add, ha, hb]
lemma splice_one (ht : 0 < t) (hL : L 1 = 1) :
    splice t u L 1 = 1 := by
  have h0 : monomial (0 : I →₀ ℕ) (1 : K) = 1 := rfl
  simpa only [h0, hL, map_one, one_mul] using
    splice_mul_expand u L ht (l := 0) (fun _ => ht) 1
private lemma monomial_split (l h : I →₀ ℕ) (c : K) :
    monomial (l + t • h) c = monomial l 1 * expand t (monomial h c) := by
  rw [expand_monomial, monomial_mul, one_mul]
lemma splice_kill (ht : 0 < t) {f : MvPolynomial I K}
    (hL : ∀ g, L (f * g) = 0) (g : MvPolynomial I K) :
    splice t u L (expand t f * g) = 0 := by
  induction g using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | monomial d c =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [monomial_split, mul_left_comm, ← map_mul (expand t),
      splice_mul_expand u L ht hl, hL, map_zero, mul_zero]
variable {wI : I → ℕ} {wJ : J → ℕ}
private lemma expand_homog {g : MvPolynomial I K} {a : ℕ}
    (hg : IsWeightedHomogeneous wI g a) :
    IsWeightedHomogeneous wI (expand t g) (t * a) := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    rw [expand_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, hd, smul_eq_mul])
lemma splice_homog (ht : 0 < t) (hu : ∀ i, IsWeightedHomogeneous wJ (u i) (wI i))
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → IsWeightedHomogeneous wJ (L f) a)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b) :
    IsWeightedHomogeneous wJ (splice t u L g) b := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    rw [splice_monomial u L ht hl, ← hd, map_add, map_nsmul, smul_eq_mul]
    exact (Homogeneous.aeval (isWeightedHomogeneous_monomial _ _ _ rfl) hu).mul
      (expand_homog (hL (isWeightedHomogeneous_monomial _ _ _ rfl)))
private lemma low_carry {l : I →₀ ℕ} (hl : ∀ i, l i < t) (i : I) :
    (∀ k, (l + Finsupp.single i 1 : I →₀ ℕ) k < t) ∨
      ∃ l' : I →₀ ℕ, (∀ k, l' k < t) ∧
        l + Finsupp.single i 1 = l' + Finsupp.single i t := by
  classical
  by_cases h : l i + 1 < t
  · left
    intro k
    by_cases hk : k = i
    · simpa [hk] using h
    · simpa [Finsupp.single_eq_of_ne hk] using hl k
  · right
    have h' : l i + 1 = t := by have := hl i; omega
    refine ⟨l.erase i, ?_, ?_⟩
    · intro k; rw [Finsupp.erase_apply]; split <;> have := hl k <;> omega
    · ext k
      by_cases hk : k = i
      · simp [hk, h']
      · simp [Finsupp.single_eq_of_ne hk, hk]
lemma splice_X_mul (ht : 0 < t) {i : I} {j : J} (hu : u i = X j) {D : ℕ}
    (hL : ∀ {f a}, IsWeightedHomogeneous wI f a → wI i + a ≤ D →
      L (X i * f) = X j * L f)
    {g : MvPolynomial I K} {b : ℕ} (hg : IsWeightedHomogeneous wI g b)
    (hb : (wI i + b) / t ≤ D) :
    splice t u L (X i * g) = X j * splice t u L g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial d r hd =>
    obtain ⟨l, h, hl, rfl⟩ := split ht d
    have hX : X i * monomial l (1 : K) = monomial (l + Finsupp.single i 1) 1 := by
      rw [monomial_add_single, pow_one, mul_comm]
    rw [monomial_split, splice_mul_expand u L ht hl, ← mul_assoc, ← mul_assoc,
      ← hu, ← aeval_X (R := K) u i, ← map_mul (aeval u), hX]
    rcases low_carry hl i with hlow | ⟨l', hl', he⟩
    · exact splice_mul_expand u L ht hlow _
    · have hw : wI i + Finsupp.weight wI h ≤ D := by
        apply le_trans _ hb
        rw [Nat.le_div_iff_mul_le ht, mul_comm, mul_add, ← hd, map_add, map_nsmul,
          smul_eq_mul, ← add_assoc]
        have hw := congrArg (Finsupp.weight wI) he
        simp only [map_add, Finsupp.weight_single, smul_eq_mul] at hw
        omega
      rw [he, monomial_add_single, ← expand_X, mul_assoc, ← map_mul (expand t),
        splice_mul_expand u L ht hl',
        hL (isWeightedHomogeneous_monomial _ _ _ rfl) hw,
        map_mul (expand t), expand_X, expand_X,
        map_mul (aeval u), map_pow, aeval_X, hu, mul_assoc]
end OAI.NumberTheory.ABC.Polar.Digit
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionDilate ===
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
variable {I J K : Type*} [Fintype I] [CommRing K]
lemma linForm_homog (A : I → J → K) (j : J) (w : ℕ) :
    IsWeightedHomogeneous (fun _ => w) (linForm A j) w :=
  IsWeightedHomogeneous.sum _ _ _ (fun _ _ => Homogeneous.smul (isWeightedHomogeneous_X ..) _)
namespace Split
open Sum
variable (A : I → J → K)
public def π : MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (linForm A))
lemma π_inr (j : J) : π A (X (inr j)) = linForm A j := by simp [π]
lemma π_inl (g : MvPolynomial I K) : π A (rename inl g) = g := by
  have : (π A).comp (rename inl) = .id _ _ := by ext; simp [π]
  exact DFunLike.congr_fun this g
lemma π_homog {w n : ℕ} {g : MvPolynomial (I ⊕ J) K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (π A g) n := by
  apply Homogeneous.aeval hg
  rintro (i | j)
  · exact isWeightedHomogeneous_X ..
  · exact linForm_homog ..
public def error (j : J) : MvPolynomial (I ⊕ J) K :=
  X (inr j) - rename inl (linForm A j)
lemma π_error (j : J) : π A (error A j) = 0 := by rw [error, map_sub, π_inr, π_inl, sub_self]
variable [Fintype J] (b : J → I → K)
public def ψ : MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (fun i => X (inl i) + ∑ j, b j i • error A j)
lemma ψ_homog {w n : ℕ} {g : MvPolynomial I K}
    (hg : IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (ψ A b g) n := by
  apply Homogeneous.aeval hg
  intro i
  refine (isWeightedHomogeneous_X ..).add (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_)
  exact Homogeneous.smul (Homogeneous.sub (isWeightedHomogeneous_X ..)
    (Homogeneous.rename (linForm_homog A j w) (fun _ => rfl))) _
lemma ψ_X (i : I) : ψ A b (X i) = X (inl i) + ∑ j, b j i • error A j :=
  aeval_X _ _
lemma π_ψ (g : MvPolynomial I K) : π A (ψ A b g) = g := by
  have : (π A).comp (ψ A b) = .id _ _ := by
    ext i : 1
    rw [AlgHom.comp_apply, ψ_X, map_add, map_sum]
    simp only [map_smul, π_error, smul_zero, Finset.sum_const_zero, add_zero]
    simp [π]
  exact DFunLike.congr_fun this g
lemma ψ_form [DecidableEq J]
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0) (j : J) :
    ψ A b (linForm A j) = X (inr j) := by
  have hb' (k : J) : ∑ i, A i j * b k i = if k = j then 1 else 0 := by
    rw [← hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [linForm, map_sum]
  simp only [map_smul, ψ_X, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, hb', ite_smul, error, linForm]
end Split
open Split Sum
variable {p : ℕ} [Fact p.Prime]
private lemma expand_eq (k : ℕ) (f : MvPolynomial J (ZMod p)) :
    f ^ (p ^ k) = expand (p ^ k) f := by
  have h : iterateFrobenius (ZMod p) p k = RingHom.id _ := by exact Subsingleton.elim _ _
  rw [← map_iterateFrobenius_expand, h, map_id]
theorem LineRetraction.dilate [Fintype J] [DecidableEq J]
    {A : I → J → ZMod p} {d q : ℕ} (r : LineRetraction A d q)
    {b : J → I → ZMod p}
    (hb : ∀ j l, ∑ i, b j i * A i l = if j = l then 1 else 0)
    (k : ℕ) {D : ℕ} (hD : D / (p ^ k) ≤ d) :
    Nonempty (LineRetraction A D (q * p ^ k)) := by
  have ht : 0 < p ^ k := pow_pos (Fact.out (p := p.Prime)).pos _
  let L := r.L ∘ₗ (π A).toLinearMap
  let u : I ⊕ J → MvPolynomial J (ZMod p) := Sum.elim (fun _ => 0) X
  refine ⟨⟨Digit.splice (p ^ k) u L ∘ₗ (ψ A b).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change Digit.splice _ _ _ (ψ A b 1) = 1
    rw [map_one]
    apply Digit.splice_one u L ht
    change r.L (π A 1) = 1
    rw [map_one, r.one]
  · intro g n hg
    apply Digit.splice_homog u L ht _ _ (ψ_homog A b hg)
    · rintro (i | j)
      · exact isWeightedHomogeneous_zero ..
      · exact isWeightedHomogeneous_X ..
    · exact fun {_ _} hf => r.homog (π_homog A hf)
  · intro j g n hg hn
    change Digit.splice _ _ _ (ψ A b (linForm A j * g)) = _
    rw [map_mul (ψ A b), ψ_form A b hb]
    refine Digit.splice_X_mul u L ht rfl ?_ (ψ_homog A b hg)
      ((Nat.div_le_div_right hn).trans hD)
    intro f a hf ha
    change r.L (π A (X (inr j) * f)) = _
    rw [map_mul (π A), π_inr]
    exact r.intertwines j (π_homog A hf) ha
  · intro i g
    change Digit.splice _ _ _ (ψ A b (X i ^ (q * p ^ k) * g)) = 0
    rw [map_mul (ψ A b), pow_mul, map_pow (ψ A b), expand_eq]
    apply Digit.splice_kill u L ht
    intro h
    change r.L (π A (ψ A b (X i ^ q) * h)) = 0
    rw [map_mul (π A), π_ψ]
    exact r.kill i _
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionSlot ===
section
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
variable {I J Ω K : Type*} [CommRing K]
lemma supported_of_high_vars {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {v : Set Ω}
    {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
    (hv : ∀ x ∈ v, n ≤ w x)
    (hc : ∀ x ∈ v, n = w x → g.coeff (Finsupp.single x 1) = 0) :
    g ∈ supported K vᶜ := by
  rw [mem_supported]
  intro x hx hxv
  obtain ⟨d, hd, hdx⟩ := (mem_vars_iff_mem_support x).mp hx
  obtain ⟨a, rfl⟩ : ∃ a, d = Finsupp.single x 1 + a :=
    exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hdx)))
  rw [mem_support_iff] at hd
  have h := hg hd
  rw [map_add, Finsupp.weight_single, one_smul] at h
  have h0 : Finsupp.weight w a = 0 := by have := hv x hxv; omega
  have ha : a = 0 := by
    have hw' := nonTorsionWeight_of (fun x => (hw x).ne')
    exact Finsupp.ext ((weightedDegree_eq_zero_iff hw').mp h0)
  rw [ha, add_zero] at hd
  exact hd (hc x hxv (by omega))
variable [Fintype I]
private lemma coeff_insert {ι : I → Ω} (hι : Function.Injective ι)
    (A : I → J → K) (i : I) (j : J) :
    (rename ι (linForm A j)).coeff (Finsupp.single (ι i) 1) = A i j := by
  classical
  simp [linForm, coeff_sum, coeff_smul, coeff_X, Finsupp.single_left_inj, hι.eq_iff]
public structure SlotOp (ι : I → Ω) (w : Ω → ℕ) (s : ℕ)
    (A : I → J → K) (E : J → MvPolynomial Ω K) (D c : ℕ) where
  F : MvPolynomial Ω K →ₗ[K] MvPolynomial Ω K
  one : F 1 = 1
  homog {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n) :
    IsWeightedHomogeneous w (F g) n
  intertwines (j : J) {g : MvPolynomial Ω K} {n : ℕ} (hg : IsWeightedHomogeneous w g n)
      (hD : s + n ≤ D) :
    F (E j * g) = rename ι (linForm A j) * F g
  kill (i : I) (g : MvPolynomial Ω K) : F (X (ι i) ^ c * g) = 0
  outside {h : MvPolynomial Ω K} (hh : h ∈ supported K (Set.range ι)ᶜ)
      (g : MvPolynomial Ω K) :
    F (h * g) = h * F g
open OpExtension
lemma slotOp_nonempty {ι : I → Ω} (hι : Function.Injective ι)
    {w : Ω → ℕ} (hw : ∀ x, 0 < w x) {s : ℕ} (hs : 0 < s)
    (hwι : ∀ i, w (ι i) = s)
    {A : I → J → K} {E : J → MvPolynomial Ω K}
    (hE : ∀ j, IsWeightedHomogeneous w (E j) s)
    (hA : ∀ i j, (E j).coeff (Finsupp.single (ι i) 1) = A i j)
    {D c : ℕ} (r : LineRetraction A (D / s) c) :
    Nonempty (SlotOp ι w s A E D c) := by
  let M (j) := rename ι (linForm A j)
  have hM (j) : IsWeightedHomogeneous w (M j) s :=
    Homogeneous.rename (linForm_homog A j s) hwι
  let e (j) := E j - M j
  have he (j) : IsWeightedHomogeneous w (e j) s := Homogeneous.sub (hE j) (hM j)
  have hout (j) : e j ∈ supported K (Set.range ι)ᶜ := by
    apply supported_of_high_vars hw (he j)
    · rintro _ ⟨i, rfl⟩; exact (hwι i).ge
    · rintro _ ⟨i, rfl⟩ _
      exact (coeff_sub _ _ _ _).trans (sub_eq_zero.mpr ((hA i j).trans
        (coeff_insert hι A i j).symm))
  let y (j) := M j - e j
  have hy (j) : IsWeightedHomogeneous w (y j) s := Homogeneous.sub (hM j) (he j)
  let L := (aeval y).toLinearMap ∘ₗ r.L
  have hscale (i) : w (ι i) = s * (fun _ : I => 1) i := by simp [hwι]
  refine ⟨⟨extend ι L, ?_, ?_, ?_, ?_, fun hh g => extend_mul_outside ι L hh g⟩⟩
  · apply extend_one ι L hι
    change aeval y (r.L 1) = _
    rw [r.one, map_one]
  · intro g n hg
    apply extend_homog ι L hι (wi := fun _ => 1) hscale _ hg
    intro f a hf
    have hre : IsWeightedHomogeneous (fun _ => s) (r.L f) (s * a) :=
      Homogeneous.reweight (r.homog hf) (AddMonoidHom.mulLeft s) (fun _ => (mul_one s).symm)
    exact Homogeneous.aeval hre hy
  · intro j g n hg hD
    have hlin : extend ι L (M j * g) = y j * extend ι L g := by
      apply extend_intertwines ι L hι (wi := fun _ => 1) hscale hg
      intro f a hf ha
      have hd : 1 + a ≤ D / s := (Nat.le_div_iff_mul_le hs).mpr (by
        rw [mul_comm, mul_add, mul_one]; omega)
      change aeval y (r.L _) = _
      rw [r.intertwines j hf hd, map_mul, aeval_X]
      rfl
    have heq : E j = M j + e j := (add_sub_cancel ..).symm
    have hye : y j + e j = M j := sub_add_cancel ..
    rw [heq, add_mul, map_add, hlin, extend_mul_outside ι L (hout j),
      ← add_mul, hye]
  · intro i g
    rw [← rename_X, ← map_pow]
    apply extend_kill ι L hι
    intro f
    change aeval y (r.L _) = _
    rw [r.kill, map_zero]
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.RetractionTriangular ===
section
noncomputable section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Polar
namespace Triangular
variable {I J : Type} [Fintype I] {p s : ℕ}
public def slot (h : Fin s) (i : I) : I × Fin s := (i, h)
variable (A : I → J → ZMod p)
public def linear (x : J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  rename (slot x.2) (linForm A x.1)
variable (E : J × Fin s → MvPolynomial (I × Fin s) (ZMod p))
public def system (m : ℕ) (x : J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  if x.2.val < m then E x else linear A x
public structure PartialRetraction (D q m : ℕ) where
  L : (MvPolynomial (I × Fin s) (ZMod p)) →ₗ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p))
  one : L 1 = 1
  homog {g : (MvPolynomial (I × Fin s) (ZMod p))} {n : ℕ} (hg : IsWeightedHomogeneous (genWeight p) g n) :
    IsWeightedHomogeneous (genWeight p) (L g) n
  intertwines (x : J × Fin s) {g : (MvPolynomial (I × Fin s) (ZMod p))} {n : ℕ}
      (hg : IsWeightedHomogeneous (genWeight p) g n)
      (hD : genWeight p x + n ≤ D) :
    L (system A E m x * g) = X x * L g
  kill (x : I × Fin s) (hx : x.2.val < m) (g : (MvPolynomial (I × Fin s) (ZMod p))) :
    L (X x ^ genCap p q x * g) = 0
lemma start [Fintype J] [DecidableEq J]
    {b : J → I → ZMod p}
    (hb : ∀ j k, ∑ i, b j i * A i k = if j = k then 1 else 0)
    (D q : ℕ) :
    Nonempty (PartialRetraction A E D q 0) := by
  let y (x : I × Fin s) : (MvPolynomial (J × Fin s) (ZMod p)) := ∑ j, b j x.1 • X (j, x.2)
  let φ : (MvPolynomial (I × Fin s) (ZMod p)) →ₐ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p)) := aeval y
  have hφ (x : J × Fin s) : φ (linear A x) = X x := by
    rcases x with ⟨k, h⟩
    have hb' (j : J) : ∑ i, A i k * b j i = if j = k then 1 else 0 := by
      rw [← hb]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [linear, linForm, φ, map_sum, map_smul, rename_X, aeval_X, y, slot,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, hb', ite_smul]
  refine ⟨⟨φ.toLinearMap, φ.map_one, ?_, ?_, ?_⟩⟩
  · intro g n hg
    apply Homogeneous.aeval hg
    intro i
    exact IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
      Homogeneous.smul (isWeightedHomogeneous_X ..) _
  · intro x g n _ _
    change φ (_ * g) = X x * φ g
    rw [system, if_neg (Nat.not_lt_zero _), map_mul, hφ]
  · intro x hx
    exact absurd hx (Nat.not_lt_zero _)
variable [Fact p.Prime]
omit [Fintype I] in
lemma outside_X (h : Fin s) (x : I × Fin s) (hx : x.2 ≠ h) :
    X x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  rw [X_mem_supported]
  rintro ⟨i, rfl⟩
  exact hx rfl
lemma outside_system
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (x : J × Fin s) (hx : x.2 ≠ h) :
    system A E h.val x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  unfold system
  split
  · rename_i hlt
    have hw (i : I) : genWeight p x < genWeight p (slot h i) :=
      Nat.pow_lt_pow_right (Fact.out (p := p.Prime)).one_lt hlt
    apply supported_of_high_vars _ (hE x)
    · rintro _ ⟨i, rfl⟩; exact (hw i).le
    · rintro _ ⟨i, rfl⟩ heq; exact absurd heq (hw i).ne
    · intro; exact pow_pos (Fact.out (p := p.Prime)).pos _
  · simp only [linear, linForm, map_sum, map_smul, rename_X]
    exact sum_mem fun i _ => (supported _ _).smul_mem (outside_X h (slot x.2 i) hx) _
lemma step {D q : ℕ}
    (hE : ∀ x, IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h : Fin s) (r : PartialRetraction A E D q h.val)
    (op : SlotOp (slot h) (genWeight p) (p ^ h.val)
      A (fun j => E (j, h)) D (q * p ^ (s - 1 - h.val))) :
    Nonempty (PartialRetraction A E D q (h.val + 1)) := by
  refine ⟨⟨r.L ∘ₗ op.F, ?_, ?_, ?_, ?_⟩⟩
  · rw [LinearMap.comp_apply, op.one, r.one]
  · exact fun hg => r.homog (op.homog hg)
  · intro x g n hg hD
    suffices op.F (system A E (h.val + 1) x * g) = system A E h.val x * op.F g from by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, this,
        r.intertwines x (op.homog hg) hD]
    by_cases hx : x.2 = h
    · rcases x with ⟨j, h'⟩
      change h' = h at hx
      subst h'
      rw [system, if_pos (Nat.lt_succ_self _), system, if_neg (Nat.lt_irrefl _)]
      exact op.intertwines j hg hD
    · have hiff : x.2.val < h.val + 1 ↔ x.2.val < h.val := by omega
      have heq : system A E (h.val + 1) x = system A E h.val x := by
        simp only [system, hiff]
      rw [heq]
      exact op.outside (outside_system A E hE h x hx) g
  · intro x hx g
    rw [LinearMap.comp_apply]
    by_cases hxe : x.2 = h
    · rcases x with ⟨i, h'⟩
      change h' = h at hxe
      subst h'
      change r.L (op.F (X (slot h i) ^ (q * _) * g)) = 0
      rw [op.kill i g, map_zero]
    · rw [op.outside (pow_mem (outside_X h x hxe) _)]
      exact r.kill x (by omega) _
omit [Fact p.Prime] in
lemma finish {D q : ℕ} (r : PartialRetraction A E D q s) :
    Nonempty (TriRetraction E D q) := by
  refine ⟨⟨r.L, r.one, r.homog, ?_, fun x => r.kill x x.2.isLt⟩⟩
  intro x g n hg hD
  simpa only [system, if_pos x.2.isLt] using r.intertwines x hg hD
end Triangular
theorem triRetraction_theorem : TriRetractionStatement := by
  intro I J _ _ _ p s d q D _ A b E hb hE hA r hD
  have build (m : ℕ) (hm : m ≤ s) :
      Nonempty (Triangular.PartialRetraction A E D q m) := by
    induction m with
    | zero => exact Triangular.start A E hb D q
    | succ m ih =>
      obtain ⟨r'⟩ := ih (by omega)
      let h : Fin s := ⟨m, hm⟩
      have hd : D / p ^ h.val / p ^ (s - 1 - h.val) ≤ d := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le
          (show h.val ≤ s - 1 by omega)]
        exact hD
      obtain ⟨rh⟩ := r.dilate hb _ hd
      have hι : Function.Injective (Triangular.slot (I := I) h) :=
        fun _ _ he => congrArg Prod.fst he
      have hp := (Fact.out (p := p.Prime)).pos
      have hw : ∀ x : I × Fin s, 0 < genWeight p x := fun _ => pow_pos hp _
      obtain ⟨op⟩ := slotOp_nonempty hι hw (pow_pos hp h.val) (fun _ => rfl)
        (fun j => hE (j, h)) (fun i j => hA i j h) rh
      exact Triangular.step A E hE h r' op
  obtain ⟨r'⟩ := build s le_rfl
  exact Triangular.finish A E r'
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearStatement ===
section
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype Filter
public def LineRetractionStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq J]
    {A : I → J → ℤ}, Moments A →
    ∀ {q : ℕ}, 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∃ b : J → I → ZMod p, ∀ j l,
        ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0) ∧
      Nonempty (LineRetraction (fun i j ↦ (A i j : ZMod p)) (card I * q / 10000) q)
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearCube ===
section
section
namespace OAI.NumberTheory.ABC.Polar.Cube
variable {I J M : Type*}
public def Pure [Zero M] (d : ℕ) (v : Finset I → M) : Prop :=
  ∀ s, s.card ≠ d → v s = 0
variable [DecidableEq I] [AddCommGroup M]
public def lower (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then 0 else v (insert i s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp
public def raise (i : I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then v (s.erase i) else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp
lemma lower_apply (i : I) (v : Finset I → M) (s) :
    lower i v s = if i ∈ s then 0 else v (insert i s) :=
  rfl
lemma raise_apply (i : I) (v : Finset I → M) (s) :
    raise i v s = if i ∈ s then v (s.erase i) else 0 :=
  rfl
lemma lower_comm (i k : I) (v : Finset I → M) :
    lower i (lower k v) = lower k (lower i v) := by
  by_cases he : i = k
  · subst k; rfl
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, hi, hk, he, Ne.symm he, Finset.insert_comm]
lemma lower_raise_comm {i k : I} (h : i ≠ k) (v : Finset I → M) :
    lower i (raise k v) = raise k (lower i v) := by
  ext s
  by_cases hi : i ∈ s <;> by_cases hk : k ∈ s <;>
    simp [lower_apply, raise_apply, hi, hk, h, h.symm, Finset.mem_erase,
      Finset.erase_insert_of_ne h]
lemma commutator (i : I) (v : Finset I → M) (s : Finset I) :
    lower i (raise i v) s - raise i (lower i v) s =
    (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  by_cases hi : i ∈ s
  · simp [lower_apply, raise_apply, hi, Finset.insert_erase hi]
  · simp [lower_apply, raise_apply, hi, Finset.erase_insert hi]
variable [Fintype I]
public def down (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • lower i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]
public def up (A : I → J → ℤ) (j : J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i, A i j • raise i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add, Finset.sum_add_distrib]
variable (A : I → J → ℤ)
lemma down_apply (j : J) (v : Finset I → M) :
    down A j v = ∑ i, A i j • lower i v := rfl
lemma up_apply (j : J) (v : Finset I → M) :
    up A j v = ∑ i, A i j • raise i v := rfl
lemma down_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    down A j v s = ∑ i, A i j • (if i ∈ s then 0 else v (insert i s)) := by
  simp [down_apply, Finset.sum_apply, lower_apply]
lemma up_apply_apply (j : J) (v : Finset I → M) (s : Finset I) :
    up A j v s = ∑ i, A i j • (if i ∈ s then v (s.erase i) else 0) := by
  simp [up_apply, Finset.sum_apply, raise_apply]
lemma map_down {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (down A j v s) = down A j (fun t ↦ f (v t)) s := by
  simp [down_apply_apply, apply_ite f]
lemma map_up {N H : Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f : H) (j : J) (v : Finset I → M) (s : Finset I) :
    f (up A j v s) = up A j (fun t ↦ f (v t)) s := by
  simp [up_apply_apply]
lemma down_congr (j : J) (s : Finset I) {v w : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = w t) :
    down A j v s = down A j w s := by
  rw [down_apply_apply, down_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rfl
  · rename_i hi
    rw [h _ (Finset.card_insert_of_notMem hi)]
lemma down_zero (j : J) (s : Finset I) {v : Finset I → M}
    (h : ∀ t, t.card = s.card + 1 → v t = 0) :
    down A j v s = 0 := by
  rw [down_congr A j s (w := 0) h, map_zero, Pi.zero_apply]
lemma pure_down {d : ℕ} (j : J) {v : Finset I → M} (h : Pure (d + 1) v) :
    Pure d (down A j v) :=
  fun s hs ↦ down_zero A j s fun t ht ↦ h t (by omega)
lemma pure_up {d : ℕ} (j : J) {v : Finset I → M} (h : Pure d v) :
    Pure (d + 1) (up A j v) := by
  intro s hs
  rw [up_apply_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i hi
    have hcard := Finset.card_erase_add_one hi
    rw [h _ (by omega), smul_zero]
  · exact smul_zero _
lemma down_comm (j l : J) (v : Finset I → M) :
    down A j (down A l v) = down A l (down A j v) := by
  simp only [down_apply, map_sum, map_zsmul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lower_comm, smul_comm]
lemma down_raise (j : J) (i : I) (v : Finset I → M) (s : Finset I) :
    down A j (raise i v) s - raise i (down A j v) s =
      A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [down_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← smul_sub, commutator]
  · intro k _ hk
    rw [lower_raise_comm hk, sub_self]
lemma down_up (j l : J) (v : Finset I → M) (s : Finset I) :
    down A j (up A l v) s - up A l (down A j v) s =
      ∑ i, A i l • A i j • (if i ∈ s then (-1 : ℤ) else 1) • v s := by
  simp only [up_apply, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, down_raise]
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearLaplacian ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
open Fintype
variable {I J : Type*} [Fintype I] [DecidableEq I]
private theorem raise_adjoint (i : I) (v w : Finset I → ℝ) :
    v ⬝ᵥ raise i w = lower i v ⬝ᵥ w := by
  simp only [dotProduct, raise_apply, lower_apply, ite_mul, mul_ite, mul_zero, zero_mul]
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  refine Finset.sum_bij' (fun s _ ↦ s.erase i) (fun s _ ↦ insert i s)
    (by simp) (by simp) ?_ ?_ ?_
  · exact fun _ hs ↦ Finset.insert_erase (Finset.mem_filter.mp hs).2
  · exact fun _ hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2
  · intro s hs
    rw [Finset.insert_erase (Finset.mem_filter.mp hs).2]
variable (A : I → J → ℤ)
private theorem up_adjoint (j : J) (v w : Finset I → ℝ) :
    v ⬝ᵥ up A j w = down A j v ⬝ᵥ w := by
  simp only [up_apply, down_apply, dotProduct_sum, sum_dotProduct, dotProduct_smul,
    smul_dotProduct, raise_adjoint]
variable [Fintype J]
private noncomputable def Q (s : Finset I) (v : J → ℝ) : ℝ :=
  ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • (∑ j, (A i j : ℝ) * v j) ^ 2
private theorem Q_zero (s : Finset I) : Q A s 0 = 0 := by simp [Q]
private theorem sum_Q (y : J → Finset I → ℝ) :
    ∑ s, Q A s (fun j ↦ y j s) =
      ∑ j, ∑ l, y j ⬝ᵥ (down A j (up A l (y l)) - up A l (down A j (y l))) := by
  unfold dotProduct
  simp only [Pi.sub_apply, down_up]
  simp_rw [Finset.mul_sum]
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  unfold Q
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pow_two, Finset.sum_mul_sum, Finset.smul_sum, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl
private theorem laplacian (y : J → Finset I → ℝ)
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) =
      (∑ s, Q A s (fun j ↦ y j s)) +
      ∑ j, ∑ l, down A l (y j) ⬝ᵥ down A l (y j) := by
  rw [sum_Q]
  simp only [map_sum, dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_sub, up_adjoint, hc j l, sub_add_cancel]
private theorem Q_pos [Nonempty I] (h : Moments A) (s : Finset I)
    (hs : 100 * s.card ≤ card I) (v : J → ℝ) (hv : v ≠ 0) :
    0 < Q A s v := by
  let b := ∑ j, v j ^ 2
  let x i := ∑ j, (A i j : ℝ) * v j
  have hb : 0 < b := by
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  have hsum :
      (10 * b * ∑ i, x i ^ 2) - (∑ i, x i ^ 4) -
        (∑ i, if i ∈ s then 100 * b ^ 2 else (0 : ℝ)) ≤
      10 * b * Q A s v := by
    change _ ≤ 10 * b * ∑ i, (if i ∈ s then (-1 : ℤ) else 1) • x i ^ 2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    conv => rhs; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split
    · rw [neg_smul, one_smul]
      linear_combination sq_nonneg (10 * b - x i ^ 2)
    · rw [one_smul]
      linear_combination sq_nonneg (x i ^ 2)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, show (∑ i, x i ^ 2) = card I * b from h.second v] at hsum
  have hcard : 100 * (s.card : ℝ) ≤ card I := by exact_mod_cast hs
  have h4 : (∑ i, x i ^ 4) ≤ 3 * (card I : ℝ) * b ^ 2 := h.fourth v
  apply pos_of_mul_pos_right _ (show 0 ≤ 10 * b by positivity)
  have hp : 0 < 6 * (card I : ℝ) * b ^ 2 := by positivity
  linear_combination hsum + h4 + b ^ 2 * hcard + hp
theorem harmonic [Nonempty I] (h : Moments A) {d : ℕ} (hd : 100 * d ≤ card I)
    (y : J → Finset I → ℝ) (hy : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j))
    (hz : ∀ j, down A j (∑ l, up A l (y l)) = 0) : y = 0 := by
  let z (s : Finset I) : J → ℝ := fun j ↦ y j s
  have pos (s) (hs : z s ≠ 0) : 0 < Q A s (z s) := by
    have hs' : s.card = d := by
      by_contra hne
      exact hs (funext fun j ↦ hy j s hne)
    exact Q_pos A h s (hs'.symm ▸ hd) (z s) hs
  have nn (s) : 0 ≤ Q A s (z s) := by
    by_cases hs : z s = 0
    · rw [hs, Q_zero]
    · exact (pos s hs).le
  funext j s
  by_contra hne
  have hpos : 0 < ∑ t, Q A t (z t) := Finset.sum_pos' (fun t _ ↦ nn t)
    ⟨s, Finset.mem_univ s, pos s (fun h0 ↦ hne (congrFun h0 j))⟩
  suffices 0 < ∑ j, y j ⬝ᵥ down A j (∑ l, up A l (y l)) by
    simp [hz] at this
  rw [laplacian A y hc]
  exact add_pos_of_pos_of_nonneg hpos (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearPotential ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
variable {I J M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable (A : I → J → ℤ)
private def closed [Module ℚ M] (d : ℕ) : Submodule ℚ (J → Finset I → M) where
  carrier := {y | (∀ j, Pure d (y j)) ∧ (∀ j l, down A j (y l) = down A l (y j))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hx j s hs, hy j s hs]
    · intro j l
      simp [hx' j l, hy' j l]
  smul_mem' := by
    rintro q y ⟨hy, hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hy j s hs]
    · intro j l
      simp [map_rat_smul, hy' j l]
variable [Fintype J]
private def divergence : (J → Finset I → M) →+ (Finset I → M) where
  toFun y := ∑ l, up A l (y l)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]
private lemma pure_divergence {d : ℕ} {y : J → Finset I → M} (hy : ∀ j, Pure d (y j)) :
    Pure (d + 1) (divergence A y) := by
  intro s hs
  change (∑ l, up A l (y l)) s = 0
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l _ ↦ pure_up A l (hy l) s hs
private lemma map_divergence {N : Type*} [AddCommGroup N] (f : M →+ N)
    (y : J → Finset I → M) (s : Finset I) :
    f (divergence A y s) = divergence A (fun l t ↦ f (y l t)) s := by
  simp [divergence, Finset.sum_apply, map_up]
private def lap : (J → Finset I → M) →+ (J → Finset I → M) where
  toFun y j := down A j (divergence A y)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp
variable [Module ℚ M]
private lemma closed_lap {d : ℕ} (y : J → Finset I → M) (hy : y ∈ closed A d) :
    lap A y ∈ closed A d :=
  ⟨fun j ↦ pure_down A j (pure_divergence A hy.1), fun j l ↦ down_comm A j l _⟩
variable [Nonempty I]
private lemma injective_lap (h : Moments A) {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hy : y ∈ closed A d) (hz : lap A y = 0) : y = 0 := by
  funext j s
  change y j s = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  let f : M →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  let x l t := f (y l t)
  have hx : x = 0 := by
    apply harmonic A h hd
    · intro l t ht
      exact show f (y l t) = 0 from (congrArg f (hy.1 l t ht)).trans (map_zero _)
    · intro i l
      funext t
      dsimp only [x]
      rw [← map_down, ← map_down, hy.2]
    · intro i
      funext t
      change down A i (divergence A x) t = 0
      have hdiv : divergence A x = fun u ↦ f (divergence A y u) :=
        funext fun _ ↦ (map_divergence A f y _).symm
      rw [hdiv, ← map_down]
      change f (lap A y i t) = 0
      rw [hz]
      exact map_zero _
  exact (Rat.castHom ℝ).injective (by rw [map_zero]; exact congrFun (congrFun hx j) s)
theorem potential [FiniteDimensional ℚ M] (h : Moments A)
    {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    (y : J → Finset I → M) (hp : ∀ j, Pure d (y j))
    (hc : ∀ j l, down A j (y l) = down A l (y j)) :
    ∃ v, Pure (d + 1) v ∧ ∀ j, down A j v = y j := by
  let S := closed (M := M) A d
  let T : S →ₗ[ℚ] S := (lap A).toRatLinearMap.restrict (closed_lap A)
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (injective_lap A h hd x.val x.property (congrArg Subtype.val hx))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj ⟨y, hp, hc⟩
  exact ⟨divergence A x.val, pure_divergence A x.property.1,
    fun j ↦ congrFun (congrArg Subtype.val hx) j⟩
end OAI.NumberTheory.ABC.Polar.Cube
end

namespace OAI.ABC
end OAI.ABC

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearRecurrence ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
open MvPolynomial
variable {I J : Type*} [Fintype I] [DecidableEq I]
public structure Solves {K : Type*} [CommRing K] (A : I → J → ℤ) (D : ℕ)
    (w : Finset I → MvPolynomial J K) : Prop where
  homog (s : Finset I) : (w s).IsHomogeneous s.card
  equation (j : J) (s : Finset I) (hs : s.card < D) : down A j w s = X j * w s
variable [Nonempty I] [Fintype J] {A : I → J → ℤ}
private theorem nextLayer (h : Moments A) {d : ℕ} (hd : 100 * d ≤ Fintype.card I)
    {w : Finset I → MvPolynomial J ℚ} (hw : Solves A d w) :
    ∃ v : Finset I → MvPolynomial J ℚ,
      (∀ s, (v s).IsHomogeneous (d + 1)) ∧
      (∀ j s, s.card = d → down A j v s = X j * w s) := by
  let H := homogeneousSubmodule J ℚ (d + 1)
  have : FiniteDimensional ℚ H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  let u j (s : Finset I) := if s.card = d then X j * w s else 0
  have hu j s : (u j s).IsHomogeneous (d + 1) := by
    dsimp only [u]
    split
    · rename_i hs
      rw [add_comm, ← hs]
      exact (isHomogeneous_X ℚ j).mul (hw.homog s)
    · exact isHomogeneous_zero ..
  let y (j : J) (s : Finset I) : H := ⟨u j s, hu j s⟩
  have hyp (j : J) : Pure d (y j) := fun _ hs ↦ Subtype.ext (if_neg hs)
  have hy (j l : J) (s : Finset I) (hs : s.card + 1 = d) :
      H.subtype (down A j (y l) s) = X l * (X j * w s) := by
    rw [map_down, ← hw.equation j s (by omega)]
    change down A j (u l) s = AddMonoidHom.mulLeft (X l) (down A j w s)
    rw [map_down]
    exact down_congr A j s fun _ ht ↦ if_pos (ht.trans hs)
  have hyc (j l : J) : down A j (y l) = down A l (y j) := by
    funext s
    by_cases hs : s.card + 1 = d
    · apply H.subtype_injective
      rw [hy j l s hs, hy l j s hs, mul_left_comm]
    · rw [down_zero A j s (fun _ ht ↦ hyp l _ (ht.symm ▸ hs)),
          down_zero A l s (fun _ ht ↦ hyp j _ (ht.symm ▸ hs))]
  obtain ⟨v, _, hv⟩ := potential A h hd y hyp hyc
  refine ⟨fun s ↦ H.subtype (v s), fun s ↦ (v s).property, ?_⟩
  intro j s hs
  rw [← map_down, hv]
  exact if_pos hs
theorem recurrence_rat (h : Moments A) (D : ℕ) (hD : 100 * D ≤ Fintype.card I) :
    ∃ w : Finset I → MvPolynomial J ℚ, Solves A D w ∧ w ∅ = 1 := by
  induction D with
  | zero =>
    refine ⟨fun s ↦ if s.card = 0 then 1 else 0, ⟨?_, by simp⟩, if_pos rfl⟩
    intro s
    split
    · rename_i hs
      rw [hs]
      exact isHomogeneous_one ..
    · exact isHomogeneous_zero ..
  | succ d ih =>
    have hd : 100 * d ≤ Fintype.card I := by omega
    obtain ⟨w, hw, hw0⟩ := ih hd
    obtain ⟨v, hvh, hv⟩ := nextLayer h hd hw
    let r (s : Finset I) := if s.card = d + 1 then v s else w s
    refine ⟨r, ⟨?_, ?_⟩, by simp [r, hw0]⟩
    · intro s
      dsimp only [r]
      split
      · rename_i hs
        rw [hs]
        exact hvh s
      · exact hw.homog s
    · intro j s hs
      rw [show r s = w s from if_neg (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [← hw.equation j s hs]
        exact down_congr A j s fun _ ht ↦ if_neg (by omega)
      · rw [← hv j s hs]
        exact down_congr A j s fun _ ht ↦ if_pos (by omega)
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearReduction ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
open MvPolynomial
variable {I J : Type*} [Fintype I] [DecidableEq I] {A : I → J → ℤ} {D : ℕ}
section
variable {K L : Type*} [CommRing K] [CommRing L] {w : Finset I → MvPolynomial J K}
private lemma Solves.scale (hw : Solves A D w) (a : K) :
    Solves A D (fun s ↦ C a * w s) where
  homog s := (hw.homog s).C_mul _
  equation j s hs := by
    have h := map_down A (AddMonoidHom.mulLeft (C a)) j w s
    rw [hw.equation j s hs] at h
    exact h.symm.trans (mul_left_comm _ _ _)
private lemma Solves.reduce (hw : Solves A D w) (f : K →+* L) :
    Solves A D (fun s ↦ map f (w s)) where
  homog s := (hw.homog s).map f
  equation j s hs := by
    rw [← map_down, hw.equation j s hs, _root_.map_mul, map_X]
private lemma Solves.reflect {f : K →+* L} (hf : Function.Injective f)
    (hw : Solves A D (fun s ↦ map f (w s))) :
    Solves A D w where
  homog s := IsHomogeneous.of_map hf (hw.homog s)
  equation j s hs := by
    apply map_injective f hf
    rw [map_down, hw.equation j s hs, _root_.map_mul, map_X]
end
private lemma clear {T : Type*} [Finite T] (w : T → MvPolynomial J ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : T → MvPolynomial J ℤ,
      (fun s ↦ map (algebraMap ℤ ℚ) (v s)) = (fun s ↦ C (d : ℚ) * w s) := by
  letI := MvPolynomial.algebraMvPolynomial (R := ℤ) (S := ℚ) (σ := J)
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C (σ := J))) w
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  have hh (s) : ∃ b, map (algebraMap ℤ ℚ) b = C (d : ℚ) * w s := by
    obtain ⟨b, hb⟩ := h s
    change algebraMap _ _ b = C d • w s at hb
    rw [Algebra.smul_def, MvPolynomial.algebraMap_def, map_C] at hb
    exact ⟨b, hb⟩
  choose v hv using hh
  exact ⟨v, funext hv⟩
open Filter
theorem recurrence_mod [Nonempty I] [Fintype J] (h : Moments A)
    (D : ℕ) (hD : 100 * D ≤ Fintype.card I) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ w : Finset I → MvPolynomial J (ZMod p), Solves A D w ∧ w ∅ = 1 := by
  obtain ⟨w, hw, hw0⟩ := recurrence_rat h D hD
  obtain ⟨d, hd, v, heq⟩ := clear w
  have hinj : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have hv : Solves A D v := by
    apply Solves.reflect hinj
    rw [heq]
    exact hw.scale d
  have hv0 : v ∅ = C d := by
    apply map_injective _ hinj
    rw [map_C]
    exact (congrFun heq ∅).trans (by rw [hw0, mul_one]; rfl)
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp
  intro _
  have hdp : (d : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz)
    rw [Int.natAbs_natCast] at hdiv
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdiv).not_gt hp
  refine ⟨_, (hv.reduce (algebraMap ℤ (ZMod p))).scale (d : ZMod p)⁻¹, ?_⟩
  rw [hv0, map_C, ← _root_.map_mul]
  change C ((d : ZMod p)⁻¹ * (d : ZMod p)) = _
  simp [hdp]
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearSquare ===
section
namespace OAI.NumberTheory.ABC.Polar.Cube
open MvPolynomial
noncomputable section
variable {I J K : Type*} [Fintype I] [CommRing K]
private def val (w : Finset I → MvPolynomial J K) (m : I →₀ ℕ) : MvPolynomial J K :=
  if ∀ i, m i ≤ 1 then w m.support else 0
private def extend (w : Finset I → MvPolynomial J K) :
    MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K (val w)
section Basis
variable (w : Finset I → MvPolynomial J K)
private theorem extend_monomial (m : I →₀ ℕ) (a : K) :
    extend w (monomial m a) = a • val w m := by
  have he : monomial m a = a • basisMonomials I K m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, extend, Module.Basis.constr_basis]
private theorem extend_one : extend w 1 = w ∅ := by
  rw [show (1 : MvPolynomial I K) = monomial 0 1 from rfl, extend_monomial]
  simp [val]
private theorem extend_kill (i : I) (g : MvPolynomial I K) :
    extend w (X i ^ 2 * g) = 0 := by
  induction g using induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial m a =>
    have h : ¬ ∀ j, (m + Finsupp.single i 2 : I →₀ ℕ) j ≤ 1 := by
      intro h
      specialize h i
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    rw [mul_comm, ← monomial_add_single, extend_monomial, val, if_neg h, smul_zero]
variable [DecidableEq I]
private theorem val_succ (i : I) (m : I →₀ ℕ) :
    val w (m + Finsupp.single i 1) = if ∀ k, m k ≤ 1 then
      (if i ∈ m.support then 0 else w (insert i m.support)) else 0 := by
  have h : (∀ k, (m + Finsupp.single i 1 : I →₀ ℕ) k ≤ 1) ↔ (∀ k, m k ≤ 1) ∧ i ∉ m.support := by
    simp only [Finsupp.add_apply, Finsupp.mem_support_iff, not_not]
    constructor
    · intro h
      refine ⟨fun k ↦ le_trans (Nat.le_add_right ..) (h k), ?_⟩
      simpa using h i
    · rintro ⟨h, hi⟩ k
      by_cases hik : i = k
      · subst k; simp [hi]
      · simpa [Finsupp.single_apply, hik] using h k
  simp only [val, h, ite_and]
  rw [Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero]
  simp
end Basis
omit [Fintype I] in
private theorem card_eq {m : I →₀ ℕ} (hm : ∀ i, m i ≤ 1) :
    m.support.card = Finsupp.weight (fun _ ↦ (1 : ℕ)) m := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have h : m i = 1 := le_antisymm (hm i)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  rw [h, one_smul]
variable [DecidableEq I] {A : I → J → ℤ} {D : ℕ} {w : Finset I → MvPolynomial J K}
private theorem extend_homog (hw : Solves A D w) {g : MvPolynomial I K} {d : ℕ}
    (hg : IsWeightedHomogeneous (fun _ ↦ 1) g d) :
    IsWeightedHomogeneous (fun _ ↦ 1) (extend w g) d := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial m a hm =>
    rw [extend_monomial]
    apply Homogeneous.smul
    unfold val
    split
    · rename_i hs
      rw [← hm, ← card_eq hs]
      exact hw.homog _
    · exact isWeightedHomogeneous_zero ..
private theorem val_equation (hw : Solves A D w) (j : J) (m : I →₀ ℕ)
    (hm : Finsupp.weight (fun _ ↦ (1 : ℕ)) m < D) :
    ∑ i, A i j • val w (m + Finsupp.single i 1) = X j * val w m := by
  simp only [val_succ]
  conv => rhs; unfold val
  by_cases hs : ∀ i, m i ≤ 1
  · simp only [if_pos hs]
    rw [← down_apply_apply, hw.equation j _ (by rwa [card_eq hs])]
  · simp only [if_neg hs, smul_zero, mul_zero, Finset.sum_const_zero]
private theorem extend_intertwines (hw : Solves A D w)
    (j : J) {g : MvPolynomial I K} {d : ℕ}
    (hg : IsWeightedHomogeneous (fun _ ↦ 1) g d)
    (hd : 1 + d ≤ D) :
    extend w (linForm (fun i j ↦ (A i j : K)) j * g) = X j * extend w g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial m a hm =>
    rw [linForm, Finset.sum_mul, map_sum]
    rw [extend_monomial, mul_smul_comm, ← val_equation hw j m (by omega),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc, map_smul, Int.cast_smul_eq_zsmul, smul_comm a,
      mul_comm, ← pow_one (X i : MvPolynomial I K), ← monomial_add_single,
      extend_monomial]
theorem square (hw : Solves A D w) (hw0 : w ∅ = 1) :
    Nonempty (LineRetraction (fun i j ↦ (A i j : K)) D 2) :=
  ⟨{ L := extend w
     one := (extend_one w).trans hw0
     homog := extend_homog hw
     intertwines := extend_intertwines hw
     kill := extend_kill w }⟩
end
end OAI.NumberTheory.ABC.Polar.Cube
end

-- === MOD: OAI.NumberTheory.ABC.Polar.LinearFold ===
section
namespace OAI.NumberTheory.ABC.Polar
private lemma sum_pow_mem {T R : Type*} [CommSemiring R] (I : Ideal R)
    (x : T → R) (hx : ∀ t, x t ^ 2 ∈ I) (s : Finset T) :
    (∑ t ∈ s, x t) ^ (s.card + 1) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
    exact I.add_pow_mem_of_pow_mem_of_le (hx t) ih (by omega)
private def annihilator {R S : Type*} [CommSemiring R] [AddCommMonoid S]
    (L : R →+ S) : Ideal R where
  carrier := {x | ∀ y, L (x * y) = 0}
  zero_mem' y := by rw [zero_mul, map_zero]
  add_mem' := by
    intro x x' hx hx' y
    rw [add_mul, map_add, hx, hx', add_zero]
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul, mul_comm r, mul_assoc, hx]
open MvPolynomial
variable {T I J K : Type*} [Fintype T] [Fintype I] [CommSemiring K]
theorem foldRetraction (A : I → J → K) {D q : ℕ}
    (r : LineRetraction (fun i : T × I ↦ A i.2) D 2)
    (hq : q = Fintype.card T + 1) :
    Nonempty (LineRetraction A D q) := by
  let Y (i : I) : MvPolynomial (T × I) K := ∑ t, X (t, i)
  have hY (i) : IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) (Y i) 1 :=
    IsWeightedHomogeneous.sum _ _ _ fun t _ ↦
      isWeightedHomogeneous_X K (fun _ ↦ 1) (t, i)
  refine ⟨⟨r.L.comp (aeval Y).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change r.L (aeval Y 1) = _
    rw [_root_.map_one, r.one]
  · intro g d hg
    exact r.homog (Homogeneous.aeval hg hY)
  · intro j g d hg hd
    have he : aeval Y (linForm A j) = linForm (fun i : T × I ↦ A i.2) j := by
      simp only [linForm, map_sum, map_smul, aeval_X, Y, Finset.smul_sum]
      rw [Fintype.sum_prod_type_right]
    change r.L (aeval Y (linForm A j * g)) = _
    rw [map_mul (aeval Y), he]
    exact r.intertwines j (Homogeneous.aeval hg hY) hd
  · intro i g
    change r.L (aeval Y (X i ^ q * g)) = 0
    rw [map_mul (aeval Y), map_pow, aeval_X, hq]
    let B := annihilator r.L.toAddMonoidHom
    have hmem := sum_pow_mem B (fun t ↦ X (t, i)) (fun t ↦ r.kill (t, i)) Finset.univ
    exact hmem _
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.Linear ===
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype Filter
section Inverse
variable {I J : Type*} [Fintype I] [Fintype J] {A : I → J → ℤ}
private lemma polar_aux {f : I → ℝ} {g : I → ℝ} {v w : J → ℝ} {c : ℝ}
    (hfg : ∑ i, (f i + g i) ^ 2 = c * ∑ j, (v j + w j) ^ 2)
    (hf : ∑ i, f i ^ 2 = c * ∑ j, v j ^ 2)
    (hg : ∑ i, g i ^ 2 = c * ∑ j, w j ^ 2) :
    ∑ i, f i * g i = c * ∑ j, v j * w j := by
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at hfg
  linear_combination hfg / 2 - hf / 2 - hg / 2
private lemma mixed (h : Moments A) (v w : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) * (∑ j, (A i j : ℝ) * w j) =
    (card I : ℝ) * ∑ j, v j * w j := by
  refine polar_aux ?_ (h.second v) (h.second w)
  simpa only [mul_add, Finset.sum_add_distrib] using h.second (fun j ↦ v j + w j)
variable [DecidableEq J]
private lemma orthogonal (h : Moments A) (j l : J) :
    ∑ i, A i j * A i l = (card I : ℤ) * if j = l then 1 else 0 := by
  apply (Int.cast_injective (α := ℝ))
  simpa [eq_comm (a := l) (b := j)] using
    mixed h (fun k ↦ if k = j then 1 else 0) (fun k ↦ if k = l then 1 else 0)
private lemma inverse [Nonempty I] (h : Moments A) (p : ℕ) [Fact p.Prime] (hp : card I < p) :
    ∃ b : J → I → ZMod p, ∀ j l,
      ∑ i, b j i * (A i l : ZMod p) = if j = l then 1 else 0 := by
  have hi : (card I : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun hd ↦ hp.not_ge (Nat.le_of_dvd Fintype.card_pos hd))
  refine ⟨fun j i ↦ (card I : ZMod p)⁻¹ * A i j, fun j l ↦ ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ hi]
  simpa using congrArg (fun n : ℤ ↦ (n : ZMod p)) (orthogonal h j l)
end Inverse
theorem lineRetraction : LineRetractionStatement := by
  intro I J _ _ _ _ A h q hq
  classical
  let D := card I * q / 10000
  let T := Fin (q - 1)
  have : Nonempty T := ⟨⟨0, by omega⟩⟩
  have ht : q = card T + 1 := by
    rw [show card T = q - 1 from Fintype.card_fin _]
    omega
  have hD : 100 * D ≤ card (T × I) := by
    rw [card_prod]
    have hq' : q ≤ card T * 2 := by omega
    have hb : card I * q ≤ card T * card I * 2 :=
      calc
        _ ≤ card I * (card T * 2) := Nat.mul_le_mul_left _ hq'
        _ = _ := by ac_rfl
    unfold D
    omega
  filter_upwards [Cube.recurrence_mod h.replicate D hD,
    eventually_gt_atTop (card I)] with p hp hi
  intro _
  refine ⟨inverse h p hi, ?_⟩
  obtain ⟨w, hw, hw0⟩ := hp
  obtain ⟨r⟩ := Cube.square hw hw0
  exact foldRetraction _ r ht
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar ===
section
section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt Filter Fintype
theorem polar : PolarStatement := by
  intro I J _ _ _ _ A s q hA hs hq
  classical
  filter_upwards [lineRetraction hA hq, eventually_gt_atTop (card I * q)] with p hp hb
  intro hp'
  let : NeZero s := ⟨hs.ne'⟩
  obtain ⟨⟨b, hb'⟩, ⟨r⟩⟩ := hp
  let D := card I * q * p ^ (s - 1) / 10000
  have hpow : 0 < p ^ (s - 1) := pow_pos hp'.out.pos _
  have hdiv : D / p ^ (s - 1) ≤ card I * q / 10000 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ hpow]
  obtain ⟨r'⟩ := triRetraction_theorem hb' (image_isWeightedHomogeneous A)
    (image_coeff p A) r hdiv
  have hD : (D : ℝ) < (p : ℝ) ^ s := by
    have h : D < p ^ s :=
      calc D ≤ card I * q * p ^ (s - 1) := Nat.div_le_self _ _
           _ < p * p ^ (s - 1) := Nat.mul_lt_mul_of_pos_right hb hpow
           _ = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
    exact_mod_cast h
  have hdeg (f : WP J s (ZMod p))
      (h : Deg (wt p) ((card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000) f) :
      Deg (wt p) D f := by
    intro m hm
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mp (h m hm)
    rw [weight_wt] at this ⊢
    rw [Nat.cast_le, Nat.le_div_iff_mul_le (by decide : 0 < 10000)]
    exact_mod_cast this
  exact ⟨{
    T := transfer r' hD
    one := transfer_one r' hD
    deg := transfer_axis r' hD
    jet := fun hf hg h => jet_transfer r' hD (hdeg _ hf) (hdeg _ hg) h
  }⟩
end OAI.NumberTheory.ABC.Polar
end

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 :=
  ⟨OAI.NumberTheory.ABC.Polar.signs, OAI.NumberTheory.ABC.Polar.polar, OAI.NumberTheory.ABC.Decoder.decoder⟩
