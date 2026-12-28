import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H1_R1

/-!
# Four cyclic sign rows for the small residual primes congruent to three modulo eight

The prime sieve leaves exactly eight candidates. The six classical lengths below
are certified here, independently of any external computation. For the two 2026
matrix orders, the remaining tasks concern cyclic sign rows of lengths 179 and 283.
A bordered construction for order 716 with four rows of length 178 does not
itself give such a certificate at 179. See arXiv:2610.27175, Table 1.

The masks come from the mathematical tables in SageMath. Each row is normalized
by multiplying by its first sign. For the Turyn data use the base sequences
A = ZW, B = Z(-W), C = X, D = Y, then AC, A(-C), BD and B(-D).

* Lengths 43, 67 and 163: Djokovic's skew supplementary difference sets.
* Lengths 59 and 107: Turyn-type data of lengths 20 and 36, respectively.
* Length 251: the supplementary difference family of arXiv:1301.3671.
-/

-- Source: https://github.com/sagemath/sage/blob/develop/src/sage/combinat/designs/difference_family.py
-- Source: https://github.com/sagemath/sage/blob/develop/src/sage/combinat/t_sequences.py
-- Reduction Hadamard.HadamardConjecture.R2.H2.R1.H2.R1.H1.R1.H1.R1 of step Hadamard.HadamardConjecture.R2.H2.R1.H2.R1.H1.R1.H1
-- Credit: @dronhond

namespace OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H1_R1_H1_R1

/- Certify a quadruple of signs using the numbers of disagreements with each shift.
The low p bits of each natural number encode the negative positions. -/
set_option maxHeartbeats 1500000 in
private lemma mask_certificate (p : ℕ) [NeZero p] (a b c d : ℕ)
    (check : ((List.range p).all fun k =>
      (((List.range p).map fun i =>
        (if a.testBit i == a.testBit ((i + k) % p) then 0 else 1) +
        (if b.testBit i == b.testBit ((i + k) % p) then 0 else 1) +
        (if c.testBit i == c.testBit ((i + k) % p) then 0 else 1) +
        (if d.testBit i == d.testBit ((i + k) % p) then 0 else 1) : List ℕ).sum ==
          if k == 0 then 0 else 2 * p)) = true) :
    ∃ (a b c d : ZMod p → ℝ),
      (∀ x, a x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x, c x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod p, ∑ t : ZMod p, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) = if k = 0 then 4 * (p : ℝ) else 0 := by
  let sg (m : ℕ) (x : ZMod p) : ℝ := if m.testBit x.val then -1 else 1
  have hsg (m : ℕ) (x : ZMod p) : sg m x ∈ ({1, -1} : Finset ℝ) := by
    unfold sg
    split <;> simp
  refine ⟨sg a, sg b, sg c, sg d, hsg a, hsg b, hsg c, hsg d, ?_⟩
  intro k
  let diff (m i : ℕ) : ℕ :=
    if m.testBit i == m.testBit ((i + k.val) % p) then 0 else 1
  let f (i : ℕ) : ℕ := diff a i + diff b i + diff c i + diff d i
  have hc : ((List.range p).map f).sum = if k.val == 0 then 0 else 2 * p :=
    eq_of_beq (List.all_eq_true.mp check k.val (List.mem_range.mpr k.val_lt))
  have hs : (∑ x : ZMod p, f x.val) = if k = 0 then 0 else 2 * p := by
    calc
      _ = ∑ i ∈ Finset.range p, f i := by
        refine Finset.sum_bij' (fun x _ => x.val) (fun i _ => (i : ZMod p))
          (fun x _ => Finset.mem_range.mpr x.val_lt) (fun i _ => Finset.mem_univ _)
          (fun x _ => ZMod.natCast_zmod_val x) ?_ (fun _ _ => rfl)
        intro i hi
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
      _ = ((List.range p).map f).sum := by
        simpa only [List.toFinset_range] using List.sum_toFinset f List.nodup_range
      _ = _ := by simpa only [beq_iff_eq, ZMod.val_eq_zero] using hc
  have mul (m : ℕ) (x : ZMod p) :
      sg m x * sg m (x + k) = 1 - 2 * (diff m x.val : ℝ) := by
    simp only [sg, diff, ZMod.val_add]
    cases m.testBit x.val <;> cases m.testBit ((x.val + k.val) % p) <;> norm_num
  calc
    _ = ∑ x : ZMod p, (4 - 2 * (f x.val : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul, mul, mul, mul]
      simp only [f, Nat.cast_add]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hs]
      by_cases hk : k = 0 <;> simp [hk, ZMod.card] <;> ring

private lemma sieve {p : ℕ} (upper : p ≤ 300) (hp : p.Prime) (lo : 23 ≤ p)
    (h4 : ¬ IsPrimePow (4 * p - 1)) (h2 : ¬ IsPrimePow (2 * p - 1)) (h8 : p % 8 = 3) :
    p ∈ [43, 59, 67, 107, 163, 179, 251, 283] := by
  have n4 : ¬ Nat.Prime (4 * p - 1) := fun h => h4 h.isPrimePow
  have n2 : ¬ Nat.Prime (2 * p - 1) := fun h => h2 h.isPrimePow
  have test : ((List.range 301).filter fun i =>
      (i % 8 == 3) && decide (23 ≤ i) && decide (Nat.Prime i) &&
      !(decide (Nat.Prime (4 * i - 1))) && !(decide (Nat.Prime (2 * i - 1)))) =
      [43, 59, 67, 107, 163, 179, 251, 283] := by decide +kernel
  rw [← test]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [h8, lo, hp, n4, n2]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private lemma cyclic_43 :
    ∃ (a b c d : ZMod 43 → ℝ),
      (∀ x, a x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x, c x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod 43, ∑ t : ZMod 43, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) = if k = 0 then 4 * (43 : ℝ) else 0 := by
  exact mask_certificate 43 5117392458156 5117392458156 3755977809018 7400404548414 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private lemma cyclic_59 :
    ∃ (a b c d : ZMod 59 → ℝ),
      (∀ x, a x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x, c x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod 59, ∑ t : ZMod 59, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) = if k = 0 then 4 * (59 : ℝ) else 0 := by
  exact mask_certificate 59 96317671461204944 480143436822459344 183697703563801552 392762692759827408 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private lemma cyclic_67 :
    ∃ (a b c d : ZMod 67 → ℝ),
      (∀ x, a x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x, c x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod 67, ∑ t : ZMod 67, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) = if k = 0 then 4 * (67 : ℝ) else 0 := by
  exact mask_certificate 67 61808106872519771730 7860292854920327566 114717466348671366736 7339548030373285052 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private lemma cyclic_107 :
    ∃ (a b c d : ZMod 107 → ℝ),
      (∀ x, a x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x, c x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod 107, ∑ t : ZMod 107, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) = if k = 0 then 4 * (107 : ℝ) else 0 := by
  exact mask_certificate 107 119248894060070021979558352815746 43010382768002748085945382766210 98959953259430309261912178198146 63299323570923647455729958815362 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private lemma cyclic_163 :
    ∃ (a b c d : ZMod 163 → ℝ),
      (∀ x, a x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x, c x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod 163, ∑ t : ZMod 163, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) = if k = 0 then 4 * (163 : ℝ) else 0 := by
  exact mask_certificate 163 1664259177461776699951958694591402940219036787638 6216067312173878904540994703258213788490468754946 10385147151030179519217636758261853422182935052370 3461422350741554151044530629799274536264528082016 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private lemma cyclic_251 :
    ∃ (a b c d : ZMod 251 → ℝ),
      (∀ x, a x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, b x ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ x, c x ∈ ({1, -1} : Finset ℝ)) ∧ (∀ x, d x ∈ ({1, -1} : Finset ℝ)) ∧
      ∀ k : ZMod 251, ∑ t : ZMod 251, (a t * a (t + k) + b t * b (t + k) +
          c t * c (t + k) + d t * d (t + k)) = if k = 0 then 4 * (251 : ℝ) else 0 := by
  exact mask_certificate 251 52965280794425670650295047753720539011539139336143150074536049197340753652 513636278905386120670303592511140215110739855352081860198522746139956938820 291364460382070376106578412880107332958551128026588478568122920587815726678 2844869184268789737870611245054648631008140836119737076387094450865481286060 (by decide +kernel)

/-- A cyclic certificate at length 179. Each nonzero shift must give 358 mismatches. -/
def H1 : Prop :=
  ∃ a b c d : ℕ,
    ((List.range 179).all fun k =>
      (((List.range 179).map fun i =>
        (if a.testBit i == a.testBit ((i + k) % 179) then 0 else 1) +
        (if b.testBit i == b.testBit ((i + k) % 179) then 0 else 1) +
        (if c.testBit i == c.testBit ((i + k) % 179) then 0 else 1) +
        (if d.testBit i == d.testBit ((i + k) % 179) then 0 else 1) : List ℕ).sum ==
          if k == 0 then 0 else 2 * 179)) = true

/-- A cyclic certificate at length 283, corresponding to the unbordered order 1132. -/
def H2 : Prop :=
  ∃ a b c d : ℕ,
    ((List.range 283).all fun k =>
      (((List.range 283).map fun i =>
        (if a.testBit i == a.testBit ((i + k) % 283) then 0 else 1) +
        (if b.testBit i == b.testBit ((i + k) % 283) then 0 else 1) +
        (if c.testBit i == c.testBit ((i + k) % 283) then 0 else 1) +
        (if d.testBit i == d.testBit ((i + k) % 283) then 0 else 1) : List ℕ).sum ==
          if k == 0 then 0 else 2 * 283)) = true

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h179 h283 p upper _ hp lo _ h4 h2 _ h8
  have mem := sieve upper hp lo h4 h2 h8
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cyclic_43
  · exact cyclic_59
  · exact cyclic_67
  · exact cyclic_107
  · exact cyclic_163
  · obtain ⟨a, b, c, d, hc⟩ := h179
    exact mask_certificate 179 a b c d hc
  · exact cyclic_251
  · obtain ⟨a, b, c, d, hc⟩ := h283
    exact mask_certificate 283 a b c d hc

end OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H1_R1_H1_R1
