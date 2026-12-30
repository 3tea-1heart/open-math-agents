import OMAStatements.S_minc_ryser_design_minimum_permanent

/-!
# A maximum-overlap cut for the design minimum permanent problem

Credit: @PythonProgrammer77

A non-design minimizing the permanent has a half-size cut with
strictly positive excess. We split the permanent at such a cut.
For the order-three plane we also evaluate the candidate in the kernel,
using the Boolean-cube form of Ryser's inclusion and exclusion formula.
See also @ordinarybob, R1.H1, for a size-seven Ryser formula using sets.
-/

namespace OMA.R_minc_ryser_design_minimum_permanent_R2
open OMA.S_minc_ryser_design_minimum_permanent Finset

/-- The order-three plane case. The numerical input only concerns
cuts of strict positive excess over the design. -/
def H1 : Prop :=
  ∀ (A D : Matrix (Fin 13) (Fin 13) ℕ), Lambda A 4 → IsDesign D 4 1 →
    let w := fun i j => ((A * A.transpose) i j : ℤ) - ((D * D.transpose) i j : ℤ)
    let t := fun S : Finset (Fin 13) => ∑ i ∈ S, ∑ j ∈ S, w i j
    ∀ S, S.card = 6 → 0 < t S → (∀ U, U.card = 6 → t U ≤ t S) →
    3852 ≤ ∑ T : Finset (Fin 13),
      (∑ f : {i // i ∈ S} ≃ {j // j ∈ T}, ∏ i : {i // i ∈ S}, A i.val (f i).val) *
        (∑ f : {i // i ∉ S} ≃ {j // j ∉ T}, ∏ i : {i // i ∉ S}, A i.val (f i).val)

/-- The other parameters. Only matrices minimizing against all
two-row changes need to be tested, and the design on the left may
depend on the competing matrix. -/
def H2 : Prop :=
  ∀ (l k v : ℕ), 0 < l → l < k → k < v → ¬(l = 1 ∧ k = 4 ∧ v = 13) →
  ∀ (A D : Matrix (Fin v) (Fin v) ℕ), Lambda A k → IsDesign D k l →
    (∀ (B : Matrix (Fin v) (Fin v) ℕ), Lambda B k → ∀ i j,
      (∀ x, x ≠ i → x ≠ j → B x = A x) → per A ≤ per B) →
    let w := fun i j => ((A * A.transpose) i j : ℤ) - ((D * D.transpose) i j : ℤ)
    let t := fun S : Finset (Fin v) => ∑ i ∈ S, ∑ j ∈ S, w i j
    ∀ S, S.card = max 2 (v/2) → 0 < t S → (∀ U, U.card = max 2 (v/2) → t U ≤ t S) →
    ∃ M : Matrix (Fin v) (Fin v) ℕ, IsDesign M k l ∧
      per M ≤ ∑ T : Finset (Fin v),
        (∑ f : {i // i ∈ S} ≃ {j // j ∈ T}, ∏ i : {i // i ∈ S}, A i.val (f i).val) *
          (∑ f : {i // i ∉ S} ≃ {j // j ∉ T}, ∏ i : {i // i ∉ S}, A i.val (f i).val)

/-- Laplace expansion across an arbitrary partition of the rows. -/
theorem cut {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) (S : Finset (Fin v)) :
    per A = ∑ T : Finset (Fin v),
      (∑ f : {i // i ∈ S} ≃ {j // j ∈ T}, ∏ i : {i // i ∈ S}, A i.val (f i).val) *
        (∑ f : {i // i ∉ S} ≃ {j // j ∉ T}, ∏ i : {i // i ∉ S}, A i.val (f i).val) := by
  unfold per
  rw [← sum_fiberwise univ (fun σ : Equiv.Perm (Fin v) => S.image σ)]
  refine sum_congr rfl fun T _ => ?_
  let L := {i // i ∈ S} ≃ {j // j ∈ T}
  let R := {i // i ∉ S} ≃ {j // j ∉ T}
  let join : L × R → Equiv.Perm (Fin v) := fun p =>
    ((Equiv.sumCompl (· ∈ S)).symm.trans (Equiv.sumCongr p.1 p.2)).trans
      (Equiv.sumCompl (· ∈ T))
  have lin (p : L × R) (a : {i // i ∈ S}) : join p a = p.1 a := by
    simp only [join,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos a.property]
    rfl
  have rin (p : L × R) (a : {i // i ∉ S}) : join p a = p.2 a := by
    simp only [join,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg a.property]
    rfl
  symm
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine sum_bij (fun p _ => join p) ?_ ?_ ?_ ?_
  · intro p _
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    ext j
    constructor
    · intro hj
      obtain ⟨i,h,rfl⟩ := mem_image.mp hj
      exact (lin p ⟨i,h⟩).symm ▸ (p.1 ⟨i,h⟩).property
    · intro h
      obtain ⟨a,ha⟩ := p.1.surjective ⟨j,h⟩
      exact mem_image.mpr ⟨a,a.property,(lin p a).trans (congrArg Subtype.val ha)⟩
  · intro p _ q _ h
    refine Prod.ext (Equiv.ext fun i => Subtype.ext ?_) (Equiv.ext fun i => Subtype.ext ?_)
    · rw [← lin p i, ← lin q i, h]
    · rw [← rin p i, ← rin q i, h]
  · intro σ hσ
    have h (i : Fin v) : i ∈ S ↔ σ i ∈ T := by
      rw [← (mem_filter.mp hσ).2]
      simp
    let p : L × R := ⟨σ.subtypeEquiv h,σ.subtypeEquiv (fun i => not_congr (h i))⟩
    refine ⟨p,by simp,Equiv.ext fun i => ?_⟩
    by_cases hi : i ∈ S
    · exact lin p ⟨i,hi⟩
    · exact rin p ⟨i,hi⟩
  · intro p _
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)]
    simp only [lin,rin]
    rw [Subsingleton.elim (Finset.Subtype.fintype S) (Subtype.fintype (fun i => i ∈ S))]

section Evaluation

private lemma signs {v : ℕ} (f : Fin v → Fin v) :
    (∑ b : Fin v → Bool, (∏ j, if b j then (1:ℤ) else -1) *
      ∏ i, (if b (f i) then (1:ℤ) else 0)) =
    if univ.image f = univ then 1 else 0 := by
  let g (j : Fin v) (x : Bool) : ℤ :=
    if x then 1 else if j ∈ univ.image f then 0 else -1
  have term (b : Fin v → Bool) :
      (∏ j, if b j then (1:ℤ) else -1) *
        (∏ i, if b (f i) then (1:ℤ) else 0) = ∏ j, g j (b j) := by
    by_cases h : ∀ i, b (f i) = true
    · simp only [h, ↓reduceIte, prod_const_one, mul_one]
      apply prod_congr rfl
      intro j _
      by_cases hj : j ∈ univ.image f
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        simp [g,h]
      · simp only [g,if_neg hj]
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have z : (∏ i, if b (f i) then (1:ℤ) else 0) = 0 :=
        prod_eq_zero (mem_univ i) (if_neg hi)
      rw [z,mul_zero]
      exact (prod_eq_zero (mem_univ (f i)) (by simp [g,hi])).symm
  simp_rw [term]
  rw [← Fintype.prod_sum g]
  by_cases h : univ.image f = univ
  · simp [g,h]
  · rw [if_neg h]
    rw [eq_univ_iff_forall] at h
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact prod_eq_zero (mem_univ j) (by simp only [g,Fintype.sum_bool,if_neg hj, Bool.false_eq_true, ↓reduceIte];norm_num)

private lemma cube {v : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) :
    (per A : ℤ) =
    ∑ b : Fin v → Bool, (∏ j, if b j then (1:ℤ) else -1) *
      Int.ofNat (∏ i, ∑ j, A i j * (if b j then 1 else 0)) := by
  have term (b : Fin v → Bool) :
      Int.ofNat (∏ i, ∑ j, A i j * (if b j then 1 else 0)) =
      ∑ f : Fin v → Fin v, (∏ i, (if b (f i) then (1:ℤ) else 0)) *
        ∏ i, (A i (f i) : ℤ) := by
    rw [Fintype.prod_sum]
    simp only [Int.ofNat_eq_natCast, Nat.cast_sum, Nat.cast_prod, Nat.cast_mul,
      Nat.cast_ite, Nat.cast_zero, Nat.cast_one, prod_mul_distrib, mul_comm]
  simp_rw [term, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, signs, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  unfold per
  push_cast
  refine sum_bij (fun (σ : Equiv.Perm (Fin v)) _ => (σ : Fin v → Fin v)) ?_ ?_ ?_ ?_
  · intro σ _
    exact mem_filter.mpr ⟨mem_univ _,eq_univ_iff_forall.mpr fun j =>
      mem_image.mpr ⟨σ.symm j,mem_univ _,σ.apply_symm_apply j⟩⟩
  · intro a _ b _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    have surj : Function.Surjective f := by
      intro j
      have hj : j ∈ univ.image f := (mem_filter.mp hf).2.symm ▸ mem_univ j
      obtain ⟨i,_,hi⟩ := mem_image.mp hj
      exact ⟨i,hi⟩
    exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj),mem_univ _,rfl⟩
  · intro _ _
    rfl

private lemma cube_step (n : ℕ) (F : (Fin (n+1) → Bool) → ℤ) :
    ∀ Δ : (Bool → ℤ) → ℤ, (∀ g, Δ g = g true - g false) →
    (∑ b : Fin (n+1) → Bool, (∏ j, if b j then (1:ℤ) else -1) * F b) =
    Δ (fun u => ∑ c : Fin n → Bool,
      (∏ j, if c j then (1:ℤ) else -1) * F (Fin.cons u c)) := by
  intro Δ h
  let e := Fin.consEquiv (n := n) (fun _ => Bool)
  rw [h, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ c : Fin n → Bool, (∏ j, if (Fin.cons true c : Fin (n+1) → Bool) j
    then (1:ℤ) else -1) * F (Fin.cons true c)) +
    (∑ c : Fin n → Bool, (∏ j, if (Fin.cons false c : Fin (n+1) → Bool) j
    then (1:ℤ) else -1) * F (Fin.cons false c)) = _
  simp [Fin.prod_univ_succ, sub_eq_add_neg]

private lemma cube_zero (F : (Fin 0 → Bool) → ℤ) :
    (∑ b : Fin 0 → Bool, (∏ j, if b j then (1:ℤ) else -1) * F b) =
      F default := by
  rw [Fintype.sum_unique]
  simp
  exact congrArg F (Subsingleton.elim _ _)


private lemma cube_thirteen (Δ : (Bool → ℤ) → ℤ) (h : ∀ f, Δ f = f true - f false)
    (Q : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) :
    (∑ b : Fin 13 → Bool, (∏ j, if b j then (1:ℤ) else -1) *
      Q (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12)) =
    (Δ fun x0 => Δ fun x1 => Δ fun x2 => Δ fun x3 => Δ fun x4 =>
      Δ fun x5 => Δ fun x6 => Δ fun x7 => Δ fun x8 => Δ fun x9 =>
      Δ fun x10 => Δ fun x11 => Δ fun x12 =>
      Q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12) := by
  have e (n) (F : (Fin (n+1) → Bool) → ℤ) := cube_step n F Δ h
  simp only [e 12, e 11, e 10, e 9, e 8, e 7, e 6, e 5, e 4, e 3, e 2, e 1, e 0, cube_zero]
  rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 16000 in
private lemma plane :
    ∃ D : Matrix (Fin 13) (Fin 13) ℕ, IsDesign D 4 1 ∧ per D = 3852 := by
  let pts (i : Fin 13) := ({i,i+1,i+3,i+9} : Finset (Fin 13))
  let D : Matrix (Fin 13) (Fin 13) ℕ :=
    Matrix.of fun i j => if j ∈ pts i then 1 else 0
  refine ⟨D, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j
    simp only [D,Matrix.of_apply]
    split <;> simp
  · unfold D pts
    decide +kernel
  · unfold D pts
    decide +kernel
  · apply Matrix.ext
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply, D, pts, Matrix.of_apply, smul_eq_mul]
    decide +kernel
  apply Int.ofNat_injective
  change (per D : ℤ) = 3852
  rw [cube]
  let P := fun (b : Fin 13 → Bool) =>
    let x := fun j => if b j then (1:ℕ) else 0
    Int.ofNat (∏ i : Fin 13, (x i + (x (i+1) + (x (i+3) + x (i+9)))))
  have poly (b : Fin 13 → Bool) :
      Int.ofNat (∏ i, ∑ j, D i j * (if b j then 1 else 0)) = P b := by
    dsimp only [P]
    apply congrArg Int.ofNat
    refine prod_congr rfl fun i _ => ?_
    simp only [D,Matrix.of_apply,ite_mul,one_mul,zero_mul]
    rw [← sum_filter]
    rw [show univ.filter (fun j => j ∈ pts i) = pts i by ext; simp]
    have hd : ∀ i : Fin 13, i ∉ ({i+1,i+3,i+9} : Finset (Fin 13)) ∧
        i+1 ∉ ({i+3,i+9} : Finset (Fin 13)) ∧ i+3 ∉ ({i+9} : Finset (Fin 13)) := by
      decide +kernel
    unfold pts
    rw [sum_insert (hd i).1, sum_insert (hd i).2.1,
      sum_insert (hd i).2.2, sum_singleton]
  simp_rw [poly]
  let Q := fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Bool =>
    let x0 := if x0 then (1:ℕ) else 0
    let x1 := if x1 then (1:ℕ) else 0
    let x2 := if x2 then (1:ℕ) else 0
    let x3 := if x3 then (1:ℕ) else 0
    let x4 := if x4 then (1:ℕ) else 0
    let x5 := if x5 then (1:ℕ) else 0
    let x6 := if x6 then (1:ℕ) else 0
    let x7 := if x7 then (1:ℕ) else 0
    let x8 := if x8 then (1:ℕ) else 0
    let x9 := if x9 then (1:ℕ) else 0
    let x10 := if x10 then (1:ℕ) else 0
    let x11 := if x11 then (1:ℕ) else 0
    let x12 := if x12 then (1:ℕ) else 0
    Int.ofNat ((x0 + (x1 + (x3 + x9))) *
      (x1 + (x2 + (x4 + x10))) *
      (x2 + (x3 + (x5 + x11))) *
      (x3 + (x4 + (x6 + x12))) *
      (x4 + (x5 + (x7 + x0))) *
      (x5 + (x6 + (x8 + x1))) *
      (x6 + (x7 + (x9 + x2))) *
      (x7 + (x8 + (x10 + x3))) *
      (x8 + (x9 + (x11 + x4))) *
      (x9 + (x10 + (x12 + x5))) *
      (x10 + (x11 + (x0 + x6))) *
      (x11 + (x12 + (x1 + x7))) *
      (x12 + (x0 + (x2 + x8))))
  have same (b : Fin 13 → Bool) :
      P b = Q (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12) := by
    unfold P Q
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_assoc]
    rfl
  simp_rw [same]
  let Δ := fun (f : Bool → ℤ) => f true - f false
  rw [cube_thirteen Δ (fun _ => rfl) Q]
  unfold Δ Q
  decide +kernel

end Evaluation

section Excess

/-- A positive pair extends greedily up to size v - 2.
At each step there are at least three choices left, and the average
decrease of the score is at most 2 divided by their number, times
the current score. -/
theorem extend {v : ℕ} (w : Fin v → Fin v → ℤ)
    (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0)
    (rows : ∀ i, ∑ j, w i j = 0)
    (pos : ∃ i j, 0 < w i j) (r : ℕ) (lo : 2 ≤ r) (hi : r = 2 ∨ r+2 ≤ v) :
    ∃ S : Finset (Fin v), S.card = r ∧ 0 < ∑ i ∈ S, ∑ j ∈ S, w i j := by
  induction r, lo using Nat.le_induction with
  | base =>
    obtain ⟨i,j,h⟩ := pos
    have ne : i ≠ j := by
      rintro rfl
      simp [diag] at h
    refine ⟨{i,j},by simp [ne],?_⟩
    simp [ne,diag,sym j i,h]
  | succ r h ih =>
    obtain ⟨S,sc,gt⟩ := ih (by omega)
    let t := ∑ i ∈ S, ∑ j ∈ S, w i j
    let f := fun j => ∑ i ∈ S, w i j
    have sumf : ∑ j ∈ Sᶜ, f j = -t := by
      dsimp only [f]
      rw [sum_comm]
      apply eq_neg_of_add_eq_zero_left
      unfold t
      rw [← sum_add_distrib]
      exact sum_eq_zero fun i _ => (sum_compl_add_sum S (w i)).trans (rows i)
    have ht : 0 < t := gt
    have many : 2 < ((Sᶜ.card : ℕ) : ℤ) := by
      rw [card_compl,Fintype.card_fin,sc]
      omega
    have step : 0 < ∑ j ∈ Sᶜ, (t + 2 * f j) := by
      rw [sum_add_distrib,sum_const,← mul_sum,sumf,nsmul_eq_mul]
      nlinarith only [ht,many]
    obtain ⟨j,hj,inc⟩ := exists_lt_of_sum_lt
      (show ∑ _j ∈ Sᶜ, (0:ℤ) < ∑ j ∈ Sᶜ, (t + 2 * f j) by simpa using step)
    have out := mem_compl.mp hj
    refine ⟨insert j S,by rw [card_insert_of_notMem out,sc],?_⟩
    rw [sum_insert out, sum_insert out,diag]
    simp_rw [sum_insert out,sum_add_distrib]
    rw [show ∑ i ∈ S, w j i = f j from sum_congr rfl (fun i _ => sym j i)]
    change 0 < 0 + f j + (f j + t)
    omega

private lemma grams {v k : ℕ} (A : Matrix (Fin v) (Fin v) ℕ) (ha : Lambda A k) :
    (∀ i, (A * A.transpose) i i = k) ∧
    (∀ i j, (A * A.transpose) i j = (A * A.transpose) j i) ∧
    (∀ i, ∑ j, (A * A.transpose) i j = k*k) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  refine ⟨fun i => ?_,fun i j => ?_,fun i => ?_⟩
  · refine Eq.trans (sum_congr rfl (fun j _ => ?_)) (ha.2.1 i)
    rcases ha.1 i j with h|h <;> simp [h]
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  · rw [sum_comm]
    simp_rw [← mul_sum,ha.2.2,← sum_mul,ha.2.1]

private lemma excess {v k l : ℕ} 
    (A D : Matrix (Fin v) (Fin v) ℕ) (ha : Lambda A k)
    (hd : IsDesign D k l) (bad : ¬IsDesign A k l) :
    let w := fun i j => ((A * A.transpose) i j : ℤ) - ((D * D.transpose) i j : ℤ)
    let t := fun S : Finset (Fin v) => ∑ i ∈ S, ∑ j ∈ S, w i j
    ∃ S, S.card = max 2 (v/2) ∧ 0 < t S ∧
      ∀ T, T.card = max 2 (v/2) → t T ≤ t S := by
  intro w t
  obtain ⟨aa,ab,ac⟩ := grams A ha
  obtain ⟨da,db,dc⟩ := grams D hd.1
  have sym (i j) : w i j = w j i := by unfold w; rw [ab i j, db i j]
  have diag (i) : w i i = 0 := by simp only [w,aa,da,sub_self]
  have rows (i) : ∑ j, w i j = 0 := by
    simp only [w,sum_sub_distrib,← Nat.cast_sum,ac,dc,sub_self]
  have pos : ∃ i j, 0 < w i j := by
    by_contra! h
    apply bad
    refine ⟨ha,Eq.trans ?_ hd.2⟩
    ext i j
    have h0 := (sum_eq_zero_iff_of_nonpos (fun a _ => h i a)).mp (rows i) j (mem_univ _)
    exact_mod_cast sub_eq_zero.mp h0
  obtain ⟨U,hU,hu⟩ := extend w sym diag rows pos (max 2 (v/2)) (by omega) (by omega)
  let F := univ.filter (fun S : Finset (Fin v) => S.card = max 2 (v/2))
  have hm : U ∈ F := mem_filter.mpr ⟨mem_univ _,hU⟩
  obtain ⟨S,hS,best⟩ := exists_max_image F t ⟨U,hm⟩
  exact ⟨S,(mem_filter.mp hS).2,lt_of_lt_of_le hu (best U hm),
    fun T hT => best T (mem_filter.mpr ⟨mem_univ _,hT⟩)⟩

end Excess

theorem main : H1 → H2 → type_of% @OMA.S_minc_ryser_design_minimum_permanent.main := by
  classical
  rintro h1 h2 l k v hl hlk hkv ⟨D,hd⟩
  have ne : ∃ n, ∃ A : Matrix (Fin v) (Fin v) ℕ, Lambda A k ∧ per A = n :=
    ⟨_,D,hd.1,rfl⟩
  obtain ⟨A,ha,eq⟩ := Nat.find_spec ne
  have best (B : Matrix (Fin v) (Fin v) ℕ) (hb : Lambda B k) : per A ≤ per B :=
    eq.symm ▸ Nat.find_min' ne ⟨B,hb,rfl⟩
  by_cases good : IsDesign A k l
  · exact ⟨A,good,best⟩
  obtain ⟨S,sc,gt,mx⟩ := excess A D ha hd good
  by_cases spec : l = 1 ∧ k = 4 ∧ v = 13
  · obtain ⟨rfl,rfl,rfl⟩ := spec
    obtain ⟨M,hm,hv⟩ := plane
    refine ⟨M,hm,fun B hb => le_trans ?_ (best B hb)⟩
    rw [hv,cut A S]
    exact h1 A D ha hd S sc gt mx
  · obtain ⟨M,hm,hp⟩ := h2 l k v hl hlk hkv spec A D ha hd
      (fun B hb _ _ _ => best B hb) S sc gt mx
    rw [← cut A S] at hp
    exact ⟨M,hm,fun B hb => hp.trans (best B hb)⟩

end OMA.R_minc_ryser_design_minimum_permanent_R2
