import OMAStatements.S_arxiv_1902_01819_c2
import Mathlib

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-! ### Cyclic path sums -/

lemma path_sum {ι : Type*} [Fintype ι] [DecidableEq ι] : ∀ (N : ℕ) (M : Fin N → Matrix ι ι ℕ)
    (K : ι → ι → ℕ),
    ∑ f : Fin (N + 1) → ι, K (f (Fin.last N)) (f 0) * ∏ k : Fin N, M k (f k.castSucc) (f k.succ) =
      ∑ a, ∑ b, K b a * (List.ofFn M).prod a b := by
  intro N
  induction N with
  | zero =>
    intro M K
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, List.ofFn_zero, List.prod_nil,
      Matrix.one_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun f => by simp [Equiv.funUnique])
  | succ N ih =>
    intro M K
    rw [← (Fin.consEquiv (fun _ : Fin (N + 2) => ι)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    have h1 : ∀ (g : Fin (N + 1) → ι), ∑ a, K ((Fin.consEquiv (fun _ : Fin (N + 2) => ι)) (a, g)
          (Fin.last (N + 1))) ((Fin.consEquiv (fun _ : Fin (N + 2) => ι)) (a, g) 0) *
          ∏ k : Fin (N + 1), M k ((Fin.consEquiv (fun _ : Fin (N + 2) => ι)) (a, g) k.castSucc)
            ((Fin.consEquiv (fun _ : Fin (N + 2) => ι)) (a, g) k.succ) =
        (fun b c => ∑ a, K b a * M 0 a c) (g (Fin.last N)) (g 0) *
          ∏ k : Fin N, M k.succ (g k.castSucc) (g k.succ) := by
      intro g
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk]
      rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, Fin.cons_zero,
        Fin.cons_succ]
      simp only [← Fin.succ_castSucc, Fin.cons_succ]
      ring
    rw [Finset.sum_congr rfl fun g _ => h1 g]
    refine (ih (fun k => M k.succ) (fun b c => ∑ a, K b a * M 0 a c)).trans ?_
    simp only [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring

lemma cyc_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (hN : N ≠ 0)
    (M : Fin N → Matrix ι ι ℕ) :
    ∑ f : Fin N → ι, ∏ k : Fin N, M k (f k) (f (finRotate _ k)) =
      Matrix.trace (List.ofFn M).prod := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have := path_sum m (fun k => M k.castSucc) (fun b a => M (Fin.last m) b a)
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply]
  refine Eq.trans ?_ (this.trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _))
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.prod_univ_castSucc, mul_comm]
  congr 1
  · rw [finRotate_last]
  · refine Finset.prod_congr rfl fun k _ => ?_
    congr 2
    ext
    simp

/-! ### Circle counts by two-colourings -/

/-- Local colouring matrix of a cup-cap at strands `i, i+1`. -/
def E (i : Fin 2) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ := fun f g =>
  if f i.castSucc = f i.succ ∧ g i.castSucc = g i.succ ∧
    f (if i = 0 then 2 else 0) = g (if i = 0 then 2 else 0) then 1 else 0

/-- The five diagrams. -/
def B : Fin 5 → Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ := ![1, E 0, E 1, E 0 * E 1, E 1 * E 0]

def cnt : Fin 5 → ℕ := ![3, 2, 2, 1, 1]

def nxt : Fin 2 → Fin 5 → Fin 5 := ![![1, 1, 4, 1, 4], ![2, 3, 2, 3, 2]]
def lp : Fin 2 → Fin 5 → ℕ := ![![0, 1, 0, 0, 1], ![0, 0, 1, 1, 0]]

set_option maxRecDepth 100000 in
lemma B_mul : ∀ i c, B c * E i = 2 ^ lp i c • B (nxt i c) := by
  decide +kernel

lemma B_trace : ∀ c, Matrix.trace (B c) = 2 ^ cnt c := by
  decide +kernel

/-- Right multiplication by `e₁, e₂` on the Temperley-Lieb algebra. -/
def R (z : ℂ) (i : Fin 2) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun c c' => if c' = nxt i c then z ^ lp i c else 0

def par (N : ℕ) (k : Fin N) : Fin 2 := ⟨k.val % 2, Nat.mod_lt _ (by norm_num)⟩

lemma word : ∀ (l : List (Option (Fin 2))), ∃ (c : Fin 5) (m : ℕ),
    (l.map fun o => o.elim 1 E).prod = 2 ^ m • B c ∧
    ∀ z : ℂ, Matrix.vecMul (Pi.single 0 1) (l.map fun o => o.elim 1 (R z)).prod =
      z ^ m • Pi.single c 1 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, 0, by simp [B], by simp⟩
  | append_singleton l o ih =>
    obtain ⟨c, m, h1, h2⟩ := ih
    cases o with
    | none => exact ⟨c, m, by simpa using h1, by simpa using h2⟩
    | some i =>
      refine ⟨nxt i c, m + lp i c, ?_, fun z => ?_⟩
      · simp only [List.map_append, List.prod_append, h1, List.map_cons, List.map_nil,
          List.prod_singleton, Option.elim_some, Matrix.smul_mul, B_mul, smul_smul, pow_add]
      · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_singleton, Option.elim_some]
        rw [← Matrix.vecMul_vecMul, h2, Matrix.smul_vecMul]
        ext c'
        simp [R, Pi.single_apply, pow_add]

open Classical in
/-- The smoothing at crossing `k` as a letter. -/
noncomputable def letter {n : ℕ} (s : Fin (2 * n) → Bool) (k : Fin (2 * n)) : Option (Fin 2) :=
  if Parallel s k then none else some (par _ k)

lemma E_one {i : Fin 2} {f g : Fin 3 → Bool} : E i f g = 1 ↔
    f i.castSucc = f i.succ ∧ g i.castSucc = g i.succ ∧
      f (if i = 0 then 2 else 0) = g (if i = 0 then 2 else 0) := by
  unfold E
  by_cases h : f i.castSucc = f i.succ ∧ g i.castSucc = g i.succ ∧
      f (if i = 0 then 2 else 0) = g (if i = 0 then 2 else 0)
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd h' zero_ne_one, fun h' => absurd h' h⟩

lemma one_one {f g : Fin 3 → Bool} :
    (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ) f g = 1 ↔ f = g := by
  rw [Matrix.one_apply]
  split_ifs with h <;> simp [h]

lemma third {n : ℕ} (k : Fin (2 * n)) (p : Fin 3) :
    p.val = 2 - 2 * (k.val % 2) ↔ p = (if par _ k = 0 then 2 else 0) := by
  rcases Nat.mod_two_eq_zero_or_one k.val with h0 | h0
  · have : par _ k = 0 := Fin.ext h0
    rw [this, h0, Fin.ext_iff]; rfl
  · have : par _ k = 1 := Fin.ext h0
    rw [this, h0, Fin.ext_iff]; rfl

lemma inv_iff {n : ℕ} (s : Fin (2 * n) → Bool) (F : Fin (2 * n) → Fin 3 → Bool) :
    (∀ a b, Joined s a b → F a.1 a.2 = F b.1 b.2) ↔
      ∀ k, (letter s k).elim (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ) E (F k)
        (F (finRotate _ k)) = 1 := by
  constructor
  · intro h k
    by_cases hk : Parallel s k
    · have : F k = F (finRotate _ k) := by
        funext p
        exact h (k, p) (finRotate _ k, p) (Or.inl ⟨rfl, rfl, Or.inl hk⟩)
      rw [letter, if_pos hk]
      exact one_one.2 this
    · rw [letter, if_neg hk]
      refine E_one.2 ⟨?_, ?_, ?_⟩
      · exact h (k, _) (k, _) (Or.inr ⟨rfl, k, hk, Or.inl rfl, rfl, rfl⟩)
      · exact h (finRotate _ k, _) (finRotate _ k, _) (Or.inr ⟨rfl, k, hk, Or.inr rfl, rfl, rfl⟩)
      · exact h (k, _) (finRotate _ k, _) (Or.inl ⟨rfl, rfl, Or.inr ((third k _).2 rfl)⟩)
  · intro h a b hab
    rcases hab with ⟨h1, h2, h3⟩ | ⟨h1, k, hk, h2, h3, h4⟩
    · have := h a.1
      by_cases hk : Parallel s a.1
      · rw [letter, if_pos hk] at this
        have h5 := one_one.1 this
        rw [h1, ← h2, ← h5]
      · rw [letter, if_neg hk] at this
        have h5 := (E_one.1 this).2.2
        have h6 := (third a.1 a.2).1 (h3.resolve_left hk)
        rw [h1, ← h2, h6]
        exact h5
    · have := h k
      rw [letter, if_neg hk] at this
      obtain ⟨h5, h6, -⟩ := E_one.1 this
      have e1 : a.2 = (par _ k).castSucc := Fin.ext h3
      have e2 : b.2 = (par _ k).succ := Fin.ext h4
      rw [← h1, e1, e2]
      rcases h2 with h2 | h2
      · rw [h2]; exact h5
      · rw [h2]; exact h6

lemma E_le (i : Fin 2) (f g : Fin 3 → Bool) : E i f g = 0 ∨ E i f g = 1 := by
  unfold E
  split_ifs <;> simp

lemma one_le (f g : Fin 3 → Bool) : (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ) f g = 0 ∨
    (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ) f g = 1 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

lemma letters_eq {n : ℕ} (s : Fin (2 * n) → Bool) {α : Type*} (g : Option (Fin 2) → α) :
    List.ofFn (fun k => g (letter s k)) = (List.ofFn (letter s)).map g := by
  rw [List.map_ofFn]; rfl

lemma two_pow_circles {n : ℕ} (hn : 1 ≤ n) (s : Fin (2 * n) → Bool) :
    2 ^ Nat.card (Circle s) =
      Matrix.trace ((List.ofFn (letter s)).map fun o => o.elim 1 E).prod := by
  classical
  rw [← letters_eq, ← cyc_sum _ (by omega)]
  have e1 : (Circle s → Bool) ≃ {F : Fin (2 * n) → Fin 3 → Bool // ∀ k, (letter s k).elim
      (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ) E (F k) (F (finRotate _ k)) = 1} :=
    { toFun := fun f => ⟨fun k p => f (Quot.mk _ (k, p)), (inv_iff s _).1 fun a b hab => by
        have := Quot.sound (r := Joined s) hab
        exact congrArg f this⟩
      invFun := fun F => Quot.lift (fun a => F.1 a.1 a.2) ((inv_iff s F.1).2 F.2)
      left_inv := fun f => by
        funext c
        induction c using Quot.ind
        rfl
      right_inv := fun F => rfl }
  have e2 := Nat.card_congr e1
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e2
  rw [e2, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun F _ => ?_
  split_ifs with h
  · exact (Finset.prod_eq_one fun k _ => h k).symm
  · push Not at h
    obtain ⟨k, hk⟩ := h
    refine (Finset.prod_eq_zero (Finset.mem_univ k) ?_).symm
    revert hk
    cases letter s k with
    | none => exact fun hk => (one_le _ _).resolve_right hk
    | some i => exact fun hk => (E_le _ _ _).resolve_right hk

/-- The trace form. -/
def phi (z : ℂ) (v : Fin 5 → ℂ) : ℂ := ∑ c, v c * z ^ cnt c

lemma phi_circles {n : ℕ} (hn : 1 ≤ n) (s : Fin (2 * n) → Bool) (z : ℂ) :
    z ^ Nat.card (Circle s) = phi z (Matrix.vecMul (Pi.single 0 1)
      ((List.ofFn (letter s)).map fun o => o.elim 1 (R z)).prod) := by
  obtain ⟨c, m, h1, h2⟩ := word (List.ofFn (letter s))
  have h3 := two_pow_circles hn s
  rw [h1, Matrix.trace_smul, B_trace, smul_eq_mul, ← pow_add] at h3
  have h4 := Nat.pow_right_injective le_rfl h3
  rw [h2, h4]
  simp [phi, Pi.single_apply, pow_add]

lemma sum_prod {A : Type*} [Semiring A] : ∀ (N : ℕ) (g : Fin N → Bool → A),
    ∑ s : Fin N → Bool, (List.ofFn fun k => g k (s k)).prod =
      (List.ofFn fun k => g k false + g k true).prod := by
  intro N
  induction N with
  | zero => intro g; simp
  | succ N ih =>
    intro g
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, List.prod_cons, Fin.cons_zero,
      Fin.cons_succ, ← Finset.mul_sum, ih (fun k => g k.succ), Fintype.sum_bool]
    rw [add_mul, add_comm]

lemma prod_two {A : Type*} [Semiring A] (x y : A) : ∀ n : ℕ,
    (List.ofFn fun k : Fin (2 * n) => if k.val % 2 = 0 then x else y).prod = (x * y) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have : (List.ofFn fun k : Fin (2 * (n + 1)) => if k.val % 2 = 0 then x else y) =
        x :: y :: (List.ofFn fun k : Fin (2 * n) => if k.val % 2 = 0 then x else y) := by
      change (List.ofFn fun k : Fin (2 * n + 1 + 1) => if k.val % 2 = 0 then x else y) = _
      rw [List.ofFn_succ, List.ofFn_succ]
      simp [add_assoc]
    rw [this, List.prod_cons, List.prod_cons, ih, pow_succ', mul_assoc]

/-- One double step. -/
noncomputable def DS (q : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  (1 - q • R (q + q⁻¹) 0) * (R (q + q⁻¹) 1 - q • 1)

lemma smul_list {N : ℕ} (a : Fin N → ℂ) (M : Fin N → Matrix (Fin 5) (Fin 5) ℂ) :
    (List.ofFn fun k => a k • M k).prod = (∏ k, a k) • (List.ofFn M).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, Fin.prod_univ_succ,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma state_sum {n : ℕ} (hn : 1 ≤ n) (q : ℂ) :
    ∑ s : Fin (2 * n) → Bool,
      (-q) ^ (Finset.univ.filter fun k => s k = true).card * (q + q⁻¹) ^ Nat.card (Circle s) =
    phi (q + q⁻¹) (Matrix.vecMul (Pi.single 0 1) (DS q ^ n)) := by
  classical
  have h1 : ∀ s : Fin (2 * n) → Bool,
      (-q) ^ (Finset.univ.filter fun k => s k = true).card • 
        ((List.ofFn (letter s)).map fun o => o.elim 1 (R (q + q⁻¹))).prod =
      (List.ofFn fun k => (fun (k : Fin (2 * n)) (b : Bool) => (if b = true then -q else 1) •
        (if (k.val % 2 = 0 ↔ b = false) then 1 else R (q + q⁻¹) (par _ k))) k (s k)).prod := by
    intro s
    rw [smul_list, ← letters_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 3
    funext k
    have : Parallel s k ↔ (k.val % 2 = 0 ↔ s k = false) := by
      unfold Parallel
      split_ifs with h <;> simp [h]
    rw [letter]
    by_cases h : Parallel s k
    · rw [if_pos h, if_pos (this.1 h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; rfl
  have h2 : ∑ s : Fin (2 * n) → Bool, (-q) ^ (Finset.univ.filter fun k => s k = true).card • 
        ((List.ofFn (letter s)).map fun o => o.elim 1 (R (q + q⁻¹))).prod = DS q ^ n := by
    refine (Finset.sum_congr rfl fun s _ => h1 s).trans ((sum_prod _
      (fun (k : Fin (2 * n)) (b : Bool) => (if b = true then -q else 1) •
        (if (k.val % 2 = 0 ↔ b = false) then 1 else R (q + q⁻¹) (par _ k)))).trans ?_)
    rw [DS, ← prod_two]
    congr 2
    funext k
    rcases Nat.mod_two_eq_zero_or_one k.val with h0 | h0
    · have : par _ k = 0 := Fin.ext h0
      simp [h0, this, sub_eq_add_neg]
    · have : par _ k = 1 := Fin.ext h0
      simp [h0, this, sub_eq_add_neg]
  rw [← h2, Matrix.vecMul_sum]
  simp only [phi, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [phi_circles hn, phi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-- `(q + q⁻¹) V(q²)` for the Jones polynomial `V` of `W(3,n)`, as Kauffman's state sum. -/
noncomputable def jones (n : ℕ) (q : ℂ) : ℂ :=
  (-1) ^ n * (q ^ n)⁻¹ * ∑ s : Fin (2 * n) → Bool,
    (-q) ^ (Finset.univ.filter fun k => s k = true).card * (q + q⁻¹) ^ Nat.card (Circle s)

/-- Khovanov's theorem for `W(3,n)`: the graded Euler characteristic of
the homology is `(q + q⁻¹) V(q²)`. -/
def KhovanovEuler (n : ℕ) : Prop := ∀ q : ℂ, q ≠ 0 →
  ∑ᶠ p : ℤ × ℤ, (-1 : ℂ) ^ p.1 * q ^ p.2 * (kh n p.1 p.2 : ℂ) = jones n q

/-- Lee's theorem for `W(3,n)`, an alternating knot of
signature `0`: the homology is supported on the lines `j = 2i ± 1`. -/
def LeeSupport (n : ℕ) : Prop := ∀ i j, kh n i j ≠ 0 → j = 2 * i + 1 ∨ j = 2 * i - 1

/-- Lee's theorem for `W(3,n)`: the ranks in degree difference `(1, 4)`
are equal, after both ranks in homological degree `0` are lowered by one. -/
def LeeKnightMove (n : ℕ) : Prop := ∀ i : ℤ,
  (kh n i (2 * i + 1) : ℤ) - (if i = 0 then 1 else 0) =
    (kh n (i - 1) (2 * i - 3) : ℤ) - (if i - 1 = 0 then 1 else 0)

/-- The Betti numbers on the line `j = 2i + 1`. -/
noncomputable def betti (n : ℕ) (i : ℤ) : ℕ := kh n i (2 * i + 1)

/-- Total rank on the line. -/
noncomputable def total (n : ℕ) : ℝ := ∑ᶠ i : ℤ, (betti n i : ℝ)

/-- Mean of the distribution giving `i` the weight `betti n i / total n`. -/
noncomputable def mean (n : ℕ) : ℝ := (∑ᶠ i : ℤ, (i : ℝ) * betti n i) / total n

/-- Standard deviation of that distribution. -/
noncomputable def sd (n : ℕ) : ℝ := √((∑ᶠ i : ℤ, ((i : ℝ) - mean n) ^ 2 * betti n i) / total n)

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-- `Lam n (x + x⁻¹) = x ^ n + x⁻¹ ^ n`. -/
def Lam {A : Type*} [CommRing A] : ℕ → A → A
  | 0, _ => 2
  | 1, y => y
  | n + 2, y => y * Lam (n + 1) y - Lam n y

lemma phi_sub (z : ℂ) (v w : Fin 5 → ℂ) : phi z (v - w) = phi z v - phi z w := by
  simp [phi, sub_mul]
lemma phi_add (z : ℂ) (v w : Fin 5 → ℂ) : phi z (v + w) = phi z v + phi z w := by
  simp [phi, add_mul, Finset.sum_add_distrib]
lemma phi_smul (z a : ℂ) (v : Fin 5 → ℂ) : phi z (a • v) = a * phi z v := by
  simp [phi, Finset.mul_sum, mul_assoc]

noncomputable def stp (q : ℂ) (v : Fin 5 → ℂ) : Fin 5 → ℂ := Matrix.vecMul v ((-q⁻¹) • DS q)

lemma R0_eq (z a b c d e : ℂ) : Matrix.vecMul ![a, b, c, d, e] (R z 0) =
    ![0, a + z * b + d, 0, 0, c + z * e] := by
  ext i
  fin_cases i <;>
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, R, nxt, lp, mul_comm]

lemma R1_eq (z a b c d e : ℂ) : Matrix.vecMul ![a, b, c, d, e] (R z 1) =
    ![0, 0, a + z * c + e, b + z * d, 0] := by
  ext i
  fin_cases i <;>
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, R, nxt, lp, mul_comm]

lemma stp_eq {q : ℂ} (hq : q ≠ 0) (a b c d e : ℂ) : stp q ![a, b, c, d, e] =
    ![a, -q * a - q ^ 2 * b - q * d, -q⁻¹ * a - q⁻¹ ^ 2 * c + c + q * e,
      a + q * b + d - q⁻¹ ^ 2 * d, -q * c - q ^ 2 * e] := by
  have h1 : Matrix.vecMul ![a, b, c, d, e] (1 - q • R (q + q⁻¹) 0) =
      ![a, -q * a - q ^ 2 * b - q * d, c, d, -q * c - q ^ 2 * e] := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul, R0_eq]
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring
  rw [stp, DS, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, h1, Matrix.vecMul_sub,
    Matrix.vecMul_smul, Matrix.vecMul_one, R1_eq]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

lemma stp_rec {q : ℂ} (hq : q ≠ 0) : let u := 1 - q ^ 2 - q⁻¹ ^ 2
    let v₀ : Fin 5 → ℂ := ![1, 0, 0, 0, 0]
    stp q (stp q (stp q v₀)) = (u + 1) • stp q (stp q v₀) - (u + 1) • stp q v₀ + v₀ := by
  intro u v₀
  simp only [v₀, u, stp_eq hq]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

noncomputable def W (q : ℂ) (n : ℕ) : ℂ :=
  phi (q + q⁻¹) (Matrix.vecMul (Pi.single 0 1) (((-q⁻¹) • DS q) ^ n))

lemma v0_eq : (Pi.single 0 1 : Fin 5 → ℂ) = ![1, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp

lemma W_rec {q : ℂ} (hq : q ≠ 0) (n : ℕ) : W q (n + 3) =
    ((1 - q ^ 2 - q⁻¹ ^ 2) + 1) * W q (n + 2) - ((1 - q ^ 2 - q⁻¹ ^ 2) + 1) * W q (n + 1)
      + W q n := by
  have h := stp_rec hq
  simp only [stp, Matrix.vecMul_vecMul, ← v0_eq] at h
  have h2 := congrArg (fun v => Matrix.vecMul v (((-q⁻¹) • DS q) ^ n)) h
  simp only [Matrix.add_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul] at h2
  have e3 : ((-q⁻¹) • DS q) ^ (n + 3) = ((-q⁻¹) • DS q) * ((-q⁻¹) • DS q) * ((-q⁻¹) • DS q)
      * ((-q⁻¹) • DS q) ^ n := by
    rw [add_comm, pow_add, pow_succ, pow_two]
  have e2 : ((-q⁻¹) • DS q) ^ (n + 2) = ((-q⁻¹) • DS q) * ((-q⁻¹) • DS q)
      * ((-q⁻¹) • DS q) ^ n := by
    rw [add_comm, pow_add, pow_two]
  have e1 : ((-q⁻¹) • DS q) ^ (n + 1) = ((-q⁻¹) • DS q) * ((-q⁻¹) • DS q) ^ n := by
    rw [pow_succ']
  unfold W
  rw [e3, e2, e1, ← phi_smul, ← phi_smul, ← phi_sub, ← phi_add, ← h2]

lemma W_eq {q : ℂ} (hq : q ≠ 0) (n : ℕ) : W q n =
    (q + q⁻¹) * (q ^ 2 + q⁻¹ ^ 2 + Lam n (1 - q ^ 2 - q⁻¹ ^ 2)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [W, pow_zero, Matrix.vecMul_one, Lam, v0_eq, phi, Fin.sum_univ_five, cnt]
      simp
      field_simp
      ring
    | 1 =>
      have : W q 1 = phi (q + q⁻¹) (stp q ![1, 0, 0, 0, 0]) := by
        rw [W, pow_one, v0_eq, stp]
      rw [this, stp_eq hq]
      simp only [Lam, phi, Fin.sum_univ_five, cnt]
      simp
      field_simp
      ring
    | 2 =>
      have : W q 2 = phi (q + q⁻¹) (stp q (stp q ![1, 0, 0, 0, 0])) := by
        rw [W, pow_two, v0_eq, stp, stp, Matrix.vecMul_vecMul]
      rw [this, stp_eq hq, stp_eq hq]
      simp only [Lam, phi, Fin.sum_univ_five, cnt]
      simp
      field_simp
      ring
    | m + 3 =>
      rw [W_rec hq, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)]
      simp only [Lam]
      ring

lemma jones_eq {n : ℕ} (hn : 1 ≤ n) {q : ℂ} (hq : q ≠ 0) : jones n q =
    (q + q⁻¹) * (q ^ 2 + q⁻¹ ^ 2 + Lam n (1 - q ^ 2 - q⁻¹ ^ 2)) := by
  rw [← W_eq hq, jones, state_sum hn, W, smul_pow, Matrix.vecMul_smul, phi_smul]
  rw [neg_pow q⁻¹, inv_pow]

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

lemma map_Lam {A C : Type*} [CommRing A] [CommRing C] (f : A →+* C) (y : A) :
    ∀ n, f (Lam n y) = Lam n (f y)
  | 0 => by simp only [Lam, map_ofNat]
  | 1 => by simp [Lam]
  | n + 2 => by simp only [Lam, map_sub, map_mul, map_Lam f y n, map_Lam f y (n + 1)]

lemma Lam_add {A : Type*} [CommRing A] {x y : A} (h : x * y = 1) :
    ∀ n, Lam n (x + y) = x ^ n + y ^ n
  | 0 => by simp [Lam]; norm_num
  | 1 => by simp [Lam]
  | n + 2 => by
    simp only [Lam, Lam_add h n, Lam_add h (n + 1)]
    linear_combination (x ^ n + y ^ n) * h

/-- `Lam n` as a polynomial. -/
noncomputable def LP (n : ℕ) : Polynomial ℝ := Lam n Polynomial.X

lemma LP_eval (n : ℕ) (y : ℝ) : (LP n).eval y = Lam n y := by
  have := map_Lam (Polynomial.evalRingHom y) Polynomial.X n
  simpa [LP] using this

noncomputable def dL (n : ℕ) : ℝ := (LP n).derivative.eval 3

noncomputable def g : ℝ := (3 + √5) / 2
noncomputable def gi : ℝ := (3 - √5) / 2

lemma sq5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
lemma ggi : g * gi = 1 := by unfold g gi; linear_combination (-1 / 4 : ℝ) * sq5
lemma g_add : g + gi = 3 := by unfold g gi; ring
lemma g_sub : g - gi = √5 := by unfold g gi; ring

lemma L3 (n : ℕ) : Lam n (3 : ℝ) = g ^ n + gi ^ n := by rw [← g_add, Lam_add ggi]

lemma dL_eq : ∀ n : ℕ, √5 * dL n = n * (g ^ n - gi ^ n)
  | 0 => by simp [dL, LP, Lam]
  | 1 => by simp [dL, LP, Lam, g_sub]
  | n + 2 => by
    have h1 := dL_eq n
    have h2 := dL_eq (n + 1)
    have h3 : dL (n + 2) = Lam (n + 1) (3 : ℝ) + 3 * dL (n + 1) - dL n := by
      rw [← LP_eval]
      simp [dL, LP, Lam, Polynomial.derivative_mul]
    rw [h3, L3, mul_sub, mul_add, h1, mul_left_comm, h2, ← g_sub, ← g_add]
    push_cast
    linear_combination ((n : ℝ) * (g ^ n - gi ^ n)) * ggi

lemma moments (T : Finset ℤ) (a : ℤ → ℝ) (n : ℕ)
    (h : ∀ x : ℝ, x ≠ 0 → (1 + x) * ∑ i ∈ T, a i * x ^ i = x * (Lam n (1 + x + x⁻¹) - x)) :
    ∑ i ∈ T, a i = (Lam n (3 : ℝ) - 1) / 2 ∧ ∑ i ∈ T, (i : ℝ) * a i = (Lam n (3 : ℝ) - 3) / 4 ∧
      ∑ i ∈ T, (i : ℝ) ^ 2 * a i = dL n - 1 := by
  set G : ℕ → ℝ → ℝ := fun k s => ∑ i ∈ T, (i : ℝ) ^ k * a i * Real.exp (i * s) with hG
  have dG : ∀ k s, HasDerivAt (G k) (G (k + 1) s) s := by
    intro k s
    have : ∀ i ∈ T, HasDerivAt (fun s => (i : ℝ) ^ k * a i * Real.exp (i * s))
        ((i : ℝ) ^ (k + 1) * a i * Real.exp (i * s)) s := by
      intro i _
      have h1 : HasDerivAt (fun s : ℝ => (i : ℝ) * s) i s := by
        simpa using (hasDerivAt_id s).const_mul (i : ℝ)
      have := (h1.exp).const_mul ((i : ℝ) ^ k * a i)
      exact this.congr_deriv (by ring)
    exact HasDerivAt.fun_sum this
  set w : ℝ → ℝ := fun s => 1 + Real.exp s + Real.exp (-s) with hw
  have dexpn : ∀ s, HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
    intro s
    simpa using (hasDerivAt_neg s).exp
  have dw : ∀ s, HasDerivAt w (Real.exp s - Real.exp (-s)) s := by
    intro s
    have := ((Real.hasDerivAt_exp s).const_add 1).add (dexpn s)
    exact this.congr_deriv (by ring)
  have dP : ∀ (P : Polynomial ℝ) s, HasDerivAt (fun s => P.eval (w s))
      (P.derivative.eval (w s) * (Real.exp s - Real.exp (-s))) s := fun P s =>
    (P.hasDerivAt (w s)).comp s (dw s)
  have e0 : ∀ s, (1 + Real.exp s) * G 0 s =
      Real.exp s * (LP n).eval (w s) - Real.exp s * Real.exp s := by
    intro s
    have := h (Real.exp s) (Real.exp_pos s).ne'
    rw [LP_eval, hw, hG]
    simp only [pow_zero, one_mul]
    rw [← Real.exp_neg] at this
    rw [← mul_sub, ← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (i : ℝ) s, Real.exp_mul, Real.rpow_intCast]
  have e1 : ∀ s, Real.exp s * G 0 s + (1 + Real.exp s) * G 1 s =
      (Real.exp s * (LP n).eval (w s) + Real.exp s *
        ((LP n).derivative.eval (w s) * (Real.exp s - Real.exp (-s)))) -
      (Real.exp s * Real.exp s + Real.exp s * Real.exp s) := by
    intro s
    have h1 := ((Real.hasDerivAt_exp s).const_add 1).mul (dG 0 s)
    have h2 := ((Real.hasDerivAt_exp s).mul (dP (LP n) s)).sub
      ((Real.hasDerivAt_exp s).mul (Real.hasDerivAt_exp s))
    have h3 : ((fun s => 1 + Real.exp s) * G 0) = ((Real.exp * fun s => (LP n).eval (w s)) -
      Real.exp * Real.exp) := funext e0
    rw [h3] at h1
    exact h1.unique h2
  have e2 := by
    have h1 := ((Real.hasDerivAt_exp 0).mul (dG 0 0)).add
      (((Real.hasDerivAt_exp 0).const_add 1).mul (dG 1 0))
    have h2 := (((Real.hasDerivAt_exp 0).mul (dP (LP n) 0)).add
      ((Real.hasDerivAt_exp 0).mul ((dP (LP n).derivative 0).mul
        ((Real.hasDerivAt_exp 0).sub (dexpn 0))))).sub
      (((Real.hasDerivAt_exp 0).mul (Real.hasDerivAt_exp 0)).add
        ((Real.hasDerivAt_exp 0).mul (Real.hasDerivAt_exp 0)))
    have h3 : (Real.exp * G 0 + (fun s => 1 + Real.exp s) * G 1) =
      ((Real.exp * fun s => (LP n).eval (w s)) + Real.exp *
        ((fun s => (LP n).derivative.eval (w s)) * (Real.exp - fun s => Real.exp (-s)))) -
      (Real.exp * Real.exp + Real.exp * Real.exp) := funext e1
    rw [h3] at h1
    exact h1.unique h2
  have e00 := e0 0
  have e10 := e1 0
  have w0 : w 0 = 3 := by simp [hw]; norm_num
  simp only [w0, Real.exp_zero, neg_zero, LP_eval, zero_add, Pi.mul_apply, Pi.sub_apply] at e00 e10 e2
  have g0 : G 0 0 = ∑ i ∈ T, a i := by simp [hG]
  have g1 : G 1 0 = ∑ i ∈ T, (i : ℝ) * a i := by simp [hG]
  have g2 : G 2 0 = ∑ i ∈ T, (i : ℝ) ^ 2 * a i := by simp [hG]
  rw [← g0, ← g1, ← g2, dL]
  norm_num at e00 e10 e2 ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

noncomputable def cM (n : ℕ) : ℝ := (Lam n (3 : ℝ) - 1) / 2
noncomputable def cm (n : ℕ) : ℝ := (Lam n (3 : ℝ) - 3) / 4 / cM n
noncomputable def cv (n : ℕ) : ℝ := (dL n - 1) / cM n - cm n ^ 2

lemma s5_gt : (2 : ℝ) < √5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
lemma s5_lt : √5 < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
lemma gi_pos : 0 < gi := by unfold gi; linarith [s5_lt]
lemma gi_lt : gi < 1 := by unfold gi; linarith [s5_gt]
lemma g_gt : 2 < g := by unfold g; linarith [s5_gt]
lemma g_gi_pow (n : ℕ) : g ^ n * gi ^ n = 1 := by rw [← mul_pow, ggi, one_pow]

lemma gi_lim : Tendsto (fun n : ℕ => gi ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one gi_pos.le gi_lt

lemma L_lim (c : ℝ) : Tendsto (fun n : ℕ => (Lam n (3 : ℝ) - c) * gi ^ n) atTop (𝓝 1) := by
  have : ∀ n, (Lam n (3 : ℝ) - c) * gi ^ n = 1 + gi ^ n * gi ^ n - c * gi ^ n := by
    intro n
    rw [L3]
    linear_combination g_gi_pow n
  simp_rw [this]
  have := (((gi_lim.mul gi_lim).const_add 1).sub (gi_lim.const_mul c))
  simpa [Function.comp_def] using this

lemma cM_lim : Tendsto (fun n : ℕ => cM n * gi ^ n) atTop (𝓝 (1 / 2)) := by
  have := (L_lim 1).div_const 2
  refine this.congr fun n => ?_
  unfold cM; ring

lemma cM_pos {n : ℕ} (hn : 1 ≤ n) : 0 < cM n := by
  have h1 : 2 < g ^ n := g_gt.trans_le (le_self_pow₀ (by linarith [g_gt]) (by omega))
  have h2 : 0 < gi ^ n := pow_pos gi_pos n
  unfold cM
  rw [L3]
  linarith

lemma cm_lim : Tendsto cm atTop (𝓝 (1 / 2)) := by
  have := ((L_lim 3).div_const 4).div cM_lim (by norm_num)
  have h : (1 : ℝ) / 4 / (1 / 2) = 1 / 2 := by norm_num
  rw [h] at this
  refine this.congr fun n => ?_
  have := (pow_pos gi_pos n).ne'
  simp only [Pi.div_apply, cm]
  rw [mul_div_right_comm, mul_div_mul_right _ _ this]

lemma inv_lim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat

lemma dL_lim : Tendsto (fun n : ℕ => (dL n - 1) * gi ^ n * (n : ℝ)⁻¹) atTop (𝓝 (1 / √5)) := by
  have h := (((gi_lim.mul gi_lim).const_sub 1).div_const √5).sub (gi_lim.mul inv_lim)
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h5 : √5 ≠ 0 := by positivity
  have h1 : dL n = n * (g ^ n - gi ^ n) / √5 := by rw [← dL_eq]; field_simp
  rw [h1]
  field_simp
  linear_combination (-(n : ℝ)) * g_gi_pow n

lemma cv_lim : Tendsto (fun n : ℕ => cv n * (n : ℝ)⁻¹) atTop (𝓝 (2 / √5)) := by
  have h := (dL_lim.div cM_lim (by norm_num)).sub ((cm_lim.pow 2).mul inv_lim)
  have e : 1 / √5 / (1 / 2) - (1 / 2) ^ 2 * 0 = 2 / √5 := by ring
  rw [e] at h
  refine h.congr fun n => ?_
  have := (pow_pos gi_pos n).ne'
  simp only [Pi.div_apply, cv]
  rw [mul_right_comm, mul_div_mul_right _ _ this]
  ring

lemma cv_atTop : Tendsto cv atTop atTop := by
  have h := cv_lim.pos_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def th (s : ℝ) (n : ℕ) : ℝ := s / √(cv n)

lemma th_lim (s : ℝ) : Tendsto (th s) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp cv_atTop).const_div_atTop s

lemma th_sq (s : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) * th s n ^ 2) atTop
    (𝓝 (s ^ 2 * (2 / √5)⁻¹)) := by
  have h := (cv_lim.inv₀ (by positivity)).const_mul (s ^ 2)
  refine h.congr' ?_
  filter_upwards [cv_atTop.eventually_gt_atTop 0] with n hn
  rw [th, div_pow, Real.sq_sqrt hn.le, mul_inv, inv_inv]
  ring

noncomputable def yy (s : ℝ) (n : ℕ) : ℝ := 1 + 2 * Real.cos (th s n)

lemma yy_lim (s : ℝ) : Tendsto (yy s) atTop (𝓝 3) := by
  have := (((Real.continuous_cos.tendsto 0).comp (th_lim s)).const_mul 2).const_add 1
  have e : 1 + 2 * Real.cos 0 = 3 := by rw [Real.cos_zero]; norm_num
  rw [e] at this
  exact this

lemma yy_sub (s : ℝ) (n : ℕ) : yy s n - 3 = -(th s n ^ 2 * Real.sinc (th s n / 2) ^ 2) := by
  have h1 : Real.sin (th s n / 2) = th s n / 2 * Real.sinc (th s n / 2) := by
    by_cases h : th s n / 2 = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  have h2 := Real.cos_two_mul (th s n / 2)
  rw [mul_div_cancel₀ (th s n) two_ne_zero] at h2
  have h3 := Real.sin_sq_add_cos_sq (th s n / 2)
  rw [h1] at h3
  unfold yy
  linear_combination 4 * h3 + 2 * h2

lemma n_yy (s : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) * (yy s n - 3)) atTop
    (𝓝 (-(s ^ 2 * (2 / √5)⁻¹))) := by
  have h1 : Tendsto (fun n => Real.sinc (th s n / 2)) atTop (𝓝 1) := by
    have := (Real.continuous_sinc.tendsto (0 / 2)).comp ((th_lim s).div_const 2)
    simpa [Function.comp_def] using this
  have := ((th_sq s).mul (h1.pow 2)).neg
  rw [one_pow, mul_one] at this
  refine this.congr fun n => ?_
  rw [yy_sub]; ring

noncomputable def GG (y : ℝ) : ℝ := (y + √(y ^ 2 - 4)) / 2
noncomputable def GI (y : ℝ) : ℝ := (y - √(y ^ 2 - 4)) / 2
noncomputable def DD (y : ℝ) : ℝ := (1 + (y + 3) / (√(y ^ 2 - 4) + √5)) / 2

lemma GG_mul {y : ℝ} (hy : 2 < y) : GG y * GI y = 1 := by
  have := Real.mul_self_sqrt (show 0 ≤ y ^ 2 - 4 by nlinarith)
  unfold GG GI
  linear_combination (-1 / 4 : ℝ) * this

lemma GI_bd {y : ℝ} (hy : 2 < y) : 0 ≤ GI y ∧ GI y ≤ 1 := by
  have h1 : √(y ^ 2 - 4) ≤ y := Real.sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  have h2 : y - 2 ≤ √(y ^ 2 - 4) := Real.le_sqrt_of_sq_le (by nlinarith)
  unfold GI
  constructor <;> linarith

lemma GG_sub {y : ℝ} (hy : 2 < y) : GG y - g = (y - 3) * DD y := by
  have h1 := Real.mul_self_sqrt (show 0 ≤ y ^ 2 - 4 by nlinarith)
  have h2 : 0 < √(y ^ 2 - 4) + √5 := by positivity
  unfold GG g DD
  field_simp
  linear_combination h1 - sq5

lemma DD_lim : Tendsto DD (𝓝 3) (𝓝 (DD 3)) := by
  have : ContinuousAt DD 3 := by
    unfold DD
    have : √((3 : ℝ) ^ 2 - 4) + √5 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  exact this

lemma DD3 : DD 3 * gi = 1 / √5 := by
  have e : ((3 : ℝ) ^ 2 - 4) = 5 := by norm_num
  have h5 : √5 ≠ 0 := by positivity
  unfold DD gi
  rw [e]
  field_simp
  linear_combination (-1 : ℝ) * sq5

lemma key (s : ℝ) : Tendsto (fun n : ℕ => Lam n (yy s n) * gi ^ n) atTop
    (𝓝 (Real.exp (-(s ^ 2 / 2)))) := by
  have hy : ∀ᶠ n in atTop, 2 < yy s n := (yy_lim s).eventually_const_lt (by norm_num)
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ((GG (yy s n) - g) * gi)) atTop
      (𝓝 (-(s ^ 2 / 2))) := by
    have h := ((n_yy s).mul (DD_lim.comp (yy_lim s))).mul_const gi
    have h5 : √5 ≠ 0 := by positivity
    have e : -(s ^ 2 * (2 / √5)⁻¹) * DD 3 * gi = -(s ^ 2 / 2) := by
      rw [mul_assoc, DD3]; field_simp
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [hy] with n hn
    rw [GG_sub hn]
    simp only [Function.comp_apply]
    ring
  have h2 := Real.tendsto_one_add_pow_exp_of_tendsto h1
  have h3 : Tendsto (fun n : ℕ => GI (yy s n) ^ n * gi ^ n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ gi_lim
    · filter_upwards [hy] with n hn
      exact mul_nonneg (pow_nonneg (GI_bd hn).1 _) (pow_nonneg gi_pos.le _)
    · filter_upwards [hy] with n hn
      exact mul_le_of_le_one_left (pow_nonneg gi_pos.le _) (pow_le_one₀ (GI_bd hn).1 (GI_bd hn).2)
  have h4 := h2.add h3
  rw [add_zero] at h4
  refine h4.congr' ?_
  filter_upwards [hy] with n hn
  have e1 : yy s n = GG (yy s n) + GI (yy s n) := by unfold GG GI; ring
  conv_rhs => rw [e1, Lam_add (GG_mul hn), add_mul]
  congr 1
  rw [← mul_pow]
  congr 1
  linear_combination (-1 : ℝ) * ggi

/-- The closed form of the characteristic function. -/
noncomputable def ph (s : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(th s n * cm n : ℝ) * Complex.I) *
    (Complex.exp (th s n * Complex.I) * ((Lam n (yy s n) : ℝ) - Complex.exp (th s n * Complex.I)) /
      (1 + Complex.exp (th s n * Complex.I))) / (cM n : ℝ)

lemma ph_lim (s : ℝ) : Tendsto (ph s) atTop (𝓝 (Complex.exp (-(s ^ 2 / 2 : ℝ)))) := by
  have hc : Continuous (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal
  have h1 : Tendsto (fun n => Complex.exp (th s n * Complex.I)) atTop (𝓝 1) := by
    have : Continuous fun x : ℝ => Complex.exp (x * Complex.I) := by fun_prop
    have := (this.tendsto 0).comp (th_lim s)
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun n => Complex.exp (-(th s n * cm n : ℝ) * Complex.I)) atTop (𝓝 1) := by
    have : Continuous fun x : ℝ => Complex.exp (-x * Complex.I) := by fun_prop
    have := (this.tendsto (0 * (1 / 2))).comp ((th_lim s).mul cm_lim)
    simpa [Function.comp_def] using this
  have h3 := (hc.tendsto _).comp (key s)
  have h4 := (hc.tendsto _).comp cM_lim
  have h5 := (hc.tendsto _).comp gi_lim
  have h6 := (h2.mul ((h1.mul (h3.sub (h1.mul h5))).div (h1.const_add 1) (by norm_num))).div h4
    (by norm_num)
  have e : (1 : ℂ) * (1 * (((Real.exp (-(s ^ 2 / 2)) : ℝ) : ℂ) - 1 * ((0 : ℝ) : ℂ)) / (1 + 1)) /
      ((1 / 2 : ℝ) : ℂ) = Complex.exp (-(s ^ 2 / 2 : ℝ)) := by
    push_cast
    ring
  rw [e] at h6
  refine h6.congr fun n => ?_
  have h7 : ((gi : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 gi_pos.ne')
  simp only [Pi.div_apply, Function.comp_apply, ph]
  push_cast
  conv_rhs => rw [← mul_div_mul_right _ _ h7]
  ring

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

lemma hdeg_range {n : ℕ} (e : Enhanced n) : -(n : ℤ) ≤ hdeg e ∧ hdeg e ≤ n := by
  unfold hdeg
  have h1 : (Finset.univ.filter fun k => e.1 k = true).card ≤ 2 * n := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun k => e.1 k = true)
  constructor <;> omega

lemma kh_range {n : ℕ} {i j : ℤ} (h : kh n i j ≠ 0) : -(n : ℤ) ≤ i ∧ i ≤ n := by
  by_contra hc
  apply h
  have h1 : chains n i j = ⊥ := by
    have : {e : Enhanced n | hdeg e = i ∧ qdeg e = j} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, -⟩
      exact hc (h1 ▸ hdeg_range e)
    rw [chains, this, Set.image_empty, Submodule.span_empty]
  have h2 : Subsingleton ↥(LinearMap.ker (d n) ⊓ chains n i j) := by
    rw [h1, inf_bot_eq]; infer_instance
  unfold kh
  exact Module.finrank_zero_of_subsingleton

noncomputable def TT (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ) - 1) (n + 1)

noncomputable def AA (n : ℕ) (x : ℂ) : ℂ := ∑ i ∈ TT n, (betti n i : ℂ) * x ^ i

lemma euler_line {n : ℕ} (hE : KhovanovEuler n) (hL : LeeSupport n) (hK : LeeKnightMove n)
    {q : ℂ} (hq : q ≠ 0) :
    (q - q⁻¹ ^ 3) * AA n (-q ^ 2) + q⁻¹ ^ 3 + q⁻¹ = jones n q := by
  classical
  rw [← hE q hq]
  have hs : (Function.support fun p : ℤ × ℤ => (-1 : ℂ) ^ p.1 * q ^ p.2 * (kh n p.1 p.2 : ℂ)) ⊆
      ↑((TT n).image (fun i : ℤ => (i, 2 * i + 1)) ∪ (TT n).image (fun i : ℤ => (i, 2 * i - 1))) := by
    rintro ⟨i, j⟩ hp
    have h0 : kh n i j ≠ 0 := by
      intro h0; apply hp; simp [h0]
    have h1 := kh_range h0
    have h2 : i ∈ TT n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [Finset.mem_coe, Finset.mem_union]
    rcases hL i j h0 with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨i, h2, by rw [h]⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨i, h2, by rw [h]⟩)
  have hd : Disjoint ((TT n).image (fun i : ℤ => (i, 2 * i + 1)))
      ((TT n).image (fun i : ℤ => (i, 2 * i - 1))) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k, -, h3⟩ := Finset.mem_image.1 h2
    simp only [Prod.mk.injEq] at h3
    omega
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_union hd,
    Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1),
    Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
  have hq2 : -q ^ 2 ≠ 0 := by simpa using hq
  have hz : ∀ i : ℤ, (-q ^ 2) ^ i = (-1) ^ i * q ^ (2 * i) := by
    intro i
    rw [neg_eq_neg_one_mul, mul_zpow, zpow_mul]; rfl
  have e1 : ∑ i ∈ TT n, (-1 : ℂ) ^ i * q ^ (2 * i + 1) * (kh n i (2 * i + 1) : ℂ) =
      q * AA n (-q ^ 2) := by
    rw [AA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz, zpow_add₀ hq, zpow_one, betti]; ring
  have hF : ∑ i ∈ TT n, (betti n (i + 1) : ℂ) * (-q ^ 2) ^ (i + 1) = AA n (-q ^ 2) := by
    have h1 := finsum_comp_equiv (Equiv.addRight (1 : ℤ))
      (f := fun i : ℤ => (betti n i : ℂ) * (-q ^ 2) ^ i)
    rw [finsum_eq_sum_of_support_subset (s := TT n), finsum_eq_sum_of_support_subset (s := TT n)]
      at h1
    · exact h1
    · intro i hi
      have h0 : kh n i (2 * i + 1) ≠ 0 := by
        intro h0; apply hi; simp [betti, h0]
      have h1 := kh_range h0
      exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    · intro i hi
      have h0 : kh n (i + 1) (2 * (i + 1) + 1) ≠ 0 := by
        intro h0; apply hi; simp [betti, h0]
      have h1 := kh_range h0
      exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have e2 : ∑ i ∈ TT n, (-1 : ℂ) ^ i * q ^ (2 * i - 1) * (kh n i (2 * i - 1) : ℂ) =
      -q⁻¹ ^ 3 * AA n (-q ^ 2) + q⁻¹ ^ 3 + q⁻¹ := by
    have h1 : ∀ i ∈ TT n, (-1 : ℂ) ^ i * q ^ (2 * i - 1) * (kh n i (2 * i - 1) : ℂ) =
        -q⁻¹ ^ 3 * ((betti n (i + 1) : ℂ) * (-q ^ 2) ^ (i + 1)) +
          (if i = -1 then q⁻¹ ^ 3 else 0) + (if i = 0 then q⁻¹ else 0) := by
      intro i _
      have h2 := hK (i + 1)
      have h3 : (kh n i (2 * i - 1) : ℤ) = betti n (i + 1) - (if i = -1 then 1 else 0) +
          (if i = 0 then 1 else 0) := by
        rw [betti]
        rw [show i + 1 - 1 = i by ring, show 2 * (i + 1) - 3 = 2 * i - 1 by ring] at h2
        have h4 : (i + 1 = 0) ↔ i = -1 := by omega
        simp only [h4] at h2
        linarith
      have h3' : (kh n i (2 * i - 1) : ℂ) = betti n (i + 1) - (if i = -1 then 1 else 0) +
          (if i = 0 then 1 else 0) := by exact_mod_cast h3
      rw [h3', zpow_add_one₀ hq2, hz, zpow_sub_one₀ hq]
      have h5 : (-1 : ℂ) ^ i * (q ^ (2 * i) * q⁻¹) * (betti n (i + 1) : ℂ) = -q⁻¹ ^ 3 *
          ((betti n (i + 1) : ℂ) * ((-1) ^ i * q ^ (2 * i) * -q ^ 2)) := by
        field_simp
      by_cases ha : i = -1
      · subst ha
        simp only [if_true] at h5 ⊢
        rw [if_neg (by norm_num), if_neg (by norm_num), ← h5]
        have : (-1 : ℂ) ^ (-1 : ℤ) * (q ^ (2 * (-1) : ℤ) * q⁻¹) = - q⁻¹ ^ 3 := by
          have : q ^ (2 * (-1) : ℤ) = q⁻¹ ^ 2 := by
            rw [show (2 * (-1) : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, inv_pow]
          rw [this]; norm_num; ring
        linear_combination (-1 : ℂ) * this
      · by_cases hb : i = 0
        · subst hb
          simp only [if_true] at h5 ⊢
          rw [if_neg (by norm_num), if_neg (by norm_num), ← h5]
          simp
          ring
        · simp only [if_neg ha, if_neg hb]
          rw [← h5]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hF, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos, if_pos]
    · exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  rw [e1, e2]
  ring

lemma Lam_cont {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    ∀ n : ℕ, Continuous (fun y : A => Lam n y)
  | 0 => by simp only [Lam]; exact continuous_const
  | 1 => by simp only [Lam]; exact continuous_id
  | n + 2 => by
    simp only [Lam]
    exact (continuous_id.mul (Lam_cont (n + 1))).sub (Lam_cont n)

lemma star {n : ℕ} (hn : 1 ≤ n) (hE : KhovanovEuler n) (hL : LeeSupport n) (hK : LeeKnightMove n)
    {x : ℂ} (hx : x ≠ 0) : (1 + x) * AA n x = x * (Lam n (1 + x + x⁻¹) - x) := by
  have h1 : ∀ x : ℂ, x ≠ 0 → x ≠ 1 → (1 + x) * AA n x = x * (Lam n (1 + x + x⁻¹) - x) := by
    intro x hx hx1
    obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (-x) two_pos
    have hq0 : q ≠ 0 := by
      rintro rfl
      apply hx
      simpa using hq
    have h2 := euler_line hE hL hK hq0
    rw [jones_eq hn hq0] at h2
    have hx' : x = -q ^ 2 := by rw [hq, neg_neg]
    have hz : q ^ 2 + 1 ≠ 0 := by
      intro h; apply hx1; rw [hx']; linear_combination (-1 : ℂ) * h
    have hu : 1 + x + x⁻¹ = 1 - q ^ 2 - q⁻¹ ^ 2 := by
      rw [hx', inv_neg, inv_pow]; ring
    rw [hu, hx']
    set Λ := Lam n (1 - q ^ 2 - q⁻¹ ^ 2)
    set α := AA n (-q ^ 2)
    have h3 : (q ^ 2 + 1) * ((1 + -q ^ 2) * α - -q ^ 2 * (Λ - -q ^ 2)) = 0 := by
      field_simp at h2
      linear_combination (-1 : ℂ) * h2
    have := (mul_eq_zero.1 h3).resolve_left hz
    linear_combination this
  by_cases hx1 : x = 1
  · subst hx1
    have c1 : ContinuousAt (fun x : ℂ => (1 + x) * AA n x) 1 := by
      unfold AA
      refine (continuousAt_const.add continuousAt_id).mul (tendsto_finsetSum _ fun i _ => ?_)
      exact continuousAt_const.mul (continuousAt_zpow₀ _ _ (Or.inl one_ne_zero))
    have c2 : ContinuousAt (fun x : ℂ => x * (Lam n (1 + x + x⁻¹) - x)) 1 := by
      refine continuousAt_id.mul (ContinuousAt.sub ?_ continuousAt_id)
      exact (Lam_cont n).continuousAt.comp
        ((continuousAt_const.add continuousAt_id).add (continuousAt_inv₀ one_ne_zero))
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (1 : ℂ))
      (c1.tendsto.mono_left nhdsWithin_le_nhds) (c2.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (one_ne_zero (α := ℂ)))] with y hy hy0
    exact h1 y hy0 hy
  · exact h1 x hx hx1

lemma star_real {n : ℕ} (hn : 1 ≤ n) (hE : KhovanovEuler n) (hL : LeeSupport n)
    (hK : LeeKnightMove n) (x : ℝ) (hx : x ≠ 0) :
    (1 + x) * ∑ i ∈ TT n, (betti n i : ℝ) * x ^ i = x * (Lam n (1 + x + x⁻¹) - x) := by
  have := star hn hE hL hK (Complex.ofReal_ne_zero.2 hx)
  have h2 : (Lam n (1 + (x : ℂ) + (x : ℂ)⁻¹)) = ((Lam n (1 + x + x⁻¹) : ℝ) : ℂ) := by
    have := map_Lam Complex.ofRealHom (1 + x + x⁻¹) n
    simpa using this.symm
  rw [h2, AA] at this
  exact_mod_cast this

lemma fs {n : ℕ} (f : ℤ → ℝ) : ∑ᶠ i : ℤ, f i * (betti n i : ℝ) =
    ∑ i ∈ TT n, f i * (betti n i : ℝ) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  have h0 : kh n i (2 * i + 1) ≠ 0 := by
    intro h0; apply hi; simp [betti, h0]
  have h1 := kh_range h0
  exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

lemma params {n : ℕ} (hn : 1 ≤ n) (hE : KhovanovEuler n) (hL : LeeSupport n)
    (hK : LeeKnightMove n) : ∑ i ∈ TT n, (betti n i : ℝ) = cM n ∧ total n = cM n ∧
      mean n = cm n ∧ sd n = √(cv n) := by
  obtain ⟨h1, h2, h3⟩ := moments (TT n) (fun i => (betti n i : ℝ)) n (star_real hn hE hL hK)
  have h0 := (cM_pos hn).ne'
  have t : total n = cM n := by
    have := fs (n := n) (fun _ => 1)
    simp only [one_mul] at this
    rw [total, this, h1, cM]
  have m : mean n = cm n := by
    rw [mean, fs (fun i => (i : ℝ)), h2, t, cm]
  refine ⟨h1, t, m, ?_⟩
  rw [sd, fs (fun i => ((i : ℝ) - mean n) ^ 2), m, t]
  congr 1
  have : ∑ i ∈ TT n, ((i : ℝ) - cm n) ^ 2 * (betti n i : ℝ) = (dL n - 1) -
      2 * cm n * ((Lam n (3 : ℝ) - 3) / 4) + cm n ^ 2 * cM n := by
    rw [cM, ← h1, ← h2, ← h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  have h4 : (Lam n (3 : ℝ) - 3) / 4 = cm n * cM n := by rw [cm]; field_simp
  rw [h4, cv]
  field_simp
  ring

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-- The standardised distribution of the ranks. -/
noncomputable def nu (n : ℕ) : Measure ℝ :=
  ∑ i ∈ TT n, ENNReal.ofReal (betti n i / cM n) • Measure.dirac (((i : ℝ) - cm n) / √(cv n))

def Good (n : ℕ) : Prop := 1 ≤ n ∧ KhovanovEuler n ∧ LeeSupport n ∧ LeeKnightMove n

lemma w_nonneg {n : ℕ} (h : Good n) (i : ℤ) : 0 ≤ (betti n i : ℝ) / cM n :=
  div_nonneg (Nat.cast_nonneg _) (cM_pos h.1).le

lemma nu_apply {n : ℕ} (h : Good n) {A : Set ℝ} (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    nu n A = ENNReal.ofReal (∑ i ∈ TT n, if ((i : ℝ) - cm n) / √(cv n) ∈ A then
      (betti n i : ℝ) / cM n else 0) := by
  rw [nu, Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul, Set.indicator_apply]
    split_ifs <;> simp
  · intro i _
    split_ifs
    · exact w_nonneg h i
    · exact le_rfl

lemma nu_prob {n : ℕ} (h : Good n) : IsProbabilityMeasure (nu n) := by
  classical
  constructor
  rw [nu_apply h MeasurableSet.univ]
  simp only [Set.mem_univ, if_true]
  rw [← Finset.sum_div, (params h.1 h.2.1 h.2.2.1 h.2.2.2).1, div_self (cM_pos h.1).ne',
    ENNReal.ofReal_one]

lemma nu_char {n : ℕ} (h : Good n) (s : ℝ) (hs : 1 + Complex.exp (th s n * Complex.I) ≠ 0) :
    charFun (nu n) s = ph s n := by
  have h1 := star h.1 h.2.1 h.2.2.1 h.2.2.2 (Complex.exp_ne_zero (th s n * Complex.I))
  have h2 : 1 + Complex.exp (th s n * Complex.I) + (Complex.exp (th s n * Complex.I))⁻¹ =
      Complex.ofRealHom (yy s n) := by
    rw [← Complex.exp_neg, yy]
    simp only [Complex.ofRealHom_eq_coe]
    push_cast
    rw [Complex.two_cos, neg_mul]
    ring
  rw [h2, ← map_Lam] at h1
  have h3 : AA n (Complex.exp (th s n * Complex.I)) = Complex.exp (th s n * Complex.I) *
      ((Lam n (yy s n) : ℝ) - Complex.exp (th s n * Complex.I)) /
      (1 + Complex.exp (th s n * Complex.I)) := by
    rw [eq_div_iff hs, mul_comm, h1]; rfl
  rw [ph, ← h3, charFun_apply_real, nu, integral_finsetSum_measure]
  · rw [AA, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (w_nonneg h i),
      ← Complex.exp_int_mul, Complex.real_smul]
    have : Complex.exp (s * (((i : ℝ) - cm n) / √(cv n) : ℝ) * Complex.I) =
        Complex.exp (-(th s n * cm n : ℝ) * Complex.I) *
          Complex.exp (i * (th s n * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [th]
      push_cast
      ring
    rw [this]
    push_cast
    ring
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma nu_Iic {n : ℕ} (h : Good n) (hv : 0 < cv n) (x : ℝ) :
    (nu n (Set.Iic x)).toReal =
      (∑ᶠ (i : ℤ) (_ : (i : ℝ) ≤ mean n + x * sd n), (betti n i : ℝ)) / total n := by
  classical
  obtain ⟨-, h2, h3, h4⟩ := params h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [nu_apply h measurableSet_Iic, ENNReal.toReal_ofReal]
  · rw [h2, h3, h4]
    have := fs (n := n) (fun i => if (i : ℝ) ≤ cm n + x * √(cv n) then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at this
    simp only [finsum_eq_if]
    rw [this, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : ((i : ℝ) - cm n) / √(cv n) ∈ Set.Iic x ↔ (i : ℝ) ≤ cm n + x * √(cv n) := by
      rw [Set.mem_Iic, div_le_iff₀ (Real.sqrt_pos.2 hv), sub_le_iff_le_add']
    simp only [h5]
    split_ifs <;> simp
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact w_nonneg h i
    · exact le_rfl

noncomputable def pm (m : Measure ℝ) (h : IsProbabilityMeasure m) : ProbabilityMeasure ℝ := ⟨m, h⟩

lemma pm_coe (m : Measure ℝ) (h : IsProbabilityMeasure m) :
    ((pm m h : ProbabilityMeasure ℝ) : Measure ℝ) = m := rfl

noncomputable def ga : ProbabilityMeasure ℝ := pm (gaussianReal 0 1) inferInstance

lemma ga_coe : (ga : Measure ℝ) = gaussianReal 0 1 := rfl

open Classical in
noncomputable def mu (n : ℕ) : ProbabilityMeasure ℝ :=
  if h : Good n then pm (nu n) (nu_prob h) else ga

lemma mu_lim : Tendsto mu atTop (𝓝 ga) := by
  classical
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro s
  have e : charFun (ga : Measure ℝ) s =
      Complex.exp (-(s ^ 2 / 2 : ℝ)) := by
    rw [ga_coe, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [e]
  have h1 : ∀ᶠ n in atTop, 1 + Complex.exp (th s n * Complex.I) ≠ 0 := by
    have : Continuous fun x : ℝ => 1 + Complex.exp (x * Complex.I) := by fun_prop
    have := (this.tendsto 0).comp (th_lim s)
    exact this.eventually_ne (by simp)
  have h2 : Tendsto (fun n => if Good n then ph s n else Complex.exp (-(s ^ 2 / 2 : ℝ))) atTop
      (𝓝 (Complex.exp (-(s ^ 2 / 2 : ℝ)))) :=
    ((ph_lim s).mono_left inf_le_left).if tendsto_const_nhds
  refine h2.congr' ?_
  filter_upwards [h1] with n hn
  by_cases hg : Good n
  · rw [if_pos hg, mu, dif_pos hg, pm_coe, nu_char hg s hn]
  · rw [if_neg hg, mu, dif_neg hg, e]

lemma final (H : ∀ n : ℕ, 1 ≤ n → Nat.Coprime 3 n →
      KhovanovEuler n ∧ LeeSupport n ∧ LeeKnightMove n) (x : ℝ) : Tendsto
    (fun n : ℕ => (∑ᶠ (i : ℤ) (_ : (i : ℝ) ≤ mean n + x * sd n), (betti n i : ℝ)) / total n)
    (atTop ⊓ 𝓟 {n | Nat.Coprime 3 n}) (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' mu_lim
    (E := Set.Iic x) (by
      rw [frontier_Iic, ga_coe]
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton x)
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  rw [cdf_eq_real]
  refine (h2.mono_left inf_le_left).congr' ?_
  have h3 : ∀ᶠ n in atTop ⊓ 𝓟 {n | Nat.Coprime 3 n}, Nat.Coprime 3 n :=
    eventually_inf_principal.2 (Eventually.of_forall fun n hn => hn)
  filter_upwards [h3, (eventually_ge_atTop 1).filter_mono inf_le_left,
    (cv_atTop.eventually_gt_atTop 0).filter_mono inf_le_left] with n hn hn1 hv
  have hg : Good n := ⟨hn1, H n hn1 hn⟩
  rw [← nu_Iic hg hv, Function.comp_apply, mu, dif_pos hg, pm_coe]

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

abbrev St (n : ℕ) := Fin (2 * n) → Bool
abbrev Pt (n : ℕ) := Fin (2 * n) × Fin 3

abbrev cl {n : ℕ} (s : St n) (a : Pt n) : Circle s := Quot.mk (Joined s) a

def InvF {n : ℕ} (s : St n) (f : Pt n → Bool) : Prop := ∀ a b, Joined s a b → f a = f b

lemma cl_eq {n : ℕ} {s : St n} {a b : Pt n} :
    cl s a = cl s b ↔ ∀ f, InvF s f → f a = f b := by
  classical
  constructor
  · intro h f hf
    exact congrArg (Quot.lift f hf) h
  · intro h
    have := h (fun x => decide (cl s x = cl s b)) (fun x y hxy => by
      have : cl s x = cl s y := Quot.sound hxy
      simp only [this])
    simpa using this

noncomputable def LM {n : ℕ} (s : St n) (k : Fin (2 * n)) :
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ := (letter s k).elim 1 E

lemma invF_iff {n : ℕ} (s : St n) (F : Pt n → Bool) :
    InvF s F ↔ ∀ k, LM s k (fun p => F (k, p)) (fun p => F (finRotate _ k, p)) = 1 :=
  inv_iff s (fun k p => F (k, p))

lemma LM_congr {n : ℕ} {s t : St n} {k : Fin (2 * n)} (h : s k = t k) : LM s k = LM t k := by
  classical
  have : Parallel s k ↔ Parallel t k := by unfold Parallel; rw [h]
  unfold LM letter
  simp only [this]

lemma tangle {n : ℕ} (hn : 1 ≤ n) (s : St n) (k : Fin (2 * n)) : ∃ c : Fin 5, ∀ u v,
    (∃ F : Pt n → Bool, (∀ p, F (k, p) = v p) ∧ (∀ p, F (finRotate _ k, p) = u p) ∧
      ∀ j ≠ k, LM s j (fun p => F (j, p)) (fun p => F (finRotate _ j, p)) = 1) ↔ B c u v ≠ 0 := by
  classical
  obtain ⟨c, m, h1, -⟩ := word ((List.ofFn (letter s)).drop (k.val + 1) ++
    (List.ofFn (letter s)).take k.val)
  refine ⟨c, fun u v => ?_⟩
  have h2 := cyc_sum _ (by omega : 2 * n ≠ 0) (Function.update (LM s) k (Matrix.single v u 1))
  have h3 : List.ofFn (Function.update (LM s) k (Matrix.single v u 1)) =
      ((List.ofFn (letter s)).map fun o => o.elim 1 E).set k.val (Matrix.single v u 1) := by
    rw [← letters_eq]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_set]
      by_cases hi : k.val = i
      · subst hi; simp
      · rw [Function.update_of_ne (by intro h; apply hi; rw [← h]), if_neg hi]
        rfl
  rw [h3, List.prod_set, if_pos (by simp), Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.trace_mul_single] at h2
  rw [List.map_append, List.prod_append, List.map_drop, List.map_take] at h1
  rw [h1] at h2
  have h4 : B c u v ≠ 0 ↔ ∑ f : Fin (2 * n) → Fin 3 → Bool, ∏ j, (Function.update (LM s) k
      (Matrix.single v u 1)) j (f j) (f (finRotate _ j)) ≠ 0 := by
    rw [h2]
    simp
  rw [h4]
  have h01 : ∀ j f g, LM s j f g ≠ 0 → LM s j f g = 1 := by
    intro j f g
    unfold LM
    cases letter s j with
    | none => exact fun h => (one_le _ _).resolve_left h
    | some i => exact fun h => (E_le _ _ _).resolve_left h
  constructor
  · rintro ⟨F, hv, hu, hF⟩
    intro h0
    have := (Finset.sum_eq_zero_iff.1 h0) (fun j p => F (j, p)) (Finset.mem_univ _)
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 this
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self] at hj
      have e1 : (fun p => F (j, p)) = v := funext hv
      have e2 : (fun p => F (finRotate _ j, p)) = u := funext hu
      rw [e1, e2, Matrix.single_apply_same] at hj
      exact one_ne_zero hj
    · rw [Function.update_of_ne hjk, hF j hjk] at hj
      exact one_ne_zero hj
  · intro h0
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    rw [Finset.prod_ne_zero_iff] at hf
    have hk := hf k (Finset.mem_univ _)
    rw [Function.update_self, Matrix.single_apply] at hk
    have hk' : v = f k ∧ u = f (finRotate _ k) := by
      by_contra hc; exact hk (if_neg hc)
    refine ⟨fun a => f a.1 a.2, fun p => by rw [hk'.1], fun p => by rw [hk'.2], fun j hj => ?_⟩
    have := hf j (Finset.mem_univ _)
    rw [Function.update_of_ne hj] at this
    exact h01 _ _ _ this

/-- The remaining strand. -/
def rr (i : Fin 2) : Fin 3 := if i = 0 then 2 else 0

def Bv (c : Fin 5) (u v : Fin 3 → Bool) : ℕ := B c u v
def vert (i : Fin 2) (c : Fin 5) : Prop := ∀ u v, Bv c u v ≠ 0 → v (rr i) = u (rr i) →
  v i.castSucc = u i.castSucc ∧ v i.succ = u i.succ
def hori (i : Fin 2) (c : Fin 5) : Prop := ∀ u v, Bv c u v ≠ 0 → v (rr i) = u (rr i) →
  v i.castSucc = v i.succ ∧ u i.castSucc = u i.succ
def sepa (i : Fin 2) (c : Fin 5) : Prop := ∃ u v, Bv c u v ≠ 0 ∧ v (rr i) = u (rr i) ∧
  v i.castSucc ≠ u i.succ

instance (i c) : Decidable (vert i c) := by unfold vert; infer_instance
instance (i c) : Decidable (hori i c) := by unfold hori; infer_instance
instance (i c) : Decidable (sepa i c) := by unfold sepa; infer_instance

set_option maxRecDepth 100000 in
lemma dec_tangle : ∀ (i : Fin 2) (c : Fin 5),
    (vert i c ∧ sepa i c) ∨ (hori i c ∧ sepa i c) := by
  decide +kernel

/-- In `Y` the two circles of `X` through `p` and `q` are merged. -/
def Mrg {n : ℕ} (X Y : St n) (p q : Pt n) : Prop :=
  cl X p ≠ cl X q ∧ ∀ a b, cl Y a = cl Y b ↔ cl X a = cl X b ∨
    ((cl X a = cl X p ∨ cl X a = cl X q) ∧ (cl X b = cl X p ∨ cl X b = cl X q))

def PP {n : ℕ} (k : Fin (2 * n)) : Pt n := (k, (par _ k).castSucc)
def QQ {n : ℕ} (k : Fin (2 * n)) : Pt n := (finRotate _ k, (par _ k).succ)

/-- Invariant away from the two arcs at `k`. -/
def OpenInv {n : ℕ} (s : St n) (k : Fin (2 * n)) (F : Pt n → Bool) : Prop :=
  (∀ j ≠ k, LM s j (fun p => F (j, p)) (fun p => F (finRotate _ j, p)) = 1) ∧
    F (k, rr (par _ k)) = F (finRotate _ k, rr (par _ k))

def TyP {n : ℕ} (k : Fin (2 * n)) (F : Pt n → Bool) : Prop :=
  F (k, (par _ k).castSucc) = F (finRotate _ k, (par _ k).castSucc) ∧
    F (k, (par _ k).succ) = F (finRotate _ k, (par _ k).succ)
def TyE {n : ℕ} (k : Fin (2 * n)) (F : Pt n → Bool) : Prop :=
  F (k, (par _ k).castSucc) = F (k, (par _ k).succ) ∧
    F (finRotate _ k, (par _ k).castSucc) = F (finRotate _ k, (par _ k).succ)

lemma fin3 (i : Fin 2) (p : Fin 3) : p = i.castSucc ∨ p = i.succ ∨ p = rr i := by
  revert i p; decide

lemma inv_open_P {n : ℕ} {s : St n} {k : Fin (2 * n)} (h : Parallel s k) (F : Pt n → Bool) :
    InvF s F ↔ OpenInv s k F ∧ TyP k F := by
  classical
  rw [invF_iff]
  have hk : LM s k = 1 := by unfold LM letter; rw [if_pos h]; rfl
  constructor
  · intro h1
    have h2 := h1 k
    rw [hk] at h2
    have h3 := fun p => congrFun (one_one.1 h2) p
    exact ⟨⟨fun j _ => h1 j, h3 _⟩, h3 _, h3 _⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ j
    by_cases hj : j = k
    · subst hj
      rw [hk, one_one]
      funext p
      rcases fin3 (par _ j) p with rfl | rfl | rfl
      · exact h3
      · exact h4
      · exact h2
    · exact h1 j hj

lemma inv_open_E {n : ℕ} {s : St n} {k : Fin (2 * n)} (h : ¬ Parallel s k) (F : Pt n → Bool) :
    InvF s F ↔ OpenInv s k F ∧ TyE k F := by
  classical
  rw [invF_iff]
  have hk : LM s k = E (par _ k) := by unfold LM letter; rw [if_neg h]; rfl
  constructor
  · intro h1
    have h2 := h1 k
    rw [hk, E_one] at h2
    exact ⟨⟨fun j _ => h1 j, h2.2.2⟩, h2.1, h2.2.1⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ j
    by_cases hj : j = k
    · subst hj
      rw [hk, E_one]
      exact ⟨h3, h4, h2⟩
    · exact h1 j hj

lemma mrg_of {n : ℕ} {X Y : St n} {k : Fin (2 * n)}
    (hX : ∀ F, InvF X F ↔ OpenInv X k F)
    (hY : ∀ F, InvF Y F ↔ OpenInv X k F ∧ F (PP k) = F (QQ k))
    (h0 : ∃ F, OpenInv X k F ∧ F (PP k) ≠ F (QQ k)) : Mrg X Y (PP k) (QQ k) := by
  classical
  refine ⟨?_, fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨F, h1, h2⟩ := h0
    exact fun h => h2 (cl_eq.1 h F ((hX F).2 h1))
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have key : ∀ a b, cl X a ≠ cl X b → cl X a ≠ cl X (PP k) → cl X a ≠ cl X (QQ k) →
        cl Y a ≠ cl Y b := by
      intro a b h1 h2 h3 h
      have hF : InvF X (fun x => decide (cl X x = cl X a)) := fun x y hxy => by
        have : cl X x = cl X y := Quot.sound hxy
        simp only [this]
      have := cl_eq.1 h _ ((hY _).2 ⟨(hX _).1 hF, by simp [h2.symm, h3.symm]⟩)
      simp [h1.symm] at this
    by_cases ha : cl X a = cl X (PP k) ∨ cl X a = cl X (QQ k)
    · have := h2 ha
      exact key b a h1.symm this.1 this.2 h.symm
    · push Not at ha
      exact key a b h1 ha.1 ha.2 h
  · rw [cl_eq]
    intro F hF
    obtain ⟨h1, h2⟩ := (hY F).1 hF
    have hc := fun {x y} (h : cl X x = cl X y) => cl_eq.1 h F ((hX F).2 h1)
    rcases h with h | ⟨h3, h4⟩
    · exact hc h
    · rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rw [hc h3, hc h4]
      · exact h2
      · exact h2.symm

lemma openInv_congr {n : ℕ} {s t : St n} {k : Fin (2 * n)} (h : ∀ j ≠ k, s j = t j)
    (F : Pt n → Bool) : OpenInv s k F ↔ OpenInv t k F := by
  unfold OpenInv
  refine and_congr (forall₂_congr fun j hj => ?_) Iff.rfl
  rw [LM_congr (h j hj)]

lemma fact_aux {n : ℕ} (hn : 1 ≤ n) {s t : St n} {k : Fin (2 * n)} (h : ∀ j ≠ k, s j = t j)
    (hs : Parallel s k) (ht : ¬ Parallel t k) :
    Mrg s t (PP k) (QQ k) ∨ Mrg t s (PP k) (QQ k) := by
  obtain ⟨c, hc⟩ := tangle hn s k
  have hB : ∀ F, OpenInv s k F → B c (fun p => F (finRotate _ k, p)) (fun p => F (k, p)) ≠ 0 :=
    fun F hF => (hc _ _).1 ⟨F, fun _ => rfl, fun _ => rfl, hF.1⟩
  have hEx : (∃ u v, B c u v ≠ 0 ∧ v (rr (par _ k)) = u (rr (par _ k)) ∧
      v (par _ k).castSucc ≠ u (par _ k).succ) → ∃ F, OpenInv s k F ∧ F (PP k) ≠ F (QQ k) := by
    rintro ⟨u, v, h1, h2, h3⟩
    obtain ⟨F, hv, hu, hF⟩ := (hc u v).2 h1
    refine ⟨F, ⟨hF, by rw [hv, hu, h2]⟩, ?_⟩
    unfold PP QQ
    rw [hv, hu]; exact h3
  rcases dec_tangle (par _ k) c with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hT : ∀ F, OpenInv s k F → TyP k F := fun F hF => h1 _ _ (hB F hF) hF.2
    refine mrg_of (fun F => ?_) (fun F => ?_) (hEx h2)
    · rw [inv_open_P hs]; exact ⟨fun h => h.1, fun h => ⟨h, hT F h⟩⟩
    · rw [inv_open_E ht, ← openInv_congr h]
      refine and_congr_right fun h3 => ?_
      obtain ⟨h4, h5⟩ := hT F h3
      unfold TyE PP QQ
      rw [← h4, ← h5]
      simp
  · right
    have hT : ∀ F, OpenInv s k F → TyE k F := fun F hF => h1 _ _ (hB F hF) hF.2
    obtain ⟨F0, h3, h4⟩ := hEx h2
    refine mrg_of (fun F => ?_) (fun F => ?_) ⟨F0, (openInv_congr h F0).1 h3, h4⟩
    · rw [inv_open_E ht]
      exact ⟨fun h => h.1, fun h' => ⟨h', hT F ((openInv_congr h F).2 h')⟩⟩
    · rw [inv_open_P hs, ← openInv_congr h]
      refine and_congr_right fun h3 => ?_
      obtain ⟨h4, h5⟩ := hT F h3
      unfold TyP PP QQ
      rw [← h4, ← h5]
      simp

lemma parallel_update {n : ℕ} (s : St n) (k : Fin (2 * n)) (hk : s k = false) :
    Parallel (Function.update s k true) k ↔ ¬ Parallel s k := by
  unfold Parallel
  rw [Function.update_self, hk]
  split_ifs <;> simp

lemma fact {n : ℕ} (hn : 1 ≤ n) {s : St n} {k : Fin (2 * n)} (hk : s k = false) :
    Mrg s (Function.update s k true) (PP k) (QQ k) ∨
      Mrg (Function.update s k true) s (PP k) (QQ k) := by
  have h : ∀ j ≠ k, s j = Function.update s k true j := fun j hj =>
    (Function.update_of_ne hj _ _).symm
  by_cases hp : Parallel s k
  · exact fact_aux hn h hp (by rw [parallel_update s k hk]; exact not_not.2 hp)
  · exact (fact_aux hn (fun j hj => (h j hj).symm) ((parallel_update s k hk).2 hp) hp).symm

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

noncomputable instance {n : ℕ} (s : St n) : Fintype (Circle s) := Fintype.ofFinite _

/-- Sums or products over the circles of `X` and of `Y`. -/
lemma Mrg.sum {n : ℕ} {X Y : St n} {p q : Pt n} (h : Mrg X Y p q) {M : Type*} [AddCommMonoid M]
    (u : Circle X → M) (v : Circle Y → M)
    (huv : ∀ a, cl X a ≠ cl X p → cl X a ≠ cl X q → u (cl X a) = v (cl Y a)) :
    ∃ R : M, ∑ c, u c = u (cl X p) + (u (cl X q) + R) ∧ ∑ c, v c = v (cl Y p) + R := by
  classical
  refine ⟨∑ c ∈ (Finset.univ.erase (cl X p)).erase (cl X q), u c, ?_, ?_⟩
  · rw [Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h.1.symm, Finset.mem_univ _⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ _)]
  · rw [← Finset.add_sum_erase _ v (Finset.mem_univ (cl Y p))]
    congr 1
    have hπ : ∀ a b, Joined X a b → cl Y a = cl Y b := fun a b hab =>
      (h.2 a b).2 (Or.inl (Quot.sound hab))
    symm
    refine Finset.sum_bij (fun c _ => Quot.lift (cl Y) hπ c) ?_ ?_ ?_ ?_
    · intro c hc
      induction c using Quot.ind with | _ a =>
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
      intro h1
      rcases (h.2 a p).1 h1 with h2 | h2
      · exact hc.2 h2
      · rcases h2.1 with h3 | h3
        · exact hc.2 h3
        · exact hc.1 h3
    · intro c hc c' hc' h1
      induction c using Quot.ind with | _ a =>
      induction c' using Quot.ind with | _ b =>
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc hc'
      rcases (h.2 a b).1 h1 with h2 | h2
      · exact h2
      · rcases h2.1 with h3 | h3
        · exact absurd h3 hc.2
        · exact absurd h3 hc.1
    · intro c hc
      induction c using Quot.ind with | _ a =>
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
      refine ⟨cl X a, ?_, rfl⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h1; exact hc ((h.2 a p).2 (Or.inr ⟨Or.inr h1, Or.inl rfl⟩))
      · intro h1; exact hc ((h.2 a p).2 (Or.inl h1))
    · intro c hc
      induction c using Quot.ind with | _ a =>
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
      exact huv a hc.2 hc.1

/-- Sums or products over the circles of `X` and of `Y`. -/
lemma Mrg.prod {n : ℕ} {X Y : St n} {p q : Pt n} (h : Mrg X Y p q) {M : Type*} [CommMonoid M]
    (u : Circle X → M) (v : Circle Y → M)
    (huv : ∀ a, cl X a ≠ cl X p → cl X a ≠ cl X q → u (cl X a) = v (cl Y a)) :
    ∃ R : M, ∏ c, u c = u (cl X p) * (u (cl X q) * R) ∧ ∏ c, v c = v (cl Y p) * R := by
  classical
  refine ⟨∏ c ∈ (Finset.univ.erase (cl X p)).erase (cl X q), u c, ?_, ?_⟩
  · rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h.1.symm, Finset.mem_univ _⟩),
      Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  · rw [← Finset.mul_prod_erase _ v (Finset.mem_univ (cl Y p))]
    congr 1
    have hπ : ∀ a b, Joined X a b → cl Y a = cl Y b := fun a b hab =>
      (h.2 a b).2 (Or.inl (Quot.sound hab))
    symm
    refine Finset.prod_bij (fun c _ => Quot.lift (cl Y) hπ c) ?_ ?_ ?_ ?_
    · intro c hc
      induction c using Quot.ind with | _ a =>
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
      intro h1
      rcases (h.2 a p).1 h1 with h2 | h2
      · exact hc.2 h2
      · rcases h2.1 with h3 | h3
        · exact hc.2 h3
        · exact hc.1 h3
    · intro c hc c' hc' h1
      induction c using Quot.ind with | _ a =>
      induction c' using Quot.ind with | _ b =>
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc hc'
      rcases (h.2 a b).1 h1 with h2 | h2
      · exact h2
      · rcases h2.1 with h3 | h3
        · exact absurd h3 hc.2
        · exact absurd h3 hc.1
    · intro c hc
      induction c using Quot.ind with | _ a =>
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
      refine ⟨cl X a, ?_, rfl⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h1; exact hc ((h.2 a p).2 (Or.inr ⟨Or.inr h1, Or.inl rfl⟩))
      · intro h1; exact hc ((h.2 a p).2 (Or.inl h1))
    · intro c hc
      induction c using Quot.ind with | _ a =>
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
      exact huv a hc.2 hc.1

def lab {n : ℕ} (e : Enhanced n) : Pt n → Bool := fun a => e.2 (cl e.1 a)

lemma lab_inv {n : ℕ} (e : Enhanced n) : InvF e.1 (lab e) := fun _ _ h => congrArg e.2 (Quot.sound h)

lemma lab_congr {n : ℕ} (e : Enhanced n) {a b : Pt n} (h : cl e.1 a = cl e.1 b) :
    lab e a = lab e b := congrArg e.2 h

lemma ext_lab {n : ℕ} {e e' : Enhanced n} (h : e.1 = e'.1) (h' : lab e = lab e') : e = e' := by
  obtain ⟨s, f⟩ := e
  obtain ⟨s', f'⟩ := e'
  dsimp only at h
  subst h
  congr 1
  funext c
  induction c using Quot.ind with | _ a =>
  exact congrFun h' a

def mkE {n : ℕ} (s : St n) (f : Pt n → Bool) (hf : InvF s f) : Enhanced n := ⟨s, Quot.lift f hf⟩

def fib {n : ℕ} {s : St n} {f : Pt n → Bool} (hf : InvF s f) : Circle s → Bool := Quot.lift f hf

@[simp] lemma lab_mkE {n : ℕ} (s : St n) (f : Pt n → Bool) (hf : InvF s f) :
    lab (mkE s f hf) = f := rfl
@[simp] lemma mkE_fst {n : ℕ} (s : St n) (f : Pt n → Bool) (hf : InvF s f) :
    (mkE s f hf).1 = s := rfl

/-- `±1`. -/
def vl (b : Bool) : ℤ := if b = true then 1 else -1

noncomputable def dg {n : ℕ} (e : Enhanced n) : ℤ := ∑ c : Circle e.1, vl (e.2 c)

lemma qdeg_eq {n : ℕ} (e : Enhanced n) : qdeg e = dg e + hdeg e := by
  unfold qdeg dg
  rw [finsum_eq_sum_of_fintype]
  rfl

lemma dg_mrg {n : ℕ} {e e' : Enhanced n} {p q : Pt n} (h : Mrg e.1 e'.1 p q)
    (hl : ∀ a, cl e.1 a ≠ cl e.1 p → cl e.1 a ≠ cl e.1 q → lab e a = lab e' a) :
    dg e + vl (lab e' p) = dg e' + vl (lab e p) + vl (lab e q) := by
  obtain ⟨R, h1, h2⟩ := h.sum (fun c => vl (e.2 c)) (fun c => vl (e'.2 c))
    (fun a h1 h2 => congrArg vl (hl a h1 h2))
  unfold dg
  rw [h1, h2]
  unfold lab
  ring

lemma card_mrg {n : ℕ} {X Y : St n} {p q : Pt n} (h : Mrg X Y p q) :
    Fintype.card (Circle X) = Fintype.card (Circle Y) + 1 := by
  obtain ⟨R, h1, h2⟩ := h.sum (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  rw [← Finset.card_univ, ← Finset.card_univ, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    h1, h2]
  ring

lemma hdeg_up {n : ℕ} {e e' : Enhanced n} {k : Fin (2 * n)} (hk : e.1 k = false)
    (h : e'.1 = Function.update e.1 k true) : hdeg e' = hdeg e + 1 := by
  classical
  unfold hdeg
  have : (Finset.univ.filter fun j => e'.1 j = true) =
      insert k (Finset.univ.filter fun j => e.1 j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, h]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [this, Finset.card_insert_of_notMem (by simp [hk])]
  push_cast
  ring

/-- Not touched by crossing `k`. -/
def Off {n : ℕ} (s : St n) (k : Fin (2 * n)) (a : Pt n) : Prop :=
  cl s a ≠ cl s (PP k) ∧ cl s a ≠ cl s (QQ k)

lemma touch {n : ℕ} (s : St n) (k : Fin (2 * n)) (b : Pt n) (h1 : b.1 = k ∨ b.1 = finRotate _ k)
    (h2 : b.2.val = k.val % 2 ∨ b.2.val = k.val % 2 + 1) :
    cl s b = cl s (PP k) ∨ cl s b = cl s (QQ k) := by
  have h2' : b.2 = (par _ k).castSucc ∨ b.2 = (par _ k).succ :=
    h2.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  obtain ⟨b1, b2⟩ := b
  dsimp only at h1 h2'
  by_cases hp : Parallel s k
  · have key : ∀ p : Fin 3, cl s (k, p) = cl s (finRotate _ k, p) := fun p =>
      Quot.sound (Or.inl ⟨rfl, rfl, Or.inl hp⟩)
    rcases h1 with rfl | rfl <;> rcases h2' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (key _)
    · exact Or.inl (key _).symm
    · exact Or.inr rfl
  · have key : ∀ c, c = k ∨ c = finRotate _ k →
        cl s (c, (par _ k).castSucc) = cl s (c, (par _ k).succ) := fun c hc =>
      Quot.sound (Or.inr ⟨rfl, k, hp, hc, rfl, rfl⟩)
    rcases h1 with rfl | rfl <;> rcases h2' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl (key _ (Or.inl rfl)).symm
    · exact Or.inr (key _ (Or.inr rfl))
    · exact Or.inr rfl

lemma off_iff {n : ℕ} (s : St n) (k : Fin (2 * n)) (a : Pt n) :
    (∀ b : Pt n, (b.1 = k ∨ b.1 = finRotate _ k) →
      (b.2.val = k.val % 2 ∨ b.2.val = k.val % 2 + 1) → cl s a ≠ cl s b) ↔ Off s k a := by
  constructor
  · intro h
    exact ⟨h (PP k) (Or.inl rfl) (Or.inl rfl), h (QQ k) (Or.inr rfl) (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ b hb1 hb2 h
    rcases touch s k b hb1 hb2 with h3 | h3
    · exact h1 (h.trans h3)
    · exact h2 (h.trans h3)

lemma Mrg.off {n : ℕ} {X Y : St n} {k : Fin (2 * n)} (h : Mrg X Y (PP k) (QQ k)) (a : Pt n) :
    Off Y k a ↔ Off X k a := by
  unfold Off
  have h1 := h.2 a (PP k)
  have h2 := h.2 a (QQ k)
  rw [ne_eq, ne_eq, h1, h2]
  tauto

lemma Mrg.pq {n : ℕ} {X Y : St n} {p q : Pt n} (h : Mrg X Y p q) : cl Y p = cl Y q :=
  (h.2 p q).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)

/-- `Edge` with a shift `c` of the quantum degree. -/
def EJ {n : ℕ} (c : ℤ) (e e' : Enhanced n) (k : Fin (2 * n)) : Prop :=
  e.1 k = false ∧ e'.1 = Function.update e.1 k true ∧ qdeg e' = qdeg e + c ∧
    ∀ a, Off e.1 k a → lab e' a = lab e a

lemma edge_eq {n : ℕ} (e e' : Enhanced n) (k : Fin (2 * n)) : Edge e e' k ↔ EJ 0 e e' k := by
  unfold Edge EJ
  rw [add_zero]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun a => ?_
  rw [← off_iff]; rfl

lemma ej_merge {n : ℕ} {c : ℤ} {e e' : Enhanced n} {k : Fin (2 * n)} (hk : e.1 k = false)
    (hu : e'.1 = Function.update e.1 k true) (hM : Mrg e.1 e'.1 (PP k) (QQ k)) :
    EJ c e e' k ↔ (∀ a, Off e.1 k a → lab e' a = lab e a) ∧
      vl (lab e' (PP k)) = vl (lab e (PP k)) + vl (lab e (QQ k)) - 1 + c := by
  unfold EJ
  rw [and_iff_right hk, and_iff_right hu, and_comm]
  refine and_congr_right fun h => ?_
  have h1 := dg_mrg hM (fun a h1 h2 => (h a ⟨h1, h2⟩).symm)
  rw [qdeg_eq, qdeg_eq, hdeg_up hk hu]
  constructor <;> intro h2 <;> linarith

lemma ej_split {n : ℕ} {c : ℤ} {e e' : Enhanced n} {k : Fin (2 * n)} (hk : e.1 k = false)
    (hu : e'.1 = Function.update e.1 k true) (hM : Mrg e'.1 e.1 (PP k) (QQ k)) :
    EJ c e e' k ↔ (∀ a, Off e.1 k a → lab e' a = lab e a) ∧
      vl (lab e' (PP k)) + vl (lab e' (QQ k)) = vl (lab e (PP k)) - 1 + c := by
  unfold EJ
  rw [and_iff_right hk, and_iff_right hu, and_comm]
  refine and_congr_right fun h => ?_
  have h1 := dg_mrg hM (fun a h1 h2 => h a ((hM.off a).2 ⟨h1, h2⟩))
  rw [qdeg_eq, qdeg_eq, hdeg_up hk hu]
  constructor <;> intro h2 <;> linarith

/-- The sign. -/
def sg {n : ℕ} (s : St n) (k : Fin (2 * n)) : ℚ :=
  (-1) ^ (Finset.univ.filter fun l => l < k ∧ s l = true).card

open Classical in
noncomputable def dJ (n : ℕ) (c : ℤ) : (Enhanced n → ℚ) →ₗ[ℚ] (Enhanced n → ℚ) :=
  Matrix.mulVecLin fun e' e => ∑ k, if EJ c e e' k then sg e.1 k else 0

lemma d_eq (n : ℕ) : d n = dJ n 0 := by
  classical
  unfold d dJ
  congr 1
  funext e' e
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [edge_eq, sg]

open Classical in
lemma dJ_apply {n : ℕ} (c : ℤ) (f : Enhanced n → ℚ) (e' : Enhanced n) :
    dJ n c f e' = ∑ e, ∑ k, if EJ c e e' k then sg e.1 k * f e else 0 := by
  change ∑ e, (∑ k, if EJ c e e' k then sg e.1 k else 0) * f e = _
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-! ### Lee's deformation in the idempotent basis -/

/-- Value of `x` or `1` at an idempotent. -/
def ww (b c : Bool) : ℚ := if b = false ∧ c = false then -1 else 1

noncomputable def ch {n : ℕ} {s : St n} (ε φ : Circle s → Bool) : ℚ := ∏ c, ww (ε c) (φ c)

open Classical in
lemma ch_orth {n : ℕ} {s : St n} (ε ε' : Circle s → Bool) :
    ∑ φ : Circle s → Bool, ch ε φ * ch φ ε' =
      if ε = ε' then 2 ^ Fintype.card (Circle s) else 0 := by
  have h1 : ∀ φ : Circle s → Bool, ch ε φ * ch φ ε' = ∏ c, (ww (ε c) (φ c) * ww (φ c) (ε' c)) :=
    fun φ => (Finset.prod_mul_distrib).symm
  rw [Finset.sum_congr rfl fun φ _ => h1 φ]
  have h2 := (Finset.prod_univ_sum (fun _ : Circle s => (Finset.univ : Finset Bool))
    (fun c b => ww (ε c) b * ww b (ε' c))).symm
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  have h3 : ∀ x y : Bool, ∑ b : Bool, ww x b * ww b y = if x = y then 2 else 0 := by
    intro x y; cases x <;> cases y <;> (simp [ww]; try norm_num)
  simp only [h3]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

noncomputable def mns {n : ℕ} (e : Enhanced n) : ℕ := ∑ c : Circle e.1, if e.2 c = false then 1 else 0

/-- Number of crossings with `s k = true` and colour `-`. -/
def mk1 {n : ℕ} (s : St n) (F : Pt n → Bool) : ℕ :=
  ∑ k, if s k = true ∧ F (PP k) = false then 1 else 0

def ones {n : ℕ} (s : St n) : ℕ := ∑ k, if s k = true then 1 else 0

/-- The gauge factor. -/
noncomputable def kap {n : ℕ} (e : Enhanced n) : ℚ :=
  2 ^ ((Fintype.card (Circle e.1) + ones e.1) / 2) * (-1) ^ ((mns e + mk1 e.1 (lab e)) / 2)

lemma kap_ne {n : ℕ} (e : Enhanced n) : kap e ≠ 0 := by unfold kap; positivity

lemma sum_up {n : ℕ} {s s' : St n} {k : Fin (2 * n)} (hk : s k = false)
    (hs : s' = Function.update s k true) (P : Fin (2 * n) → Prop) [DecidablePred P] :
    (∑ j, if s' j = true ∧ P j then 1 else 0) =
      (∑ j, if s j = true ∧ P j then 1 else 0) + if P k then 1 else 0 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ (fun j => if s j = true ∧ P j then 1 else 0)
      (Finset.mem_univ k)]
  have : ∑ x ∈ Finset.univ.erase k, (if s' x = true ∧ P x then 1 else 0) =
      ∑ x ∈ Finset.univ.erase k, (if s x = true ∧ P x then 1 else 0) :=
    Finset.sum_congr rfl fun j hj => by
      rw [hs, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  simp [hs, hk]
  ring

lemma ones_up {n : ℕ} {s s' : St n} {k : Fin (2 * n)} (hk : s k = false)
    (hs : s' = Function.update s k true) : ones s' = ones s + 1 := by
  have := sum_up hk hs (fun _ => True)
  simpa [ones] using this

/-- The structure constant of the edge at `k`. -/
noncomputable def coe1 {n : ℕ} (s s' : St n) (k : Fin (2 * n)) (F : Pt n → Bool) : ℚ :=
  open Classical in if Mrg s s' (PP k) (QQ k) then 1 else if F (PP k) = false then -2 else 2

lemma mrg_asymm {n : ℕ} {X Y : St n} {p q : Pt n} (h : Mrg X Y p q) : ¬ Mrg Y X p q := by
  intro h'
  have := card_mrg h
  have := card_mrg h'
  omega

lemma mns_mrg {n : ℕ} {e e' : Enhanced n} {p q : Pt n} (h : Mrg e.1 e'.1 p q)
    (hl : lab e = lab e') :
    mns e = mns e' + if lab e p = false then 1 else 0 := by
  obtain ⟨R, h1, h2⟩ := h.sum (fun c => if e.2 c = false then 1 else 0)
    (fun c => if e'.2 c = false then 1 else 0)
    (fun a _ _ => by
      have : e.2 (cl e.1 a) = e'.2 (cl e'.1 a) := congrFun hl a
      rw [this])
  have hq : lab e q = lab e p := by
    rw [hl]; exact (lab_congr e' h.pq).symm
  have h3 : e'.2 (cl e'.1 p) = lab e p := by rw [hl]; rfl
  have h4 : e.2 (cl e.1 p) = lab e p := rfl
  have h5 : e.2 (cl e.1 q) = lab e p := hq
  unfold mns
  rw [h1, h2, h3, h4, h5]
  ring

lemma kap_up {n : ℕ} (hn : 1 ≤ n) {e e' : Enhanced n} {k : Fin (2 * n)} (hk : e.1 k = false)
    (hs : e'.1 = Function.update e.1 k true) (hl : lab e = lab e') :
    kap e' = coe1 e.1 e'.1 k (lab e) * kap e := by
  classical
  have h1 := ones_up hk hs
  have h2 : mk1 e'.1 (lab e') = mk1 e.1 (lab e) + if lab e (PP k) = false then 1 else 0 := by
    unfold mk1
    rw [← hl]
    exact sum_up hk hs (fun j => lab e (PP j) = false)
  have hf := fact hn hk
  rw [← hs] at hf
  unfold kap coe1
  rcases hf with hM | hM
  · rw [if_pos hM, h2, h1, card_mrg hM, mns_mrg hM hl, one_mul]
    congr 3 <;> ring
  · rw [if_neg (mrg_asymm hM), h2, h1, card_mrg hM, mns_mrg hM hl.symm, ← hl]
    rw [show Fintype.card (Circle e.1) + 1 + (ones e.1 + 1) =
      Fintype.card (Circle e.1) + ones e.1 + 2 by ring, Nat.add_div_right _ two_pos]
    split_ifs with h
    · rw [show mns e + 1 + (mk1 e.1 (lab e) + 1) = mns e + mk1 e.1 (lab e) + 2 by ring,
        Nat.add_div_right _ two_pos, pow_succ, pow_succ]
      ring
    · rw [add_zero, add_zero, pow_succ]
      ring

open Classical in
/-- Lee's differential, `x² = 1`. -/
noncomputable def DL (n : ℕ) : (Enhanced n → ℚ) →ₗ[ℚ] (Enhanced n → ℚ) := dJ n 0 + dJ n 4

def LE {n : ℕ} (e e' : Enhanced n) (k : Fin (2 * n)) : Prop := EJ 0 e e' k ∨ EJ 4 e e' k

open Classical in
lemma DL_apply {n : ℕ} (f : Enhanced n → ℚ) (e' : Enhanced n) :
    DL n f e' = ∑ e, ∑ k, if LE e e' k then sg e.1 k * f e else 0 := by
  unfold DL
  rw [LinearMap.add_apply, Pi.add_apply, dJ_apply, dJ_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold LE
  by_cases h0 : EJ 0 e e' k
  · have h4 : ¬ EJ 4 e e' k := fun h4 => by
      have := h0.2.2.1; have := h4.2.2.1; omega
    simp [h0, h4]
  · simp [h0]

lemma vl_inj {a b : Bool} (h : vl a = vl b) : a = b := by
  revert h; cases a <;> cases b <;> simp [vl]

open Classical in
/-- The local computation behind the change of basis. -/
lemma local_sum {n : ℕ} (hn : 1 ≤ n) {s s' : St n} {k : Fin (2 * n)} (hk : s k = false)
    (hs : s' = Function.update s k true) (ε : Circle s → Bool) (φ : Circle s' → Bool) :
    ∑ ε' : Circle s' → Bool, (if LE ⟨s, ε⟩ ⟨s', ε'⟩ k then ch ε' φ else 0) =
      if hF : InvF s (lab ⟨s', φ⟩) then
        coe1 s s' k (lab ⟨s', φ⟩) * ch ε (fib hF) else 0 := by
  have hf := fact hn hk
  rw [← hs] at hf
  set F := lab ⟨s', φ⟩ with hFdef
  have hF' : InvF s' F := lab_inv ⟨s', φ⟩
  set x := lab (⟨s, ε⟩ : Enhanced n) (PP k) with hx
  set y := lab (⟨s, ε⟩ : Enhanced n) (QQ k) with hy
  rcases hf with hM | hM
  · -- merge
    have hF : InvF s F := fun a b hab =>
      cl_eq.1 ((hM.2 a b).2 (Or.inl (Quot.sound hab))) F hF'
    rw [dif_pos hF, coe1, if_pos hM, one_mul]
    have hG : InvF s' (fun a => if Off s k a then lab (⟨s, ε⟩ : Enhanced n) a else (x == y)) := by
      intro a b hab
      have h1 : cl s' a = cl s' b := Quot.sound hab
      have h2 : Off s k a ↔ Off s k b := by
        rw [← hM.off, ← hM.off]; unfold Off; rw [h1]
      dsimp only
      by_cases ha : Off s k a
      · rw [if_pos ha, if_pos (h2.1 ha)]
        rcases (hM.2 a b).1 h1 with h3 | h3
        · exact lab_congr (⟨s, ε⟩ : Enhanced n) h3
        · exact absurd h3.1 (by unfold Off at ha; tauto)
      · rw [if_neg ha, if_neg (fun h => ha (h2.2 h))]
    set e0 : Circle s' → Bool := (mkE s' _ hG).2 with he0
    have hoffp : ¬ Off s k (PP k) := fun h => h.1 rfl
    have hu : ∀ ε', LE ⟨s, ε⟩ ⟨s', ε'⟩ k ↔ ε' = e0 := by
      intro ε'
      unfold LE
      rw [ej_merge (e := ⟨s, ε⟩) (e' := ⟨s', ε'⟩) hk hs hM,
        ej_merge (e := ⟨s, ε⟩) (e' := ⟨s', ε'⟩) hk hs hM, ← and_or_left]
      constructor
      · rintro ⟨h1, h2⟩
        have : (⟨s', ε'⟩ : Enhanced n) = ⟨s', e0⟩ := by
          refine ext_lab rfl ?_
          have hp : lab (⟨s', ε'⟩ : Enhanced n) (PP k) = (x == y) := by
            rw [← hx, ← hy] at h2
            revert h2
            cases lab (⟨s', ε'⟩ : Enhanced n) (PP k) <;> cases x <;> cases y <;> simp [vl]
          funext a
          change _ = if Off s k a then lab (⟨s, ε⟩ : Enhanced n) a else (x == y)
          by_cases ha : Off s k a
          · rw [if_pos ha]; exact h1 a ha
          · rw [if_neg ha, ← hp]
            refine lab_congr (⟨s', ε'⟩ : Enhanced n) ((hM.2 a (PP k)).2 (Or.inr ⟨?_, Or.inl rfl⟩))
            unfold Off at ha; tauto
        exact eq_of_heq (Sigma.mk.inj this).2
      · rintro rfl
        have e1 : lab (⟨s', e0⟩ : Enhanced n) =
          (fun a => if Off s k a then lab (⟨s, ε⟩ : Enhanced n) a else (x == y)) := rfl
        rw [e1, ← hx, ← hy]
        refine ⟨fun a ha => if_pos ha, ?_⟩
        dsimp only
        rw [if_neg hoffp]
        cases x <;> cases y <;> simp [vl]
    simp only [hu]
    rw [Finset.sum_ite_eq' Finset.univ e0, if_pos (Finset.mem_univ _)]
    obtain ⟨R, h1, h2⟩ := hM.prod (fun c => ww (ε c) ((fib hF) c)) (fun c => ww (e0 c) (φ c))
      (fun a h1 h2 => by
        have : e0 (cl s' a) = lab (⟨s, ε⟩ : Enhanced n) a := if_pos ⟨h1, h2⟩
        rw [this]; rfl)
    unfold ch
    rw [h1, h2]
    have a1 : e0 (cl s' (PP k)) = (x == y) := if_neg hoffp
    have a2 : φ (cl s' (PP k)) = F (PP k) := rfl
    have a3 : (fib hF) (cl s (PP k)) = F (PP k) := rfl
    have a4 : (fib hF) (cl s (QQ k)) = F (PP k) := (lab_congr (⟨s', φ⟩ : Enhanced n) hM.pq).symm
    have a5 : ε (cl s (PP k)) = x := rfl
    have a6 : ε (cl s (QQ k)) = y := rfl
    rw [a1, a2, a3, a4, a5, a6, ← mul_assoc]
    congr 1
    cases x <;> cases y <;> cases F (PP k) <;> simp [ww]
  · -- split
    have hxy : y = x := (lab_congr (⟨s, ε⟩ : Enhanced n) hM.pq).symm
    have hG : ∀ z : Bool, InvF s' (fun a => if Off s k a then lab (⟨s, ε⟩ : Enhanced n) a else
        if cl s' a = cl s' (PP k) then z else xor z x) := by
      intro z a b hab
      have h1 : cl s' a = cl s' b := Quot.sound hab
      have h2 : Off s k a ↔ Off s k b := by
        rw [hM.off, hM.off]; unfold Off; rw [h1]
      dsimp only
      rw [h1]
      by_cases ha : Off s k a
      · rw [if_pos ha, if_pos (h2.1 ha)]
        exact lab_congr (⟨s, ε⟩ : Enhanced n) ((hM.2 a b).2 (Or.inl h1))
      · rw [if_neg ha, if_neg (fun h => ha (h2.2 h))]
    set e0 : Bool → (Circle s' → Bool) := fun z => (mkE s' _ (hG z)).2 with he0
    have hoffp : ¬ Off s k (PP k) := fun h => h.1 rfl
    have hoffq : ¬ Off s k (QQ k) := fun h => h.2 rfl
    have v1 : ∀ z, e0 z (cl s' (PP k)) = z := fun z => by
      change (if Off s k (PP k) then _ else _) = z
      rw [if_neg hoffp, if_pos rfl]
    have v2 : ∀ z, e0 z (cl s' (QQ k)) = xor z x := fun z => by
      change (if Off s k (QQ k) then _ else _) = xor z x
      rw [if_neg hoffq, if_neg hM.1.symm]
    have v3 : ∀ z a, Off s k a → e0 z (cl s' a) = lab (⟨s, ε⟩ : Enhanced n) a := fun z a ha =>
      if_pos ha
    have hu : ∀ ε', LE ⟨s, ε⟩ ⟨s', ε'⟩ k ↔ ∃ z, e0 z = ε' := by
      intro ε'
      unfold LE
      rw [ej_split (e := ⟨s, ε⟩) (e' := ⟨s', ε'⟩) hk hs hM,
        ej_split (e := ⟨s, ε⟩) (e' := ⟨s', ε'⟩) hk hs hM, ← and_or_left]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨ε' (cl s' (PP k)), ?_⟩
        have h3 : ε' (cl s' (QQ k)) = xor (ε' (cl s' (PP k))) x := by
          have e1 : lab (⟨s', ε'⟩ : Enhanced n) (PP k) = ε' (cl s' (PP k)) := rfl
          have e2 : lab (⟨s', ε'⟩ : Enhanced n) (QQ k) = ε' (cl s' (QQ k)) := rfl
          rw [e1, e2, ← hx] at h2
          revert h2
          cases ε' (cl s' (PP k)) <;> cases ε' (cl s' (QQ k)) <;> cases x <;> simp [vl]
        funext c
        induction c using Quot.ind with | _ a =>
        by_cases ha : Off s k a
        · exact (v3 _ a ha).trans (h1 a ha).symm
        · have ha' : ¬ Off s' k a := fun h => ha ((hM.off a).2 h)
          have : cl s' a = cl s' (PP k) ∨ cl s' a = cl s' (QQ k) := by
            unfold Off at ha'; tauto
          change e0 _ (cl s' a) = ε' (cl s' a)
          rcases this with h | h
          · rw [h, v1]
          · rw [h, v2, h3]
      · rintro ⟨z, rfl⟩
        refine ⟨fun a ha => v3 z a ha, ?_⟩
        have e1 : lab (⟨s', e0 z⟩ : Enhanced n) (PP k) = z := v1 z
        have e2 : lab (⟨s', e0 z⟩ : Enhanced n) (QQ k) = xor z x := v2 z
        rw [e1, e2, ← hx]
        cases z <;> cases x <;> simp [vl]
    have hinj : Function.Injective e0 := fun z z' h => by rw [← v1 z, ← v1 z', h]
    have hsum : ∑ ε' : Circle s' → Bool, (if LE ⟨s, ε⟩ ⟨s', ε'⟩ k then ch ε' φ else 0) =
        ∑ z : Bool, ch (e0 z) φ := by
      rw [← Finset.sum_filter, ← Finset.sum_image (f := fun ε' => ch ε' φ) (g := e0)
        (s := Finset.univ) (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ε'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hu]
    rw [hsum]
    set ψ : Circle s → Bool := fun c => φ (cl s' (Quot.out c)) with hψ
    have hψ1 : ∀ a, Off s k a → ψ (cl s a) = φ (cl s' a) := by
      intro a ha
      have h1 : cl s (Quot.out (cl s a)) = cl s a := Quot.out_eq (cl s a)
      have h2 : cl s' (Quot.out (cl s a)) = cl s' a := by
        rcases (hM.2 _ _).1 h1 with h | h
        · exact h
        · exact absurd h.2 (by have := (hM.off a).1 ha; unfold Off at this; tauto)
      rw [hψ]
      exact congrArg φ h2
    have hc : ∀ z, ch (e0 z) φ = ww z (F (PP k)) * (ww (xor z x) (F (QQ k)) *
        (ww x (ψ (cl s (PP k))) * ch ε ψ)) := by
      intro z
      obtain ⟨R, h1, h2⟩ := hM.prod (fun c => ww (e0 z c) (φ c)) (fun c => ww (ε c) (ψ c))
        (fun a h1 h2 => by
          have ha : Off s k a := (hM.off a).2 ⟨h1, h2⟩
          rw [v3 z a ha, hψ1 a ha]; rfl)
      have h3 : ww x (ψ (cl s (PP k))) * ww x (ψ (cl s (PP k))) = 1 := by
        cases x <;> cases ψ (cl s (PP k)) <;> simp [ww]
      have h4 : ε (cl s (PP k)) = x := rfl
      unfold ch
      rw [h1, h2, v1, v2, h4, ← mul_assoc (ww x _) (ww x _), h3, one_mul]
      rfl
    rw [Fintype.sum_bool, hc, hc]
    split_ifs with hF
    · have hψF : ψ = (fib hF) := by
        funext c
        have h1 : cl s (Quot.out c) = c := Quot.out_eq c
        conv_rhs => rw [← h1]
        rfl
      have hq : F (QQ k) = F (PP k) := (cl_eq.1 hM.pq F hF).symm
      have hp : ψ (cl s (PP k)) = F (PP k) := by rw [hψF]; rfl
      rw [coe1, if_neg (mrg_asymm hM), ← hψF, hq, hp]
      cases x <;> cases F (PP k) <;> simp [ww] <;> ring
    · have hpq : F (PP k) ≠ F (QQ k) := by
        intro h
        apply hF
        intro a b hab
        have hF2 := fun {a b} (h : cl s' a = cl s' b) => cl_eq.1 h F hF'
        rcases (hM.2 a b).1 (Quot.sound hab) with h1 | ⟨h1, h2⟩
        · exact hF2 h1
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [hF2 h1, hF2 h2]
          · exact h
          · exact h.symm
      revert hpq
      cases x <;> cases F (PP k) <;> cases F (QQ k) <;> cases ψ (cl s (PP k)) <;> simp [ww]

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

open Classical in
lemma sumE {n : ℕ} (g : Enhanced n → ℚ) :
    ∑ e, g e = ∑ s : St n, ∑ ε : Circle s → Bool, g ⟨s, ε⟩ := by
  refine Eq.trans ?_ (@Fintype.sum_sigma (St n) (fun s => Circle s → Bool) ℚ _ _ _ g)
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

lemma ww_comm (a b : Bool) : ww a b = ww b a := by cases a <;> cases b <;> simp [ww]

lemma ch_comm {n : ℕ} {s : St n} (ε φ : Circle s → Bool) : ch ε φ = ch φ ε :=
  Finset.prod_congr rfl fun _ _ => ww_comm _ _

open Classical in
/-- The change of basis. -/
noncomputable def TF {n : ℕ} (f : Enhanced n → ℚ) (s : St n) (F : Pt n → Bool) : ℚ :=
  if hF : InvF s F then (kap (mkE s F hF))⁻¹ * ∑ ε : Circle s → Bool, ch ε (fib hF) * f ⟨s, ε⟩
  else 0

lemma TF_not {n : ℕ} (f : Enhanced n → ℚ) {s : St n} {F : Pt n → Bool} (h : ¬ InvF s F) :
    TF f s F = 0 := dif_neg h

lemma mkE_lab {n : ℕ} (e : Enhanced n) (h : InvF e.1 (lab e)) : mkE e.1 (lab e) h = e :=
  ext_lab rfl rfl

open Classical in
lemma TF_inv {n : ℕ} (f : Enhanced n → ℚ) (s : St n) (ε : Circle s → Bool) :
    2 ^ Fintype.card (Circle s) * f ⟨s, ε⟩ =
      ∑ φ : Circle s → Bool, ch ε φ * (kap ⟨s, φ⟩ * TF f s (lab ⟨s, φ⟩)) := by
  classical
  have h1 : ∀ φ : Circle s → Bool, kap ⟨s, φ⟩ * TF f s (lab ⟨s, φ⟩) =
      ∑ ε' : Circle s → Bool, ch ε' φ * f ⟨s, ε'⟩ := by
    intro φ
    have h : mkE s (lab ⟨s, φ⟩) (lab_inv ⟨s, φ⟩) = ⟨s, φ⟩ :=
      mkE_lab (⟨s, φ⟩ : Enhanced n) (lab_inv ⟨s, φ⟩)
    have h' : fib (lab_inv ⟨s, φ⟩) = φ := eq_of_heq (Sigma.mk.inj h).2
    have h'' : TF f s (lab ⟨s, φ⟩) = (kap (mkE s (lab ⟨s, φ⟩) (lab_inv ⟨s, φ⟩)))⁻¹ *
        ∑ ε : Circle s → Bool, ch ε (fib (lab_inv ⟨s, φ⟩)) * f ⟨s, ε⟩ := dif_pos _
    rw [h'', h, h', ← mul_assoc, mul_inv_cancel₀ (kap_ne _), one_mul]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ ε' : Circle s → Bool, ∑ φ : Circle s → Bool, ch ε φ * (ch ε' φ * f ⟨s, ε'⟩) =
      (if ε = ε' then 2 ^ Fintype.card (Circle s) else 0) * f ⟨s, ε'⟩ := by
    intro ε'
    rw [← ch_orth, Finset.sum_mul]
    exact Finset.sum_congr rfl fun φ _ => by rw [ch_comm ε' φ]; ring
  simp only [h2, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma TF_inj {n : ℕ} {f g : Enhanced n → ℚ} (h : ∀ s F, TF f s F = TF g s F) : f = g := by
  funext e
  obtain ⟨s, ε⟩ := e
  have h1 := TF_inv f s ε
  have h2 := TF_inv g s ε
  simp only [h] at h1
  rw [← h2] at h1
  exact mul_left_cancel₀ (by positivity) h1

lemma TF_surj {n : ℕ} (G : St n → (Pt n → Bool) → ℚ) (hG : ∀ s F, ¬ InvF s F → G s F = 0) :
    ∃ f : Enhanced n → ℚ, (∀ s F, TF f s F = G s F) ∧
      ∀ s, (∀ F, G s F = 0) → ∀ ε, f ⟨s, ε⟩ = 0 := by
  classical
  refine ⟨fun e => (2 ^ Fintype.card (Circle e.1))⁻¹ * ∑ φ : Circle e.1 → Bool,
    ch e.2 φ * (kap ⟨e.1, φ⟩ * G e.1 (lab ⟨e.1, φ⟩)), fun s F => ?_, fun s hs ε => ?_⟩
  · by_cases hF : InvF s F
    · rw [TF, dif_pos hF]
      change (kap (mkE s F hF))⁻¹ * ∑ ε : Circle s → Bool, ch ε (fib hF) *
        ((2 ^ Fintype.card (Circle s))⁻¹ * ∑ φ : Circle s → Bool,
          ch ε φ * (kap ⟨s, φ⟩ * G s (lab ⟨s, φ⟩))) = _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∀ φ : Circle s → Bool, ∑ ε : Circle s → Bool, (kap (mkE s F hF))⁻¹ *
          (ch ε (fib hF) * ((2 ^ Fintype.card (Circle s))⁻¹ *
            (ch ε φ * (kap ⟨s, φ⟩ * G s (lab ⟨s, φ⟩))))) =
          (if (fib hF) = φ then 2 ^ Fintype.card (Circle s) else 0) *
            ((kap (mkE s F hF))⁻¹ * (2 ^ Fintype.card (Circle s))⁻¹ *
              (kap ⟨s, φ⟩ * G s (lab ⟨s, φ⟩))) := by
        intro φ
        rw [← ch_orth, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ε _ => by rw [ch_comm ε (fib hF)]; ring
      simp only [h2, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
      have h3 := kap_ne (mkE s F hF)
      have h4 : kap ⟨s, (fib hF)⟩ = kap (mkE s F hF) := rfl
      have h5 : lab (⟨s, (fib hF)⟩ : Enhanced n) = F := rfl
      rw [h4, h5]
      field_simp
    · rw [TF_not _ hF, hG s F hF]
  · simp [hs]

lemma TF_zero {n : ℕ} {f : Enhanced n → ℚ} {s : St n} (h : ∀ ε, f ⟨s, ε⟩ = 0) (F : Pt n → Bool) :
    TF f s F = 0 := by
  unfold TF
  split_ifs
  · simp [h]
  · rfl

lemma sg_upd_not {n : ℕ} (s : St n) {k l : Fin (2 * n)} (b : Bool) (h : ¬ k < l) :
    sg (Function.update s k b) l = sg s l := by
  unfold sg
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hj => ?_
  rw [Function.update_of_ne]
  rintro rfl
  exact h hj

lemma sg_upd_true {n : ℕ} (s : St n) {k l : Fin (2 * n)} (h : k < l) (hs : s k = false) :
    sg (Function.update s k true) l = -sg s l := by
  classical
  unfold sg
  have : (Finset.univ.filter fun j => j < l ∧ Function.update s k true j = true) =
      insert k (Finset.univ.filter fun j => j < l ∧ s j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hj : j = k
    · subst hj; simp [h]
    · simp [hj]
  rw [this, Finset.card_insert_of_notMem (by simp [hs]), pow_succ]
  ring

lemma sg_upd_false {n : ℕ} (s : St n) {k l : Fin (2 * n)} (h : k < l) (hs : s k = true) :
    sg (Function.update s k false) l = -sg s l := by
  have := sg_upd_true (Function.update s k false) h (Function.update_self _ _ _)
  rw [Function.update_idem, ← hs, Function.update_eq_self] at this
  rw [this, neg_neg]

lemma sg_sq {n : ℕ} (s : St n) (k : Fin (2 * n)) : sg s k * sg s k = 1 := by
  unfold sg
  rw [← mul_pow]; norm_num

lemma upd_back {n : ℕ} {s : St n} {k : Fin (2 * n)} (hs : s k = true) :
    s = Function.update (Function.update s k false) k true := by
  rw [Function.update_idem, ← hs, Function.update_eq_self]

lemma coe1_ne {n : ℕ} (s s' : St n) (k : Fin (2 * n)) (F : Pt n → Bool) : coe1 s s' k F ≠ 0 := by
  unfold coe1
  split_ifs <;> norm_num

open Classical in
lemma TF_DL {n : ℕ} (hn : 1 ≤ n) (f : Enhanced n → ℚ) {s' : St n} {F : Pt n → Bool}
    (hF : InvF s' F) : TF (DL n f) s' F =
      ∑ k, if s' k = true then sg s' k * TF f (Function.update s' k false) F else 0 := by
  rw [TF, dif_pos hF]
  set φ : Circle s' → Bool := fib hF with hφ
  have h1 : ∀ ε' : Circle s' → Bool, ch ε' φ * DL n f ⟨s', ε'⟩ = ∑ k, ∑ s : St n,
      ∑ ε : Circle s → Bool, sg s k * f ⟨s, ε⟩ *
        (if LE ⟨s, ε⟩ ⟨s', ε'⟩ k then ch ε' φ else 0) := by
    intro ε'
    rw [DL_apply, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sumE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun ε' _ => h1 ε', Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  by_cases hk : s' k = true
  · rw [if_pos hk, Finset.sum_eq_single (Function.update s' k false)]
    · rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      have h2 := fun ε => local_sum hn (s := Function.update s' k false) (s' := s') (k := k)
        (Function.update_self _ _ _) (upd_back hk) ε φ
      rw [Finset.sum_congr rfl fun ε _ => by rw [h2 ε]]
      have h3 : lab (⟨s', φ⟩ : Enhanced n) = F := rfl
      simp only [h3]
      by_cases hF0 : InvF (Function.update s' k false) F
      · have h4 := kap_up hn (e := mkE (Function.update s' k false) F hF0) (e' := mkE s' F hF)
          (k := k) (Function.update_self _ _ _) (upd_back hk) rfl
        rw [TF, dif_pos hF0]
        simp only [dif_pos hF0]
        rw [h4, sg_upd_not s' false (lt_irrefl k)]
        have h5 := kap_ne (mkE (Function.update s' k false) F hF0)
        have h6 := coe1_ne (Function.update s' k false) s' k F
        simp only [mkE_fst, lab_mkE]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => ?_
        field_simp
        rfl
      · rw [TF_not _ hF0]
        simp only [dif_neg hF0]
        simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun ε' _ => Finset.sum_eq_zero fun ε _ => ?_
      rw [if_neg, mul_zero]
      intro h
      apply hs
      have h2 : s k = false ∧ s' = Function.update s k true := by
        rcases h with h | h <;> exact ⟨h.1, h.2.1⟩
      rw [h2.2, Function.update_idem, ← h2.1, Function.update_eq_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hk]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun ε' _ =>
      Finset.sum_eq_zero fun ε _ => ?_)
    rw [if_neg, mul_zero]
    intro h
    apply hk
    have h2 : s' = Function.update s k true := by
      rcases h with h | h <;> exact h.2.1
    rw [h2, Function.update_self]

/-- Compatibility of a colouring with the `b`-smoothing at `k`. -/
def InvL {n : ℕ} (b : Bool) (k : Fin (2 * n)) (F : Pt n → Bool) : Prop :=
  LM (fun _ => b) k (fun p => F (k, p)) (fun p => F (finRotate _ k, p)) = 1

lemma invF_iff' {n : ℕ} (s : St n) (F : Pt n → Bool) : InvF s F ↔ ∀ k, InvL (s k) k F := by
  rw [invF_iff]
  refine forall_congr' fun k => ?_
  unfold InvL
  rw [LM_congr (s := s) (t := fun _ => s k) rfl]

lemma DL_sq {n : ℕ} (hn : 1 ≤ n) (f : Enhanced n → ℚ) : DL n (DL n f) = 0 := by
  classical
  refine TF_inj fun s F => ?_
  rw [TF_zero (f := 0) (fun _ => rfl)]
  by_cases hF : InvF s F
  swap
  · exact TF_not _ hF
  rw [TF_DL hn _ hF]
  set t : Fin (2 * n) → Fin (2 * n) → ℚ := fun k l => if s k = true ∧ s l = true ∧ k ≠ l then
    sg s k * (sg (Function.update s k false) l *
      TF f (Function.update (Function.update s k false) l false) F) else 0 with ht
  have h1 : ∀ k, (if s k = true then sg s k * TF (DL n f) (Function.update s k false) F else 0) =
      ∑ l, t k l := by
    intro k
    by_cases hk : s k = true
    swap
    · rw [if_neg hk]; symm
      exact Finset.sum_eq_zero fun l _ => if_neg fun h => hk h.1
    rw [if_pos hk]
    by_cases hF1 : InvF (Function.update s k false) F
    · rw [TF_DL hn _ hF1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = k
      · subst hl; simp [ht]
      · rw [Function.update_of_ne hl]
        simp only [ht, hk, true_and, ne_eq, Ne.symm hl, not_false_eq_true, and_true]
        split_ifs <;> simp
    · rw [TF_not _ hF1, mul_zero]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [ht]
      split_ifs with h
      · rw [TF_not, mul_zero, mul_zero]
        intro h2
        apply hF1
        rw [invF_iff'] at h2 hF ⊢
        intro j
        by_cases hj : j = l
        · subst hj
          rw [Function.update_of_ne (Ne.symm h.2.2)]; exact hF j
        · have := h2 j
          rwa [Function.update_of_ne hj] at this
      · rfl
  rw [Finset.sum_congr rfl fun k _ => h1 k]
  have h2 : ∀ k l, t k l = -t l k := by
    have h3 : ∀ k l, l < k → t k l = -t l k := by
      intro k l hlk
      simp only [ht]
      by_cases hk : s k = true
      swap
      · simp [hk]
      by_cases hl : s l = true
      swap
      · simp [hl]
      rw [if_pos ⟨hk, hl, hlk.ne'⟩, if_pos ⟨hl, hk, hlk.ne⟩, sg_upd_not s false (not_lt.2 hlk.le),
        sg_upd_false s hlk hl, Function.update_comm hlk.ne]
      ring
    intro k l
    rcases lt_trichotomy l k with h | h | h
    · exact h3 k l h
    · subst h; simp [ht]
    · rw [h3 l k h, neg_neg]
  have h3 : ∑ k, ∑ l, t k l = -∑ k, ∑ l, t k l := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => h2 l k
  linarith

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-! ### Colourings compatible with exactly one state -/

def Ec (i : Fin 2) (f g : Fin 3 → Bool) : Prop :=
  f i.castSucc = f i.succ ∧ g i.castSucc = g i.succ ∧ f (rr i) = g (rr i)

instance (i f g) : Decidable (Ec i f g) := by unfold Ec; infer_instance

def tauF (i : Fin 2) (f : Fin 3 → Bool) : Fin 3 → Bool :=
  fun p => if f i.castSucc = f i.succ ∧ p ≠ rr i then !(f p) else f p

set_option maxRecDepth 100000 in
lemma dec_tau : ∀ (i : Fin 2) (f g : Fin 3 → Bool), ¬ (f = g ∧ Ec i f g) → (f = g ∨ Ec i f g) →
    g = tauF i f ∧ (f = g ↔ f i.castSucc ≠ f i.succ) := by
  decide +kernel

def T3 (f : Fin 3 → Bool) : Fin 3 → Bool := tauF 1 (tauF 0 f)

lemma dec_T3 : ∀ f : Fin 3 → Bool, T3 (T3 (T3 f)) = f := by decide +kernel
lemma dec_T3' : ∀ f : Fin 3 → Bool, T3 f = f →
    (∀ i : Fin 2, f i.castSucc ≠ f i.succ) ∧ ∀ i : Fin 2, tauF i f = f := by decide +kernel

lemma invL_iff {n : ℕ} (b : Bool) (k : Fin (2 * n)) (F : Pt n → Bool) :
    InvL b k F ↔ if (k.val % 2 = 0 ↔ b = false) then
      (fun p => F (k, p)) = (fun p => F (finRotate _ k, p)) else
      Ec (par _ k) (fun p => F (k, p)) (fun p => F (finRotate _ k, p)) := by
  classical
  have : Parallel (fun _ : Fin (2 * n) => b) k ↔ (k.val % 2 = 0 ↔ b = false) := by
    unfold Parallel
    split_ifs with h <;> simp [h]
  unfold InvL
  by_cases h : Parallel (fun _ : Fin (2 * n) => b) k
  · have hk : LM (fun _ : Fin (2 * n) => b) k = 1 := by unfold LM letter; rw [if_pos h]; rfl
    rw [hk, if_pos (this.1 h)]; exact one_one
  · have hk : LM (fun _ : Fin (2 * n) => b) k = E (par _ k) := by
      unfold LM letter; rw [if_neg h]; rfl
    rw [hk, if_neg (fun h' => h (this.2 h'))]; exact E_one

lemma invL_pair {n : ℕ} (k : Fin (2 * n)) (F : Pt n → Bool) :
    (InvL false k F ∧ InvL true k F ↔ (fun p => F (k, p)) = (fun p => F (finRotate _ k, p)) ∧
      Ec (par _ k) (fun p => F (k, p)) (fun p => F (finRotate _ k, p))) ∧
    ∀ b, InvL b k F → (fun p => F (k, p)) = (fun p => F (finRotate _ k, p)) ∨
      Ec (par _ k) (fun p => F (k, p)) (fun p => F (finRotate _ k, p)) := by
  constructor
  · rw [invL_iff, invL_iff]
    by_cases h : k.val % 2 = 0 <;> simp [h, and_comm]
  · intro b
    rw [invL_iff]
    split_ifs
    · exact Or.inl
    · exact Or.inr

lemma rot_val {n : ℕ} (k : Fin (2 * n)) : (finRotate _ k).val = (k.val + 1) % (2 * n) := by
  have hk := k.isLt
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  revert k
  rw [hm]
  intro k _
  rw [finRotate_apply, Fin.val_add]
  rcases m with _ | m
  · simp
  · rfl

lemma ones_odd (n : ℕ) : ∑ k : Fin (2 * n), (if k.val % 2 = 1 then 1 else 0) = n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k % 2 = 1 then 1 else 0)]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [if_neg (by omega), if_pos (by omega)]

lemma unique_deg {n : ℕ} (hn : 1 ≤ n) (hc : Nat.Coprime 3 n) {s : St n} {F : Pt n → Bool}
    (hs : InvF s F) (hno : ∀ k, ¬ (InvL false k F ∧ InvL true k F)) : ones s = n := by
  have hN : 0 < 2 * n := by omega
  set u : ℕ → Fin 3 → Bool := fun m p => F (⟨m % (2 * n), Nat.mod_lt _ hN⟩, p) with hu
  rw [invF_iff'] at hs
  have hstep : ∀ m, u (m + 1) = tauF (par _ (⟨m % (2 * n), Nat.mod_lt _ hN⟩ : Fin (2 * n))) (u m) ∧
      (u m = u (m + 1) ↔ u m (par _ (⟨m % (2 * n), Nat.mod_lt _ hN⟩ : Fin (2 * n))).castSucc ≠
        u m (par _ (⟨m % (2 * n), Nat.mod_lt _ hN⟩ : Fin (2 * n))).succ) := by
    intro m
    set k : Fin (2 * n) := ⟨m % (2 * n), Nat.mod_lt _ hN⟩ with hk
    have h1 : finRotate _ k = ⟨(m + 1) % (2 * n), Nat.mod_lt _ hN⟩ := by
      apply Fin.ext
      rw [rot_val]
      simp [hk, Nat.add_mod]
    have h2 := (invL_pair k F).2 _ (hs k)
    have h3 := fun h => hno k ((invL_pair k F).1.2 h)
    rw [h1] at h2 h3
    exact dec_tau _ _ _ h3 h2
  have hpar : ∀ m i, m % 2 = i.val → par _ (⟨m % (2 * n), Nat.mod_lt _ hN⟩ : Fin (2 * n)) = i := by
    intro m i h
    apply Fin.ext
    change m % (2 * n) % 2 = i.val
    rw [Nat.mod_mul_right_mod, h]
  have h2 : ∀ m, u (2 * m) = T3^[m] (u 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        (hstep _).1, (hstep _).1, hpar (2 * m) 0 (by simp), hpar (2 * m + 1) 1 (by change _ = 1; omega)]
      rfl
  have hper : Function.IsPeriodicPt T3 n (u 0) := by
    change T3^[n] (u 0) = u 0
    rw [← h2]
    simp [hu]
  have hper3 : Function.IsPeriodicPt T3 3 (u 0) := dec_T3 (u 0)
  have h1 := hper3.gcd hper
  rw [hc] at h1
  obtain ⟨h3, h4⟩ := dec_T3' (u 0) h1
  have hconst : ∀ m, u m = u 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [(hstep m).1, ih, h4]
  refine Eq.trans ?_ (ones_odd n)
  unfold ones
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (⟨k.val % (2 * n), Nat.mod_lt _ hN⟩ : Fin (2 * n)) = k :=
    Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have h5 : (fun p => F (k, p)) = (fun p => F (finRotate _ k, p)) := by
    have := (hconst k.val).trans (hconst (k.val + 1)).symm
    have h6 : finRotate _ k = ⟨(k.val + 1) % (2 * n), Nat.mod_lt _ hN⟩ := Fin.ext (rot_val k)
    rw [h6]
    simp only [hu, hk] at this
    exact this
  have h6 := hno k
  rw [(invL_pair k F).1, and_iff_right h5] at h6
  have h7 := hs k
  rw [invL_iff] at h7
  by_cases h8 : (k.val % 2 = 0 ↔ s k = false)
  · by_cases h9 : s k = true
    · rw [if_pos h9, if_pos]
      have : ¬ k.val % 2 = 0 := fun h => by rw [h8.1 h] at h9; simp at h9
      omega
    · rw [if_neg h9, if_neg]
      have := h8.2 (by simpa using h9)
      omega
  · rw [if_neg h8] at h7
    exact absurd h7 h6

lemma hdeg_ones {n : ℕ} (e : Enhanced n) : hdeg e = (ones e.1 : ℤ) - n := by
  unfold hdeg ones
  rw [Finset.card_filter]

lemma ones_down {n : ℕ} {s : St n} {k : Fin (2 * n)} (hk : s k = true) :
    ones s = ones (Function.update s k false) + 1 :=
  ones_up (Function.update_self _ _ _) (upd_back hk)

/-- Lee's complex is exact outside degree `0`. -/
lemma lee_exact {n : ℕ} (hn : 1 ≤ n) (hc : Nat.Coprime 3 n) {i : ℤ} (hi : i ≠ 0)
    (x : Enhanced n → ℚ) (hx : ∀ e, x e ≠ 0 → hdeg e = i) (hD : DL n x = 0) :
    ∃ y : Enhanced n → ℚ, (∀ e, y e ≠ 0 → hdeg e = i - 1) ∧ DL n y = x := by
  classical
  have hG0 : ∀ s F, TF x s F ≠ 0 → (ones s : ℤ) - n = i := by
    intro s F h
    by_contra h1
    apply h
    refine TF_zero (fun ε => ?_) F
    by_contra h2
    exact h1 (by rw [← hx _ h2, hdeg_ones])
  set H : St n → (Pt n → Bool) → ℚ := fun s F =>
    if h : ∃ k, InvL false k F ∧ InvL true k F then
      if s h.choose = false ∧ InvF s F then
        sg s h.choose * TF x (Function.update s h.choose true) F else 0
    else 0 with hH
  have hHinv : ∀ s F, ¬ InvF s F → H s F = 0 := by
    intro s F h
    simp only [hH]
    split_ifs with h1 h2
    · exact absurd h2.2 h
    · rfl
    · rfl
  obtain ⟨y, hy1, hy2⟩ := TF_surj H hHinv
  refine ⟨y, ?_, ?_⟩
  · intro e he
    by_contra h1
    apply he
    obtain ⟨s, ε⟩ := e
    refine hy2 s (fun F => ?_) ε
    simp only [hH]
    split_ifs with h h2
    · refine mul_eq_zero_of_right _ ?_
      by_contra h3
      have h4 := hG0 _ _ h3
      rw [ones_up h2.1 rfl] at h4
      apply h1
      rw [hdeg_ones]
      push_cast at h4
      simp only
      linarith
    · rfl
    · rfl
  · refine TF_inj fun s F => ?_
    by_cases hF : InvF s F
    swap
    · rw [TF_not _ hF, TF_not _ hF]
    rw [TF_DL hn _ hF]
    simp only [hy1]
    by_cases h : ∃ k, InvL false k F ∧ InvL true k F
    swap
    · have h1 : TF x s F = 0 := by
        by_contra h2
        have h3 := hG0 _ _ h2
        rw [unique_deg hn hc hF (not_exists.1 h)] at h3
        apply hi; rw [← h3]; ring
      rw [h1]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [hH, dif_neg h]
      simp
    set k0 := h.choose with hk0
    have hk := h.choose_spec
    rw [← hk0] at hk
    have hbth : ∀ b, InvL b k0 F := fun b => by cases b; exacts [hk.1, hk.2]
    have hinv : ∀ b s, InvF s F → InvF (Function.update s k0 b) F := by
      intro b s hs
      rw [invF_iff'] at hs ⊢
      intro j
      by_cases hj : j = k0
      · subst hj; exact hbth _
      · rw [Function.update_of_ne hj]; exact hs j
    have hHv : ∀ s, H s F = if s k0 = false ∧ InvF s F then
        sg s k0 * TF x (Function.update s k0 true) F else 0 := by
      intro s; simp only [hH, dif_pos h, ← hk0]
    simp only [hHv]
    by_cases hs : s k0 = true
    · rw [Finset.sum_eq_single k0]
      · rw [if_pos hs, if_pos ⟨Function.update_self _ _ _, hinv _ _ hF⟩, ← upd_back hs,
          sg_upd_not s false (lt_irrefl _), ← mul_assoc, sg_sq, one_mul]
      · intro k _ hkk
        rw [Function.update_of_ne (Ne.symm hkk)]
        simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hs' : s k0 = false := by simpa using hs
      have h1 : TF (DL n x) (Function.update s k0 true) F = 0 := by
        rw [hD]; exact TF_zero (fun _ => rfl) F
      rw [TF_DL hn _ (hinv _ _ hF), ← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
        Function.update_self, if_pos rfl, Function.update_idem, ← hs', Function.update_eq_self,
        hs'] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), if_neg hs, zero_add]
      have h2 : ∀ k ∈ Finset.univ.erase k0,
          (if s k = true then sg s k * (if Function.update s k false k0 = false ∧
            InvF (Function.update s k false) F then sg (Function.update s k false) k0 *
              TF x (Function.update (Function.update s k false) k0 true) F else 0) else 0) =
          -sg s k0 * (if Function.update s k0 true k = true then sg (Function.update s k0 true) k *
            TF x (Function.update (Function.update s k0 true) k false) F else 0) := by
        intro k hk1
        have hkk := Finset.ne_of_mem_erase hk1
        rw [Function.update_of_ne hkk, Function.update_of_ne (Ne.symm hkk),
          Function.update_comm hkk]
        by_cases hsk : s k = true
        swap
        · simp [hsk]
        rw [if_pos hsk, if_pos hsk]
        by_cases hik : InvF (Function.update s k false) F
        · rw [if_pos ⟨hs', hik⟩]
          rcases lt_or_gt_of_ne hkk with h3 | h3
          · rw [sg_upd_false s h3 hsk, sg_upd_not s true (not_lt.2 h3.le)]; ring
          · rw [sg_upd_not s false (not_lt.2 h3.le), sg_upd_true s h3 hs']; ring
        · rw [if_neg (fun h => hik h.2), TF_not]
          · simp
          · intro h3
            apply hik
            have h4 := hinv false _ h3
            have h5 : Function.update (Function.update (Function.update s k0 true) k false) k0 false =
                Function.update s k false := by
              funext j
              by_cases h6 : j = k0
              · subst h6; simp [Ne.symm hkk, hs']
              · by_cases h7 : j = k
                · subst h7; simp [h6]
                · simp [h6, h7]
            rw [h5] at h4
            exact h4
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
      have h3 : sg (Function.update s k0 true) k0 = sg s k0 := sg_upd_not s true (lt_irrefl _)
      rw [h3] at h1
      have h4 := sg_sq s k0
      linear_combination (-sg s k0) * h1 + TF x s F * h4

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-! ### The differential and its gradings -/

noncomputable abbrev dz (n : ℕ) := dJ n 0

lemma dJ_congr {n : ℕ} {c : ℤ} {f g : Enhanced n → ℚ} {e' : Enhanced n}
    (h : ∀ e k, EJ c e e' k → f e = g e) : dJ n c f e' = dJ n c g e' := by
  classical
  rw [dJ_apply, dJ_apply]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h1
  · rw [h e k h1]
  · rfl

lemma dJ_ne {n : ℕ} {c : ℤ} {f : Enhanced n → ℚ} {e' : Enhanced n} (h : dJ n c f e' ≠ 0) :
    ∃ e k, EJ c e e' k ∧ f e ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [dJ_congr (g := 0) (fun e k hk => hc e k hk), map_zero]; rfl

lemma dJ_eq_zero {n : ℕ} {c : ℤ} {f : Enhanced n → ℚ} {e' : Enhanced n}
    (h : ∀ e k, EJ c e e' k → f e = 0) : dJ n c f e' = 0 := by
  by_contra hc
  obtain ⟨e, k, h1, h2⟩ := dJ_ne hc
  exact h2 (h e k h1)

lemma EJ.hd {n : ℕ} {c : ℤ} {e e' : Enhanced n} {k : Fin (2 * n)} (h : EJ c e e' k) :
    hdeg e' = hdeg e + 1 := hdeg_up h.1 h.2.1

open Classical in
noncomputable def comp {n : ℕ} (j : ℤ) (f : Enhanced n → ℚ) : Enhanced n → ℚ :=
  fun e => if qdeg e = j then f e else 0

lemma dJ_comp {n : ℕ} (c j : ℤ) (f : Enhanced n → ℚ) :
    comp (j + c) (dJ n c f) = dJ n c (comp j f) := by
  funext e'
  unfold comp
  split_ifs with h
  · refine dJ_congr fun e k hk => ?_
    rw [if_pos]
    have := hk.2.2.1
    omega
  · symm
    refine dJ_eq_zero fun e k hk => ?_
    rw [if_neg]
    have := hk.2.2.1
    omega

lemma comp_add {n : ℕ} (j : ℤ) (f g : Enhanced n → ℚ) : comp j (f + g) = comp j f + comp j g := by
  funext e; unfold comp; simp only [Pi.add_apply]; split_ifs <;> simp

lemma comp_sub {n : ℕ} (j : ℤ) (f g : Enhanced n → ℚ) : comp j (f - g) = comp j f - comp j g := by
  funext e; unfold comp; simp only [Pi.sub_apply]; split_ifs <;> simp

lemma comp_comp {n : ℕ} (j j' : ℤ) (f : Enhanced n → ℚ) :
    comp j (comp j' f) = if j = j' then comp j f else 0 := by
  funext e; unfold comp
  split_ifs <;> simp_all

lemma comp_DL {n : ℕ} (j : ℤ) (f : Enhanced n → ℚ) :
    comp j (DL n f) = dJ n 0 (comp j f) + dJ n 4 (comp (j - 4) f) := by
  unfold DL
  rw [LinearMap.add_apply, comp_add]
  have h1 := dJ_comp 0 j f
  have h2 := dJ_comp 4 (j - 4) f
  rw [add_zero] at h1
  rw [sub_add_cancel] at h2
  rw [h1, h2]

lemma ext_comp {n : ℕ} {f g : Enhanced n → ℚ} (h : ∀ j, comp j f = comp j g) : f = g := by
  funext e
  have := congrFun (h (qdeg e)) e
  simpa [comp] using this

lemma dz_sq {n : ℕ} (hn : 1 ≤ n) (f : Enhanced n → ℚ) : dJ n 0 (dJ n 0 f) = 0 := by
  refine ext_comp fun j => ?_
  have h := DL_sq hn (comp j f)
  have h1 := congrArg (comp j) h
  have e0 : comp j (dJ n 0 (dJ n 0 f)) = dJ n 0 (dJ n 0 (comp j f)) := by
    have a := dJ_comp 0 j (dJ n 0 f)
    have b := dJ_comp 0 j f
    rw [add_zero] at a b
    rw [a, b]
  rw [e0]
  rw [comp_DL, comp_DL, comp_DL, comp_comp, comp_comp, comp_comp, if_pos rfl,
    if_neg (by omega), if_neg (by omega)] at h1
  simp only [map_zero, add_zero] at h1
  rw [h1]

lemma anti {n : ℕ} (hn : 1 ≤ n) (f : Enhanced n → ℚ) :
    dJ n 0 (dJ n 4 f) = -dJ n 4 (dJ n 0 f) := by
  have h := DL_sq hn f
  refine ext_comp fun j => ?_
  have h0 := dz_sq hn
  have h1 := DL_sq hn (comp (j - 4) f)
  have h2 := congrArg (comp j) h1
  rw [comp_DL, comp_DL, comp_DL, comp_comp, comp_comp, comp_comp, if_pos rfl,
    if_neg (by omega), if_neg (by omega)] at h2
  simp only [map_zero, add_zero, zero_add] at h2
  have a1 := dJ_comp 0 j (dJ n 4 f)
  have a2 := dJ_comp 4 (j - 4) f
  have a3 := dJ_comp 4 (j - 4) (dJ n 0 f)
  have a4 := dJ_comp 0 (j - 4) f
  rw [add_zero] at a1 a4
  rw [sub_add_cancel] at a2 a3
  have a5 : comp j (-dJ n 4 (dJ n 0 f)) = -comp j (dJ n 4 (dJ n 0 f)) := by
    funext e; simp only [comp, Pi.neg_apply]; split_ifs <;> simp
  rw [a5, a1, a2, a3, a4]
  have h3 : comp j (0 : Enhanced n → ℚ) = 0 := by funext e; simp [comp]
  rw [h3] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-! ### Partially resolved diagrams -/

def MM {n : ℕ} (m : ℕ) (t s : St n) : Prop := ∀ k, m ≤ k.val → s k = t k

/-- Exactness at `(i, j)` for the enhanced states in `P`. -/
def EX {n : ℕ} (P : Enhanced n → Prop) (i j : ℤ) : Prop :=
  ∀ f : Enhanced n → ℚ, (∀ e, f e ≠ 0 → P e ∧ hdeg e = i ∧ qdeg e = j) →
    (∀ e, P e → dJ n 0 f e = 0) → ∃ g : Enhanced n → ℚ,
      (∀ e, g e ≠ 0 → P e ∧ hdeg e = i - 1 ∧ qdeg e = j) ∧ ∀ e, P e → dJ n 0 g e = f e

open Classical in
noncomputable def cut {n : ℕ} (P : Enhanced n → Prop) (f : Enhanced n → ℚ) : Enhanced n → ℚ :=
  fun e => if P e then f e else 0

lemma EJ.mono {n : ℕ} {c : ℤ} {e e' : Enhanced n} {k : Fin (2 * n)} (h : EJ c e e' k)
    (j : Fin (2 * n)) : e.1 j = true → e'.1 j = true := by
  intro h1
  rw [h.2.1]
  by_cases hj : j = k
  · subst hj; simp
  · rw [Function.update_of_ne hj]; exact h1

lemma cut_closed {n : ℕ} (hn : 1 ≤ n) {m : ℕ} {t : St n} {g : Enhanced n → ℚ}
    (hg : ∀ e, g e ≠ 0 → MM m t e.1) {e : Enhanced n} (he : MM m t e.1) :
    dJ n 0 (cut (fun e => MM m t e.1) (dJ n 0 g)) e = 0 := by
  have h1 := congrFun (dz_sq hn g) e
  refine Eq.trans ?_ h1
  refine dJ_congr fun e1 k hk => ?_
  unfold cut
  split_ifs with h
  · rfl
  · by_contra h2
    obtain ⟨e2, l, h3, h4⟩ := dJ_ne (Ne.symm h2)
    apply h
    intro j hj
    have a1 := hg _ h4 j hj
    have a2 := he j hj
    have a3 := h3.mono j
    have a4 := hk.mono j
    cases h5 : t j
    · rw [h5] at a2
      by_contra h6
      rw [a4 (by simpa using h6)] at a2
      simp at a2
    · rw [h5] at a1
      exact a3 a1

/-- Closedness is kept when a boundary is subtracted. -/
lemma cut_sub {n : ℕ} (hn : 1 ≤ n) {m : ℕ} {t : St n} {f g : Enhanced n → ℚ}
    (hf : ∀ e, f e ≠ 0 → MM m t e.1) (hfc : ∀ e, MM m t e.1 → dJ n 0 f e = 0)
    (hg : ∀ e, g e ≠ 0 → MM m t e.1) {e : Enhanced n} (he : MM m t e.1) :
    dJ n 0 (cut (fun e => MM m t e.1) (f - dJ n 0 g)) e = 0 := by
  have : cut (fun e => MM m t e.1) (f - dJ n 0 g) = f - cut (fun e => MM m t e.1) (dJ n 0 g) := by
    funext e
    simp only [cut, Pi.sub_apply]
    split_ifs with h
    · rfl
    · by_contra h2
      exact h (hf e (fun h3 => h2 (by rw [h3]; simp)))
  rw [this, map_sub, Pi.sub_apply, hfc e he, cut_closed hn hg he, sub_zero]

lemma MM_upd {n : ℕ} {t s : St n} {e0 : Fin (2 * n)} (b : Bool) :
    MM e0.val (Function.update t e0 b) s ↔ MM (e0.val + 1) t s ∧ s e0 = b := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by omega)
      rwa [Function.update_of_ne (by rintro rfl; omega)] at this
    · have := h e0 le_rfl
      rwa [Function.update_self] at this
  · rintro ⟨h1, h2⟩ k hk
    by_cases h : k = e0
    · subst h; rw [Function.update_self]; exact h2
    · rw [Function.update_of_ne h]
      refine h1 k ?_
      have : k.val ≠ e0.val := fun h' => h (Fin.ext h')
      omega

lemma step_good {n : ℕ} (hn : 1 ≤ n) {t : St n} {e0 : Fin (2 * n)} {i j : ℤ}
    (h0 : EX (fun e : Enhanced n => MM e0.val (Function.update t e0 false) e.1) i j)
    (h1 : EX (fun e : Enhanced n => MM e0.val (Function.update t e0 true) e.1) i j) :
    EX (fun e : Enhanced n => MM (e0.val + 1) t e.1) i j := by
  classical
  intro f hf hfc
  obtain ⟨g0, a1, a2⟩ := h0 (cut (fun e => e.1 e0 = false) f) (by
    intro e he
    unfold cut at he
    split_ifs at he with h
    · obtain ⟨b1, b2⟩ := hf e he
      exact ⟨(MM_upd _).2 ⟨b1, h⟩, b2⟩
    · exact absurd rfl he) (by
    intro e he
    rw [← hfc e ((MM_upd _).1 he).1]
    refine dJ_congr fun e1 k hk => ?_
    unfold cut
    rw [if_pos]
    by_contra h
    have := hk.mono e0 (by simpa using h)
    rw [((MM_upd _).1 he).2] at this
    simp at this)
  have a1' : ∀ e, g0 e ≠ 0 → MM (e0.val + 1) t e.1 := fun e he => ((MM_upd _).1 (a1 e he).1).1
  have hf' : ∀ e, f e ≠ 0 → MM (e0.val + 1) t e.1 := fun e he => (hf e he).1
  set f1 := cut (fun e => MM (e0.val + 1) t e.1) (f - dJ n 0 g0) with hf1
  have b0 : ∀ e : Enhanced n, e.1 e0 = false → f1 e = 0 := by
    intro e he
    simp only [hf1, cut, Pi.sub_apply]
    split_ifs with h
    · rw [a2 e ((MM_upd _).2 ⟨h, he⟩)]
      simp [cut, he]
    · rfl
  obtain ⟨g1, c1, c2⟩ := h1 f1 (by
    intro e he
    have h2 : e.1 e0 = true := by
      by_contra h; exact he (b0 e (by simpa using h))
    simp only [hf1, cut, Pi.sub_apply] at he
    split_ifs at he with h
    · refine ⟨(MM_upd _).2 ⟨h, h2⟩, ?_⟩
      by_cases h3 : f e = 0
      · rw [h3, zero_sub, neg_ne_zero] at he
        obtain ⟨e1, k, h4, h5⟩ := dJ_ne he
        have := (a1 e1 h5).2
        refine ⟨by rw [h4.hd, this.1]; ring, by rw [h4.2.2.1, this.2]; ring⟩
      · exact (hf e h3).2
    · exact absurd rfl he) (fun e he => cut_sub hn hf' hfc a1' ((MM_upd _).1 he).1)
  refine ⟨g0 + g1, ?_, ?_⟩
  · intro e he
    by_cases h : g0 e = 0
    · have : g1 e ≠ 0 := by simpa [h] using he
      exact ⟨((MM_upd _).1 (c1 e this).1).1, (c1 e this).2⟩
    · exact ⟨a1' e h, (a1 e h).2⟩
  · intro e he
    rw [map_add, Pi.add_apply]
    by_cases h : e.1 e0 = false
    · have h2 : dJ n 0 g1 e = 0 := dJ_eq_zero fun e1 k hk => by
        by_contra h3
        have := hk.mono e0 ((MM_upd _).1 (c1 e1 h3).1).2
        rw [h] at this; simp at this
      rw [h2, a2 e ((MM_upd _).2 ⟨he, h⟩)]
      simp [cut, h]
    · have h' : e.1 e0 = true := by simpa using h
      rw [c2 e ((MM_upd _).2 ⟨he, h'⟩)]
      simp only [hf1, cut, Pi.sub_apply, if_pos he]
      ring

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-! ### Removing a kink -/

/-- Smoothing the crossing `e0` by `b` cuts off a circle (through `p0`) which no free crossing
touches. -/
structure Kink {n : ℕ} (t : St n) (b : Bool) (e0 : Fin (2 * n)) (p0 q0 : Pt n) : Prop where
  pq : (p0 = PP e0 ∧ q0 = QQ e0) ∨ (p0 = QQ e0 ∧ q0 = PP e0)
  fine : ∀ s : St n, MM (e0.val + 1) t s → s e0 = b → Mrg s (Function.update s e0 (!b)) p0 q0
  free : ∀ s : St n, MM (e0.val + 1) t s → s e0 = b → ∀ j : Fin (2 * n), j.val < e0.val → Off s j p0

section
variable {n : ℕ} {t : St n} {b : Bool} {e0 : Fin (2 * n)} {p0 q0 : Pt n}

open Classical in
noncomputable def resF (s : St n) (p0 q0 : Pt n) (F : Pt n → Bool) : Pt n → Bool :=
  fun a => if cl s a = cl s p0 then F q0 else F a

open Classical in
noncomputable def addF (s : St n) (p0 : Pt n) (β : Bool) (F : Pt n → Bool) : Pt n → Bool :=
  fun a => if cl s a = cl s p0 then β else F a

lemma inv_cl {s : St n} {F : Pt n → Bool} (h : ∀ a b, cl s a = cl s b → F a = F b) : InvF s F :=
  fun a b hab => h a b (Quot.sound hab)

lemma inv_cl' {s : St n} {F : Pt n → Bool} (h : InvF s F) {a b : Pt n} (hab : cl s a = cl s b) :
    F a = F b := cl_eq.1 hab F h

lemma res_inv {s s' : St n} (hM : Mrg s s' p0 q0) {F : Pt n → Bool} (hF : InvF s F) :
    InvF s' (resF s p0 q0 F) := by
  refine inv_cl fun a b hab => ?_
  have key : ∀ a, (cl s a = cl s p0 ∨ cl s a = cl s q0) → resF s p0 q0 F a = F q0 := by
    intro a ha
    unfold resF
    split_ifs with h
    · rfl
    · exact inv_cl' hF (ha.resolve_left h)
  rcases (hM.2 a b).1 hab with h | ⟨h1, h2⟩
  · unfold resF
    rw [h, inv_cl' hF h]
  · rw [key a h1, key b h2]

lemma add_inv {s s' : St n} (hM : Mrg s s' p0 q0) (β : Bool) {F : Pt n → Bool} (hF : InvF s' F) :
    InvF s (addF s p0 β F) := by
  refine inv_cl fun a b hab => ?_
  unfold addF
  rw [hab, inv_cl' hF ((hM.2 a b).2 (Or.inl hab))]

open Classical in
noncomputable def rsE (e0 : Fin (2 * n)) (p0 q0 : Pt n) (e : Enhanced n) : Enhanced n :=
  if h : InvF (Function.update e.1 e0 (!(e.1 e0))) (resF e.1 p0 q0 (lab e)) then mkE _ _ h else e

open Classical in
noncomputable def adE (e0 : Fin (2 * n)) (p0 : Pt n) (β : Bool) (e : Enhanced n) : Enhanced n :=
  if h : InvF (Function.update e.1 e0 (!(e.1 e0)))
    (addF (Function.update e.1 e0 (!(e.1 e0))) p0 β (lab e)) then mkE _ _ h else e

lemma MM_same {s : St n} (c : Bool) (h : MM (e0.val + 1) t s) :
    MM (e0.val + 1) t (Function.update s e0 c) := by
  intro k hk
  rw [Function.update_of_ne (by rintro rfl; omega)]
  exact h k hk

lemma rs_spec (K : Kink t b e0 p0 q0) {e : Enhanced n} (hm : MM (e0.val + 1) t e.1)
    (hb : e.1 e0 = b) : (rsE e0 p0 q0 e).1 = Function.update e.1 e0 (!b) ∧
      lab (rsE e0 p0 q0 e) = resF e.1 p0 q0 (lab e) := by
  have h := res_inv (K.fine _ hm hb) (lab_inv e)
  rw [← hb] at h
  unfold rsE
  rw [dif_pos h, ← hb]
  exact ⟨rfl, rfl⟩

lemma ad_fine (K : Kink t b e0 p0 q0) {e : Enhanced n} (hm : MM (e0.val + 1) t e.1)
    (hb : e.1 e0 = !b) : Mrg (Function.update e.1 e0 b) e.1 p0 q0 := by
  have := K.fine _ (MM_same b hm) (Function.update_self _ _ _)
  rwa [Function.update_idem, ← hb, Function.update_eq_self] at this

lemma ad_spec (K : Kink t b e0 p0 q0) (β : Bool) {e : Enhanced n} (hm : MM (e0.val + 1) t e.1)
    (hb : e.1 e0 = !b) : (adE e0 p0 β e).1 = Function.update e.1 e0 b ∧
      lab (adE e0 p0 β e) = addF (Function.update e.1 e0 b) p0 β (lab e) := by
  have h := add_inv (ad_fine K hm hb) β (lab_inv e)
  have h2 : b = !(e.1 e0) := by rw [hb, Bool.not_not]
  rw [h2] at h
  unfold adE
  rw [dif_pos h, h2]
  exact ⟨rfl, rfl⟩

lemma ad_lab (K : Kink t b e0 p0 q0) (β : Bool) {e : Enhanced n} (hm : MM (e0.val + 1) t e.1)
    (hb : e.1 e0 = !b) : lab (adE e0 p0 β e) p0 = β := by
  rw [(ad_spec K β hm hb).2]
  exact if_pos rfl

lemma ad_mm (K : Kink t b e0 p0 q0) (β : Bool) {e : Enhanced n} (hm : MM (e0.val + 1) t e.1)
    (hb : e.1 e0 = !b) : MM (e0.val + 1) t (adE e0 p0 β e).1 ∧ (adE e0 p0 β e).1 e0 = b := by
  rw [(ad_spec K β hm hb).1]
  exact ⟨MM_same _ hm, Function.update_self _ _ _⟩

lemma rs_mm (K : Kink t b e0 p0 q0) {e : Enhanced n} (hm : MM (e0.val + 1) t e.1)
    (hb : e.1 e0 = b) : MM (e0.val + 1) t (rsE e0 p0 q0 e).1 ∧ (rsE e0 p0 q0 e).1 e0 = !b := by
  rw [(rs_spec K hm hb).1]
  exact ⟨MM_same _ hm, Function.update_self _ _ _⟩

lemma rs_ad (K : Kink t b e0 p0 q0) (β : Bool) {e : Enhanced n} (hm : MM (e0.val + 1) t e.1)
    (hb : e.1 e0 = !b) : rsE e0 p0 q0 (adE e0 p0 β e) = e := by
  obtain ⟨h1, h2⟩ := ad_mm K β hm hb
  obtain ⟨h3, h4⟩ := rs_spec K h1 h2
  obtain ⟨h5, h6⟩ := ad_spec K β hm hb
  have hM := ad_fine K hm hb
  refine ext_lab ?_ ?_
  · rw [h3, h5, Function.update_idem, ← hb, Function.update_eq_self]
  · rw [h4, h5, h6]
    funext a
    unfold resF addF
    rw [if_neg hM.1.symm]
    split_ifs with h
    · exact lab_congr e ((hM.2 q0 a).2 (Or.inr ⟨Or.inr rfl, Or.inl h⟩))
    · rfl

lemma ad_rs (K : Kink t b e0 p0 q0) {e : Enhanced n} (hm : MM (e0.val + 1) t e.1)
    (hb : e.1 e0 = b) : adE e0 p0 (lab e p0) (rsE e0 p0 q0 e) = e := by
  obtain ⟨h1, h2⟩ := rs_mm K hm hb
  obtain ⟨h3, h4⟩ := ad_spec K (lab e p0) h1 h2
  obtain ⟨h5, h6⟩ := rs_spec K hm hb
  have h7 : (adE e0 p0 (lab e p0) (rsE e0 p0 q0 e)).1 = e.1 := by
    rw [h3, h5, Function.update_idem, ← hb, Function.update_eq_self]
  refine ext_lab h7 ?_
  rw [h4, ← h3, h7, h6]
  funext a
  unfold resF addF
  split_ifs with h
  · exact (lab_congr e h).symm
  · exact if_neg h

lemma rs_deg (K : Kink t b e0 p0 q0) {e : Enhanced n} (hm : MM (e0.val + 1) t e.1)
    (hb : e.1 e0 = b) : hdeg e = hdeg (rsE e0 p0 q0 e) + vl b ∧
      qdeg e = qdeg (rsE e0 p0 q0 e) + vl (lab e p0) + vl b := by
  obtain ⟨h5, h6⟩ := rs_spec K hm hb
  have hM := K.fine _ hm hb
  rw [← h5] at hM
  have h1 := dg_mrg hM (fun a h1 h2 => by rw [h6]; exact (if_neg h1).symm)
  have h2 : lab (rsE e0 p0 q0 e) p0 = lab e q0 := by rw [h6]; exact if_pos rfl
  rw [h2] at h1
  have h3 : hdeg e = hdeg (rsE e0 p0 q0 e) + vl b := by
    cases b
    · have := hdeg_up (e := e) (e' := rsE e0 p0 q0 e) hb h5
      simp [vl]; linarith
    · have h7 : e.1 = Function.update (rsE e0 p0 q0 e).1 e0 true := by
        rw [h5, Function.update_idem, ← hb, Function.update_eq_self]
      have := hdeg_up (e := rsE e0 p0 q0 e) (e' := e) (by rw [h5]; simp) h7
      simp [vl]; linarith
  refine ⟨h3, ?_⟩
  rw [qdeg_eq, qdeg_eq]
  linarith

lemma EJ.lt {c : ℤ} {e e' : Enhanced n} {k : Fin (2 * n)} (h : EJ c e e' k)
    (hm : MM (e0.val + 1) t e.1) (hm' : MM (e0.val + 1) t e'.1) (he : e.1 e0 = e'.1 e0) :
    k.val < e0.val := by
  have h1 : e'.1 k = true := by rw [h.2.1]; simp
  by_contra h2
  rcases eq_or_lt_of_le (not_lt.1 h2) with h3 | h3
  · have : e0 = k := Fin.ext h3
    subst this
    rw [h.1, h1] at he; simp at he
  · have a1 := hm k h3
    have a2 := hm' k h3
    rw [h.1] at a1
    rw [h1, ← a1] at a2
    simp at a2

/-- Edges at free crossings do not see the cut-off circle. -/
lemma edge_free (hn : 1 ≤ n) (K : Kink t b e0 p0 q0) {e e' : Enhanced n}
    (hm : MM (e0.val + 1) t e.1) (hb : e.1 e0 = b)
    (hm' : MM (e0.val + 1) t e'.1) (hb' : e'.1 e0 = b) {j : Fin (2 * n)} (hj : j.val < e0.val) :
    EJ 0 e e' j ↔ lab e' p0 = lab e p0 ∧ EJ 0 (rsE e0 p0 q0 e) (rsE e0 p0 q0 e') j := by
  obtain ⟨h1, h2⟩ := rs_spec K hm hb
  obtain ⟨h1', h2'⟩ := rs_spec K hm' hb'
  have hM := K.fine _ hm hb
  have hM' := K.fine _ hm' hb'
  have hje : j ≠ e0 := by rintro rfl; exact lt_irrefl _ hj
  have o1 := K.free _ hm hb j hj
  have o2 := K.free _ hm' hb' j hj
  have hd := (rs_deg K hm hb).2
  have hd' := (rs_deg K hm' hb').2
  have A : (rsE e0 p0 q0 e).1 j = e.1 j := by rw [h1, Function.update_of_ne hje]
  have hst : ((rsE e0 p0 q0 e').1 = Function.update (rsE e0 p0 q0 e).1 j true) ↔
      e'.1 = Function.update e.1 j true := by
    rw [h1, h1', Function.update_comm hje.symm]
    constructor
    · intro h
      funext i
      by_cases hi : i = e0
      · subst hi; rw [Function.update_of_ne hje.symm, hb, hb']
      · have := congrFun h i
        rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
    · intro h; rw [h]
  unfold EJ
  rw [hst, A]
  have coarse : ∀ {x y}, cl e.1 x = cl e.1 y → cl (rsE e0 p0 q0 e).1 x = cl (rsE e0 p0 q0 e).1 y := by
    intro x y h; rw [h1]; exact (hM.2 x y).2 (Or.inl h)
  constructor
  · rintro ⟨c1, c2, c3, c4⟩
    have hf := fact hn c1
    rw [← c2] at hf
    have lp : lab e' p0 = lab e p0 := c4 p0 o1
    refine ⟨lp, c1, c2, by rw [lp] at hd'; linarith, fun a ha => ?_⟩
    have oa : ∀ x, cl (rsE e0 p0 q0 e).1 x = cl (rsE e0 p0 q0 e).1 a → Off e.1 j x := fun x hx =>
      ⟨fun h => ha.1 (hx.symm.trans (coarse h)), fun h => ha.2 (hx.symm.trans (coarse h))⟩
    have Z : cl e'.1 a = cl e'.1 p0 ↔ cl e.1 a = cl e.1 p0 := by
      unfold Off at o1 o2
      rcases hf with hf | hf
      · rw [hf.2]; tauto
      · rw [hf.2]; tauto
    rw [h2, h2']
    unfold resF
    by_cases hz : cl e.1 a = cl e.1 p0
    · rw [if_pos hz, if_pos (Z.2 hz)]
      refine c4 q0 (oa q0 ?_)
      rw [h1]
      exact (hM.2 q0 a).2 (Or.inr ⟨Or.inr rfl, Or.inl hz⟩)
    · rw [if_neg hz, if_neg (fun h => hz (Z.1 h))]
      exact c4 a (oa a rfl)
  · rintro ⟨lp, c1, c2, c3, c4⟩
    have hf := fact hn c1
    rw [← c2] at hf
    refine ⟨c1, c2, by rw [lp] at hd'; linarith, fun a ha => ?_⟩
    have Z : cl e'.1 a = cl e'.1 p0 ↔ cl e.1 a = cl e.1 p0 := by
      unfold Off at o1 o2
      rcases hf with hf | hf
      · rw [hf.2]; tauto
      · rw [hf.2]; tauto
    by_cases hz : cl e.1 a = cl e.1 p0
    · rw [lab_congr e' (Z.2 hz), lab_congr e hz, lp]
    · have h3 : lab (rsE e0 p0 q0 e) a = lab e a := by rw [h2]; exact if_neg hz
      have h3' : lab (rsE e0 p0 q0 e') a = lab e' a := by
        rw [h2']; exact if_neg (fun h => hz (Z.1 h))
      rw [← h3, ← h3']
      refine c4 a ?_
      have key : ∀ x, cl e.1 p0 ≠ cl e.1 x → cl e.1 a ≠ cl e.1 x →
          cl (rsE e0 p0 q0 e).1 a ≠ cl (rsE e0 p0 q0 e).1 x := by
        intro x hx1 hx2 h
        rw [h1] at h
        rcases (hM.2 a x).1 h with h4 | ⟨h4, h5⟩
        · exact hx2 h4
        · have h6 := h4.resolve_left hz
          have h7 := h5.resolve_left (fun h => hx1 h.symm)
          exact hx2 (h6.trans h7.symm)
      exact ⟨key _ o1.1 ha.1, key _ o1.2 ha.2⟩

/-- The edges at `e0` itself, when the kink sits at the end of the edge. -/
lemma edge_L (K : Kink t true e0 p0 q0) {e e' : Enhanced n}
    (hm' : MM (e0.val + 1) t e'.1) (hb' : e'.1 e0 = true) (hl : lab e' p0 = false) :
    EJ 0 e e' e0 ↔ e = rsE e0 p0 q0 e' := by
  obtain ⟨h1, h2⟩ := rs_spec K hm' hb'
  have hM := K.fine _ hm' hb'
  have hoff : ∀ a, Off (rsE e0 p0 q0 e').1 e0 a ↔ cl e'.1 a ≠ cl e'.1 p0 ∧ cl e'.1 a ≠ cl e'.1 q0 := by
    intro a
    rw [← h1] at hM
    unfold Off
    rcases K.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ne_eq, ne_eq, hM.2, hM.2] <;> tauto
  have hs : ∀ e : Enhanced n, e.1 = (rsE e0 p0 q0 e').1 → (EJ 0 e e' e0 ↔
      (∀ a, Off e.1 e0 a → lab e' a = lab e a) ∧ lab e p0 = lab e' q0) := by
    intro e he
    have a1 : e.1 e0 = false := by rw [he, h1]; simp
    have a2 : e'.1 = Function.update e.1 e0 true := by
      rw [he, h1, Function.update_idem, ← hb', Function.update_eq_self]
    have hM1 : Mrg e'.1 e.1 p0 q0 := by rw [he, h1]; exact hM
    have hvl : ∀ x y : Bool, vl false + vl x = vl y - 1 + 0 ↔ y = x := by
      intro x y; cases x <;> cases y <;> simp [vl]
    rcases K.pq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [ej_split a1 a2 (by rw [← hp, ← hq]; exact hM1), ← hp, ← hq, hl, hvl]
    · have hM2 : Mrg e'.1 e.1 q0 p0 := ⟨hM1.1.symm, fun a b => by rw [hM1.2]; tauto⟩
      rw [ej_split a1 a2 (by rw [← hp, ← hq]; exact hM2), ← hp, ← hq, hl, add_comm (vl _), hvl,
        lab_congr e hM1.pq]
  constructor
  · intro h
    have he : e.1 = (rsE e0 p0 q0 e').1 := by
      rw [h1, h.2.1, Function.update_idem, Bool.not_true, ← h.1, Function.update_eq_self]
    obtain ⟨h3, h4⟩ := (hs e he).1 h
    refine ext_lab he ?_
    rw [h2]
    funext a
    unfold resF
    split_ifs with h5
    · rw [← h4]
      refine lab_congr e ?_
      rw [he, h1]
      exact (hM.2 a p0).2 (Or.inl h5)
    · by_cases h6 : cl e'.1 a = cl e'.1 q0
      · rw [lab_congr e' h6, ← h4]
        refine lab_congr e ?_
        rw [he, h1]
        exact (hM.2 a p0).2 (Or.inr ⟨Or.inr h6, Or.inl rfl⟩)
      · exact (h3 a (by rw [he, hoff]; exact ⟨h5, h6⟩)).symm
  · rintro rfl
    rw [hs _ rfl, h2]
    refine ⟨fun a ha => ?_, if_pos rfl⟩
    rw [hoff] at ha
    exact (if_neg ha.1).symm

/-- The edges at `e0` itself, when the kink sits at the start of the edge. -/
lemma edge_U (K : Kink t false e0 p0 q0) {e e' : Enhanced n}
    (hm : MM (e0.val + 1) t e.1) (hb : e.1 e0 = false) (hl : lab e p0 = true) :
    EJ 0 e e' e0 ↔ e' = rsE e0 p0 q0 e := by
  obtain ⟨h1, h2⟩ := rs_spec K hm hb
  have hM := K.fine _ hm hb
  have hoff : ∀ a, Off e.1 e0 a ↔ cl e.1 a ≠ cl e.1 p0 ∧ cl e.1 a ≠ cl e.1 q0 := by
    intro a
    unfold Off
    rcases K.pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hs : ∀ e' : Enhanced n, e'.1 = (rsE e0 p0 q0 e).1 → (EJ 0 e e' e0 ↔
      (∀ a, Off e.1 e0 a → lab e' a = lab e a) ∧ lab e' p0 = lab e q0) := by
    intro e' he
    have a2 : e'.1 = Function.update e.1 e0 true := by rw [he, h1]; rfl
    have hM1 : Mrg e.1 e'.1 p0 q0 := by rw [he, h1]; exact hM
    have hvl : ∀ x y : Bool, vl y = vl true + vl x - 1 + 0 ↔ y = x := by
      intro x y; cases x <;> cases y <;> simp [vl]
    rcases K.pq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [ej_merge hb a2 (by rw [← hp, ← hq]; exact hM1), ← hp, ← hq, hl, hvl]
    · have hM2 : Mrg e.1 e'.1 q0 p0 := ⟨hM1.1.symm, fun a b => by rw [hM1.2]; tauto⟩
      rw [ej_merge hb a2 (by rw [← hp, ← hq]; exact hM2), ← hp, ← hq, hl, add_comm (vl (lab e q0)),
        hvl, lab_congr e' hM1.pq]
  constructor
  · intro h
    have he : e'.1 = (rsE e0 p0 q0 e).1 := by rw [h1, h.2.1]; rfl
    obtain ⟨h3, h4⟩ := (hs e' he).1 h
    refine ext_lab he ?_
    rw [h2]
    funext a
    unfold resF
    split_ifs with h5
    · rw [← h4]
      refine lab_congr e' ?_
      rw [he, h1]
      exact (hM.2 a p0).2 (Or.inl h5)
    · by_cases h6 : cl e.1 a = cl e.1 q0
      · rw [lab_congr e h6, ← h4]
        refine lab_congr e' ?_
        rw [he, h1]
        exact (hM.2 a p0).2 (Or.inr ⟨Or.inr h6, Or.inl rfl⟩)
      · exact h3 a (by rw [hoff]; exact ⟨h5, h6⟩)
  · rintro rfl
    rw [hs _ rfl, h2]
    refine ⟨fun a ha => ?_, if_pos rfl⟩
    rw [hoff] at ha
    exact if_neg ha.1

end

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

section
variable {n : ℕ} {t : St n} {b : Bool} {e0 : Fin (2 * n)} {p0 q0 : Pt n}

/-- States where the kink is cut off, and the others. -/
def Fi (t : St n) (e0 : Fin (2 * n)) (b : Bool) (e : Enhanced n) : Prop :=
  MM (e0.val + 1) t e.1 ∧ e.1 e0 = b

open Classical in
noncomputable def pull (t : St n) (b : Bool) (e0 : Fin (2 * n)) (p0 : Pt n) (β : Bool)
    (f : Enhanced n → ℚ) : Enhanced n → ℚ :=
  fun e => if Fi t e0 (!b) e then f (adE e0 p0 β e) else 0

open Classical in
noncomputable def push (t : St n) (b : Bool) (e0 : Fin (2 * n)) (p0 q0 : Pt n) (β : Bool)
    (g : Enhanced n → ℚ) : Enhanced n → ℚ :=
  fun e => if Fi t e0 b e ∧ lab e p0 = β then g (rsE e0 p0 q0 e) else 0

lemma pull_push (K : Kink t b e0 p0 q0) (β : Bool) {g : Enhanced n → ℚ}
    (hg : ∀ e, g e ≠ 0 → Fi t e0 (!b) e) : pull t b e0 p0 β (push t b e0 p0 q0 β g) = g := by
  funext e
  unfold pull push
  split_ifs with h1 h2
  · rw [rs_ad K β h1.1 h1.2]
  · exact absurd ⟨ad_mm K β h1.1 h1.2, ad_lab K β h1.1 h1.2⟩ h2
  · by_contra h; exact h1 (hg e (Ne.symm h))

lemma pull_push_ne (K : Kink t b e0 p0 q0) {β β' : Bool} (hβ : β ≠ β') (g : Enhanced n → ℚ) :
    pull t b e0 p0 β (push t b e0 p0 q0 β' g) = 0 := by
  funext e
  unfold pull push
  split_ifs with h1 h2
  · rw [ad_lab K β h1.1 h1.2] at h2
    exact absurd h2.2 hβ
  · rfl
  · rfl

/-- On the cut-off part the differential is that of the diagram without the circle. -/
lemma dz_pull (hn : 1 ≤ n) (K : Kink t b e0 p0 q0) (β : Bool) {f : Enhanced n → ℚ}
    (hf : ∀ e, f e ≠ 0 → Fi t e0 b e) {e' : Enhanced n} (he' : Fi t e0 (!b) e') :
    dJ n 0 f (adE e0 p0 β e') = dJ n 0 (pull t b e0 p0 β f) e' := by
  classical
  rw [dJ_apply, dJ_apply]
  set A := Finset.univ.filter (fun e : Enhanced n => Fi t e0 (!b) e) with hA
  have hm' := ad_mm K β he'.1 he'.2
  have hinj : Set.InjOn (adE e0 p0 β) (A : Set (Enhanced n)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have hy' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    rw [← rs_ad K β hx'.1 hx'.2, ← rs_ad K β hy'.1 hy'.2, hxy]
  have h1 : ∀ e ∈ A, (∑ k, if EJ 0 (adE e0 p0 β e) (adE e0 p0 β e') k then
      sg (adE e0 p0 β e).1 k * f (adE e0 p0 β e) else 0) =
      ∑ k, if EJ 0 e e' k then sg e.1 k * pull t b e0 p0 β f e else 0 := by
    intro e he
    have he2 := (Finset.mem_filter.1 he).2
    have hm := ad_mm K β he2.1 he2.2
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : EJ 0 (adE e0 p0 β e) (adE e0 p0 β e') k ↔ EJ 0 e e' k := by
      constructor
      · intro h
        have hk := h.lt hm.1 hm'.1 (hm.2.trans hm'.2.symm)
        have := ((edge_free hn K hm.1 hm.2 hm'.1 hm'.2 hk).1 h).2
        rwa [rs_ad K β he2.1 he2.2, rs_ad K β he'.1 he'.2] at this
      · intro h
        have hk := h.lt he2.1 he'.1 (he2.2.trans he'.2.symm)
        refine (edge_free hn K hm.1 hm.2 hm'.1 hm'.2 hk).2 ⟨?_, ?_⟩
        · rw [ad_lab K β he2.1 he2.2, ad_lab K β he'.1 he'.2]
        · rwa [rs_ad K β he2.1 he2.2, rs_ad K β he'.1 he'.2]
    by_cases h : EJ 0 e e' k
    · have hk := h.lt he2.1 he'.1 (he2.2.trans he'.2.symm)
      rw [if_pos (hiff.2 h), if_pos h, pull, if_pos he2, (ad_spec K β he2.1 he2.2).1,
        sg_upd_not _ _ (by rw [Fin.lt_def]; omega)]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
  have h2 : ∑ e, (∑ k, if EJ 0 e e' k then sg e.1 k * pull t b e0 p0 β f e else 0) =
      ∑ e ∈ A, (∑ k, if EJ 0 e e' k then sg e.1 k * pull t b e0 p0 β f e else 0) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
    have : ¬ Fi t e0 (!b) e := fun h => he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [pull, if_neg this]; simp
  rw [h2, ← Finset.sum_congr rfl h1, ← Finset.sum_image (f := fun e1 => ∑ k,
    if EJ 0 e1 (adE e0 p0 β e') k then sg e1.1 k * f e1 else 0) hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with h
  · by_cases h3 : f e = 0
    · rw [h3, mul_zero]
    · exfalso
      apply he
      obtain ⟨h4, h5⟩ := hf e h3
      have hk := h.lt h4 hm'.1 (h5.trans hm'.2.symm)
      have h6 := ((edge_free hn K h4 h5 hm'.1 hm'.2 hk).1 h).1
      rw [ad_lab K β he'.1 he'.2] at h6
      have h7 := ad_rs K h4 h5
      rw [← h6] at h7
      exact Finset.mem_image.2 ⟨rsE e0 p0 q0 e, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        rs_mm K h4 h5⟩, h7⟩
  · rfl

open Classical in
lemma dJ_single {f : Enhanced n → ℚ} {e' e1 : Enhanced n} {k1 : Fin (2 * n)}
    (h1 : EJ 0 e1 e' k1) (h : ∀ e k, EJ 0 e e' k → f e ≠ 0 → e = e1 ∧ k = k1) :
    dJ n 0 f e' = sg e1.1 k1 * f e1 := by
  rw [dJ_apply, Finset.sum_eq_single e1, Finset.sum_eq_single k1, if_pos h1]
  · intro k _ hk
    split_ifs with h2
    · by_cases h3 : f e1 = 0
      · rw [h3, mul_zero]
      · exact absurd (h _ _ h2 h3).2 hk
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro e _ he
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h2
    · by_cases h3 : f e = 0
      · rw [h3, mul_zero]
      · exact absurd (h _ _ h2 h3).1 he
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ev_L (hn : 1 ≤ n) (K : Kink t true e0 p0 q0) {f : Enhanced n → ℚ}
    (hf : ∀ e, f e ≠ 0 → MM (e0.val + 1) t e.1)
    (hf2 : ∀ e, Fi t e0 true e → lab e p0 = false → f e = 0) {e' : Enhanced n}
    (he' : Fi t e0 true e') (hl : lab e' p0 = false) :
    dJ n 0 f e' = sg (rsE e0 p0 q0 e').1 e0 * f (rsE e0 p0 q0 e') := by
  refine dJ_single ((edge_L K he'.1 he'.2 hl).2 rfl) fun e k h h1 => ?_
  by_cases hb : e.1 e0 = true
  · exfalso
    have hk := h.lt (hf e h1) he'.1 (hb.trans he'.2.symm)
    have := ((edge_free hn K (hf e h1) hb he'.1 he'.2 hk).1 h).1
    exact h1 (hf2 e ⟨hf e h1, hb⟩ (this.symm.trans hl))
  · have hk : k = e0 := by
      by_contra hk
      have := h.2.1
      apply hb
      rw [← he'.2, this, Function.update_of_ne (Ne.symm hk)]
    subst hk
    exact ⟨(edge_L K he'.1 he'.2 hl).1 h, rfl⟩

lemma ev_U (K : Kink t false e0 p0 q0) {f : Enhanced n → ℚ}
    (hf : ∀ e, f e ≠ 0 → Fi t e0 false e ∧ lab e p0 = true) {e' : Enhanced n}
    (he' : Fi t e0 true e') :
    dJ n 0 f e' = sg (adE e0 p0 true e').1 e0 * f (adE e0 p0 true e') := by
  have h0 := ad_mm K true he'.1 he'.2
  have hl := ad_lab K true he'.1 he'.2
  refine dJ_single ((edge_U K h0.1 h0.2 hl).2 (rs_ad K true he'.1 he'.2).symm) fun e k h h1 => ?_
  obtain ⟨⟨h2, h3⟩, h4⟩ := hf e h1
  have hk : k = e0 := by
    by_contra hk
    have := h.2.1
    have h5 := he'.2
    rw [this, Function.update_of_ne (Ne.symm hk), h3] at h5
    simp at h5
  subst hk
  have h5 := (edge_U K h2 h3 h4).1 h
  refine ⟨?_, rfl⟩
  have h6 := ad_rs K h2 h3
  rw [h4, ← h5] at h6
  exact h6.symm

/-- Homogeneity of a chain after subtraction of a boundary. -/
lemma cut_deg {m : ℕ} {f g : Enhanced n → ℚ} {i j : ℤ}
    (hf : ∀ e, f e ≠ 0 → MM m t e.1 ∧ hdeg e = i ∧ qdeg e = j)
    (hg : ∀ e, g e ≠ 0 → MM m t e.1 ∧ hdeg e = i - 1 ∧ qdeg e = j) (e : Enhanced n)
    (he : cut (fun e => MM m t e.1) (f - dJ n 0 g) e ≠ 0) :
    MM m t e.1 ∧ hdeg e = i ∧ qdeg e = j := by
  unfold cut at he
  split_ifs at he with h
  · by_cases h3 : f e = 0
    · rw [Pi.sub_apply, h3, zero_sub, neg_ne_zero] at he
      obtain ⟨e1, k, h4, h5⟩ := dJ_ne he
      have := (hg e1 h5).2
      exact ⟨h, by rw [h4.hd, this.1]; ring, by rw [h4.2.2.1, this.2]; ring⟩
    · exact hf e h3
  · exact absurd rfl he

lemma kink_L (hn : 1 ≤ n) (K : Kink t true e0 p0 q0) {i j : ℤ}
    (h0 : EX (fun e : Enhanced n => MM e0.val (Function.update t e0 false) e.1) (i - 1) (j - 2)) :
    EX (fun e : Enhanced n => MM (e0.val + 1) t e.1) i j := by
  classical
  intro f hf hfc
  have hf' := fun e he => (hf e he).1
  -- first step: kill the part with label `-`
  set g0 : Enhanced n → ℚ := fun e => if Fi t e0 false e then
    sg e.1 e0 * f (adE e0 p0 false e) else 0 with hg0
  have g0s : ∀ e, g0 e ≠ 0 → MM (e0.val + 1) t e.1 ∧ hdeg e = i - 1 ∧ qdeg e = j := by
    intro e he
    simp only [hg0] at he
    split_ifs at he with h
    · have h1 := right_ne_zero_of_mul he
      have h2 := hf _ h1
      have h3 := ad_mm K false h.1 h.2
      have h4 := rs_deg K h3.1 h3.2
      rw [rs_ad K false h.1 h.2, ad_lab K false h.1 h.2, h2.2.1, h2.2.2] at h4
      simp only [vl] at h4
      refine ⟨h.1, by simp at h4; linarith [h4.1], by simp at h4; linarith [h4.2]⟩
    · exact absurd rfl he
  set f1 := cut (fun e => MM (e0.val + 1) t e.1) (f - dJ n 0 g0) with hf1
  have f1s := cut_deg hf g0s
  rw [← hf1] at f1s
  have f1c : ∀ e, MM (e0.val + 1) t e.1 → dJ n 0 f1 e = 0 := fun e he =>
    cut_sub hn hf' hfc (fun e he => (g0s e he).1) he
  have f1m : ∀ e, Fi t e0 true e → lab e p0 = false → f1 e = 0 := by
    intro e he hl
    have h2 : dJ n 0 g0 e = f e := by
      rw [ev_L hn K (fun e he => (g0s e he).1) (fun e h _ => ?_) he hl]
      · have h3 := rs_mm K he.1 he.2
        have h4 := ad_rs K he.1 he.2
        rw [hl] at h4
        simp only [hg0]
        rw [if_pos (show Fi t e0 false _ from h3), h4, ← mul_assoc, sg_sq, one_mul]
      · simp only [hg0]
        rw [if_neg]
        rintro ⟨-, h5⟩
        rw [h.2] at h5; simp at h5
    simp only [hf1, cut, Pi.sub_apply, if_pos he.1, h2, sub_self]
  have f1z : ∀ e, Fi t e0 false e → f1 e = 0 := by
    intro e he
    have h3 := ad_mm K false he.1 he.2
    have h4 := f1c _ h3.1
    rw [ev_L hn K (fun e he => (f1s e he).1) f1m h3 (ad_lab K false he.1 he.2),
      rs_ad K false he.1 he.2] at h4
    refine (mul_eq_zero.1 h4).resolve_left fun h5 => ?_
    have := sg_sq e.1 e0
    rw [h5] at this; simp at this
  have f1f : ∀ e, f1 e ≠ 0 → Fi t e0 true e := by
    intro e he
    refine ⟨(f1s e he).1, ?_⟩
    by_contra h
    exact he (f1z e ⟨(f1s e he).1, by simpa using h⟩)
  -- the part with label `+`
  obtain ⟨g1, a1, a2⟩ := h0 (pull t true e0 p0 true f1) (by
    intro e he
    unfold pull at he
    split_ifs at he with h
    · have h2 := f1s _ he
      have h3 := ad_mm K true h.1 h.2
      have h4 := rs_deg K h3.1 h3.2
      rw [rs_ad K true h.1 h.2, ad_lab K true h.1 h.2, h2.2.1, h2.2.2] at h4
      simp only [vl] at h4
      refine ⟨(MM_upd _).2 h, by simp at h4; linarith [h4.1], by simp at h4; linarith [h4.2]⟩
    · exact absurd rfl he) (by
    intro e he
    have h := (MM_upd _).1 he
    rw [← dz_pull hn K true f1f (show Fi t e0 (!true) e from h)]
    exact f1c _ (ad_mm K true h.1 h.2).1)
  have g1f : ∀ e, g1 e ≠ 0 → Fi t e0 (!true) e := fun e he => (MM_upd _).1 (a1 e he).1
  set G := push t true e0 p0 q0 true g1 with hG
  have Gs : ∀ e, G e ≠ 0 → Fi t e0 true e ∧ hdeg e = i - 1 ∧ qdeg e = j := by
    intro e he
    simp only [hG, push] at he
    split_ifs at he with h
    · have h2 := a1 _ he
      have h4 := rs_deg K h.1.1 h.1.2
      rw [h.2, h2.2.1, h2.2.2] at h4
      simp only [vl] at h4
      refine ⟨h.1, by simp at h4; linarith [h4.1], by simp at h4; linarith [h4.2]⟩
    · exact absurd rfl he
  have dG : ∀ e, MM (e0.val + 1) t e.1 → dJ n 0 G e = f1 e := by
    intro e he
    by_cases hb : e.1 e0 = true
    · have h5 := ad_rs K he hb
      have h6 := rs_mm K he hb
      cases hl : lab e p0
      · rw [f1m e ⟨he, hb⟩ hl, ← h5, hl, dz_pull hn K false (fun e he => (Gs e he).1) h6, hG,
          pull_push_ne K (by simp), map_zero]
        rfl
      · rw [← h5, hl, dz_pull hn K true (fun e he => (Gs e he).1) h6, hG, pull_push K true g1f,
          a2 _ ((MM_upd _).2 h6), pull, if_pos (show Fi t e0 (!true) _ from h6)]
    · have hb' : e.1 e0 = false := by simpa using hb
      rw [f1z e ⟨he, hb'⟩]
      refine dJ_eq_zero fun e1 k hk => ?_
      by_contra h
      exact hb (hk.mono e0 (Gs e1 h).1.2)
  refine ⟨g0 + G, fun e he => ?_, fun e he => ?_⟩
  · by_cases h : g0 e = 0
    · have : G e ≠ 0 := by simpa [h] using he
      exact ⟨(Gs e this).1.1, (Gs e this).2⟩
    · exact g0s e h
  · rw [map_add, Pi.add_apply, dG e he]
    simp only [hf1, cut, Pi.sub_apply, if_pos he]
    ring

lemma kink_U (hn : 1 ≤ n) (K : Kink t false e0 p0 q0) {i j : ℤ}
    (h0 : EX (fun e : Enhanced n => MM e0.val (Function.update t e0 true) e.1) (i + 1) (j + 2)) :
    EX (fun e : Enhanced n => MM (e0.val + 1) t e.1) i j := by
  classical
  intro f hf hfc
  -- the step which removes the part on the merged side
  have step : ∀ f : Enhanced n → ℚ,
      (∀ e, f e ≠ 0 → MM (e0.val + 1) t e.1 ∧ hdeg e = i ∧ qdeg e = j) →
      (∀ e, MM (e0.val + 1) t e.1 → dJ n 0 f e = 0) → ∃ g : Enhanced n → ℚ,
        (∀ e, g e ≠ 0 → MM (e0.val + 1) t e.1 ∧ hdeg e = i - 1 ∧ qdeg e = j) ∧
        (∀ e, Fi t e0 true e → dJ n 0 g e = f e) ∧
        ∀ e, Fi t e0 false e → lab e p0 = false → dJ n 0 g e = 0 := by
    intro f hf hfc
    set g0 : Enhanced n → ℚ := fun e => if Fi t e0 false e ∧ lab e p0 = true then
      sg e.1 e0 * f (rsE e0 p0 q0 e) else 0 with hg0
    have g0f : ∀ e, g0 e ≠ 0 → Fi t e0 false e ∧ lab e p0 = true := by
      intro e he
      simp only [hg0] at he
      split_ifs at he with h
      · exact h
      · exact absurd rfl he
    refine ⟨g0, ?_, ?_, ?_⟩
    · intro e he
      have h := g0f e he
      simp only [hg0, if_pos h] at he
      have h2 := hf _ (right_ne_zero_of_mul he)
      have h4 := rs_deg K h.1.1 h.1.2
      rw [h.2, h2.2.1, h2.2.2] at h4
      simp only [vl] at h4
      refine ⟨h.1.1, by simp at h4; linarith [h4.1], by simp at h4; linarith [h4.2]⟩
    · intro e he
      have h3 := ad_mm K true he.1 he.2
      rw [ev_U K g0f he]
      simp only [hg0]
      rw [if_pos ⟨h3, ad_lab K true he.1 he.2⟩, rs_ad K true he.1 he.2, ← mul_assoc, sg_sq, one_mul]
    · intro e he hl
      have h6 := rs_mm K he.1 he.2
      have h5 := ad_rs K he.1 he.2
      have : pull t false e0 p0 false g0 = 0 := by
        funext e1
        unfold pull
        split_ifs with h
        · by_contra h7
          have := (g0f _ h7).2
          rw [ad_lab K false h.1 h.2] at this
          simp at this
        · rfl
      rw [← h5, hl, dz_pull hn K false (fun e he => (g0f e he).1) h6, this, map_zero]
      rfl
  obtain ⟨g0, g0s, g0a, -⟩ := step f hf hfc
  set f1 := cut (fun e => MM (e0.val + 1) t e.1) (f - dJ n 0 g0) with hf1
  have f1s := cut_deg hf g0s
  rw [← hf1] at f1s
  have f1c : ∀ e, MM (e0.val + 1) t e.1 → dJ n 0 f1 e = 0 := fun e he =>
    cut_sub hn (fun e he => (hf e he).1) hfc (fun e he => (g0s e he).1) he
  have f1z : ∀ e, Fi t e0 true e → f1 e = 0 := by
    intro e he
    simp only [hf1, cut, Pi.sub_apply, if_pos he.1, g0a e he, sub_self]
  have f1f : ∀ e, f1 e ≠ 0 → Fi t e0 false e := by
    intro e he
    refine ⟨(f1s e he).1, ?_⟩
    by_contra h
    exact he (f1z e ⟨(f1s e he).1, by simpa using h⟩)
  obtain ⟨g1, a1, a2⟩ := h0 (pull t false e0 p0 false f1) (by
    intro e he
    unfold pull at he
    split_ifs at he with h
    · have h2 := f1s _ he
      have h3 := ad_mm K false h.1 h.2
      have h4 := rs_deg K h3.1 h3.2
      rw [rs_ad K false h.1 h.2, ad_lab K false h.1 h.2, h2.2.1, h2.2.2] at h4
      simp only [vl] at h4
      refine ⟨(MM_upd _).2 h, by simp at h4; linarith [h4.1], by simp at h4; linarith [h4.2]⟩
    · exact absurd rfl he) (by
    intro e he
    have h := (MM_upd _).1 he
    rw [← dz_pull hn K false f1f (show Fi t e0 (!false) e from h)]
    exact f1c _ (ad_mm K false h.1 h.2).1)
  have g1f : ∀ e, g1 e ≠ 0 → Fi t e0 (!false) e := fun e he => (MM_upd _).1 (a1 e he).1
  set G := push t false e0 p0 q0 false g1 with hG
  have Gf : ∀ e, G e ≠ 0 → Fi t e0 false e := by
    intro e he
    simp only [hG, push] at he
    split_ifs at he with h
    · exact h.1
    · exact absurd rfl he
  have Gs : ∀ e, G e ≠ 0 → MM (e0.val + 1) t e.1 ∧ hdeg e = i - 1 ∧ qdeg e = j := by
    intro e he
    simp only [hG, push] at he
    split_ifs at he with h
    · have h2 := a1 _ he
      have h4 := rs_deg K h.1.1 h.1.2
      rw [h.2, h2.2.1, h2.2.2] at h4
      simp only [vl] at h4
      refine ⟨h.1.1, by simp at h4; linarith [h4.1], by simp at h4; linarith [h4.2]⟩
    · exact absurd rfl he
  have dG : ∀ e, Fi t e0 false e → lab e p0 = false → dJ n 0 G e = f1 e := by
    intro e he hl
    have h5 := ad_rs K he.1 he.2
    have h6 := rs_mm K he.1 he.2
    rw [← h5, hl, dz_pull hn K false Gf h6, hG, pull_push K false g1f,
      a2 _ ((MM_upd _).2 h6), pull, if_pos (show Fi t e0 (!false) _ from h6)]
  set f2 := cut (fun e => MM (e0.val + 1) t e.1) (f1 - dJ n 0 G) with hf2
  have f2s := cut_deg f1s Gs
  rw [← hf2] at f2s
  have f2c : ∀ e, MM (e0.val + 1) t e.1 → dJ n 0 f2 e = 0 := fun e he =>
    cut_sub hn (fun e he => (f1s e he).1) f1c (fun e he => (Gs e he).1) he
  have f2m : ∀ e, Fi t e0 false e → lab e p0 = false → f2 e = 0 := by
    intro e he hl
    simp only [hf2, cut, Pi.sub_apply, if_pos he.1, dG e he hl, sub_self]
  obtain ⟨g2, g2s, g2a, g2b⟩ := step f2 f2s f2c
  set f3 := cut (fun e => MM (e0.val + 1) t e.1) (f2 - dJ n 0 g2) with hf3
  have f3s := cut_deg f2s g2s
  rw [← hf3] at f3s
  have f3c : ∀ e, MM (e0.val + 1) t e.1 → dJ n 0 f3 e = 0 := fun e he =>
    cut_sub hn (fun e he => (f2s e he).1) f2c (fun e he => (g2s e he).1) he
  have f3z : ∀ e, Fi t e0 true e → f3 e = 0 := by
    intro e he
    simp only [hf3, cut, Pi.sub_apply, if_pos he.1, g2a e he, sub_self]
  have f3m : ∀ e, Fi t e0 false e → lab e p0 = false → f3 e = 0 := by
    intro e he hl
    simp only [hf3, cut, Pi.sub_apply, if_pos he.1, g2b e he hl, f2m e he hl, sub_self]
  have f3f : ∀ e, f3 e ≠ 0 → Fi t e0 false e ∧ lab e p0 = true := by
    intro e he
    have h1 : Fi t e0 false e := by
      refine ⟨(f3s e he).1, ?_⟩
      by_contra h
      exact he (f3z e ⟨(f3s e he).1, by simpa using h⟩)
    refine ⟨h1, ?_⟩
    by_contra h
    exact he (f3m e h1 (by simpa using h))
  have f30 : ∀ e, f3 e = 0 := by
    intro e
    by_contra h
    obtain ⟨h1, h2⟩ := f3f e h
    have h6 := rs_mm K h1.1 h1.2
    have h5 := ad_rs K h1.1 h1.2
    have h7 := f3c _ h6.1
    rw [ev_U K f3f h6, ← h2, h5] at h7
    rcases mul_eq_zero.1 h7 with h8 | h8
    · have := sg_sq e.1 e0
      rw [h8] at this; simp at this
    · exact h h8
  refine ⟨g0 + G + g2, fun e he => ?_, fun e he => ?_⟩
  · by_cases h : g0 e = 0
    · by_cases h' : G e = 0
      · exact g2s e (by simpa [h, h'] using he)
      · exact Gs e h'
    · exact g0s e h
  · rw [map_add, map_add, Pi.add_apply, Pi.add_apply]
    have h1 := f30 e
    simp only [hf3, hf2, hf1, cut, Pi.sub_apply, if_pos he] at h1
    linarith

end

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-! ### Kinks exist when the count of circles goes the wrong way -/

def Lc (c : Bool) (i : Fin 2) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ :=
  if (i = 0 ↔ c = false) then 1 else E i

def Lcv (c : Bool) (i : Fin 2) (g u : Fin 3 → Bool) : ℕ := Lc c i g u

def con (cs : Fin 3) (g : Fin 3 → Bool) : Prop :=
  if cs = 0 then True else if cs = 1 then (g 0 = false ∧ g 1 = false) else ∀ p, g p = false

def aa (c : Bool) (cs : Fin 3) : Fin 5 := if c = false then ![0, 0, 2] cs else ![0, 1, 1] cs

def trk (c c' : Bool) (cs : Fin 3) (i : Fin 2) (d : Fin 5) : ℕ :=
  Matrix.trace (B (aa c cs) * Lc c' i * B d)

def kex (c : Bool) (cs : Fin 3) (i : Fin 2) (d : Fin 5) : Prop :=
  ∃ g u : Fin 3 → Bool, con cs g ∧ Lcv (!c) i g u = 1 ∧ Bv d u g ≠ 0 ∧ g i.castSucc ≠ u i.succ

instance (cs g) : Decidable (con cs g) := by unfold con; infer_instance
instance (c cs i d) : Decidable (kex c cs i d) := by unfold kex; infer_instance

set_option maxRecDepth 100000 in
lemma dec_kink : ∀ (c : Bool) (cs : Fin 3) (i : Fin 2) (d : Fin 5), (cs.val = 2 ∨ i.val = cs.val) →
    trk c c cs i d < trk c (!c) cs i d → kex c cs i d := by
  decide +kernel

lemma LM_eq {n : ℕ} (s : St n) (k : Fin (2 * n)) : LM s k = Lc (s k) (par _ k) := by
  classical
  have : Parallel s k ↔ (par _ k = 0 ↔ s k = false) := by
    unfold Parallel
    have : par _ k = 0 ↔ k.val % 2 = 0 := by rw [Fin.ext_iff]; rfl
    rw [this]
    split_ifs with h <;> simp [h]
  unfold LM letter Lc
  by_cases h : Parallel s k
  · rw [if_pos h, if_pos (this.1 h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; rfl

def i2 (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩

def pre (c : Bool) (l : ℕ) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ :=
  ((List.range l).map fun k => Lc c (i2 k)).prod

def csOf (l : ℕ) : Fin 3 := if l = 0 then 0 else if l = 1 then 1 else 2

lemma pre_eq (c : Bool) (l : ℕ) : ∃ r, pre c l = 2 ^ r • B (aa c (csOf l)) := by
  induction l with
  | zero => exact ⟨0, by cases c <;> simp [pre, aa, csOf, B]⟩
  | succ l ih =>
    obtain ⟨r, hr⟩ := ih
    have h1 : pre c (l + 1) = pre c l * Lc c (i2 l) := by
      unfold pre; rw [List.range_succ, List.map_append, List.prod_append]; simp
    rw [h1, hr, Matrix.smul_mul]
    have hE : ∀ i a a', nxt i a = a' → ∃ r', 2 ^ r • (B a * E i) = 2 ^ r' • B a' := by
      intro i a a' h
      refine ⟨r + lp i a, ?_⟩
      rw [B_mul, smul_smul, ← pow_add, h]
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl
    · have hi : i2 l = 0 := Fin.ext hl
      rw [hi]
      cases c
      · refine ⟨r, ?_⟩
        have : aa false (csOf (l + 1)) = aa false (csOf l) := by
          rcases l with _ | _ | l
          · rfl
          · simp at hl
          · rfl
        rw [this]; simp [Lc]
      · have : Lc true 0 = E 0 := by simp [Lc]
        rw [this]
        apply hE
        rcases l with _ | _ | l <;> rfl
    · have hi : i2 l = 1 := Fin.ext hl
      rw [hi]
      cases c
      · have : Lc false 1 = E 1 := by simp [Lc]
        rw [this]
        apply hE
        rcases l with _ | _ | l
        · simp at hl
        · rfl
        · rfl
      · refine ⟨r, ?_⟩
        have : aa true (csOf (l + 1)) = aa true (csOf l) := by
          rcases l with _ | _ | l
          · simp at hl
          · rfl
          · rfl
        rw [this]; simp [Lc]

/-- The extreme state: `c` below `l`, then `t`. -/
def stx {n : ℕ} (l : ℕ) (t : St n) (c : Bool) : St n := fun k => if k.val < l then c else t k

noncomputable def tailL {n : ℕ} (l : ℕ) (t : St n) :
    List (Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ) := (List.ofFn (LM t)).drop l

lemma tail_B {n : ℕ} (l : ℕ) (t : St n) : ∃ d r, (tailL l t).prod = 2 ^ r • B d := by
  obtain ⟨d, r, h, -⟩ := word ((List.ofFn (letter t)).drop l)
  refine ⟨d, r, ?_⟩
  rw [← h, tailL, List.map_drop, ← letters_eq]
  rfl

lemma ofFn_split {n : ℕ} (e0 : Fin (2 * n)) (M : Fin (2 * n) → Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ)
    (A : ℕ → Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ) (t : St n)
    (h1 : ∀ k : Fin (2 * n), k.val < e0.val → M k = A k.val)
    (h2 : ∀ k : Fin (2 * n), e0.val < k.val → M k = LM t k) :
    (List.ofFn M).prod = ((List.range e0.val).map A).prod * M e0 * (tailL (e0.val + 1) t).prod := by
  have : List.ofFn M = (List.range e0.val).map A ++ [M e0] ++ tailL (e0.val + 1) t := by
    have he := e0.isLt
    apply List.ext_getElem
    · simp [tailL]; omega
    · intro i hi hi'
      rw [List.getElem_ofFn]
      rcases lt_trichotomy i e0.val with h | h | h
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa using h)]
        rw [h1 _ h]; simp
      · subst h
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        unfold tailL
        rw [List.getElem_drop, List.getElem_ofFn, h2 _ h]
        congr 1
        apply Fin.ext
        simp; omega
  rw [this, List.prod_append, List.prod_append, List.prod_singleton]

lemma card_trace {n : ℕ} (hn : 1 ≤ n) (s : St n) :
    2 ^ Fintype.card (Circle s) = Matrix.trace (List.ofFn (LM s)).prod := by
  rw [← Nat.card_eq_fintype_card, two_pow_circles hn, ← letters_eq]
  rfl

lemma stx_trace {n : ℕ} (hn : 1 ≤ n) (e0 : Fin (2 * n)) (t : St n) (c : Bool) :
    ∃ d r, (∀ c', 2 ^ Fintype.card (Circle (Function.update (stx (e0.val + 1) t c) e0 c')) =
      2 ^ r * trk c c' (csOf e0.val) (par _ e0) d) ∧ ∃ r', (tailL (e0.val + 1) t).prod = 2 ^ r' • B d := by
  obtain ⟨d, r1, h1⟩ := tail_B (e0.val + 1) t
  obtain ⟨r2, h2⟩ := pre_eq c e0.val
  refine ⟨d, r1 + r2, fun c' => ?_, r1, h1⟩
  rw [card_trace hn, ofFn_split e0 _ (fun k => Lc c (i2 k)) t]
  · change Matrix.trace (pre c e0.val * _ * _) = _
    rw [h1, h2, LM_eq, Function.update_self, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul, trk, smul_eq_mul, ← pow_add, add_comm r2]
  · intro k hk
    rw [LM_eq, Function.update_of_ne (by rintro rfl; omega), stx, if_pos (by omega)]
    rfl
  · intro k hk
    refine LM_congr ?_
    rw [Function.update_of_ne (by rintro rfl; omega), stx, if_neg (by omega)]

lemma Mrg.symm' {n : ℕ} {X Y : St n} {p q : Pt n} (h : Mrg X Y p q) : Mrg X Y q p :=
  ⟨h.1.symm, fun a b => by rw [h.2]; tauto⟩

set_option maxHeartbeats 1000000 in
lemma kink_ex {n : ℕ} (hn : 1 ≤ n) (e0 : Fin (2 * n)) (t : St n) (c : Bool)
    (h : Fintype.card (Circle (stx (e0.val + 1) t c)) <
      Fintype.card (Circle (Function.update (stx (e0.val + 1) t c) e0 (!c)))) :
    ∃ p0 q0, Kink t (!c) e0 p0 q0 := by
  classical
  obtain ⟨d, r, h1, r', h2⟩ := stx_trace hn e0 t c
  have h3 := h1 c
  have h4 := h1 (!c)
  have h5 : Function.update (stx (e0.val + 1) t c) e0 c = stx (e0.val + 1) t c := by
    conv_rhs => rw [← Function.update_eq_self e0 (stx (e0.val + 1) t c)]
    congr 1
    simp [stx]
  rw [h5] at h3
  have h6 : trk c c (csOf e0.val) (par _ e0) d < trk c (!c) (csOf e0.val) (par _ e0) d := by
    have := Nat.pow_lt_pow_right (a := 2) (by norm_num) h
    rw [h3, h4] at this
    exact Nat.lt_of_mul_lt_mul_left this
  obtain ⟨g, u, g1, g2, g3, g4⟩ := dec_kink c (csOf e0.val) (par _ e0) d (by
    change (csOf e0.val).val = 2 ∨ e0.val % 2 = (csOf e0.val).val
    unfold csOf
    split_ifs with a1 a2
    · right; rw [a1]; rfl
    · right; rw [a2]; rfl
    · left; rfl) h6
  have g1' : ∀ j : Fin (2 * n), j.val < e0.val → g (par _ j).castSucc = false ∧
      g (par _ j).succ = false := by
    intro j hj
    by_cases a2 : e0.val = 1
    · have hcs : csOf e0.val = 1 := by simp [csOf, a2]
      rw [hcs] at g1
      have g1a : g 0 = false ∧ g 1 = false := by simpa [con] using g1
      have : par _ j = 0 := Fin.ext (by change j.val % 2 = 0; omega)
      rw [this]; exact g1a
    · have hcs : csOf e0.val = 2 := by
        unfold csOf; rw [if_neg (by omega), if_neg a2]
      rw [hcs] at g1
      have g1a : ∀ p, g p = false := by simpa [con] using g1
      exact ⟨g1a _, g1a _⟩
  -- the colouring
  set M : Fin (2 * n) → Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℕ := fun j =>
    if j.val < e0.val then Matrix.single g g 1 else if j = e0 then Matrix.single g u 1 else LM t j
    with hM
  have hsum := cyc_sum _ (by omega : 2 * n ≠ 0) M
  have hMe : M e0 = Matrix.single g u 1 := by simp [hM]
  rw [ofFn_split e0 M (fun _ => Matrix.single g g 1) t (fun k hk => if_pos hk) (fun k hk => by
    have : k ≠ e0 := by rintro rfl; omega
    exact (if_neg (by omega)).trans (if_neg this)), hMe] at hsum
  have hpow : ∀ l, ((List.range l).map fun _ => (Matrix.single g g 1 : Matrix (Fin 3 → Bool)
      (Fin 3 → Bool) ℕ)).prod * Matrix.single g u 1 = Matrix.single g u 1 := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [List.range_succ, List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_singleton]
      rw [Matrix.mul_assoc, Matrix.single_mul_single_same, one_mul, ih]
  rw [hpow, h2, Matrix.trace_mul_comm, Matrix.trace_mul_single] at hsum
  have hne : ∑ f : Fin (2 * n) → Fin 3 → Bool, ∏ k, M k (f k) (f (finRotate _ k)) ≠ 0 := by
    rw [hsum]
    have g3' : B d u g ≠ 0 := g3
    simp [g3']
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.prod_ne_zero_iff] at hf
  have f1 : ∀ j : Fin (2 * n), j.val < e0.val → f j = g ∧ f (finRotate _ j) = g := by
    intro j hj
    have := hf j (Finset.mem_univ _)
    simp only [hM, if_pos hj] at this
    rw [Matrix.single_apply] at this
    by_contra hc
    exact this (if_neg fun h => hc ⟨h.1.symm, h.2.symm⟩)
  have f2 : f e0 = g ∧ f (finRotate _ e0) = u := by
    have := hf e0 (Finset.mem_univ _)
    rw [hMe, Matrix.single_apply] at this
    by_contra hc
    exact this (if_neg fun h => hc ⟨h.1.symm, h.2.symm⟩)
  set ζ : Pt n → Bool := fun a => f a.1 a.2 with hζ
  have hinv : ∀ s : St n, MM (e0.val + 1) t s → s e0 = (!c) → InvF s ζ := by
    intro s hs hb
    rw [invF_iff]
    intro j
    change LM s j (f j) (f (finRotate _ j)) = 1
    rcases lt_trichotomy j.val e0.val with hj | hj | hj
    · obtain ⟨a1, a2⟩ := f1 j hj
      rw [a1, a2, LM_eq]
      unfold Lc
      split_ifs
      · exact one_one.2 rfl
      · exact E_one.2 ⟨by rw [(g1' j hj).1, (g1' j hj).2], by rw [(g1' j hj).1, (g1' j hj).2], rfl⟩
    · have hj' : j = e0 := Fin.ext hj
      subst hj'
      rw [f2.1, f2.2, LM_eq, hb]
      exact g2
    · have := hf j (Finset.mem_univ _)
      simp only [hM] at this
      rw [if_neg (by omega), if_neg (by rintro rfl; omega)] at this
      rw [LM_congr (hs j hj)]
      rw [LM_eq] at this ⊢
      unfold Lc at this ⊢
      split_ifs at this ⊢
      · exact (one_le _ _).resolve_left this
      · exact (E_le _ _ _).resolve_left this
  have hPQ : ζ (PP e0) ≠ ζ (QQ e0) := by
    change f e0 _ ≠ f (finRotate _ e0) _
    rw [f2.1, f2.2]; exact g4
  have hfine : ∀ s : St n, MM (e0.val + 1) t s → s e0 = (!c) →
      Mrg s (Function.update s e0 (!(!c))) (PP e0) (QQ e0) := by
    intro s hs hb
    have hne : cl s (PP e0) ≠ cl s (QQ e0) := fun h => hPQ (cl_eq.1 h ζ (hinv s hs hb))
    cases hc : s e0
    · have h7 := fact hn hc
      rw [← hb, hc]
      exact h7.resolve_right fun h => hne h.pq
    · have h7 := fact hn (s := Function.update s e0 false) (k := e0) (Function.update_self _ _ _)
      rw [← upd_back hc] at h7
      rw [← hb, hc]
      exact h7.resolve_left fun h => hne h.pq
  have hfree : ∀ p0, ζ p0 = true → ∀ s : St n, MM (e0.val + 1) t s → s e0 = (!c) →
      ∀ j : Fin (2 * n), j.val < e0.val → Off s j p0 := by
    intro p0 hp s hs hb j hj
    obtain ⟨a1, a2⟩ := f1 j hj
    constructor
    · intro h
      have := cl_eq.1 h ζ (hinv s hs hb)
      rw [hp] at this
      have h8 : ζ (PP j) = false := by change f j _ = false; rw [a1]; exact (g1' j hj).1
      rw [h8] at this; simp at this
    · intro h
      have := cl_eq.1 h ζ (hinv s hs hb)
      rw [hp] at this
      have h8 : ζ (QQ j) = false := by
        change f (finRotate _ j) _ = false; rw [a2]; exact (g1' j hj).2
      rw [h8] at this; simp at this
  cases hz : ζ (PP e0)
  · have hq : ζ (QQ e0) = true := by
      cases h9 : ζ (QQ e0)
      · exact absurd (hz.trans h9.symm) hPQ
      · rfl
    refine ⟨QQ e0, PP e0, Or.inr ⟨rfl, rfl⟩, fun s hs hb => ?_, hfree _ hq⟩
    have := hfine s hs hb
    exact this.symm'
  · exact ⟨PP e0, QQ e0, Or.inl ⟨rfl, rfl⟩, hfine, hfree _ hz⟩

lemma dg_bd {n : ℕ} (e : Enhanced n) : -(Fintype.card (Circle e.1) : ℤ) ≤ dg e ∧
    dg e ≤ Fintype.card (Circle e.1) := by
  unfold dg
  constructor
  · have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Circle e.1)) (fun c => vl (e.2 c)) (-1)
      (fun c _ => by unfold vl; split_ifs <;> norm_num)
    simpa using this
  · have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Circle e.1)) (fun c => vl (e.2 c)) 1
      (fun c _ => by unfold vl; split_ifs <;> norm_num)
    simpa using this

lemma stx_upd {n : ℕ} (e0 : Fin (2 * n)) (t : St n) (c c' : Bool) :
    stx e0.val (Function.update t e0 c') c = Function.update (stx (e0.val + 1) t c) e0 c' := by
  funext k
  unfold stx
  by_cases hk : k = e0
  · subst hk; simp
  · have : k.val ≠ e0.val := fun h => hk (Fin.ext h)
    rw [Function.update_of_ne hk, Function.update_of_ne hk]
    split_ifs <;> first | rfl | omega

lemma stx_self {n : ℕ} (e0 : Fin (2 * n)) (t : St n) (c : Bool) :
    Function.update (stx (e0.val + 1) t c) e0 c = stx (e0.val + 1) t c := by
  conv_rhs => rw [← Function.update_eq_self e0 (stx (e0.val + 1) t c)]
  congr 1
  simp [stx]

lemma EX_base {n : ℕ} {t : St n} {i j : ℤ}
    (h : ∀ e : Enhanced n, e.1 = t → ¬ (hdeg e = i ∧ qdeg e = j)) :
    EX (fun e : Enhanced n => MM 0 t e.1) i j := by
  intro f hf _
  have : f = 0 := by
    funext e
    by_contra h1
    obtain ⟨h2, h3⟩ := hf e h1
    exact h e (funext fun k => h2 k (Nat.zero_le _)) h3
  subst this
  exact ⟨0, fun e he => absurd rfl he, fun e _ => by rw [map_zero]⟩

/-- No homology below the lower line. -/
lemma lower {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (hl : l ≤ 2 * n) : ∀ (t : St n) (i j : ℤ),
    j - 2 * i - n < -(Fintype.card (Circle (stx l t false)) : ℤ) - ones (stx l t false) →
    EX (fun e : Enhanced n => MM l t e.1) i j := by
  induction l with
  | zero =>
    intro t i j h
    refine EX_base fun e he => ?_
    rintro ⟨h1, h2⟩
    have h3 : stx 0 t false = t := by funext k; simp [stx]
    rw [h3, ← he] at h
    have := (dg_bd e).1
    rw [qdeg_eq] at h2
    rw [hdeg_ones] at h1 h2
    linarith
  | succ l ih =>
    intro t i j h
    set e0 : Fin (2 * n) := ⟨l, by omega⟩ with he0
    have hA0 := stx_upd e0 t false false
    have hA1 := stx_upd e0 t false true
    rw [stx_self] at hA0
    have hz : stx (e0.val + 1) t false e0 = false := by simp [stx]
    have ih' := fun t => ih (by omega) t
    rcases fact hn hz with hM | hM
    · have h1 := card_mrg hM
      have h2 := ones_up hz rfl
      refine step_good (e0 := e0) hn (ih' _ i j ?_) (ih' _ i j ?_)
      · change _ < -(Fintype.card (Circle (stx e0.val _ false)) : ℤ) - ones (stx e0.val _ false)
        rw [hA0]; exact h
      · change _ < -(Fintype.card (Circle (stx e0.val _ false)) : ℤ) - ones (stx e0.val _ false)
        rw [hA1, h2]
        change _ < -(Fintype.card (Circle (stx (e0.val + 1) t false)) : ℤ) -
          ones (stx (e0.val + 1) t false) at h
        rw [h1] at h
        push_cast at h ⊢
        linarith
    · obtain ⟨p0, q0, K⟩ := kink_ex hn e0 t false (by
        have := card_mrg hM
        simp only [Bool.not_false]; omega)
      refine kink_L hn K (ih' _ (i - 1) (j - 2) ?_)
      change _ < -(Fintype.card (Circle (stx e0.val _ false)) : ℤ) - ones (stx e0.val _ false)
      rw [hA0]
      have : j - 2 - 2 * (i - 1) - n = j - 2 * i - n := by ring
      rw [this]; exact h

/-- No homology above the upper line. -/
lemma upper {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (hl : l ≤ 2 * n) : ∀ (t : St n) (i j : ℤ),
    (Fintype.card (Circle (stx l t true)) : ℤ) - ones (stx l t true) < j - 2 * i - n →
    EX (fun e : Enhanced n => MM l t e.1) i j := by
  induction l with
  | zero =>
    intro t i j h
    refine EX_base fun e he => ?_
    rintro ⟨h1, h2⟩
    have h3 : stx 0 t true = t := by funext k; simp [stx]
    rw [h3, ← he] at h
    have := (dg_bd e).2
    rw [qdeg_eq] at h2
    rw [hdeg_ones] at h1 h2
    linarith
  | succ l ih =>
    intro t i j h
    set e0 : Fin (2 * n) := ⟨l, by omega⟩ with he0
    have hB1 := stx_upd e0 t true true
    have hB0 := stx_upd e0 t true false
    rw [stx_self] at hB1
    have hz : stx (e0.val + 1) t true e0 = true := by simp [stx]
    have ih' := fun t => ih (by omega) t
    have hf := fact hn (s := Function.update (stx (e0.val + 1) t true) e0 false) (k := e0)
      (Function.update_self _ _ _)
    rw [← upd_back hz] at hf
    rcases hf with hM | hM
    · obtain ⟨p0, q0, K⟩ := kink_ex hn e0 t true (by
        have := card_mrg hM
        simp only [Bool.not_true]; omega)
      refine kink_U hn K (ih' _ (i + 1) (j + 2) ?_)
      change (Fintype.card (Circle (stx e0.val _ true)) : ℤ) - ones (stx e0.val _ true) < _
      rw [hB1]
      have : j + 2 - 2 * (i + 1) - n = j - 2 * i - n := by ring
      rw [this]; exact h
    · have h1 := card_mrg hM
      have h2 := ones_down hz
      change (Fintype.card (Circle (stx (e0.val + 1) t true)) : ℤ) -
          ones (stx (e0.val + 1) t true) < _ at h
      refine step_good (e0 := e0) hn (ih' _ i j ?_) (ih' _ i j ?_)
      · change (Fintype.card (Circle (stx e0.val _ true)) : ℤ) - ones (stx e0.val _ true) < _
        rw [hB0]
        rw [h1, h2] at h
        push_cast at h ⊢
        linarith
      · change (Fintype.card (Circle (stx e0.val _ true)) : ℤ) - ones (stx e0.val _ true) < _
        rw [hB1]; exact h

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-! ### Support on two lines -/

lemma E_pow (i : Fin 2) (n : ℕ) (hn : 1 ≤ n) : Matrix.trace (E i ^ n) = 2 ^ (n + 1) := by
  have h2 : ∀ i, E i * E i = 2 • E i := by decide +kernel
  have h3 : ∀ i, Matrix.trace (E i) = 4 := by decide +kernel
  have : ∀ m, E i ^ (m + 1) = 2 ^ m • E i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, Matrix.smul_mul, h2, smul_smul, pow_succ]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [this, Matrix.trace_smul, h3, smul_eq_mul]
  ring

lemma card_const {n : ℕ} (hn : 1 ≤ n) (c : Bool) :
    Fintype.card (Circle (fun _ : Fin (2 * n) => c)) = n + 1 := by
  have h := card_trace hn (fun _ : Fin (2 * n) => c)
  have h1 : List.ofFn (LM (fun _ : Fin (2 * n) => c)) = List.ofFn (fun k : Fin (2 * n) =>
      if k.val % 2 = 0 then Lc c 0 else Lc c 1) := by
    congr 1
    funext k
    rw [LM_eq]
    rcases Nat.mod_two_eq_zero_or_one k.val with h0 | h0
    · have : par _ k = 0 := Fin.ext h0
      rw [this, if_pos h0]
    · have : par _ k = 1 := Fin.ext h0
      rw [this, if_neg (by omega)]
  rw [h1, prod_two] at h
  have h2 : Matrix.trace ((Lc c 0 * Lc c 1) ^ n) = 2 ^ (n + 1) := by
    cases c
    · have : Lc false 0 * Lc false 1 = E 1 := by simp [Lc]
      rw [this, E_pow _ _ hn]
    · have : Lc true 0 * Lc true 1 = E 0 := by simp [Lc]
      rw [this, E_pow _ _ hn]
  rw [h2] at h
  exact Nat.pow_right_injective le_rfl h

lemma stx_full {n : ℕ} (t : St n) (c : Bool) : stx (2 * n) t c = fun _ => c := by
  funext k; simp [stx]

lemma par_state {n : ℕ} (hn : 1 ≤ n) : ∀ (m : ℕ) (s : St n), ones s = m →
    (Fintype.card (Circle s) + m) % 2 = (n + 1) % 2 := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have : s = fun _ => false := by
      funext k
      by_contra h
      have h1 : s k = true := by simpa using h
      have := ones_down h1
      omega
    rw [this, card_const hn]
  | succ m ih =>
    intro s hs
    obtain ⟨k, hk⟩ : ∃ k, s k = true := by
      by_contra h
      push Not at h
      have : ones s = 0 := Finset.sum_eq_zero fun k _ => if_neg (h k)
      omega
    have h1 := ones_down hk
    have h2 := ih _ (by omega : ones (Function.update s k false) = m)
    have hf := fact hn (s := Function.update s k false) (k := k) (Function.update_self _ _ _)
    rw [← upd_back hk] at hf
    rcases hf with h | h <;> have := card_mrg h <;> omega

lemma par_e {n : ℕ} (hn : 1 ≤ n) (e : Enhanced n) : qdeg e - 2 * hdeg e ≠ 0 := by
  have h1 := par_state hn _ e.1 rfl
  have h2 : dg e = Fintype.card (Circle e.1) - 2 * (mns e : ℤ) := by
    unfold dg mns
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold vl
    cases e.2 c <;> simp
  rw [qdeg_eq, h2, hdeg_ones]
  omega

/-- Homogeneous chains. -/
def Hm {n : ℕ} (i j : ℤ) (f : Enhanced n → ℚ) : Prop := ∀ e, f e ≠ 0 → hdeg e = i ∧ qdeg e = j

lemma thin {n : ℕ} (hn : 1 ≤ n) {i j : ℤ} (h1 : j - 2 * i ≠ 1) (h2 : j - 2 * i ≠ -1)
    {y : Enhanced n → ℚ} (hy : Hm i j y) (hd : dJ n 0 y = 0) :
    ∃ w, Hm (i - 1) j w ∧ dJ n 0 w = y := by
  by_cases h0 : j - 2 * i = 0
  · refine ⟨0, fun e he => absurd rfl he, ?_⟩
    rw [map_zero]
    funext e
    by_contra h
    obtain ⟨h3, h4⟩ := hy e (Ne.symm h)
    apply par_e hn e
    rw [h3, h4]; exact h0
  have key : EX (fun e : Enhanced n => MM (2 * n) (fun _ => false) e.1) i j := by
    rcases lt_or_gt_of_ne h0 with h | h
    · apply lower hn _ le_rfl
      rw [stx_full, card_const hn]
      have : ones (fun _ : Fin (2 * n) => false) = 0 := by simp [ones]
      rw [this]; push_cast; omega
    · apply upper hn _ le_rfl
      rw [stx_full, card_const hn]
      have : ones (fun _ : Fin (2 * n) => true) = 2 * n := by simp [ones]
      rw [this]; push_cast; omega
  have hM : ∀ e : Enhanced n, MM (2 * n) (fun _ => false) e.1 := fun e k hk =>
    absurd k.isLt (not_lt.2 hk)
  obtain ⟨g, a1, a2⟩ := key y (fun e he => ⟨hM e, hy e he⟩) (fun e _ => by rw [hd]; rfl)
  exact ⟨g, fun e he => (a1 e he).2, funext fun e => a2 e (hM e)⟩

/-! ### From Lee's complex to the knight move -/

def Cc {n : ℕ} (i : ℤ) (f : Enhanced n → ℚ) : Prop := ∀ e, f e ≠ 0 → hdeg e = i
def Fl {n : ℕ} (p : ℤ) (f : Enhanced n → ℚ) : Prop := ∀ e, f e ≠ 0 → p ≤ qdeg e

lemma Cc.add {n : ℕ} {i : ℤ} {f g : Enhanced n → ℚ} (hf : Cc i f) (hg : Cc i g) : Cc i (f + g) := by
  intro e he
  by_cases h : f e = 0
  · exact hg e (by simpa [h] using he)
  · exact hf e h
lemma Cc.neg {n : ℕ} {i : ℤ} {f : Enhanced n → ℚ} (hf : Cc i f) : Cc i (-f) :=
  fun e he => hf e (by simpa using he)
lemma Fl.add {n : ℕ} {i : ℤ} {f g : Enhanced n → ℚ} (hf : Fl i f) (hg : Fl i g) : Fl i (f + g) := by
  intro e he
  by_cases h : f e = 0
  · exact hg e (by simpa [h] using he)
  · exact hf e h
lemma Fl.neg {n : ℕ} {i : ℤ} {f : Enhanced n → ℚ} (hf : Fl i f) : Fl i (-f) :=
  fun e he => hf e (by simpa using he)
lemma Fl.mono {n : ℕ} {i j : ℤ} (h : i ≤ j) {f : Enhanced n → ℚ} (hf : Fl j f) : Fl i f :=
  fun e he => h.trans (hf e he)
lemma Hm.cc {n : ℕ} {i j : ℤ} {f : Enhanced n → ℚ} (hf : Hm i j f) : Cc i f := fun e he => (hf e he).1
lemma Hm.fl {n : ℕ} {i j : ℤ} {f : Enhanced n → ℚ} (hf : Hm i j f) : Fl j f :=
  fun e he => (hf e he).2.ge

lemma Hm.dJ {n : ℕ} {i j c : ℤ} {f : Enhanced n → ℚ} (hf : Hm i j f) :
    Hm (i + 1) (j + c) (dJ n c f) := by
  intro e he
  obtain ⟨e1, k, h1, h2⟩ := dJ_ne he
  obtain ⟨h3, h4⟩ := hf e1 h2
  exact ⟨by rw [h1.hd, h3], by rw [h1.2.2.1, h4]⟩

lemma Cc.DL {n : ℕ} {i : ℤ} {f : Enhanced n → ℚ} (hf : Cc i f) : Cc (i + 1) (DL n f) := by
  intro e he
  unfold P_arxiv_1902_01819_c2.DL at he
  rw [LinearMap.add_apply, Pi.add_apply] at he
  by_cases h : dJ n 0 f e = 0
  · rw [h, zero_add] at he
    obtain ⟨e1, k, h1, h2⟩ := dJ_ne he
    rw [h1.hd, hf e1 h2]
  · obtain ⟨e1, k, h1, h2⟩ := dJ_ne h
    rw [h1.hd, hf e1 h2]

lemma Fl.DL {n : ℕ} {i : ℤ} {f : Enhanced n → ℚ} (hf : Fl i f) : Fl i (DL n f) := by
  intro e he
  unfold P_arxiv_1902_01819_c2.DL at he
  rw [LinearMap.add_apply, Pi.add_apply] at he
  by_cases h : dJ n 0 f e = 0
  · rw [h, zero_add] at he
    obtain ⟨e1, k, h1, h2⟩ := dJ_ne he
    have := hf e1 h2; have := h1.2.2.1; omega
  · obtain ⟨e1, k, h1, h2⟩ := dJ_ne h
    have := hf e1 h2; have := h1.2.2.1; omega

lemma comp_zero_of_fl {n : ℕ} {p j : ℤ} (h : j < p) {f : Enhanced n → ℚ} (hf : Fl p f) :
    comp j f = 0 := by
  funext e
  unfold comp
  split_ifs with h1
  · by_contra h2
    have := hf e h2; omega
  · rfl

lemma comp_hm {n : ℕ} {i : ℤ} (j : ℤ) {f : Enhanced n → ℚ} (hf : Cc i f) : Hm i j (comp j f) := by
  intro e he
  unfold comp at he
  split_ifs at he with h
  · exact ⟨hf e he, h⟩
  · exact absurd rfl he

lemma fl_succ {n : ℕ} {p : ℤ} {f : Enhanced n → ℚ} (hf : Fl p f) (h : comp p f = 0) :
    Fl (p + 1) f := by
  intro e he
  have h1 := hf e he
  rcases eq_or_lt_of_le h1 with h2 | h2
  · have := congrFun h e
    unfold comp at this
    rw [if_pos h2.symm] at this
    exact absurd this he
  · omega

lemma comp_self {n : ℕ} {i j : ℤ} {f : Enhanced n → ℚ} (hf : Hm i j f) : comp j f = f := by
  funext e
  unfold comp
  split_ifs with h
  · rfl
  · by_contra h1
    exact h (hf e (Ne.symm h1)).2

lemma qbd (n : ℕ) : ∃ M : ℕ, ∀ e : Enhanced n, -(M : ℤ) < qdeg e ∧ qdeg e < M := by
  refine ⟨∑ e : Enhanced n, ((qdeg e).natAbs + 1), fun e => ?_⟩
  have := Finset.single_le_sum (f := fun e : Enhanced n => (qdeg e).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  omega

lemma lee_ext {n : ℕ} (hn : 1 ≤ n) (i : ℤ) : ∀ (m : ℕ) (p : ℤ), (∀ e : Enhanced n, qdeg e < p + m) →
    2 * i + 3 < p → ∀ x : Enhanced n → ℚ, Cc i x → Fl p (DL n x) →
      ∃ x', Cc i x' ∧ Fl p x' ∧ DL n (x + x') = 0 := by
  intro m
  induction m with
  | zero =>
    intro p hp _ x hx hD
    refine ⟨0, fun e he => absurd rfl he, fun e he => absurd rfl he, ?_⟩
    rw [add_zero]
    funext e
    by_contra h
    have := hD e h; have := hp e; push_cast at this; omega
  | succ m ih =>
    intro p hp hpi x hx hD
    have h1 := comp_DL p (DL n x)
    rw [DL_sq hn, comp_zero_of_fl (show p - 4 < p by omega) hD, map_zero, add_zero] at h1
    have h0 : comp p (0 : Enhanced n → ℚ) = 0 := by funext e; simp [comp]
    rw [h0] at h1
    obtain ⟨w, w1, w2⟩ := thin hn (by omega) (by omega) (comp_hm p hx.DL) h1.symm
    rw [add_sub_cancel_right] at w1
    have h2 : Fl (p + 1) (DL n (x + -w)) := by
      refine fl_succ ?_ ?_
      · rw [map_add]
        exact hD.add (w1.fl.neg.DL)
      · rw [map_add, map_neg, ← sub_eq_add_neg, comp_sub, comp_DL p w,
          comp_zero_of_fl (show p - 4 < p by omega) w1.fl, map_zero, add_zero, comp_self w1, w2,
          sub_self]
    obtain ⟨x2, a1, a2, a3⟩ := ih (p + 1) (fun e => by have := hp e; push_cast at this ⊢; omega)
      (by omega) (x + -w) (hx.add w1.cc.neg) h2
    refine ⟨-w + x2, w1.cc.neg.add a1, w1.fl.neg.add (a2.mono (by omega)), ?_⟩
    rw [← add_assoc]; exact a3

lemma lee_low {n : ℕ} (hn : 1 ≤ n) (i p : ℤ) (hpi : p ≤ 2 * i - 1) : ∀ (m : ℕ)
    (y : Enhanced n → ℚ), Cc i y → Fl p (DL n y) → Fl (p - m) y →
      ∃ w, Cc (i - 1) w ∧ Fl p (y - DL n w) := by
  intro m
  induction m with
  | zero =>
    intro y hy _ hf
    refine ⟨0, fun e he => absurd rfl he, ?_⟩
    rw [map_zero, sub_zero]
    simpa using hf
  | succ m ih =>
    intro y hy hD hf
    set r : ℤ := p - (m + 1 : ℕ) with hr
    have hrp : r < p := by rw [hr]; push_cast; omega
    have h1 := comp_DL r y
    rw [comp_zero_of_fl hrp hD, comp_zero_of_fl (show r - 4 < r by omega) hf, map_zero,
      add_zero] at h1
    obtain ⟨w, w1, w2⟩ := thin hn (by omega) (by omega) (comp_hm r hy) h1.symm
    have w3 : Cc i (DL n w) := by have := w1.cc.DL; rwa [sub_add_cancel] at this
    have h2 : Fl (p - m) (y - DL n w) := by
      have : p - m = r + 1 := by rw [hr]; push_cast; ring
      rw [this]
      refine fl_succ ?_ ?_
      · rw [sub_eq_add_neg]; exact hf.add w1.fl.DL.neg
      · rw [comp_sub, comp_DL r w, comp_zero_of_fl (show r - 4 < r by omega) w1.fl, map_zero,
          add_zero, comp_self w1, w2, sub_self]
    have h3 : Fl p (DL n (y - DL n w)) := by rw [map_sub, DL_sq hn, sub_zero]; exact hD
    have h4 : Cc i (y - DL n w) := by rw [sub_eq_add_neg]; exact hy.add w3.neg
    obtain ⟨w', b1, b2⟩ := ih _ h4 h3 h2
    refine ⟨w + w', w1.cc.add b1, ?_⟩
    rw [map_add, ← sub_sub]; exact b2

lemma lee_low' {n : ℕ} (hn : 1 ≤ n) (i p : ℤ) (hpi : p ≤ 2 * i - 1)
    (y : Enhanced n → ℚ) (hy : Cc i y) (hD : Fl p (DL n y)) :
    ∃ w, Cc (i - 1) w ∧ Fl p (y - DL n w) := by
  obtain ⟨M, hM⟩ := qbd n
  refine lee_low hn i p hpi (p + M).toNat y hy hD fun e _ => ?_
  have := (hM e).1
  omega

lemma lee_ext' {n : ℕ} (hn : 1 ≤ n) (i p : ℤ) (hpi : 2 * i + 3 < p)
    (x : Enhanced n → ℚ) (hx : Cc i x) (hD : Fl p (DL n x)) :
    ∃ x', Cc i x' ∧ Fl p x' ∧ DL n (x + x') = 0 := by
  obtain ⟨M, hM⟩ := qbd n
  refine lee_ext hn i (M - p).toNat p (fun e => ?_) hpi x hx hD
  have := (hM e).2
  omega

lemma DL_of_closed {n : ℕ} {x : Enhanced n → ℚ} (hx : dJ n 0 x = 0) : DL n x = dJ n 4 x := by
  unfold DL; rw [LinearMap.add_apply, hx, zero_add]

lemma knight_surj {n : ℕ} (hn : 1 ≤ n) (hc : Nat.Coprime 3 n) {i : ℤ} (hi : i ≠ 0)
    {x : Enhanced n → ℚ} (hx : Hm i (2 * i + 1) x) (hd : dJ n 0 x = 0) :
    ∃ y w, Hm (i - 1) (2 * i - 3) y ∧ dJ n 0 y = 0 ∧ Hm (i - 1) (2 * i + 1) w ∧
      x = dJ n 0 w + dJ n 4 y := by
  have h1 : Fl (2 * i + 5) (DL n x) := by
    rw [DL_of_closed hd]
    exact (hx.dJ (c := 4)).fl.mono (by omega)
  obtain ⟨x', a1, a2, a3⟩ := lee_ext' hn i (2 * i + 5) (by omega) x hx.cc h1
  obtain ⟨y, b1, b2⟩ := lee_exact hn hc hi (x + x') (hx.cc.add a1) a3
  have h2 : Fl (2 * i + 1) (DL n y) := by
    rw [b2]; exact hx.fl.add (a2.mono (by omega))
  obtain ⟨w, c1, c2⟩ := lee_low' hn (i - 1) (2 * i - 3) (by omega) y b1 (h2.mono (by omega))
  set y' := y - DL n w with hy'
  have hD : DL n y' = x + x' := by rw [hy', map_sub, DL_sq hn, sub_zero, b2]
  have hcy : Cc (i - 1) y' := by
    have := c1.DL; rw [sub_add_cancel] at this
    rw [hy', sub_eq_add_neg y]; exact Cc.add b1 this.neg
  refine ⟨comp (2 * i - 3) y', comp (2 * i + 1) y', comp_hm _ hcy, ?_, comp_hm _ hcy, ?_⟩
  · have h3 := comp_DL (2 * i - 3) y'
    rw [comp_zero_of_fl (show 2 * i - 3 - 4 < 2 * i - 3 by omega) c2, map_zero, add_zero, hD,
      comp_zero_of_fl (show 2 * i - 3 < 2 * i + 1 by omega)
        (hx.fl.add (a2.mono (by omega)))] at h3
    exact h3.symm
  · have h3 := comp_DL (2 * i + 1) y'
    rw [hD, comp_add, comp_self hx, comp_zero_of_fl (show 2 * i + 1 < 2 * i + 5 by omega) a2,
      add_zero, show 2 * i + 1 - 4 = 2 * i - 3 by ring] at h3
    exact h3

lemma knight_inj {n : ℕ} (hn : 1 ≤ n) (hc : Nat.Coprime 3 n) {i : ℤ} (hi : i - 1 ≠ 0)
    {y w : Enhanced n → ℚ} (hy : Hm (i - 1) (2 * i - 3) y) (hd : dJ n 0 y = 0)
    (hw : Hm (i - 1) (2 * i + 1) w) (h : dJ n 4 y = dJ n 0 w) :
    ∃ z, Hm (i - 1 - 1) (2 * i - 3) z ∧ dJ n 0 z = y := by
  have h1 : DL n (y + -w) = -dJ n 4 w := by
    rw [map_add, DL_of_closed hd, h, map_neg]
    unfold DL; rw [LinearMap.add_apply]; abel
  have h2 : Fl (2 * i + 5) (DL n (y + -w)) := by
    rw [h1]; exact ((hw.dJ (c := 4)).fl.mono (by omega)).neg
  have hcY : Cc (i - 1) (y + -w) := hy.cc.add hw.cc.neg
  obtain ⟨x', a1, a2, a3⟩ := lee_ext' hn (i - 1) (2 * i + 5) (by omega) _ hcY h2
  obtain ⟨z, b1, b2⟩ := lee_exact hn hc hi _ (hcY.add a1) a3
  have hF : Fl (2 * i - 3) (y + -w + x') :=
    (hy.fl.add (hw.fl.neg.mono (by omega))).add (a2.mono (by omega))
  obtain ⟨u, c1, c2⟩ := lee_low' hn (i - 1 - 1) (2 * i - 5) (by omega) z b1
    (by rw [b2]; exact hF.mono (by omega))
  set z' := z - DL n u with hz'
  have hD : DL n z' = y + -w + x' := by rw [hz', map_sub, DL_sq hn, sub_zero, b2]
  have hcz : Cc (i - 1 - 1) z' := by
    have := c1.DL; rw [sub_add_cancel] at this
    rw [hz', sub_eq_add_neg z]; exact Cc.add b1 this.neg
  refine ⟨comp (2 * i - 3) z', comp_hm _ hcz, ?_⟩
  have h3 := comp_DL (2 * i - 3) z'
  rw [comp_zero_of_fl (show 2 * i - 3 - 4 < 2 * i - 5 by omega) c2, map_zero, add_zero, hD,
    comp_add, comp_add, comp_self hy,
    comp_zero_of_fl (show 2 * i - 3 < 2 * i + 1 by omega) hw.fl.neg,
    comp_zero_of_fl (show 2 * i - 3 < 2 * i + 5 by omega) a2, add_zero, add_zero] at h3
  exact h3.symm

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-! ### Ranks -/

lemma chains_eq (n : ℕ) (i j : ℤ) [DecidableEq (Enhanced n)] : chains n i j =
    Submodule.span ℚ ((fun e => (Pi.single e 1 : Enhanced n → ℚ)) ''
      {e | hdeg e = i ∧ qdeg e = j}) := by
  unfold chains
  congr!

lemma mem_chains {n : ℕ} {i j : ℤ} {f : Enhanced n → ℚ} : f ∈ chains n i j ↔ Hm i j f := by
  classical
  rw [chains_eq]
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, he, rfl⟩ := hx
      intro e' h'
      by_cases h1 : e' = e
      · subst h1; exact he
      · exact absurd (Pi.single_eq_of_ne h1 _) h'
    | zero => exact fun e he => absurd rfl he
    | add x y _ _ hx hy =>
      intro e he
      by_cases h : x e = 0
      · exact hy e (by simpa [h] using he)
      · exact hx e h
    | smul a x _ hx => exact fun e he => hx e (right_ne_zero_of_mul he)
  · intro h
    have : f = ∑ e, f e • (Pi.single e 1 : Enhanced n → ℚ) := by
      funext e'
      rw [Finset.sum_apply, Finset.sum_eq_single e']
      · simp
      · intro e _ he
        simp [Pi.single_eq_of_ne (Ne.symm he)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this]
    refine Submodule.sum_mem _ fun e _ => ?_
    by_cases h1 : f e = 0
    · rw [h1, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, h e h1, rfl⟩)

open Classical in
noncomputable def cc (n : ℕ) (i j : ℤ) : ℕ := ∑ e : Enhanced n, if hdeg e = i ∧ qdeg e = j then 1 else 0

lemma finrank_chains (n : ℕ) (i j : ℤ) : Module.finrank ℚ (chains n i j) = cc n i j := by
  classical
  have hli : LinearIndependent ℚ (fun e : {e : Enhanced n // hdeg e = i ∧ qdeg e = j} =>
      (Pi.single e.1 1 : Enhanced n → ℚ)) := by
    have := (Pi.basisFun ℚ (Enhanced n)).linearIndependent.comp
      (Subtype.val : {e : Enhanced n // hdeg e = i ∧ qdeg e = j} → _) Subtype.val_injective
    have h : (fun e : {e : Enhanced n // hdeg e = i ∧ qdeg e = j} =>
        (Pi.single e.1 1 : Enhanced n → ℚ)) = ⇑(Pi.basisFun ℚ (Enhanced n)) ∘ Subtype.val := by
      funext e
      rw [Function.comp_apply, Pi.basisFun_apply]
    rw [h]; exact this
  have h2 : chains n i j = Submodule.span ℚ (Set.range (fun e : {e : Enhanced n //
      hdeg e = i ∧ qdeg e = j} => (Pi.single e.1 1 : Enhanced n → ℚ))) := by
    rw [chains_eq]
    congr 1
    ext f
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨⟨e, he⟩, rfl⟩
    · rintro ⟨e, rfl⟩; exact ⟨e.1, e.2, rfl⟩
  rw [h2, finrank_span_eq_card hli, Fintype.card_subtype, cc, Finset.card_filter]

noncomputable def ZZ (n : ℕ) (i j : ℤ) : Submodule ℚ (Enhanced n → ℚ) :=
  LinearMap.ker (d n) ⊓ chains n i j
noncomputable def BB (n : ℕ) (i j : ℤ) : Submodule ℚ (Enhanced n → ℚ) :=
  (chains n (i - 1) j).map (d n)

lemma mem_ZZ {n : ℕ} {i j : ℤ} {f : Enhanced n → ℚ} : f ∈ ZZ n i j ↔ dJ n 0 f = 0 ∧ Hm i j f := by
  unfold ZZ
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_chains, d_eq]

lemma mem_BB {n : ℕ} {i j : ℤ} {f : Enhanced n → ℚ} :
    f ∈ BB n i j ↔ ∃ w, Hm (i - 1) j w ∧ dJ n 0 w = f := by
  unfold BB
  rw [Submodule.mem_map, d_eq]
  simp only [mem_chains]

lemma BB_le {n : ℕ} (hn : 1 ≤ n) (i j : ℤ) : BB n i j ≤ ZZ n i j := by
  intro f hf
  obtain ⟨w, h1, rfl⟩ := mem_BB.1 hf
  refine mem_ZZ.2 ⟨dz_sq hn w, ?_⟩
  have := h1.dJ (c := 0)
  rwa [sub_add_cancel, add_zero] at this

lemma kh_def (n : ℕ) (i j : ℤ) : kh n i j =
    Module.finrank ℚ (↥(ZZ n i j) ⧸ (BB n i j).submoduleOf (ZZ n i j)) := rfl

noncomputable def rk (n : ℕ) (i j : ℤ) : ℕ := Module.finrank ℚ ((chains n i j).map (d n))

lemma kh_rk {n : ℕ} (hn : 1 ≤ n) (i j : ℤ) : (kh n i j : ℤ) = cc n i j - rk n i j - rk n (i - 1) j := by
  have h1 := Submodule.finrank_quotient_add_finrank ((BB n i j).submoduleOf (ZZ n i j))
  rw [← kh_def] at h1
  have h2 : Module.finrank ℚ ((BB n i j).submoduleOf (ZZ n i j)) = rk n (i - 1) j :=
    (Submodule.submoduleOfEquivOfLe (BB_le hn i j)).finrank_eq
  have h3 := LinearMap.finrank_range_add_finrank_ker ((d n).domRestrict (chains n i j))
  rw [LinearMap.range_domRestrict, finrank_chains] at h3
  have h4 : Module.finrank ℚ (LinearMap.ker ((d n).domRestrict (chains n i j))) =
      Module.finrank ℚ (ZZ n i j) := by
    rw [LinearMap.ker_domRestrict]
    have h5 : ((LinearMap.ker (d n)).comap (chains n i j).subtype) =
        (ZZ n i j).submoduleOf (chains n i j) := by
      ext x
      simp only [Submodule.mem_comap, Submodule.submoduleOf, ZZ, Submodule.mem_inf]
      exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
    rw [h5]; exact (Submodule.submoduleOfEquivOfLe inf_le_right).finrank_eq
  rw [h2] at h1
  change rk n i j + _ = _ at h3
  omega

lemma chains_bot {n : ℕ} {i j : ℤ} (h : ¬ (-(n : ℤ) ≤ i ∧ i ≤ n)) : chains n i j = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [mem_chains] at hf
  rw [Submodule.mem_bot]
  funext e
  by_contra h1
  exact h ((hf e h1).1 ▸ hdeg_range e)

lemma rk_zero {n : ℕ} {i j : ℤ} (h : ¬ (-(n : ℤ) ≤ i ∧ i ≤ n)) : rk n i j = 0 := by
  unfold rk
  rw [chains_bot h, Submodule.map_bot, finrank_bot]

lemma shift_sum {n : ℕ} (F : ℤ → ℂ) (hF : ∀ i, F i ≠ 0 → -(n : ℤ) ≤ i ∧ i ≤ n) :
    ∑ i ∈ TT n, F (i - 1) = ∑ i ∈ TT n, F i := by
  have h1 := finsum_comp_equiv (Equiv.subRight (1 : ℤ)) (f := F)
  rw [finsum_eq_sum_of_support_subset (s := TT n), finsum_eq_sum_of_support_subset (s := TT n)] at h1
  · exact h1
  · intro i hi
    have := hF i hi
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  · intro i hi
    have := hF (i - 1) hi
    exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)

lemma euler_j {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    ∑ i ∈ TT n, (-1 : ℂ) ^ i * (kh n i j : ℂ) = ∑ i ∈ TT n, (-1 : ℂ) ^ i * (cc n i j : ℂ) := by
  have h1 := shift_sum (n := n) (fun i => (-1 : ℂ) ^ i * (rk n i j : ℂ)) (fun i hi => by
    by_contra h
    exact hi (by simp [rk_zero h]))
  have h2 : ∀ i ∈ TT n, (-1 : ℂ) ^ i * (kh n i j : ℂ) = (-1 : ℂ) ^ i * (cc n i j : ℂ) -
      (-1 : ℂ) ^ i * (rk n i j : ℂ) + (-1 : ℂ) ^ (i - 1) * (rk n (i - 1) j : ℂ) := by
    intro i _
    have h3 : (kh n i j : ℂ) = cc n i j - rk n i j - rk n (i - 1) j := by exact_mod_cast kh_rk hn i j
    rw [h3, zpow_sub_one₀ (by norm_num)]
    norm_num; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1]
  ring

lemma zpow_sum' {ι : Type*} (s : Finset ι) (f : ι → ℤ) {q : ℂ} (hq : q ≠ 0) :
    q ^ (∑ i ∈ s, f i) = ∏ i ∈ s, q ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hq, ih]

lemma chain_sum (n : ℕ) {q : ℂ} (hq : q ≠ 0) :
    ∑ e : Enhanced n, (-1 : ℂ) ^ hdeg e * q ^ qdeg e = jones n q := by
  classical
  have h0 : ∑ e : Enhanced n, (-1 : ℂ) ^ hdeg e * q ^ qdeg e =
      ∑ s : St n, ∑ F : Circle s → Bool, (-1 : ℂ) ^ hdeg (⟨s, F⟩ : Enhanced n) *
        q ^ qdeg (⟨s, F⟩ : Enhanced n) := by
    rw [← Fintype.sum_sigma']
    refine Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [h0, jones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : (Finset.univ.filter fun k => s k = true).card = ones s := by
    unfold ones; rw [Finset.card_filter]
  have h1 : ∀ F : Circle s → Bool, (-1 : ℂ) ^ hdeg (⟨s, F⟩ : Enhanced n) *
      q ^ qdeg (⟨s, F⟩ : Enhanced n) = ((-1) ^ n * (q ^ n)⁻¹ * (-q) ^ ones s) *
        ∏ c, q ^ vl (F c) := by
    intro F
    rw [qdeg_eq, hdeg_ones, zpow_add₀ hq, zpow_sub₀ hq, zpow_sub₀ (by norm_num), dg,
      zpow_sum' _ _ hq, neg_pow q]
    simp only [zpow_natCast]
    have : ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := by
      rw [← inv_pow]; norm_num
    rw [div_eq_mul_inv, div_eq_mul_inv, this]
    ring
  rw [Finset.sum_congr rfl fun F _ => h1 F, ← Finset.mul_sum]
  have h2 : ∑ F : Circle s → Bool, ∏ c, q ^ vl (F c) = (q + q⁻¹) ^ Nat.card (Circle s) := by
    have h3 := Finset.prod_univ_sum (fun _ : Circle s => (Finset.univ : Finset Bool))
      (fun _ b => q ^ vl b)
    rw [Fintype.piFinset_univ] at h3
    have h4 : ∑ b : Bool, q ^ vl b = q + q⁻¹ := by
      rw [Fintype.sum_bool]; simp [vl]
    rw [h4, Finset.prod_const, Finset.card_univ] at h3
    rw [Nat.card_eq_fintype_card, h3]
  rw [h2, hc, mul_assoc]

lemma khEuler {n : ℕ} (hn : 1 ≤ n) : KhovanovEuler n := by
  classical
  intro q hq
  set J : Finset ℤ := Finset.univ.image (fun e : Enhanced n => qdeg e) with hJ
  have hs : (Function.support fun p : ℤ × ℤ => (-1 : ℂ) ^ p.1 * q ^ p.2 * (kh n p.1 p.2 : ℂ)) ⊆
      ↑(TT n ×ˢ J) := by
    rintro ⟨i, j⟩ hp
    have h0 : kh n i j ≠ 0 := by
      intro h0; apply hp; simp [h0]
    have h1 := kh_range h0
    rw [Finset.mem_coe, Finset.mem_product]
    refine ⟨Finset.mem_Icc.2 ⟨by change _ ≤ i; omega, by change i ≤ _; omega⟩, ?_⟩
    by_contra h2
    apply h0
    have h3 : Subsingleton ↥(ZZ n i j) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have key : ∀ a : ↥(ZZ n i j), a.1 = 0 := by
        intro a
        funext e
        by_contra h
        exact h2 (Finset.mem_image.2 ⟨e, Finset.mem_univ _, ((mem_ZZ.1 a.2).2 e h).2⟩)
      rw [key a, key b]
    rw [kh_def]
    exact Module.finrank_zero_of_subsingleton
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_product_right, ← chain_sum n hq]
  have h1 : ∀ j ∈ J, ∑ i ∈ TT n, (-1 : ℂ) ^ i * q ^ j * (kh n i j : ℂ) =
      ∑ i ∈ TT n, (-1 : ℂ) ^ i * q ^ j * (cc n i j : ℂ) := by
    intro j _
    have := congrArg (fun z => q ^ j * z) (euler_j hn j)
    simp only [Finset.mul_sum] at this
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (this.trans (Finset.sum_congr rfl fun i _ => ?_))
      <;> ring
  dsimp only
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ i j, (-1 : ℂ) ^ i * q ^ j * (cc n i j : ℂ) = ∑ e : Enhanced n,
      if hdeg e = i ∧ qdeg e = j then (-1 : ℂ) ^ hdeg e * q ^ qdeg e else 0 := by
    intro i j
    unfold cc
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [h.1, h.2, mul_one]
    · rw [mul_zero]
  simp only [h2]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single (qdeg e), Finset.sum_eq_single (hdeg e), if_pos ⟨rfl, rfl⟩]
  · intro i _ hi; exact if_neg fun h => hi h.1.symm
  · intro h
    have := hdeg_range e
    exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h
  · intro j _ hj; exact Finset.sum_eq_zero fun i _ => if_neg fun h => hj h.2.symm
  · intro h; exact absurd (Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩) h

lemma khSupport {n : ℕ} (hn : 1 ≤ n) : LeeSupport n := by
  intro i j h
  by_contra hc
  push Not at hc
  apply h
  have h1 : (BB n i j).submoduleOf (ZZ n i j) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨h2, h3⟩ := mem_ZZ.1 x.2
    exact mem_BB.2 (thin hn (by omega) (by omega) h3 h2)
  rw [kh_def]
  have := Submodule.finrank_quotient_add_finrank ((BB n i j).submoduleOf (ZZ n i j))
  have h2 := congrArg (fun S : Submodule ℚ ↥(ZZ n i j) => Module.finrank ℚ ↥S) h1
  simp only [finrank_top] at h2
  omega

lemma knight {n : ℕ} (hn : 1 ≤ n) (hc : Nat.Coprime 3 n) {i : ℤ} (h0 : i ≠ 0) (h1 : i - 1 ≠ 0) :
    kh n i (2 * i + 1) = kh n (i - 1) (2 * i - 3) := by
  have hz : ∀ y : ↥(ZZ n (i - 1) (2 * i - 3)), dJ n 4 y.1 ∈ ZZ n i (2 * i + 1) := by
    intro y
    obtain ⟨a, b⟩ := mem_ZZ.1 y.2
    refine mem_ZZ.2 ⟨by rw [anti hn, a, map_zero, neg_zero], ?_⟩
    have := b.dJ (c := 4)
    rwa [sub_add_cancel, show 2 * i - 3 + 4 = 2 * i + 1 by ring] at this
  set φ : ↥(ZZ n (i - 1) (2 * i - 3)) →ₗ[ℚ]
      (↥(ZZ n i (2 * i + 1)) ⧸ (BB n i (2 * i + 1)).submoduleOf (ZZ n i (2 * i + 1))) :=
    (Submodule.mkQ _).comp (LinearMap.codRestrict _ ((dJ n 4).comp (Submodule.subtype _)) hz) with hφ
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨a, b⟩ := mem_ZZ.1 x.2
    obtain ⟨y, w, y1, y2, w1, h⟩ := knight_surj hn hc h0 b a
    refine ⟨⟨y, mem_ZZ.2 ⟨y2, y1⟩⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 ?_
    change dJ n 4 y - x.1 ∈ BB n i (2 * i + 1)
    have : dJ n 4 y - x.1 = -dJ n 0 w := by rw [h]; abel
    rw [this]
    exact Submodule.neg_mem _ (mem_BB.2 ⟨w, w1, rfl⟩)
  have hk : LinearMap.ker φ = (BB n (i - 1) (2 * i - 3)).submoduleOf (ZZ n (i - 1) (2 * i - 3)) := by
    ext y
    obtain ⟨a, b⟩ := mem_ZZ.1 y.2
    have h2 : y ∈ LinearMap.ker φ ↔ dJ n 4 y.1 ∈ BB n i (2 * i + 1) := by
      rw [LinearMap.mem_ker]
      exact Submodule.Quotient.mk_eq_zero _
    have h3 : y ∈ (BB n (i - 1) (2 * i - 3)).submoduleOf (ZZ n (i - 1) (2 * i - 3)) ↔
        y.1 ∈ BB n (i - 1) (2 * i - 3) := Iff.rfl
    rw [h2, h3, mem_BB, mem_BB]
    constructor
    · rintro ⟨w, w1, w2⟩
      exact knight_inj hn hc h1 b a w1 w2.symm
    · rintro ⟨z, z1, z2⟩
      refine ⟨-dJ n 4 z, ?_, by rw [map_neg, anti hn, neg_neg, z2]⟩
      have := z1.dJ (c := 4)
      rw [sub_add_cancel, show 2 * i - 3 + 4 = 2 * i + 1 by ring] at this
      exact fun e he => this e (by simpa using he)
  rw [kh_def, kh_def]
  exact ((Submodule.quotEquivOfEq _ _ hk.symm).trans
    (φ.quotKerEquivOfSurjective hs)).finrank_eq.symm

lemma two_lines {n : ℕ} (hn : 1 ≤ n) {q : ℂ} (hq : q ≠ 0) :
    ∑ i ∈ TT n, (-1 : ℂ) ^ i * q ^ (2 * i + 1) * (kh n i (2 * i + 1) : ℂ) +
      ∑ i ∈ TT n, (-1 : ℂ) ^ i * q ^ (2 * i - 1) * (kh n i (2 * i - 1) : ℂ) = jones n q := by
  classical
  rw [← khEuler hn q hq]
  have hs : (Function.support fun p : ℤ × ℤ => (-1 : ℂ) ^ p.1 * q ^ p.2 * (kh n p.1 p.2 : ℂ)) ⊆
      ↑((TT n).image (fun i : ℤ => (i, 2 * i + 1)) ∪ (TT n).image (fun i : ℤ => (i, 2 * i - 1))) := by
    rintro ⟨i, j⟩ hp
    have h0 : kh n i j ≠ 0 := by
      intro h0; apply hp; simp [h0]
    have h1 := kh_range h0
    have h2 : i ∈ TT n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [Finset.mem_coe, Finset.mem_union]
    rcases khSupport hn i j h0 with h | h
    · exact Or.inl (Finset.mem_image.2 ⟨i, h2, by rw [h]⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨i, h2, by rw [h]⟩)
  have hd : Disjoint ((TT n).image (fun i : ℤ => (i, 2 * i + 1)))
      ((TT n).image (fun i : ℤ => (i, 2 * i - 1))) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k, -, h3⟩ := Finset.mem_image.1 h2
    simp only [Prod.mk.injEq] at h3
    omega
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_union hd,
    Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1),
    Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]

lemma Lam_neg_one : ∀ m, Lam (3 * m) (-1 : ℂ) = 2 ∧ Lam (3 * m + 1) (-1 : ℂ) = -1 ∧
    Lam (3 * m + 2) (-1 : ℂ) = -1 := by
  intro m
  induction m with
  | zero => refine ⟨rfl, rfl, ?_⟩; norm_num [Lam]
  | succ m ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have h3 : Lam (3 * (m + 1)) (-1 : ℂ) = 2 := by
      change (-1 : ℂ) * Lam (3 * m + 2) (-1) - Lam (3 * m + 1) (-1) = 2
      rw [h1, h2]; norm_num
    have h4 : Lam (3 * (m + 1) + 1) (-1 : ℂ) = -1 := by
      change (-1 : ℂ) * Lam (3 * (m + 1)) (-1) - Lam (3 * m + 2) (-1) = -1
      rw [h3, h2]; norm_num
    refine ⟨h3, h4, ?_⟩
    change (-1 : ℂ) * Lam (3 * (m + 1) + 1) (-1) - Lam (3 * (m + 1)) (-1) = -1
    rw [h3, h4]; norm_num

lemma Lam_cop {n : ℕ} (hc : Nat.Coprime 3 n) : Lam n (-1 : ℂ) = -1 := by
  have h : n % 3 ≠ 0 := by
    intro h
    have h1 : 3 ∣ n := Nat.dvd_of_mod_eq_zero h
    have h2 := Nat.Coprime.eq_one_of_dvd hc h1
    omega
  have h1 := Lam_neg_one (n / 3)
  rcases (by omega : n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2) with h2 | h2
  · rw [h2]; exact h1.2.1
  · rw [h2]; exact h1.2.2

lemma khKnight {n : ℕ} (hn : 1 ≤ n) (hc : Nat.Coprime 3 n) : LeeKnightMove n := by
  classical
  -- `a i` and `b i` are the ranks on the two lines
  set a : ℤ → ℂ := fun i => (kh n i (2 * i + 1) : ℂ) with ha
  set b : ℤ → ℂ := fun i => (kh n i (2 * i - 1) : ℂ) with hb
  have hab : ∀ i, i ≠ 0 → i ≠ 1 → b (i - 1) = a i := by
    intro i h0 h1
    have := knight hn hc h0 (sub_ne_zero.2 h1)
    simp only [ha, hb]
    rw [this, show 2 * (i - 1) - 1 = 2 * i - 3 by ring]
  have hbs : ∀ i, b i ≠ 0 → -(n : ℤ) ≤ i ∧ i ≤ n := fun i hi =>
    kh_range (j := 2 * i - 1) (fun h => hi (by simp [hb, h]))
  have hsum : ∀ g : ℤ → ℂ, ∑ i ∈ TT n, (g i * a i - g i * b (i - 1)) =
      g 0 * (a 0 - b (-1)) + g 1 * (a 1 - b 0) := by
    intro g
    have h1 : ({0, 1} : Finset ℤ) ⊆ TT n := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [← Finset.sum_subset h1, Finset.sum_pair (by norm_num)]
    · norm_num; ring
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hab i hi.1 hi.2, sub_self]
  have hs1 := shift_sum (n := n) (fun i => (-1 : ℂ) ^ i * b i) (fun i hi => hbs i (right_ne_zero_of_mul hi))
  have hs2 := shift_sum (n := n) b hbs
  have e1 : (a 0 - b (-1)) - (a 1 - b 0) = 2 := by
    have h := two_lines hn (q := 1) one_ne_zero
    rw [jones_eq hn one_ne_zero] at h
    norm_num at h
    rw [Lam_cop hc] at h
    have h2 := hsum (fun i => (-1) ^ i)
    simp only [zpow_zero, zpow_one] at h2
    have h3 : ∑ i ∈ TT n, ((-1 : ℂ) ^ i * a i - (-1) ^ i * b (i - 1)) =
        ∑ i ∈ TT n, (-1 : ℂ) ^ i * a i + ∑ i ∈ TT n, (-1 : ℂ) ^ i * b i := by
      rw [← hs1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zpow_sub_one₀ (by norm_num)]; norm_num; ring
    rw [h3] at h2
    have h4 : ∑ i ∈ TT n, (-1 : ℂ) ^ i * a i + ∑ i ∈ TT n, (-1 : ℂ) ^ i * b i = 2 := by
      refine h.trans ?_
      norm_num
    rw [h4] at h2
    linear_combination -h2
  have e2 : (a 0 - b (-1)) + (a 1 - b 0) = 0 := by
    have h := two_lines hn (q := Complex.I) Complex.I_ne_zero
    rw [jones_eq hn Complex.I_ne_zero, Complex.inv_I, add_neg_cancel, zero_mul] at h
    have hz : ∀ i : ℤ, Complex.I ^ (2 * i) = (-1) ^ i := by
      intro i
      rw [zpow_mul]; congr 1
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, Complex.I_sq]
    have hm : ∀ i : ℤ, (-1 : ℂ) ^ i * (-1) ^ i = 1 := by
      intro i; rw [← mul_zpow]; norm_num
    have h2 := hsum (fun _ => 1)
    simp only [one_mul, Finset.sum_sub_distrib] at h2
    rw [hs2] at h2
    have h3 : Complex.I * (∑ i ∈ TT n, a i - ∑ i ∈ TT n, b i) = 0 := by
      rw [← h, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [zpow_add_one₀ Complex.I_ne_zero, hz]
        linear_combination (-(Complex.I * a i)) * hm i
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [zpow_sub_one₀ Complex.I_ne_zero, hz, Complex.inv_I]
        linear_combination (Complex.I * b i) * hm i
    rw [← h2]
    exact (mul_eq_zero.1 h3).resolve_left Complex.I_ne_zero
  have k0 : a 0 = b (-1) + 1 := by linear_combination (e1 + e2) / 2
  have k1 : a 1 = b 0 - 1 := by linear_combination (e2 - e1) / 2
  intro i
  by_cases h0 : i = 0
  · subst h0
    have : (kh n 0 (2 * 0 + 1) : ℤ) = kh n (-1) (2 * (-1) - 1) + 1 := by
      simp only [ha, hb] at k0; exact_mod_cast k0
    norm_num at this ⊢
    rw [this]; ring
  by_cases h1 : i = 1
  · subst h1
    have : (kh n 1 (2 * 1 + 1) : ℤ) = kh n 0 (2 * 0 - 1) - 1 := by
      simp only [ha, hb] at k1; exact_mod_cast k1
    norm_num at this ⊢
    rw [this]
  · rw [knight hn hc h0 (sub_ne_zero.2 h1), if_neg h0, if_neg (sub_ne_zero.2 h1)]

end OMA.P_arxiv_1902_01819_c2

namespace OMA.P_arxiv_1902_01819_c2
open Filter Topology MeasureTheory ProbabilityTheory
open OMA.S_arxiv_1902_01819_c2

/-! ### The lower line is the mirror image of the upper line -/

lemma coeffs {n : ℕ} (c : ℤ → ℂ)
    (h : ∀ x : ℂ, x ≠ 0 → 1 + x ≠ 0 → ∑ i ∈ TT n, c i * x ^ i = 0) : ∀ i ∈ TT n, c i = 0 := by
  classical
  set P : Polynomial ℂ := ∑ i ∈ TT n, Polynomial.C (c i) * Polynomial.X ^ (i + n + 1).toNat with hP
  have hev : ∀ x : ℂ, x ≠ 0 → 1 + x ≠ 0 → P.eval x = 0 := by
    intro x h0 h1
    have h2 := congrArg (fun z => x ^ ((n : ℤ) + 1) * z) (h x h0 h1)
    simp only [Finset.mul_sum, mul_zero] at h2
    rw [hP, Polynomial.eval_finsetSum, ← h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h3 := Finset.mem_Icc.1 hi
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_left_comm, ← zpow_add₀ h0]
    congr 2; ring
  have h0 : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono (s := ({0, -1} : Set ℂ)ᶜ) ?_ (Set.Finite.infinite_compl (by simp))
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    change P.eval x = Polynomial.eval x 0
    rw [hev x hx.1 (fun h => hx.2 (by linear_combination h)), Polynomial.eval_zero]
  intro i hi
  have h1 := congrArg (fun Q : Polynomial ℂ => Q.coeff (i + n + 1).toNat) h0
  simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at h1
  rw [Finset.sum_eq_single i] at h1
  · simpa using h1
  · intro k hk hki
    have a1 := Finset.mem_Icc.1 hk
    have a2 := Finset.mem_Icc.1 hi
    rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd hi h

lemma mirror {n : ℕ} (hn : 1 ≤ n) (hc : Nat.Coprime 3 n) (i : ℤ) :
    kh n (-i) (2 * (-i) + -1) = betti n i := by
  classical
  set b : ℤ → ℂ := fun i => (kh n i (2 * i + -1) : ℂ) with hb
  have hbs : ∀ i, b i ≠ 0 → -(n : ℤ) ≤ i ∧ i ≤ n := fun i hi =>
    kh_range (j := 2 * i + -1) (fun h => hi (by simp [hb, h]))
  have hK := khKnight hn hc
  have hba : ∀ i, b (i - 1) = betti n i - (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) := by
    intro i
    have h := hK i
    have h1 : (kh n (i - 1) (2 * (i - 1) + -1) : ℤ) =
        betti n i - (if i = 0 then 1 else 0) + (if i = 1 then 1 else 0) := by
      rw [show 2 * (i - 1) + -1 = 2 * i - 3 by ring, betti]
      simp only [sub_eq_zero] at h
      linarith
    simp only [hb]
    exact_mod_cast h1
  have hB : ∀ y : ℂ, y ≠ 0 → y * ∑ i ∈ TT n, b i * y ^ i = AA n y - 1 + y := by
    intro y hy
    have h := shift_sum (n := n) (fun i => b i * y ^ (i + 1)) (fun i hi => hbs i (left_ne_zero_of_mul hi))
    have h1 : y * ∑ i ∈ TT n, b i * y ^ i = ∑ i ∈ TT n, b i * y ^ (i + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zpow_add_one₀ hy]; ring
    rw [h1, ← h]
    have h2 : ∀ i ∈ TT n, b (i - 1) * y ^ (i - 1 + 1) = (betti n i : ℂ) * y ^ i -
        (if i = 0 then 1 else 0) + (if i = 1 then y else 0) := by
      intro i _
      rw [hba, sub_add_cancel]
      by_cases h0 : i = 0
      · subst h0; simp
      · by_cases h3 : i = 1
        · subst h3; simp; ring
        · simp [h0, h3]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos, if_pos, AA]
    · exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hst := fun {x : ℂ} (hx : x ≠ 0) => star hn (khEuler hn) (khSupport hn) hK hx
  have hneg : ∀ f : ℤ → ℂ, ∑ i ∈ TT n, f (-i) = ∑ i ∈ TT n, f i := by
    intro f
    refine Finset.sum_nbij' (fun i => -i) (fun i => -i) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_Icc.1 hi
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro i hi
      have := Finset.mem_Icc.1 hi
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro i _; exact neg_neg i
    · intro i _; exact neg_neg i
    · intro i _; rfl
  have key := coeffs (n := n) (fun i => b (-i) - betti n i) (by
    intro x hx h1
    have hy : x⁻¹ ≠ 0 := inv_ne_zero hx
    have e1 : ∑ i ∈ TT n, b (-i) * x ^ i = ∑ i ∈ TT n, b i * x⁻¹ ^ i := by
      rw [← hneg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_neg, inv_zpow, zpow_neg]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [e1]
    change _ - AA n x = 0
    have h2 := hB _ hy
    have h3 := hst hx
    have h4 := hst hy
    rw [inv_inv, show 1 + x⁻¹ + x = 1 + x + x⁻¹ by ring] at h4
    set L := Lam n (1 + x + x⁻¹)
    set Bs := ∑ i ∈ TT n, b i * x⁻¹ ^ i
    have h5 : Bs = x * (AA n x⁻¹ - 1 + x⁻¹) := by rw [← h2]; field_simp
    have h6 : (1 + x) * AA n x⁻¹ = L - x⁻¹ := by
      have := congrArg (fun z => x * z) h4
      have e : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
      linear_combination this + (L - x⁻¹ - AA n x⁻¹) * e
    apply (mul_eq_zero.1 (?_ : (1 + x) * (Bs - AA n x) = 0)).resolve_left h1
    have e : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    rw [h5]
    linear_combination x * h6 - h3 + x * e)
  by_cases hi : i ∈ TT n
  · have := key i hi
    have h2 : b (-i) = betti n i := by linear_combination this
    simp only [hb] at h2
    exact_mod_cast h2
  · have h1 : kh n (-i) (2 * (-i) + -1) = 0 := by
      by_contra h
      have := kh_range h
      exact hi (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have h2 : betti n i = 0 := by
      by_contra h
      have := kh_range h
      exact hi (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    rw [h1, h2]

lemma nu_Ici {n : ℕ} (h : Good n) (hv : 0 < cv n) (x : ℝ) :
    (nu n (Set.Ici (-x))).toReal =
      (∑ᶠ (i : ℤ) (_ : ((-i : ℤ) : ℝ) ≤ -mean n + x * sd n), (betti n i : ℝ)) / total n := by
  classical
  obtain ⟨-, h2, h3, h4⟩ := params h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [nu_apply h measurableSet_Ici, ENNReal.toReal_ofReal]
  · rw [h2, h3, h4]
    have := fs (n := n) (fun i => if ((-i : ℤ) : ℝ) ≤ -cm n + x * √(cv n) then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at this
    simp only [finsum_eq_if]
    rw [this, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : ((i : ℝ) - cm n) / √(cv n) ∈ Set.Ici (-x) ↔
        ((-i : ℤ) : ℝ) ≤ -cm n + x * √(cv n) := by
      rw [Set.mem_Ici, le_div_iff₀ (Real.sqrt_pos.2 hv)]
      push_cast
      constructor <;> intro h <;> linarith
    simp only [h5]
    split_ifs <;> simp
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact w_nonneg h i
    · exact le_rfl

lemma low_params {n : ℕ} (hn : 1 ≤ n) (hc : Nat.Coprime 3 n) :
    OMA.S_arxiv_1902_01819_c2.total n (-1) = total n ∧
    OMA.S_arxiv_1902_01819_c2.mean n (-1) = -mean n ∧
    OMA.S_arxiv_1902_01819_c2.sd n (-1) = sd n := by
  have hm : ∀ i, OMA.S_arxiv_1902_01819_c2.betti n (-1) (-i) = betti n i := mirror hn hc
  have t : OMA.S_arxiv_1902_01819_c2.total n (-1) = total n := by
    unfold OMA.S_arxiv_1902_01819_c2.total total
    rw [← finsum_comp_equiv (Equiv.neg ℤ)]
    exact finsum_congr fun i => by rw [Equiv.neg_apply, hm]
  have m : OMA.S_arxiv_1902_01819_c2.mean n (-1) = -mean n := by
    unfold OMA.S_arxiv_1902_01819_c2.mean mean
    rw [t, ← finsum_comp_equiv (Equiv.neg ℤ), ← neg_div, ← finsum_neg_distrib]
    congr 1
    exact finsum_congr fun i => by rw [Equiv.neg_apply, hm]; push_cast; ring
  refine ⟨t, m, ?_⟩
  unfold OMA.S_arxiv_1902_01819_c2.sd sd
  rw [t, m, ← finsum_comp_equiv (Equiv.neg ℤ)]
  congr 2
  exact finsum_congr fun i => by rw [Equiv.neg_apply, hm]; push_cast; ring

lemma gauss_symm (x : ℝ) : gaussianReal 0 1 (Set.Ici (-x)) = gaussianReal 0 1 (Set.Iic x) := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  conv_rhs => rw [← h]
  rw [Measure.map_apply measurable_neg measurableSet_Iic]
  congr 1
  ext y
  simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_Iic]
  constructor <;> intro h <;> linarith

lemma final_low (x : ℝ) : Tendsto
    (fun n : ℕ => (∑ᶠ (i : ℤ) (_ : (i : ℝ) ≤ OMA.S_arxiv_1902_01819_c2.mean n (-1) +
      x * OMA.S_arxiv_1902_01819_c2.sd n (-1)), (OMA.S_arxiv_1902_01819_c2.betti n (-1) i : ℝ)) /
        OMA.S_arxiv_1902_01819_c2.total n (-1))
    (atTop ⊓ 𝓟 {n | Nat.Coprime 3 n}) (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' mu_lim
    (E := Set.Ici (-x)) (by
      rw [frontier_Ici, ga_coe]
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      exact measure_singleton (-x))
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1
  rw [ga_coe, gauss_symm] at h2
  rw [cdf_eq_real]
  refine (h2.mono_left inf_le_left).congr' ?_
  have h3 : ∀ᶠ n in atTop ⊓ 𝓟 {n | Nat.Coprime 3 n}, Nat.Coprime 3 n :=
    eventually_inf_principal.2 (Eventually.of_forall fun n hn => hn)
  filter_upwards [h3, (eventually_ge_atTop 1).filter_mono inf_le_left,
    (cv_atTop.eventually_gt_atTop 0).filter_mono inf_le_left] with n hn hn1 hv
  have hg : Good n := ⟨hn1, khEuler hn1, khSupport hn1, khKnight hn1 hn⟩
  obtain ⟨t, m, s⟩ := low_params hn1 hn
  have hm : ∀ i, OMA.S_arxiv_1902_01819_c2.betti n (-1) (-i) = betti n i := mirror hn1 hn
  rw [t, m, s, ← finsum_comp_equiv (Equiv.neg ℤ)]
  simp only [Equiv.neg_apply, hm]
  rw [← nu_Ici hg hv, Function.comp_apply, mu, dif_pos hg, pm_coe]

end OMA.P_arxiv_1902_01819_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01819_c2.main := by
  intro ε hε x
  rcases hε with rfl | rfl
  · exact OMA.P_arxiv_1902_01819_c2.final (fun n hn hc =>
      ⟨OMA.P_arxiv_1902_01819_c2.khEuler hn, OMA.P_arxiv_1902_01819_c2.khSupport hn,
        OMA.P_arxiv_1902_01819_c2.khKnight hn hc⟩) x
  · exact OMA.P_arxiv_1902_01819_c2.final_low x
