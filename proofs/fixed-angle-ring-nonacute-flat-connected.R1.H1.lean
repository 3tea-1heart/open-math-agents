-- Credit: @longvvy
import OMAReductions.R_fixed_angle_ring_nonacute_flat_connected_R1

open scoped Polynomial
open Set Filter Topology Metric

namespace FixedAngleH1Proof

/-! ## Module 1: Semialgebraic Sets in `Fin n → ℝ` -/

inductive Sign3 : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

instance : Fintype Sign3 where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

noncomputable def signOf (x : ℝ) : Sign3 :=
  if x < 0 then .neg else if 0 < x then .pos else .zero

lemma signOf_lt_zero {x : ℝ} : signOf x = .neg ↔ x < 0 := by
  unfold signOf
  split_ifs with h1 h2
  · constructor
    · intro _; exact h1
    · intro _; rfl
  · constructor
    · intro h; cases h
    · intro h; exact (h1 h).elim
  · constructor
    · intro h; cases h
    · intro h; exact (h1 h).elim

lemma signOf_pos {x : ℝ} : signOf x = .pos ↔ 0 < x := by
  unfold signOf
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · intro h; exact (lt_asymm h1 h).elim
  · constructor
    · intro _; exact h2
    · intro _; rfl
  · constructor
    · intro h; cases h
    · intro h; exact (h2 h).elim

lemma signOf_eq_zero {x : ℝ} : signOf x = .zero ↔ x = 0 := by
  unfold signOf
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · intro h; exact (lt_irrefl (0 : ℝ) (h ▸ h1)).elim
  · constructor
    · intro h; cases h
    · intro h; exact (lt_irrefl (0 : ℝ) (h ▸ h2)).elim
  · constructor
    · intro _; exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    · intro _; rfl

lemma signOf_ne_zero {x : ℝ} : signOf x ≠ .zero ↔ x ≠ 0 :=
  not_congr signOf_eq_zero

def Sign3.mul : Sign3 → Sign3 → Sign3
  | .zero, _ => .zero
  | _, .zero => .zero
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

def Sign3.negSign : Sign3 → Sign3
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

lemma Sign3.mul_self_left {σ s : Sign3} (hσ : σ ≠ .zero) :
    Sign3.mul σ (Sign3.mul σ s) = s := by
  cases σ <;> cases s <;> simp at hσ ⊢ <;> rfl

lemma signOf_mul (a b : ℝ) : signOf (a * b) = Sign3.mul (signOf a) (signOf b) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [signOf_lt_zero.mpr ha, signOf_lt_zero.mpr hb, signOf_pos.mpr (mul_pos_of_neg_of_neg ha hb)]
    rfl
  · rw [mul_zero, signOf_eq_zero.mpr rfl, signOf_lt_zero.mpr ha]; rfl
  · rw [signOf_lt_zero.mpr ha, signOf_pos.mpr hb, signOf_lt_zero.mpr (mul_neg_of_neg_of_pos ha hb)]
    rfl
  · rw [zero_mul, signOf_eq_zero.mpr rfl, signOf_lt_zero.mpr hb]; rfl
  · rw [zero_mul, signOf_eq_zero.mpr rfl]; rfl
  · rw [zero_mul, signOf_eq_zero.mpr rfl, signOf_pos.mpr hb]; rfl
  · rw [signOf_pos.mpr ha, signOf_lt_zero.mpr hb, signOf_lt_zero.mpr (mul_neg_of_pos_of_neg ha hb)]
    rfl
  · rw [mul_zero, signOf_eq_zero.mpr rfl, signOf_pos.mpr ha]; rfl
  · rw [signOf_pos.mpr ha, signOf_pos.mpr hb, signOf_pos.mpr (mul_pos ha hb)]
    rfl

lemma signOf_neg (a : ℝ) : signOf (-a) = Sign3.negSign (signOf a) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [signOf_lt_zero.mpr ha, signOf_pos.mpr (neg_pos.mpr ha)]; rfl
  · rw [neg_zero, signOf_eq_zero.mpr rfl]; rfl
  · rw [signOf_pos.mpr ha, signOf_lt_zero.mpr (neg_neg_of_pos ha)]; rfl

lemma signOf_pow {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    signOf (a ^ k) = if Even k then .pos else signOf a := by
  induction k with
  | zero =>
    simp [signOf_pos.mpr zero_lt_one]
  | succ k ih =>
    rw [pow_succ, signOf_mul, ih]
    simp only [Nat.even_add_one]
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · rw [signOf_lt_zero.mpr hlt]
      by_cases he : Even k <;> simp [he, Sign3.mul]
    · exact (ha rfl).elim
    · rw [signOf_pos.mpr hgt]
      by_cases he : Even k <;> simp [he, Sign3.mul]

abbrev BasicCond (n : ℕ) := List (MvPolynomial (Fin n) ℝ) × List (MvPolynomial (Fin n) ℝ)

def evalBasic {n : ℕ} (b : BasicCond n) (x : Fin n → ℝ) : Prop :=
  (∀ p ∈ b.1, MvPolynomial.eval x p = 0) ∧ (∀ q ∈ b.2, 0 < MvPolynomial.eval x q)

def evalDNF {n : ℕ} (L : List (BasicCond n)) (x : Fin n → ℝ) : Prop :=
  ∃ b ∈ L, evalBasic b x

def IsSemialgebraic {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ L : List (BasicCond n), S = { x | evalDNF L x }

lemma isSemialgebraic_empty {n : ℕ} : IsSemialgebraic (∅ : Set (Fin n → ℝ)) :=
  ⟨[], by ext x; simp [evalDNF]⟩

lemma isSemialgebraic_univ {n : ℕ} : IsSemialgebraic (Set.univ : Set (Fin n → ℝ)) :=
  ⟨[([], [])], by ext x; simp [evalDNF, evalBasic]⟩

lemma isSemialgebraic_eq_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | MvPolynomial.eval x p = 0 } :=
  ⟨[([p], [])], by ext x; simp [evalDNF, evalBasic]⟩

lemma isSemialgebraic_pos {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | 0 < MvPolynomial.eval x q } :=
  ⟨[([], [q])], by ext x; simp [evalDNF, evalBasic]⟩

lemma isSemialgebraic_lt_zero {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | MvPolynomial.eval x q < 0 } := by
  convert isSemialgebraic_pos (-q) using 1
  ext x
  simp

lemma isSemialgebraic_sign {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Sign3) :
    IsSemialgebraic { x : Fin n → ℝ | signOf (MvPolynomial.eval x p) = s } := by
  cases s with
  | neg =>
    convert isSemialgebraic_lt_zero p using 1
    ext x; simp [signOf_lt_zero]
  | zero =>
    convert isSemialgebraic_eq_zero p using 1
    ext x; simp [signOf_eq_zero]
  | pos =>
    convert isSemialgebraic_pos p using 1
    ext x; simp [signOf_pos]

lemma IsSemialgebraic.union {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsSemialgebraic A) (hB : IsSemialgebraic B) : IsSemialgebraic (A ∪ B) := by
  rcases hA with ⟨LA, rfl⟩
  rcases hB with ⟨LB, rfl⟩
  refine ⟨LA ++ LB, ?_⟩
  ext x
  simp [evalDNF, or_and_right, exists_or]

lemma IsSemialgebraic.inter {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsSemialgebraic A) (hB : IsSemialgebraic B) : IsSemialgebraic (A ∩ B) := by
  rcases hA with ⟨LA, rfl⟩
  rcases hB with ⟨LB, rfl⟩
  refine ⟨LA.flatMap (fun a => LB.map (fun b => (a.1 ++ b.1, a.2 ++ b.2))), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred, evalDNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, ha1, ha2⟩, ⟨b, hb, hb1, hb2⟩⟩
    refine ⟨(a.1 ++ b.1, a.2 ++ b.2), ⟨a, ha, b, hb, rfl⟩, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ha1 p hp
      · exact hb1 p hp
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ha2 q hq
      · exact hb2 q hq
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h1, h2⟩
    refine ⟨⟨a, ha, fun p hp => h1 p (List.mem_append_left _ hp),
      fun q hq => h2 q (List.mem_append_left _ hq)⟩,
      ⟨b, hb, fun p hp => h1 p (List.mem_append_right _ hp),
      fun q hq => h2 q (List.mem_append_right _ hq)⟩⟩

lemma isSemialgebraic_ne_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | MvPolynomial.eval x p ≠ 0 } := by
  have : { x : Fin n → ℝ | MvPolynomial.eval x p ≠ 0 } =
      { x | MvPolynomial.eval x p < 0 } ∪ { x | 0 < MvPolynomial.eval x p } := by
    ext x
    exact ne_iff_lt_or_gt (a := MvPolynomial.eval x p) (b := (0 : ℝ))
  rw [this]
  exact (isSemialgebraic_lt_zero p).union (isSemialgebraic_pos p)

lemma isSemialgebraic_le_zero {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | MvPolynomial.eval x q ≤ 0 } := by
  have : { x : Fin n → ℝ | MvPolynomial.eval x q ≤ 0 } =
      { x | MvPolynomial.eval x q < 0 } ∪ { x | MvPolynomial.eval x q = 0 } := by
    ext x
    exact le_iff_lt_or_eq (a := MvPolynomial.eval x q) (b := (0 : ℝ))
  rw [this]
  exact (isSemialgebraic_lt_zero q).union (isSemialgebraic_eq_zero q)

lemma isSemialgebraic_compl_basic {n : ℕ} (b : BasicCond n) :
    IsSemialgebraic ({ x : Fin n → ℝ | evalBasic b x }ᶜ) := by
  rcases b with ⟨ps, qs⟩
  have hps : ∀ L : List (MvPolynomial (Fin n) ℝ),
      IsSemialgebraic { x : Fin n → ℝ | ¬ ∀ p ∈ L, MvPolynomial.eval x p = 0 } := by
    intro L
    induction L with
    | nil => simpa using isSemialgebraic_empty
    | cons p tl ih =>
      have : { x : Fin n → ℝ | ¬ ∀ r ∈ p :: tl, MvPolynomial.eval x r = 0 } =
          { x | MvPolynomial.eval x p ≠ 0 } ∪ { x | ¬ ∀ r ∈ tl, MvPolynomial.eval x r = 0 } := by
        ext x
        simp only [Set.mem_union, Set.mem_ofPred, List.forall_mem_cons, not_and_or]
      rw [this]
      exact (isSemialgebraic_ne_zero p).union ih
  have hqs : ∀ L : List (MvPolynomial (Fin n) ℝ),
      IsSemialgebraic { x : Fin n → ℝ | ¬ ∀ q ∈ L, 0 < MvPolynomial.eval x q } := by
    intro L
    induction L with
    | nil => simpa using isSemialgebraic_empty
    | cons q tl ih =>
      have : { x : Fin n → ℝ | ¬ ∀ r ∈ q :: tl, 0 < MvPolynomial.eval x r } =
          { x | MvPolynomial.eval x q ≤ 0 } ∪ { x | ¬ ∀ r ∈ tl, 0 < MvPolynomial.eval x r } := by
        ext x
        simp only [Set.mem_union, Set.mem_ofPred, List.forall_mem_cons, not_and_or, not_lt]
      rw [this]
      exact (isSemialgebraic_le_zero q).union ih
  have : ({ x : Fin n → ℝ | evalBasic (ps, qs) x }ᶜ) =
      { x | ¬ ∀ p ∈ ps, MvPolynomial.eval x p = 0 } ∪
      { x | ¬ ∀ q ∈ qs, 0 < MvPolynomial.eval x q } := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred, evalBasic, not_and_or]
  rw [this]
  exact (hps ps).union (hqs qs)

lemma IsSemialgebraic.compl {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsSemialgebraic A) :
    IsSemialgebraic (Aᶜ) := by
  rcases hA with ⟨L, rfl⟩
  induction L with
  | nil =>
    convert isSemialgebraic_univ (n := n)
    ext x; simp [evalDNF]
  | cons b tl ih =>
    have : ({ x : Fin n → ℝ | evalDNF (b :: tl) x }ᶜ) =
        ({ x | evalBasic b x }ᶜ) ∩ ({ x | evalDNF tl x }ᶜ) := by
      ext x; simp [evalDNF]
    rw [this]
    exact (isSemialgebraic_compl_basic b).inter ih

lemma IsSemialgebraic.diff {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsSemialgebraic A) (hB : IsSemialgebraic B) : IsSemialgebraic (A \ B) :=
  hA.inter hB.compl

lemma isSemialgebraic_biUnion_list {n : ℕ} {α : Type*} (L : List α)
    (f : α → Set (Fin n → ℝ)) (hf : ∀ a ∈ L, IsSemialgebraic (f a)) :
    IsSemialgebraic (⋃ a ∈ L, f a) := by
  induction L with
  | nil => simpa using isSemialgebraic_empty
  | cons a tl ih =>
    have : (⋃ x ∈ a :: tl, f x) = f a ∪ (⋃ x ∈ tl, f x) := by
      ext y; simp
    rw [this]
    exact (hf a List.mem_cons_self).union (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))

lemma isSemialgebraic_biUnion_finset {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → Set (Fin n → ℝ)) (hf : ∀ a ∈ s, IsSemialgebraic (f a)) :
    IsSemialgebraic (⋃ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemialgebraic_empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma isSemialgebraic_biInter_finset {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → Set (Fin n → ℝ)) (hf : ∀ a ∈ s, IsSemialgebraic (f a)) :
    IsSemialgebraic (⋂ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemialgebraic_univ
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma isSemialgebraic_iUnion_fintype {n : ℕ} {α : Type*} [Fintype α]
    (f : α → Set (Fin n → ℝ)) (hf : ∀ a, IsSemialgebraic (f a)) :
    IsSemialgebraic (⋃ a, f a) := by
  simpa using isSemialgebraic_biUnion_finset Finset.univ f (fun a _ => hf a)

lemma isSemialgebraic_iInter_fintype {n : ℕ} {α : Type*} [Fintype α]
    (f : α → Set (Fin n → ℝ)) (hf : ∀ a, IsSemialgebraic (f a)) :
    IsSemialgebraic (⋂ a, f a) := by
  simpa using isSemialgebraic_biInter_finset Finset.univ f (fun a _ => hf a)

lemma eval_bind₁_real {m n : ℕ} (Φ : Fin n → MvPolynomial (Fin m) ℝ)
    (p : MvPolynomial (Fin n) ℝ) (y : Fin m → ℝ) :
    MvPolynomial.eval y (MvPolynomial.bind₁ Φ p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval y (Φ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma IsSemialgebraic.preimage_poly {m n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S)
    (Φ : Fin n → MvPolynomial (Fin m) ℝ) :
    IsSemialgebraic ((fun y i => MvPolynomial.eval y (Φ i)) ⁻¹' S) := by
  rcases hS with ⟨L, rfl⟩
  refine ⟨L.map (fun b => (b.1.map (MvPolynomial.bind₁ Φ), b.2.map (MvPolynomial.bind₁ Φ))), ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred, evalDNF, List.mem_map, evalBasic]
  constructor
  · rintro ⟨b, hb, hb1, hb2⟩
    refine ⟨_, ⟨b, hb, rfl⟩, ?_, ?_⟩
    · intro r hr
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      rw [eval_bind₁_real]
      exact hb1 p hp
    · intro r hr
      rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
      rw [eval_bind₁_real]
      exact hb2 q hq
  · rintro ⟨_, ⟨b, hb, rfl⟩, h1, h2⟩
    refine ⟨b, hb, ?_, ?_⟩
    · intro p hp
      have := h1 (MvPolynomial.bind₁ Φ p) (List.mem_map_of_mem hp)
      rwa [eval_bind₁_real] at this
    · intro q hq
      have := h2 (MvPolynomial.bind₁ Φ q) (List.mem_map_of_mem hq)
      rwa [eval_bind₁_real] at this

/-! ### Univariate splitting `Fin (n + 1) → ℝ` as `Fin.snoc x t` -/

noncomputable def toUnivar {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    Polynomial (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun i => Fin.lastCases Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j)) i) p

lemma eval_map_toUnivar {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    ((toUnivar p).map (MvPolynomial.eval x)).eval t = MvPolynomial.eval (Fin.snoc x t) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [toUnivar]
  | add p q hp hq =>
    have hadd : toUnivar (p + q) = toUnivar p + toUnivar q := by
      simp [toUnivar, MvPolynomial.eval₂_add]
    rw [hadd, Polynomial.map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    have hmul : toUnivar (p * MvPolynomial.X i) =
        toUnivar p * Fin.lastCases Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j)) i := by
      simp [toUnivar, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [hmul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.eval_X]
    congr 1
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp

noncomputable def fromUnivar {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℝ)) :
    MvPolynomial (Fin (n + 1)) ℝ :=
  P.eval₂ (MvPolynomial.rename Fin.castSucc).toRingHom (MvPolynomial.X (Fin.last n))

lemma eval_fromUnivar {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (t : ℝ) :
    MvPolynomial.eval (Fin.snoc x t) (fromUnivar P) = (P.map (MvPolynomial.eval x)).eval t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : fromUnivar (p + q) = fromUnivar p + fromUnivar q := by
      simp [fromUnivar, Polynomial.eval₂_add]
    rw [hadd, map_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial k a =>
    simp only [fromUnivar, Polynomial.eval₂_monomial, Polynomial.map_monomial,
      Polynomial.eval_monomial, map_mul, map_pow, MvPolynomial.eval_X, Fin.snoc_last]
    congr 1
    change MvPolynomial.eval (Fin.snoc x t) (MvPolynomial.rename Fin.castSucc a) =
      MvPolynomial.eval x a
    rw [MvPolynomial.eval_rename]
    have hcomp : Fin.snoc x t ∘ Fin.castSucc = x := by
      ext j; simp
    rw [hcomp]

/-! ### 1D Semialgebraic Germ Lemma near `0⁺` -/

lemma univar_eventually_const_sign (p : ℝ[X]) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ s : Sign3, ∀ t ∈ Set.Ioo 0 δ, signOf (p.eval t) = s := by
  classical
  by_cases hp : p = 0
  · refine ⟨1, zero_lt_one, .zero, fun t _ => ?_⟩
    simp [hp, signOf_eq_zero]
  · let posRoots := p.roots.toFinset.filter (fun r => 0 < r)
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, p.eval t ≠ 0 := by
      by_cases hne : posRoots.Nonempty
      · refine ⟨posRoots.min' hne, (Finset.mem_filter.mp (Finset.min'_mem posRoots hne)).2, ?_⟩
        intro t ht hzero
        have hmem : t ∈ posRoots := by
          rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp]
          exact ⟨hzero, ht.1⟩
        exact (not_le_of_gt ht.2) (Finset.min'_le posRoots t hmem)
      · refine ⟨1, zero_lt_one, fun t ht hzero => hne ⟨t, ?_⟩⟩
        rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact ⟨hzero, ht.1⟩
    rcases hδ_ex with ⟨δ, hδ, hnz⟩
    have ht0 : δ / 2 ∈ Set.Ioo 0 δ := ⟨by linarith, by linarith⟩
    refine ⟨δ, hδ, signOf (p.eval (δ / 2)), fun t ht => ?_⟩
    have hpt0 : p.eval (δ / 2) ≠ 0 := hnz (δ / 2) ht0
    have hpt : p.eval t ≠ 0 := hnz t ht
    have hsame : (0 < p.eval t ↔ 0 < p.eval (δ / 2)) := by
      by_contra hdiff
      let a := min t (δ / 2)
      let b := max t (δ / 2)
      have hab : a ≤ b := min_le_max
      have ha_mem : a ∈ Set.Ioo 0 δ := ⟨lt_min ht.1 ht0.1, min_lt_iff.mpr (Or.inl ht.2)⟩
      have hb_mem : b ∈ Set.Ioo 0 δ := ⟨lt_of_lt_of_le ha_mem.1 hab, max_lt ht.2 ht0.2⟩
      have hneg_pos : p.eval a * p.eval b < 0 := by
        rcases le_total t (δ / 2) with hle | hle
        · have ha_eq : a = t := min_eq_left hle
          have hb_eq : b = δ / 2 := max_eq_right hle
          rw [ha_eq, hb_eq]
          rcases lt_or_gt_of_ne hpt with h1 | h1 <;> rcases lt_or_gt_of_ne hpt0 with h2 | h2
          · exfalso; apply hdiff; exact ⟨fun h => (lt_asymm h h1).elim, fun h => (lt_asymm h h2).elim⟩
          · exact mul_neg_of_neg_of_pos h1 h2
          · exact mul_neg_of_pos_of_neg h1 h2
          · exfalso; apply hdiff; exact ⟨fun _ => h2, fun _ => h1⟩
        · have ha_eq : a = δ / 2 := min_eq_right hle
          have hb_eq : b = t := max_eq_left hle
          rw [ha_eq, hb_eq]
          rcases lt_or_gt_of_ne hpt with h1 | h1 <;> rcases lt_or_gt_of_ne hpt0 with h2 | h2
          · exfalso; apply hdiff; exact ⟨fun h => (lt_asymm h h1).elim, fun h => (lt_asymm h h2).elim⟩
          · exact mul_neg_of_pos_of_neg h2 h1
          · exact mul_neg_of_neg_of_pos h2 h1
          · exfalso; apply hdiff; exact ⟨fun _ => h2, fun _ => h1⟩
      rcases lt_or_gt_of_ne (hnz a ha_mem) with ha_lt | ha_gt
      · have hb_gt : 0 < p.eval b := by nlinarith
        obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hab p.continuous.continuousOn
          ⟨ha_lt.le, hb_gt.le⟩
        exact hnz c ⟨lt_of_lt_of_le ha_mem.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 hb_mem.2⟩ hc_eq
      · have hb_lt : p.eval b < 0 := by nlinarith
        obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hab p.continuous.continuousOn
          ⟨hb_lt.le, ha_gt.le⟩
        exact hnz c ⟨lt_of_lt_of_le ha_mem.1 hc_mem.1, lt_of_le_of_lt hc_mem.2 hb_mem.2⟩ hc_eq
    rcases lt_or_gt_of_ne hpt0 with h0 | h0
    · have h1 : p.eval t < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => not_lt.mpr h0.le (hsame.mp h))) hpt
      rw [signOf_lt_zero.mpr h1, signOf_lt_zero.mpr h0]
    · have h1 : 0 < p.eval t := hsame.mpr h0
      rw [signOf_pos.mpr h1, signOf_pos.mpr h0]

lemma list_univar_eventually_const_sign (ps : List ℝ[X]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ ps, ∃ s : Sign3, ∀ t ∈ Set.Ioo 0 δ, signOf (p.eval t) = s := by
  induction ps with
  | nil => exact ⟨1, zero_lt_one, fun _ h => (List.not_mem_nil h).elim⟩
  | cons p tl ih =>
    rcases univar_eventually_const_sign p with ⟨δ1, hδ1, s1, hs1⟩
    rcases ih with ⟨δ2, hδ2, htl⟩
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨s1, fun t ht => hs1 t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩⟩
    · rcases htl q hq with ⟨s, hs⟩
      exact ⟨s, fun t ht => hs t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩⟩

lemma IsSemialgebraic.eventually_Ioo_mem_or_not_mem {S : Set (Fin 1 → ℝ)}
    (hS : IsSemialgebraic S) :
    ∃ δ : ℝ, 0 < δ ∧
      ((∀ t ∈ Set.Ioo 0 δ, (fun _ : Fin 1 => t) ∈ S) ∨
       (∀ t ∈ Set.Ioo 0 δ, (fun _ : Fin 1 => t) ∉ S)) := by
  rcases hS with ⟨L, rfl⟩
  let allPolys : List ℝ[X] :=
    L.flatMap (fun b =>
      (b.1.map (fun p => (toUnivar p).map (MvPolynomial.eval Fin.elim0))) ++
      (b.2.map (fun q => (toUnivar q).map (MvPolynomial.eval Fin.elim0))))
  rcases list_univar_eventually_const_sign allPolys with ⟨δ, hδ, hconst⟩
  have hsnoc : ∀ t : ℝ, Fin.snoc (Fin.elim0 : Fin 0 → ℝ) t = (fun _ : Fin 1 => t) := by
    intro t; ext i; fin_cases i; rfl
  have ht0 : δ / 2 ∈ Set.Ioo 0 δ := ⟨by linarith, by linarith⟩
  have heq_mem : ∀ t ∈ Set.Ioo 0 δ, evalDNF L (fun _ => t) ↔ evalDNF L (fun _ => (δ / 2)) := by
    intro t ht
    simp only [evalDNF, evalBasic]
    refine exists_congr (fun b => and_congr_right fun hb => and_congr ?_ ?_)
    · refine forall_congr' (fun p => imp_congr_right fun hp => ?_)
      have hmem : (toUnivar p).map (MvPolynomial.eval Fin.elim0) ∈ allPolys := by
        rw [List.mem_flatMap]
        exact ⟨b, hb, List.mem_append_left _ (List.mem_map_of_mem hp)⟩
      rcases hconst _ hmem with ⟨s, hs⟩
      rw [← hsnoc t, ← hsnoc (δ / 2), ← eval_map_toUnivar, ← eval_map_toUnivar,
        ← signOf_eq_zero, ← signOf_eq_zero, hs t ht, hs (δ / 2) ht0]
    · refine forall_congr' (fun q => imp_congr_right fun hq => ?_)
      have hmem : (toUnivar q).map (MvPolynomial.eval Fin.elim0) ∈ allPolys := by
        rw [List.mem_flatMap]
        exact ⟨b, hb, List.mem_append_right _ (List.mem_map_of_mem hq)⟩
      rcases hconst _ hmem with ⟨s, hs⟩
      rw [← hsnoc t, ← hsnoc (δ / 2), ← eval_map_toUnivar, ← eval_map_toUnivar,
        ← signOf_pos, ← signOf_pos, hs t ht, hs (δ / 2) ht0]
  by_cases h0 : evalDNF L (fun _ => (δ / 2))
  · exact ⟨δ, hδ, Or.inl (fun t ht => (heq_mem t ht).mpr h0)⟩
  · exact ⟨δ, hδ, Or.inr (fun t ht h => h0 ((heq_mem t ht).mp h))⟩

/-! ## Module 2: Pseudo-Remainder and Univariate Sign Tableau over `ℝ` -/

section PseudoRem

variable {R : Type*} [CommRing R]

noncomputable def pseudoRemAux (h : R[X]) : ℕ → R[X] → ℕ × R[X]
  | 0, g => (0, g)
  | fuel + 1, g =>
    by
      classical
      exact
        if g = 0 then (0, 0)
        else if g.natDegree < h.natDegree then (0, g)
        else
          let m := g.natDegree
          let d := h.natDegree
          let g1 := Polynomial.C h.leadingCoeff * g.erase m -
            Polynomial.C g.leadingCoeff * (Polynomial.X ^ (m - d) * h.erase d)
          let res := pseudoRemAux h fuel g1
          (res.1 + 1, res.2)

lemma erase_lead_add_monomial (p : R[X]) :
    Polynomial.C p.leadingCoeff * Polynomial.X ^ p.natDegree + p.erase p.natDegree = p := by
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k = p.natDegree
  · subst hk
    rw [if_pos rfl, mul_one, Polynomial.erase_same, add_zero, Polynomial.coeff_natDegree]
  · rw [if_neg hk, mul_zero, zero_add, Polynomial.erase_ne p hk]

lemma natDegree_erase_lead_lt {p : R[X]} (hd : 0 < p.natDegree) :
    (p.erase p.natDegree).natDegree < p.natDegree := by
  have hle : (p.erase p.natDegree).natDegree ≤ p.natDegree - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    by_cases hkeq : k = p.natDegree
    · subst hkeq; exact Polynomial.erase_same p p.natDegree
    · rw [Polynomial.erase_ne p hkeq]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  omega

lemma pseudoRem_step_deg {g h : R[X]} (_hg : g ≠ 0) (hd : h.natDegree ≤ g.natDegree) :
    let m := g.natDegree
    let d := h.natDegree
    let g1 := Polynomial.C h.leadingCoeff * g.erase m -
      Polynomial.C g.leadingCoeff * (Polynomial.X ^ (m - d) * h.erase d)
    (Polynomial.C h.leadingCoeff * g =
      Polynomial.C g.leadingCoeff * Polynomial.X ^ (m - d) * h + g1) ∧
    (g1 = 0 ∨ g1.natDegree < g.natDegree) := by
  intro m d g1
  have hg_split := erase_lead_add_monomial g
  have hh_split := erase_lead_add_monomial h
  have heq : Polynomial.C h.leadingCoeff * g =
      Polynomial.C g.leadingCoeff * Polynomial.X ^ (m - d) * h + g1 := by
    dsimp [g1, m, d]
    calc
      Polynomial.C h.leadingCoeff * g
          = Polynomial.C h.leadingCoeff *
              (Polynomial.C g.leadingCoeff * Polynomial.X ^ g.natDegree + g.erase g.natDegree) := by
            rw [hg_split]
      _ = Polynomial.C g.leadingCoeff * Polynomial.X ^ (g.natDegree - h.natDegree) *
              (Polynomial.C h.leadingCoeff * Polynomial.X ^ h.natDegree) +
            Polynomial.C h.leadingCoeff * g.erase g.natDegree := by
            have hpow : Polynomial.X ^ g.natDegree =
                (Polynomial.X : R[X]) ^ (g.natDegree - h.natDegree) * Polynomial.X ^ h.natDegree := by
              rw [← pow_add, Nat.sub_add_cancel hd]
            rw [hpow]; ring
      _ = Polynomial.C g.leadingCoeff * Polynomial.X ^ (g.natDegree - h.natDegree) *
              (h - h.erase h.natDegree) +
            Polynomial.C h.leadingCoeff * g.erase g.natDegree := by
            have : Polynomial.C h.leadingCoeff * Polynomial.X ^ h.natDegree = h - h.erase h.natDegree :=
              eq_sub_of_add_eq hh_split
            rw [this]
      _ = _ := by ring
  refine ⟨heq, ?_⟩
  by_cases hg1 : g1 = 0
  · exact Or.inl hg1
  · right
    by_cases hm0 : g.natDegree = 0
    · have hd0 : h.natDegree = 0 := Nat.eq_zero_of_le_zero (hm0 ▸ hd)
      have hge : g.erase m = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hm0]
        ext k; cases k <;> simp [m, hm0]
      have hhe : h.erase d = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        ext k; cases k <;> simp [d, hd0]
      exfalso; apply hg1; simp [g1, hge, hhe]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hterm1 : (Polynomial.C h.leadingCoeff * g.erase m).natDegree < m :=
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (natDegree_erase_lead_lt hm_pos)
      have hterm2 : (Polynomial.C g.leadingCoeff * (Polynomial.X ^ (m - d) * h.erase d)).natDegree < m := by
        by_cases hd0 : d = 0
        · have hhe : h.erase d = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
            ext k; cases k <;> simp [d, hd0]
          simpa [hhe] using hm_pos
        · by_cases hhe0 : h.erase d = 0
          · simpa [hhe0] using hm_pos
          · refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
            refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
            have hpow_le : (Polynomial.X ^ (m - d) : R[X]).natDegree ≤ m - d :=
              Polynomial.natDegree_X_pow_le (m - d)
            have hlt : (h.erase d).natDegree < d :=
              natDegree_erase_lead_lt (p := h) (Nat.pos_of_ne_zero hd0)
            have hm_ge_d : d ≤ m := hd
            omega
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hterm1 hterm2)

noncomputable def pseudoRem (g h : R[X]) : ℕ × R[X] :=
  by
    classical
    exact
      if h = 0 then (0, (0 : R[X]))
      else if h.natDegree = 0 then (1, (0 : R[X]))
      else pseudoRemAux h (g.natDegree + 1) g

lemma pseudoRemAux_spec {h : R[X]} (hd : 0 < h.natDegree) :
    ∀ (fuel : ℕ) (g : R[X]), (g = 0 ∨ g.natDegree < fuel) →
      (∃ q : R[X], Polynomial.C h.leadingCoeff ^ (pseudoRemAux h fuel g).1 * g =
        q * h + (pseudoRemAux h fuel g).2) ∧
      ((pseudoRemAux h fuel g).2 = 0 ∨ (pseudoRemAux h fuel g).2.natDegree < h.natDegree)
  | 0, g, hg => by
    rcases hg with rfl | hlt
    · dsimp only [pseudoRemAux]
      exact ⟨⟨0, by simp⟩, Or.inl rfl⟩
    · exact (Nat.not_lt_zero _ hlt).elim
  | fuel + 1, g, hg => by
    classical
    dsimp only [pseudoRemAux]
    by_cases hg0 : g = 0
    · subst hg0
      rw [if_pos rfl]
      exact ⟨⟨0, by simp⟩, Or.inl rfl⟩
    · rw [if_neg hg0]
      by_cases hlt : g.natDegree < h.natDegree
      · rw [if_pos hlt]
        exact ⟨⟨0, by simp⟩, Or.inr hlt⟩
      · rw [if_neg hlt]
        have hle : h.natDegree ≤ g.natDegree := not_lt.mp hlt
        let g1 := Polynomial.C h.leadingCoeff * g.erase g.natDegree -
          Polynomial.C g.leadingCoeff * (Polynomial.X ^ (g.natDegree - h.natDegree) * h.erase h.natDegree)
        obtain ⟨heq, hdeg1⟩ :
            (Polynomial.C h.leadingCoeff * g =
              Polynomial.C g.leadingCoeff * Polynomial.X ^ (g.natDegree - h.natDegree) * h + g1) ∧
            (g1 = 0 ∨ g1.natDegree < g.natDegree) :=
          pseudoRem_step_deg hg0 hle
        have hfuel1 : g1 = 0 ∨ g1.natDegree < fuel := by
          rcases hdeg1 with h0 | hlt1
          · exact Or.inl h0
          · rcases hg with rfl | hgf
            · exact (hg0 rfl).elim
            · exact Or.inr (Nat.lt_of_lt_of_le hlt1 (Nat.le_of_lt_succ hgf))
        obtain ⟨⟨q1, hq1⟩, hr1⟩ := pseudoRemAux_spec hd fuel g1 hfuel1
        refine ⟨⟨Polynomial.C h.leadingCoeff ^ (pseudoRemAux h fuel g1).1 *
          (Polynomial.C g.leadingCoeff * Polynomial.X ^ (g.natDegree - h.natDegree)) + q1, ?_⟩, hr1⟩
        dsimp only
        rw [pow_succ, mul_assoc, heq, mul_add, hq1]
        ring

lemma pseudoRem_spec (g h : R[X]) (hh : h ≠ 0) :
    (∃ q : R[X], Polynomial.C h.leadingCoeff ^ (pseudoRem g h).1 * g = q * h + (pseudoRem g h).2) ∧
    ((pseudoRem g h).2 = 0 ∨ (pseudoRem g h).2.natDegree < h.natDegree) := by
  classical
  have hdef : pseudoRem g h =
      (if h.natDegree = 0 then (1, (0 : R[X])) else pseudoRemAux h (g.natDegree + 1) g) := by
    unfold pseudoRem; rw [if_neg hh]
  rw [hdef]
  by_cases hd0 : h.natDegree = 0
  · rw [if_pos hd0]
    refine ⟨⟨g, ?_⟩, Or.inl rfl⟩
    dsimp
    rw [pow_one, add_zero, Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.leadingCoeff_C]
    ring
  · rw [if_neg hd0]
    exact pseudoRemAux_spec (Nat.pos_of_ne_zero hd0) (g.natDegree + 1) g
      (Or.inr (Nat.lt_succ_self _))

end PseudoRem

/-! ### Interval cells and Sign Tableaux on `ℝ` -/

def intervalCell {r : ℕ} (ξ : Fin r → ℝ) (k : Fin (r + 1)) : Set ℝ :=
  { t : ℝ | (∀ j : Fin r, j.1 < k.1 → ξ j < t) ∧ (∀ j : Fin r, k.1 ≤ j.1 → t < ξ j) }

lemma intervalCell_contains_Ioo {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ) (k : Fin (r + 1)) :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ intervalCell ξ k := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨0, 1, zero_lt_one, fun t _ => ⟨fun j => j.elim0, fun j => j.elim0⟩⟩
  · by_cases hk0 : k.1 = 0
    · refine ⟨ξ ⟨0, hr⟩ - 2, ξ ⟨0, hr⟩ - 1, by linarith, fun t ht => ⟨?_, ?_⟩⟩
      · intro j hj; omega
      · intro j _
        have h0j : ξ ⟨0, hr⟩ ≤ ξ j := hξ.monotone (Nat.zero_le j.1)
        linarith [ht.2]
    · by_cases hkr : k.1 < r
      · have hprev : k.1 - 1 < r := by omega
        have hlt : ξ ⟨k.1 - 1, hprev⟩ < ξ ⟨k.1, hkr⟩ := hξ (by show k.1 - 1 < k.1; omega)
        refine ⟨ξ ⟨k.1 - 1, hprev⟩, ξ ⟨k.1, hkr⟩, hlt, fun t ht => ⟨?_, ?_⟩⟩
        · intro j hj
          have hle : j ≤ ⟨k.1 - 1, hprev⟩ := by show j.1 ≤ k.1 - 1; omega
          exact lt_of_le_of_lt (hξ.monotone hle) ht.1
        · intro j hj
          have hle : (⟨k.1, hkr⟩ : Fin r) ≤ j := hj
          exact lt_of_lt_of_le ht.2 (hξ.monotone hle)
      · have hlast : r - 1 < r := by omega
        refine ⟨ξ ⟨r - 1, hlast⟩ + 1, ξ ⟨r - 1, hlast⟩ + 2, by linarith, fun t ht => ⟨?_, ?_⟩⟩
        · intro j _
          have hle : j ≤ ⟨r - 1, hlast⟩ := by show j.1 ≤ r - 1; omega
          exact lt_of_le_of_lt (hξ.monotone hle) (by linarith [ht.1])
        · intro j hj; omega

lemma intervalCell_nonempty {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ) (k : Fin (r + 1)) :
    (intervalCell ξ k).Nonempty := by
  obtain ⟨a, b, hab, hsub⟩ := intervalCell_contains_Ioo hξ k
  exact ⟨(a + b) / 2, hsub ⟨by linarith, by linarith⟩⟩

lemma intervalCell_convex {r : ℕ} (ξ : Fin r → ℝ) (k : Fin (r + 1)) {a b t : ℝ}
    (ha : a ∈ intervalCell ξ k) (hb : b ∈ intervalCell ξ k) (hat : a ≤ t) (htb : t ≤ b) :
    t ∈ intervalCell ξ k :=
  ⟨fun j hj => lt_of_lt_of_le (ha.1 j hj) hat, fun j hj => lt_of_le_of_lt htb (hb.2 j hj)⟩

lemma poly_eq_zero_of_eval_zero_on_Ioo {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hzero : ∀ t ∈ Set.Ioo a b, p.eval t = 0) : p = 0 := by
  classical
  by_contra hp
  let N := p.natDegree + 1
  let f : Fin N → ℝ := fun m => a + ((m.1 : ℝ) + 1) / ((N : ℝ) + 1) * (b - a)
  have hf_inj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
    have h1 : ((i.1 : ℝ) + 1) / ((N : ℝ) + 1) = ((j.1 : ℝ) + 1) / ((N : ℝ) + 1) :=
      mul_right_cancel₀ hba (add_left_cancel hij)
    have h2 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := (div_left_inj' hN).mp h1
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h2))
  have hf_mem : ∀ m : Fin N, f m ∈ p.roots.toFinset := by
    intro m
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    apply hzero
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hfrac_pos : 0 < ((m.1 : ℝ) + 1) / ((N : ℝ) + 1) := by positivity
    have hfrac_lt : ((m.1 : ℝ) + 1) / ((N : ℝ) + 1) < 1 := by
      rw [div_lt_one hNpos]
      exact_mod_cast Nat.succ_lt_succ m.2
    dsimp [f]
    exact ⟨by nlinarith, by nlinarith⟩
  have hcard1 : N ≤ p.roots.toFinset.card := by
    calc
      N = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun m _ => hf_mem m)
  have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  omega

lemma downward_finset_eq_filter_lt {r : ℕ} (S : Finset (Fin r))
    (hdown : ∀ i j : Fin r, i < j → j ∈ S → i ∈ S) :
    S = Finset.univ.filter (fun j : Fin r => j.1 < S.card) := by
  let S' := Finset.univ.filter (fun j : Fin r => j.1 < S.card)
  have hle : S.card ≤ r := le_trans (Finset.card_le_univ S) (by simp)
  have hcard : S'.card = S.card := by
    let emb : Fin S.card ↪ Fin r := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hle⟩,
      fun i1 i2 h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heq : S' = Finset.univ.map emb := by
      ext j
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hsub : S ⊆ S' := by
    intro j hj
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    have hge' : S.card ≤ j.1 := not_lt.mp hge
    have hS'_sub : S' ⊆ S := by
      intro i hi
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hdown i j (show i.1 < j.1 from lt_of_lt_of_le hi hge') hj
    have hj_not : j ∉ S' := by
      simp [S', not_lt.mpr hge']
    have hlt_card : S'.card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hS'_sub |>.mpr ⟨j, hj, hj_not⟩)
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard])

lemma mem_range_or_intervalCell {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ) (t : ℝ) :
    (∃ j : Fin r, t = ξ j) ∨ (∃ k : Fin (r + 1), t ∈ intervalCell ξ k) := by
  classical
  by_cases h : ∃ j : Fin r, t = ξ j
  · exact Or.inl h
  · right
    have hne : ∀ j : Fin r, t ≠ ξ j := fun j hj => h ⟨j, hj⟩
    let S : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => ξ j < t)
    have hdown : ∀ i j : Fin r, i < j → j ∈ S → i ∈ S := by
      intro i j hij hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_trans (hξ hij) hj
    have hSeq := downward_finset_eq_filter_lt S hdown
    have hle : S.card ≤ r := le_trans (Finset.card_le_univ S) (by simp)
    refine ⟨⟨S.card, Nat.lt_succ_of_le hle⟩, ?_, ?_⟩
    · intro j hj
      have hjS : j ∈ S := by
        rw [hSeq]; simp [hj]
      exact (Finset.mem_filter.mp hjS).2
    · intro j hj
      have hjnot : j ∉ S := by
        rw [hSeq]; simp [not_lt.mpr hj]
      have hge : t ≤ ξ j := not_lt.mp fun hlt => hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact lt_of_le_of_ne hge (hne j)

lemma not_mem_intervalCell_self {r : ℕ} (ξ : Fin r → ℝ) (j : Fin r) (k : Fin (r + 1)) :
    ξ j ∉ intervalCell ξ k := by
  intro hmem
  by_cases h : j.1 < k.1
  · exact lt_irrefl _ (hmem.1 j h)
  · exact lt_irrefl _ (hmem.2 j (not_lt.mp h))

lemma intervalCell_disjoint {r : ℕ} {ξ : Fin r → ℝ} {k1 k2 : Fin (r + 1)} {t : ℝ}
    (h1 : t ∈ intervalCell ξ k1) (h2 : t ∈ intervalCell ξ k2) : k1 = k2 := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hj : k1.1 < r := by omega
    exact lt_asymm (h1.2 ⟨k1.1, hj⟩ le_rfl) (h2.1 ⟨k1.1, hj⟩ hlt)
  · have hj : k2.1 < r := by omega
    exact lt_asymm (h2.2 ⟨k2.1, hj⟩ le_rfl) (h1.1 ⟨k2.1, hj⟩ hgt)

structure Tableau (s : ℕ) where
  r : ℕ
  ptSign : Fin r → Fin s → Sign3
  ivSign : Fin (r + 1) → Fin s → Sign3

def RealizesRawTableau {s : ℕ} (ps : Fin s → ℝ[X]) (T : Tableau s) (ξ : Fin T.r → ℝ) : Prop :=
  StrictMono ξ ∧
  (∀ j : Fin T.r, ∀ i : Fin s, signOf ((ps i).eval (ξ j)) = T.ptSign j i) ∧
  (∀ k : Fin (T.r + 1), ∀ t ∈ intervalCell ξ k, ∀ i : Fin s, signOf ((ps i).eval t) = T.ivSign k i)

def RealizesTableau {s : ℕ} (ps : Fin s → ℝ[X]) (T : Tableau s) (ξ : Fin T.r → ℝ) : Prop :=
  RealizesRawTableau ps T ξ ∧
  (∀ j : Fin T.r, ∃ i : Fin s, ps i ≠ 0 ∧ (ps i).eval (ξ j) = 0)

lemma RealizesRawTableau.ivSign_eq_zero_iff {s : ℕ} {ps : Fin s → ℝ[X]} {T : Tableau s}
    {ξ : Fin T.r → ℝ} (hT : RealizesRawTableau ps T ξ) (k : Fin (T.r + 1)) (i : Fin s) :
    T.ivSign k i = .zero ↔ ps i = 0 := by
  constructor
  · intro hzero
    obtain ⟨a, b, hab, hsub⟩ := intervalCell_contains_Ioo hT.1 k
    refine poly_eq_zero_of_eval_zero_on_Ioo hab fun t ht => ?_
    exact signOf_eq_zero.mp ((hT.2.2 k t (hsub ht) i).trans hzero)
  · intro h0
    obtain ⟨t0, ht0⟩ := intervalCell_nonempty hT.1 k
    have := hT.2.2 k t0 ht0 i
    rw [h0, Polynomial.eval_zero, signOf_eq_zero.mpr rfl] at this
    exact this.symm

lemma RealizesTableau.range_eq_roots {s : ℕ} {ps : Fin s → ℝ[X]} {T : Tableau s}
    {ξ : Fin T.r → ℝ} (hT : RealizesTableau ps T ξ) :
    Set.range ξ = { t : ℝ | ∃ i : Fin s, ps i ≠ 0 ∧ (ps i).eval t = 0 } := by
  ext t
  constructor
  · rintro ⟨j, rfl⟩
    exact hT.2 j
  · rintro ⟨i, hnz, heval⟩
    rcases mem_range_or_intervalCell hT.1.1 t with ⟨j, rfl⟩ | ⟨k, hk⟩
    · exact ⟨j, rfl⟩
    · exfalso
      have hsign : T.ivSign k i = .zero := by
        rw [← hT.1.2.2 k t hk i, signOf_eq_zero]
        exact heval
      exact hnz ((hT.1.ivSign_eq_zero_iff k i).mp hsign)

lemma strictMono_fin_unique_of_range_eq {r1 r2 : ℕ} {ξ1 : Fin r1 → ℝ} {ξ2 : Fin r2 → ℝ}
    (h1 : StrictMono ξ1) (h2 : StrictMono ξ2) (hrange : Set.range ξ1 = Set.range ξ2) :
    r1 = r2 ∧ ∀ (h : r1 = r2), ξ1 = ξ2 ∘ Fin.cast h := by
  classical
  have himg : Finset.univ.image ξ1 = Finset.univ.image ξ2 := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp hrange t
  have c1 : (Finset.univ.image ξ1).card = r1 := by
    rw [Finset.card_image_of_injective Finset.univ h1.injective, Finset.card_fin]
  have c2 : (Finset.univ.image ξ2).card = r2 := by
    rw [Finset.card_image_of_injective Finset.univ h2.injective, Finset.card_fin]
  have hr : r1 = r2 := by rw [← c1, himg, c2]
  refine ⟨hr, fun h => ?_⟩
  subst h
  have hcount : ∀ {ξ : Fin r1 → ℝ} (hξ : StrictMono ξ) (j : Fin r1),
      ((Finset.univ.image ξ).filter (fun y => y < ξ j)).card = j.1 := by
    intro ξ hξ j
    have heq : (Finset.univ.image ξ).filter (fun y => y < ξ j) =
        (Finset.univ.filter (fun i : Fin r1 => i.1 < j.1)).image ξ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hlt⟩
        exact ⟨i, hξ.lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨i, hij, rfl⟩
        exact ⟨⟨i, rfl⟩, hξ hij⟩
    rw [heq, Finset.card_image_of_injective _ hξ.injective]
    let emb : Fin j.1 ↪ Fin r1 := ⟨fun i => ⟨i.1, lt_trans i.2 j.2⟩,
      fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
    have hfin : Finset.univ.filter (fun i : Fin r1 => i.1 < j.1) = Finset.univ.map emb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi => ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
    rw [hfin, Finset.card_map, Finset.card_fin]
  ext j
  have hmem : ξ1 j ∈ Set.range ξ2 := hrange ▸ ⟨j, rfl⟩
  rcases hmem with ⟨k, hk⟩
  have hjk : j.1 = k.1 := by
    rw [← hcount h1 j, ← hcount h2 k, himg, hk]
  have h_eq : j = k := Fin.ext hjk
  subst h_eq
  exact hk.symm

lemma RealizesTableau.unique_roots {s : ℕ} {ps : Fin s → ℝ[X]} {T : Tableau s}
    {ξ1 ξ2 : Fin T.r → ℝ} (h1 : RealizesTableau ps T ξ1) (h2 : RealizesTableau ps T ξ2) :
    ξ1 = ξ2 := by
  have hrange : Set.range ξ1 = Set.range ξ2 := h1.range_eq_roots.trans h2.range_eq_roots.symm
  exact (strictMono_fin_unique_of_range_eq h1.1.1 h2.1.1 hrange).2 rfl

/-! ### Compressing a `RawTableau` to a canonical `Tableau` -/

lemma list_pairwise_finRange_lt (r : ℕ) : (List.finRange r).Pairwise (· < ·) := by
  rw [List.pairwise_iff_get]
  intro i j hij
  simp only [List.get_eq_getElem, List.getElem_finRange]
  exact hij

def compressRawTableau {s : ℕ} (isNZ : Fin s → Bool) (raw : Tableau s) : Tableau s :=
  let idxs : List (Fin raw.r) :=
    (List.finRange raw.r).filter (fun j =>
      (List.finRange s).any (fun i => isNZ i && (raw.ptSign j i == .zero)))
  { r := idxs.length
    ptSign := fun u => raw.ptSign (idxs.get u)
    ivSign := fun v =>
      if h : v.1 = 0 then raw.ivSign 0
      else
        let u : Fin idxs.length := ⟨v.1 - 1, by omega⟩
        raw.ivSign (idxs.get u).succ }

lemma compressRawTableau_spec {s : ℕ} {ps : Fin s → ℝ[X]} {isNZ : Fin s → Bool}
    (hisNZ : ∀ i : Fin s, isNZ i = true ↔ ps i ≠ 0)
    {raw : Tableau s} {ζ : Fin raw.r → ℝ} (hraw : RealizesRawTableau ps raw ζ) :
    let T := compressRawTableau isNZ raw
    let idxs := (List.finRange raw.r).filter (fun j =>
      (List.finRange s).any (fun i => isNZ i && (raw.ptSign j i == .zero)))
    RealizesTableau ps T (fun u : Fin T.r => ζ (idxs.get u)) := by
  intro T idxs
  have hTr : T.r = idxs.length := rfl
  let pred : Fin raw.r → Bool := fun j =>
    (List.finRange s).any (fun i => isNZ i && (raw.ptSign j i == .zero))
  have hpw : idxs.Pairwise (· < ·) := (list_pairwise_finRange_lt raw.r).filter pred
  have hidx_mono : StrictMono (fun u : Fin idxs.length => idxs.get u) :=
    fun u1 u2 hu => List.pairwise_iff_get.mp hpw u1 u2 hu
  let ξ : Fin T.r → ℝ := fun u => ζ (idxs.get u)
  have hξ_mono : StrictMono ξ := hraw.1.comp hidx_mono
  have hactual : ∀ j : Fin raw.r, pred j = true ↔ ∃ i : Fin s, ps i ≠ 0 ∧ (ps i).eval (ζ j) = 0 := by
    intro j
    simp only [pred, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq,
      hisNZ, ← hraw.2.1 j, signOf_eq_zero]
  have hmem_idxs : ∀ j : Fin raw.r, pred j = true → ∃ u : Fin idxs.length, idxs.get u = j := by
    intro j hj
    have hmem : j ∈ idxs := List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
    rcases List.mem_iff_get.mp hmem with ⟨u, hu⟩
    exact ⟨u, hu⟩
  have hno_root_iv : ∀ v : Fin (T.r + 1), ∀ t ∈ intervalCell ξ v, ∀ i : Fin s,
      ps i ≠ 0 → (ps i).eval t ≠ 0 := by
    intro v t ht i hnz heval
    rcases mem_range_or_intervalCell hraw.1 t with ⟨j, rfl⟩ | ⟨k, hk⟩
    · have hpj : pred j = true := (hactual j).mpr ⟨i, hnz, heval⟩
      rcases hmem_idxs j hpj with ⟨u, rfl⟩
      exact not_mem_intervalCell_self ξ u v ht
    · have hsign : raw.ivSign k i = .zero := by
        rw [← hraw.2.2 k t hk i, signOf_eq_zero]; exact heval
      exact hnz ((hraw.ivSign_eq_zero_iff k i).mp hsign)
  have hsub_iv : ∀ v : Fin (T.r + 1),
      let k' : Fin (raw.r + 1) :=
        if h : v.1 = 0 then 0 else (idxs.get ⟨v.1 - 1, by omega⟩).succ
      intervalCell ζ k' ⊆ intervalCell ξ v := by
    intro v k' t ht
    dsimp [k'] at ht
    split_ifs at ht with hv0
    · refine ⟨fun u hu => by omega, fun u _ => ht.2 (idxs.get u) (Nat.zero_le _)⟩
    · let u0 : Fin idxs.length := ⟨v.1 - 1, by omega⟩
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have hle : u ≤ u0 := by show u.1 ≤ v.1 - 1; omega
        have hlt1 : (idxs.get u).1 < (idxs.get u0).succ.1 :=
          Nat.lt_succ_of_le (hidx_mono.monotone hle)
        exact ht.1 (idxs.get u) hlt1
      · have hlt_u : u0 < u := by show v.1 - 1 < u.1; omega
        have hle1 : (idxs.get u0).succ.1 ≤ (idxs.get u).1 :=
          Nat.succ_le_of_lt (hidx_mono hlt_u)
        exact ht.2 (idxs.get u) hle1
  refine ⟨⟨hξ_mono, ?_, ?_⟩, ?_⟩
  · intro u i
    exact hraw.2.1 (idxs.get u) i
  · intro v t ht i
    let k' : Fin (raw.r + 1) :=
      if h : v.1 = 0 then 0 else (idxs.get ⟨v.1 - 1, by omega⟩).succ
    have hTeq : T.ivSign v i = raw.ivSign k' i := by
      dsimp [T, compressRawTableau, k']
      split_ifs <;> rfl
    rw [hTeq]
    obtain ⟨t0, ht0⟩ := intervalCell_nonempty hraw.1 k'
    have ht0_v : t0 ∈ intervalCell ξ v := hsub_iv v ht0
    rw [← hraw.2.2 k' t0 ht0 i]
    by_cases hnz : ps i = 0
    · simp [hnz]
    · have h1 : (ps i).eval t ≠ 0 := hno_root_iv v t ht i hnz
      have h2 : (ps i).eval t0 ≠ 0 := hno_root_iv v t0 ht0_v i hnz
      by_contra hdiff
      let a := min t t0
      let b := max t t0
      have hab : a ≤ b := min_le_max
      have hconv : ∀ c ∈ Set.Icc a b, c ∈ intervalCell ξ v := by
        intro c hc
        dsimp [a, b] at hc
        rcases le_total t t0 with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hc
          exact intervalCell_convex ξ v ht ht0_v hc.1 hc.2
        · rw [min_eq_right hle, max_eq_left hle] at hc
          exact intervalCell_convex ξ v ht0_v ht hc.1 hc.2
      have hprod : (ps i).eval a * (ps i).eval b < 0 := by
        dsimp [a, b]
        rcases le_total t t0 with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          rcases lt_or_gt_of_ne h1 with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
          · exfalso; apply hdiff; rw [signOf_lt_zero.mpr hlt1, signOf_lt_zero.mpr hlt2]
          · exact mul_neg_of_neg_of_pos hlt1 hgt2
          · exact mul_neg_of_pos_of_neg hgt1 hlt2
          · exfalso; apply hdiff; rw [signOf_pos.mpr hgt1, signOf_pos.mpr hgt2]
        · rw [min_eq_right hle, max_eq_left hle]
          rcases lt_or_gt_of_ne h1 with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
          · exfalso; apply hdiff; rw [signOf_lt_zero.mpr hlt1, signOf_lt_zero.mpr hlt2]
          · exact mul_neg_of_pos_of_neg hgt2 hlt1
          · exact mul_neg_of_neg_of_pos hlt2 hgt1
          · exfalso; apply hdiff; rw [signOf_pos.mpr hgt1, signOf_pos.mpr hgt2]
      have ha_nz : (ps i).eval a ≠ 0 := hno_root_iv v a (hconv a ⟨le_rfl, hab⟩) i hnz
      rcases lt_or_gt_of_ne ha_nz with ha_lt | ha_gt
      · have hb_gt : 0 < (ps i).eval b := by nlinarith
        obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hab (ps i).continuous.continuousOn
          ⟨ha_lt.le, hb_gt.le⟩
        exact hno_root_iv v c (hconv c hc_mem) i hnz hc_eq
      · have hb_lt : (ps i).eval b < 0 := by nlinarith
        obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hab (ps i).continuous.continuousOn
          ⟨hb_lt.le, ha_gt.le⟩
        exact hno_root_iv v c (hconv c hc_mem) i hnz hc_eq
  · intro u
    have hmem : idxs.get u ∈ idxs := List.get_mem idxs u
    exact (hactual (idxs.get u)).mp (List.mem_filter.mp hmem).2

/-! ### Polynomial Asymptotic Sign at `±∞` and Strict Monotonicity on Intervals -/

lemma poly_eval_sign_large {g : ℝ[X]} (hd : 1 ≤ g.natDegree) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ t : ℝ, B < t → signOf (g.eval t) = signOf g.leadingCoeff) ∧
      (∀ t : ℝ, t < -B → signOf (g.eval t) =
        if Even g.natDegree then signOf g.leadingCoeff else Sign3.negSign (signOf g.leadingCoeff)) := by
  let d := g.natDegree
  have hg0 : g ≠ 0 := fun h => by simp [h] at hd
  have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  have hlc_abs : 0 < |g.leadingCoeff| := abs_pos.mpr hlc
  let S := ∑ k ∈ Finset.range d, |g.coeff k|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let B := 1 + S / |g.leadingCoeff|
  have hB1 : 1 ≤ B := by
    dsimp [B]
    linarith [div_nonneg hS_nn hlc_abs.le]
  have hsplit : ∀ t : ℝ, g.eval t = g.leadingCoeff * t ^ d + ∑ k ∈ Finset.range d, g.coeff k * t ^ k := by
    intro t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    rfl
  have hrem_bound : ∀ t : ℝ, B < |t| →
      |∑ k ∈ Finset.range d, g.coeff k * t ^ k| < |g.leadingCoeff * t ^ d| := by
    intro t ht
    have ht1 : 1 < |t| := lt_of_le_of_lt hB1 ht
    have ht_pos : 0 < |t| := lt_trans zero_lt_one ht1
    have hsum_le : |∑ k ∈ Finset.range d, g.coeff k * t ^ k| ≤ S * |t| ^ (d - 1) := by
      calc
        |∑ k ∈ Finset.range d, g.coeff k * t ^ k|
            ≤ ∑ k ∈ Finset.range d, |g.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range d, |g.coeff k| * |t| ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range d, |g.coeff k| * |t| ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkle : k ≤ d - 1 := by
              have := Finset.mem_range.mp hk; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1.le hkle) (abs_nonneg _)
        _ = S * |t| ^ (d - 1) := by rw [← Finset.sum_mul]
    have hSlc : S < |g.leadingCoeff| * |t| := by
      have : S / |g.leadingCoeff| < |t| - 1 := by dsimp [B] at ht; linarith
      have : S < (|t| - 1) * |g.leadingCoeff| := (div_lt_iff₀ hlc_abs).mp this
      linarith
    have hpow_pos : 0 < |t| ^ (d - 1) := pow_pos ht_pos _
    calc
      |∑ k ∈ Finset.range d, g.coeff k * t ^ k| ≤ S * |t| ^ (d - 1) := hsum_le
      _ < (|g.leadingCoeff| * |t|) * |t| ^ (d - 1) := mul_lt_mul_of_pos_right hSlc hpow_pos
      _ = |g.leadingCoeff| * |t| ^ d := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]
      _ = |g.leadingCoeff * t ^ d| := by rw [abs_mul, abs_pow]
  have hsame_sign : ∀ a r : ℝ, |r| < |a| → signOf (a + r) = signOf a := by
    intro a r hr
    have hbounds := abs_lt.mp hr
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [abs_of_neg ha] at hbounds
      rw [signOf_lt_zero.mpr (by linarith), signOf_lt_zero.mpr ha]
    · exfalso
      rw [abs_zero] at hr
      linarith [abs_nonneg r]
    · rw [abs_of_pos ha] at hbounds
      rw [signOf_pos.mpr (by linarith), signOf_pos.mpr ha]
  refine ⟨B, hB1, ?_, ?_⟩
  · intro t ht
    have ht_pos : 0 < t := lt_trans (lt_of_lt_of_le zero_lt_one hB1) ht
    have habs : B < |t| := by rwa [abs_of_pos ht_pos]
    rw [hsplit t, hsame_sign _ _ (hrem_bound t habs), signOf_mul,
      signOf_pos.mpr (pow_pos ht_pos d)]
    cases signOf g.leadingCoeff <;> rfl
  · intro t ht
    have ht_neg : t < 0 := lt_trans ht (by linarith)
    have habs : B < |t| := by rw [abs_of_neg ht_neg]; linarith
    rw [hsplit t, hsame_sign _ _ (hrem_bound t habs), signOf_mul,
      signOf_pow ht_neg.ne d, signOf_lt_zero.mpr ht_neg]
    dsimp [d]
    by_cases he : Even g.natDegree <;> cases signOf g.leadingCoeff <;> simp [he, Sign3.mul, Sign3.negSign]

def closedIntervalCell {r : ℕ} (ξ : Fin r → ℝ) (k : Fin (r + 1)) : Set ℝ :=
  { t : ℝ | (∀ j : Fin r, j.1 < k.1 → ξ j ≤ t) ∧ (∀ j : Fin r, k.1 ≤ j.1 → t ≤ ξ j) }

lemma intervalCell_subset_closed {r : ℕ} (ξ : Fin r → ℝ) (k : Fin (r + 1)) :
    intervalCell ξ k ⊆ closedIntervalCell ξ k :=
  fun _ ht => ⟨fun j hj => (ht.1 j hj).le, fun j hj => (ht.2 j hj).le⟩

lemma Ioo_subset_intervalCell_of_closed {r : ℕ} (ξ : Fin r → ℝ) (k : Fin (r + 1))
    {a b : ℝ} (ha : a ∈ closedIntervalCell ξ k) (hb : b ∈ closedIntervalCell ξ k) :
    Set.Ioo a b ⊆ intervalCell ξ k :=
  fun _ ht => ⟨fun j hj => lt_of_le_of_lt (ha.1 j hj) ht.1,
    fun j hj => lt_of_lt_of_le ht.2 (hb.2 j hj)⟩

lemma poly_strictMono_or_anti_on_closedIntervalCell {r : ℕ} {η : Fin r → ℝ} {k : Fin (r + 1)}
    (g : ℝ[X]) {s_d : Sign3}
    (hderiv : ∀ t ∈ intervalCell η k, signOf (g.derivative.eval t) = s_d) :
    (s_d = .pos → StrictMonoOn (fun t => g.eval t) (closedIntervalCell η k)) ∧
    (s_d = .neg → StrictAntiOn (fun t => g.eval t) (closedIntervalCell η k)) := by
  have hmvt : ∀ a ∈ closedIntervalCell η k, ∀ b ∈ closedIntervalCell η k, a < b →
      ∃ c ∈ intervalCell η k, g.derivative.eval c * (b - a) = g.eval b - g.eval a := by
    intro a ha b hb hab
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t => g.eval t) g.derivative.eval
      hab g.continuous.continuousOn (fun x _ => g.hasDerivAt x)
    refine ⟨c, Ioo_subset_intervalCell_of_closed η k ha hb hc_mem, ?_⟩
    exact (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hc_eq
  refine ⟨fun hpos a ha b hb hab => ?_, fun hneg a ha b hb hab => ?_⟩
  · obtain ⟨c, hc, heq⟩ := hmvt a ha b hb hab
    have hdc : 0 < g.derivative.eval c := signOf_pos.mp ((hderiv c hc).trans hpos)
    have hba : 0 < b - a := sub_pos.mpr hab
    linarith [mul_pos hdc hba]
  · obtain ⟨c, hc, heq⟩ := hmvt a ha b hb hab
    have hdc : g.derivative.eval c < 0 := signOf_lt_zero.mp ((hderiv c hc).trans hneg)
    have hba : 0 < b - a := sub_pos.mpr hab
    linarith [mul_neg_of_neg_of_pos hdc hba]

/-! ### Stage B & Stage C: Combinatorial Tableau Reconstruction -/

def isOppositeNonzero (sL sR : Sign3) : Bool :=
  ((sL == .neg) && (sR == .pos)) || ((sL == .pos) && (sR == .neg))

def insertPolyStepLists {s : ℕ} (i0 : Fin s) (d : ℕ) (σ_g : Sign3)
    (TH : Tableau s) (gPt : Fin TH.r → Sign3) :
    ∀ (m : ℕ), m ≤ TH.r → List (Fin s → Sign3) × List (Fin s → Sign3)
  | 0, _ =>
    let sL := if Even d then σ_g else Sign3.negSign σ_g
    let sR := if h : 0 < TH.r then gPt ⟨0, h⟩ else σ_g
    let baseIv := TH.ivSign 0
    if isOppositeNonzero sL sR then
      ([Function.update baseIv i0 .zero],
       [Function.update baseIv i0 sL, Function.update baseIv i0 sR])
    else
      ([], [Function.update baseIv i0 (if sL ≠ .zero then sL else sR)])
  | v + 1, hv =>
    let prev := insertPolyStepLists i0 d σ_g TH gPt v (Nat.le_of_succ_le hv)
    let u : Fin TH.r := ⟨v, hv⟩
    let ptHere := Function.update (TH.ptSign u) i0 (gPt u)
    let sL := gPt u
    let sR := if h : v + 1 < TH.r then gPt ⟨v + 1, h⟩ else σ_g
    let baseIv := TH.ivSign ⟨v + 1, Nat.succ_lt_succ hv⟩
    if isOppositeNonzero sL sR then
      (prev.1 ++ [ptHere, Function.update baseIv i0 .zero],
       prev.2 ++ [Function.update baseIv i0 sL, Function.update baseIv i0 sR])
    else
      (prev.1 ++ [ptHere],
       prev.2 ++ [Function.update baseIv i0 (if sL ≠ .zero then sL else sR)])

lemma insertPolyStepLists_len {s : ℕ} (i0 : Fin s) (d : ℕ) (σ_g : Sign3)
    (TH : Tableau s) (gPt : Fin TH.r → Sign3) :
    ∀ (m : ℕ) (hm : m ≤ TH.r),
      (insertPolyStepLists i0 d σ_g TH gPt m hm).2.length =
        (insertPolyStepLists i0 d σ_g TH gPt m hm).1.length + 1
  | 0, _ => by
    dsimp [insertPolyStepLists]
    split_ifs <;> simp
  | v + 1, hv => by
    have ih := insertPolyStepLists_len i0 d σ_g TH gPt v (Nat.le_of_succ_le hv)
    dsimp [insertPolyStepLists]
    split_ifs <;> simp [ih]

lemma list_get_append_left {α : Type*} (l1 l2 : List α) {i : ℕ} (hi : i < l1.length)
    (h : i < (l1 ++ l2).length) : (l1 ++ l2).get ⟨i, h⟩ = l1.get ⟨i, hi⟩ :=
  List.getElem_append_left hi

lemma list_get_append_singleton {α : Type*} (l : List α) (a : α)
    {i : ℕ} (hi : i = l.length) (h : i < (l ++ [a]).length) :
    (l ++ [a]).get ⟨i, h⟩ = a := by
  subst hi; simp

lemma list_get_append_pair_first {α : Type*} (l : List α) (a b : α)
    {i : ℕ} (hi : i = l.length) (h : i < (l ++ [a, b]).length) :
    (l ++ [a, b]).get ⟨i, h⟩ = a := by
  subst hi; simp

lemma list_get_append_pair_second {α : Type*} (l : List α) (a b : α)
    {i : ℕ} (hi : i = l.length + 1) (h : i < (l ++ [a, b]).length) :
    (l ++ [a, b]).get ⟨i, h⟩ = b := by
  subst hi; simp

def insertPolyRawTableau {s : ℕ} (i0 : Fin s) (d : ℕ) (σ_g : Sign3)
    (TH : Tableau s) (gPt : Fin TH.r → Sign3) : Tableau s :=
  let pair := insertPolyStepLists i0 d σ_g TH gPt TH.r le_rfl
  have hlen : pair.2.length = pair.1.length + 1 :=
    insertPolyStepLists_len i0 d σ_g TH gPt TH.r le_rfl
  { r := pair.1.length
    ptSign := fun j => pair.1.get j
    ivSign := fun k => pair.2.get (Fin.cast hlen.symm k) }

def prefixIntervalCellNat {r : ℕ} (η : Fin r → ℝ) (m : ℕ)
    (pts : List ℝ) (k : ℕ) : Set ℝ :=
  { t : ℝ |
    (∀ (j : ℕ) (hj : j < pts.length), j < k → pts[j] < t) ∧
    (∀ (j : ℕ) (hj : j < pts.length), k ≤ j → t < pts[j]) ∧
    (∀ hlt : m < r, t < η ⟨m, hlt⟩) }

def sLeftOf (d : ℕ) (σ_g : Sign3) {r : ℕ} (gPt : Fin r → Sign3) (v : Fin (r + 1)) : Sign3 :=
  if h : v.1 = 0 then (if Even d then σ_g else Sign3.negSign σ_g)
  else gPt ⟨v.1 - 1, by omega⟩

def sRightOf (σ_g : Sign3) {r : ℕ} (gPt : Fin r → Sign3) (v : Fin (r + 1)) : Sign3 :=
  if h : v.1 < r then gPt ⟨v.1, h⟩ else σ_g

lemma insertPolyRawTableau_spec {s : ℕ} {ps : Fin s → ℝ[X]} (i0 : Fin s)
    (hd : 1 ≤ (ps i0).natDegree)
    {TH : Tableau s} {η : Fin TH.r → ℝ}
    (hTH : RealizesTableau (Function.update ps i0 (ps i0).derivative) TH η)
    {gPt : Fin TH.r → Sign3}
    (hgPt : ∀ u : Fin TH.r, signOf ((ps i0).eval (η u)) = gPt u) :
    ∃ ζ : Fin (insertPolyRawTableau i0 (ps i0).natDegree (signOf (ps i0).leadingCoeff) TH gPt).r → ℝ,
      RealizesRawTableau ps
        (insertPolyRawTableau i0 (ps i0).natDegree (signOf (ps i0).leadingCoeff) TH gPt) ζ := by
  let g := ps i0
  let d := g.natDegree
  let σ_g := signOf g.leadingCoeff
  let hs := Function.update ps i0 g.derivative
  have hg0 : g ≠ 0 := fun h => by simp [g, h] at hd
  have hderiv_nz : g.derivative ≠ 0 := by
    intro h
    have hcoeff : g.derivative.coeff (d - 1) = 0 := by simp [h]
    rw [Polynomial.coeff_derivative] at hcoeff
    have hsub : d - 1 + 1 = g.natDegree := Nat.sub_add_cancel hd
    rw [hsub] at hcoeff
    have hd_pos : ((d - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact Polynomial.leadingCoeff_ne_zero.mpr hg0 ((mul_eq_zero.mp hcoeff).resolve_right hd_pos)
  obtain ⟨B, hB1, hB_top, hB_bot⟩ := poly_eval_sign_large (g := g) hd
  -- Analyse `g` on each single interval `intervalCell η v`
  have hsingle : ∀ v : Fin (TH.r + 1),
      if isOppositeNonzero (sLeftOf d σ_g gPt v) (sRightOf σ_g gPt v) = true then
        ∃ z ∈ intervalCell η v, g.eval z = 0 ∧
          (∀ t ∈ intervalCell η v, t < z → signOf (g.eval t) = sLeftOf d σ_g gPt v) ∧
          (∀ t ∈ intervalCell η v, z < t → signOf (g.eval t) = sRightOf σ_g gPt v)
      else
        ∀ t ∈ intervalCell η v, signOf (g.eval t) =
          (if sLeftOf d σ_g gPt v ≠ .zero then sLeftOf d σ_g gPt v else sRightOf σ_g gPt v) := by
    intro v
    let sL := sLeftOf d σ_g gPt v
    let sR := sRightOf σ_g gPt v
    change if isOppositeNonzero sL sR = true then _ else _
    have hs_deriv_iv : ∀ t ∈ intervalCell η v, signOf (g.derivative.eval t) = TH.ivSign v i0 := by
      intro t ht
      have := hTH.1.2.2 v t ht i0
      simpa [hs] using this
    have hsd_nz : TH.ivSign v i0 ≠ .zero := by
      intro hz
      exact hderiv_nz (by simpa [hs] using (hTH.1.ivSign_eq_zero_iff v i0).mp hz)
    have ⟨hmono_pos, hanti_neg⟩ := poly_strictMono_or_anti_on_closedIntervalCell g hs_deriv_iv
    have hleft_pt : ∀ t0 ∈ intervalCell η v,
        ∃ tL ∈ closedIntervalCell η v, tL < t0 ∧ signOf (g.eval tL) = sL := by
      intro t0 ht0
      by_cases hv0 : v.1 = 0
      · have hsL_def : sL = (if Even d then σ_g else Sign3.negSign σ_g) := by
          simp [sL, sLeftOf, hv0]
        let tL := min (-B - 1) (t0 - 1)
        have htL_lt_t0 : tL < t0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have htL_lt_B : tL < -B := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have htL_mem : tL ∈ intervalCell η v :=
          ⟨fun j hj => by omega, fun j hj => lt_trans htL_lt_t0 (ht0.2 j hj)⟩
        refine ⟨tL, intervalCell_subset_closed η v htL_mem, htL_lt_t0, ?_⟩
        rw [hsL_def]
        exact hB_bot tL htL_lt_B
      · have hv_pos : 0 < v.1 := Nat.pos_of_ne_zero hv0
        have huL_lt : v.1 - 1 < TH.r := by have := v.2; omega
        let uL : Fin TH.r := ⟨v.1 - 1, huL_lt⟩
        have hsL_def : sL = gPt uL := by simp [sL, sLeftOf, hv0, uL]
        have huL_mem : η uL ∈ closedIntervalCell η v := by
          refine ⟨fun j hj => hTH.1.1.monotone (show j.1 ≤ v.1 - 1 by omega),
            fun j hj => hTH.1.1.monotone (show v.1 - 1 ≤ j.1 by omega)⟩
        refine ⟨η uL, huL_mem, ht0.1 uL (show v.1 - 1 < v.1 by omega), ?_⟩
        rw [hsL_def]
        exact hgPt uL
    have hright_pt : ∀ t0 ∈ intervalCell η v,
        ∃ tR ∈ closedIntervalCell η v, t0 < tR ∧ signOf (g.eval tR) = sR := by
      intro t0 ht0
      by_cases hvr : v.1 < TH.r
      · let uR : Fin TH.r := ⟨v.1, hvr⟩
        have hsR_def : sR = gPt uR := by simp [sR, sRightOf, hvr, uR]
        have huR_mem : η uR ∈ closedIntervalCell η v := by
          refine ⟨fun j hj => hTH.1.1.monotone (show j.1 ≤ v.1 by omega),
            fun j hj => hTH.1.1.monotone hj⟩
        refine ⟨η uR, huR_mem, ht0.2 uR le_rfl, ?_⟩
        rw [hsR_def]
        exact hgPt uR
      · have hsR_def : sR = σ_g := by simp [sR, sRightOf, hvr]
        let tR := max (B + 1) (t0 + 1)
        have ht0_lt_tR : t0 < tR := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hB_lt_tR : B < tR := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have htR_mem : tR ∈ intervalCell η v :=
          ⟨fun j hj => lt_trans (ht0.1 j hj) ht0_lt_tR, fun j hj => by have := j.2; omega⟩
        refine ⟨tR, intervalCell_subset_closed η v htR_mem, ht0_lt_tR, ?_⟩
        rw [hsR_def]
        exact hB_top tR hB_lt_tR
    by_cases hopp : isOppositeNonzero sL sR = true
    · rw [if_pos hopp]
      obtain ⟨t0, ht0⟩ := intervalCell_nonempty hTH.1.1 v
      obtain ⟨tL, htL_cl, htL0, hsL_eq⟩ := hleft_pt t0 ht0
      obtain ⟨tR, htR_cl, ht0R, hsR_eq⟩ := hright_pt t0 ht0
      have htLR : tL < tR := lt_trans htL0 ht0R
      simp only [isOppositeNonzero, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hopp
      rcases hopp with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · have hgL : g.eval tL < 0 := signOf_lt_zero.mp (hsL_eq.trans hL)
        have hgR : 0 < g.eval tR := signOf_pos.mp (hsR_eq.trans hR)
        obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc htLR.le g.continuous.continuousOn
          ⟨hgL.le, hgR.le⟩
        have hz_ne_L : z ≠ tL := fun h => by subst h; linarith
        have hz_ne_R : z ≠ tR := fun h => by subst h; linarith
        have hz_Ioo : z ∈ Set.Ioo tL tR :=
          ⟨lt_of_le_of_ne hz_mem.1 hz_ne_L.symm, lt_of_le_of_ne hz_mem.2 hz_ne_R⟩
        have hz_iv : z ∈ intervalCell η v := Ioo_subset_intervalCell_of_closed η v htL_cl htR_cl hz_Ioo
        have hsd_pos : TH.ivSign v i0 = .pos := by
          cases hsd : TH.ivSign v i0 with
          | zero => exact (hsd_nz hsd).elim
          | pos => rfl
          | neg =>
            have := hanti_neg hsd htL_cl htR_cl htLR
            linarith
        have hmono := hmono_pos hsd_pos
        refine ⟨z, hz_iv, hz_eq, ?_, ?_⟩
        · intro t ht htz
          have := hmono (intervalCell_subset_closed η v ht) (intervalCell_subset_closed η v hz_iv) htz
          rw [hz_eq] at this
          exact (signOf_lt_zero.mpr this).trans hL.symm
        · intro t ht hzt
          have := hmono (intervalCell_subset_closed η v hz_iv) (intervalCell_subset_closed η v ht) hzt
          rw [hz_eq] at this
          exact (signOf_pos.mpr this).trans hR.symm
      · have hgL : 0 < g.eval tL := signOf_pos.mp (hsL_eq.trans hL)
        have hgR : g.eval tR < 0 := signOf_lt_zero.mp (hsR_eq.trans hR)
        obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' htLR.le g.continuous.continuousOn
          ⟨hgR.le, hgL.le⟩
        have hz_ne_L : z ≠ tL := fun h => by subst h; linarith
        have hz_ne_R : z ≠ tR := fun h => by subst h; linarith
        have hz_Ioo : z ∈ Set.Ioo tL tR :=
          ⟨lt_of_le_of_ne hz_mem.1 hz_ne_L.symm, lt_of_le_of_ne hz_mem.2 hz_ne_R⟩
        have hz_iv : z ∈ intervalCell η v := Ioo_subset_intervalCell_of_closed η v htL_cl htR_cl hz_Ioo
        have hsd_neg : TH.ivSign v i0 = .neg := by
          cases hsd : TH.ivSign v i0 with
          | zero => exact (hsd_nz hsd).elim
          | neg => rfl
          | pos =>
            have := hmono_pos hsd htL_cl htR_cl htLR
            linarith
        have hanti := hanti_neg hsd_neg
        refine ⟨z, hz_iv, hz_eq, ?_, ?_⟩
        · intro t ht htz
          have := hanti (intervalCell_subset_closed η v ht) (intervalCell_subset_closed η v hz_iv) htz
          rw [hz_eq] at this
          exact (signOf_pos.mpr this).trans hL.symm
        · intro t ht hzt
          have := hanti (intervalCell_subset_closed η v hz_iv) (intervalCell_subset_closed η v ht) hzt
          rw [hz_eq] at this
          exact (signOf_lt_zero.mpr this).trans hR.symm
    · rw [if_neg hopp]
      intro t ht
      obtain ⟨tL, htL_cl, htLt, hsL_eq⟩ := hleft_pt t ht
      obtain ⟨tR, htR_cl, httR, hsR_eq⟩ := hright_pt t ht
      have ht_cl : t ∈ closedIntervalCell η v := intervalCell_subset_closed η v ht
      have hnot_both_zero : ¬(sL = .zero ∧ sR = .zero) := by
        rintro ⟨hzL, hzR⟩
        have hgL0 : g.eval tL = 0 := signOf_eq_zero.mp (hsL_eq.trans hzL)
        have hgR0 : g.eval tR = 0 := signOf_eq_zero.mp (hsR_eq.trans hzR)
        cases hsd : TH.ivSign v i0 with
        | zero => exact hsd_nz hsd
        | pos =>
          have := hmono_pos hsd htL_cl htR_cl (lt_trans htLt httR)
          linarith
        | neg =>
          have := hanti_neg hsd htL_cl htR_cl (lt_trans htLt httR)
          linarith
      let smid := if sL ≠ .zero then sL else sR
      have hsmid_cases : (smid = .pos ∧ 0 ≤ g.eval tL ∧ 0 ≤ g.eval tR) ∨
          (smid = .neg ∧ g.eval tL ≤ 0 ∧ g.eval tR ≤ 0) := by
        simp only [isOppositeNonzero, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hopp
        cases hL : sL <;> cases hR : sR
        · right
          refine ⟨by simp [smid, hL], (signOf_lt_zero.mp (hsL_eq.trans hL)).le,
            (signOf_lt_zero.mp (hsR_eq.trans hR)).le⟩
        · right
          refine ⟨by simp [smid, hL], (signOf_lt_zero.mp (hsL_eq.trans hL)).le, ?_⟩
          rw [signOf_eq_zero.mp (hsR_eq.trans hR)]
        · exfalso; exact hopp (Or.inl ⟨hL, hR⟩)
        · right
          refine ⟨by simp [smid, hL, hR], ?_, (signOf_lt_zero.mp (hsR_eq.trans hR)).le⟩
          rw [signOf_eq_zero.mp (hsL_eq.trans hL)]
        · exfalso; exact hnot_both_zero ⟨hL, hR⟩
        · left
          refine ⟨by simp [smid, hL, hR], ?_, (signOf_pos.mp (hsR_eq.trans hR)).le⟩
          rw [signOf_eq_zero.mp (hsL_eq.trans hL)]
        · exfalso; exact hopp (Or.inr ⟨hL, hR⟩)
        · left
          refine ⟨by simp [smid, hL], (signOf_pos.mp (hsL_eq.trans hL)).le, ?_⟩
          rw [signOf_eq_zero.mp (hsR_eq.trans hR)]
        · left
          refine ⟨by simp [smid, hL], (signOf_pos.mp (hsL_eq.trans hL)).le,
            (signOf_pos.mp (hsR_eq.trans hR)).le⟩
      show signOf (g.eval t) = smid
      rcases hsmid_cases with ⟨hsm, hL_nn, hR_nn⟩ | ⟨hsm, hL_np, hR_np⟩
      · rw [hsm, signOf_pos]
        cases hsd : TH.ivSign v i0 with
        | zero => exact (hsd_nz hsd).elim
        | pos => exact lt_of_le_of_lt hL_nn (hmono_pos hsd htL_cl ht_cl htLt)
        | neg => exact lt_of_le_of_lt hR_nn (hanti_neg hsd ht_cl htR_cl httR)
      · rw [hsm, signOf_lt_zero]
        cases hsd : TH.ivSign v i0 with
        | zero => exact (hsd_nz hsd).elim
        | pos => exact lt_of_lt_of_le (hmono_pos hsd ht_cl htR_cl httR) hR_np
        | neg => exact lt_of_lt_of_le (hanti_neg hsd htL_cl ht_cl htLt) hL_np
  -- Assemble `pts : List ℝ` inductively over `m = 0, ..., TH.r` using non-dependent `getD`
  let defVec : Fin s → Sign3 := fun _ => .zero
  have hprefix : ∀ (m : ℕ) (hm : m ≤ TH.r),
      ∃ pts : List ℝ,
        pts.length = (insertPolyStepLists i0 d σ_g TH gPt m hm).1.length ∧
        pts.Pairwise (· < ·) ∧
        (∀ hlt : m < TH.r, ∀ x ∈ pts, x < η ⟨m, hlt⟩) ∧
        (∀ (j : ℕ) (_ : j < pts.length) (i : Fin s),
          signOf ((ps i).eval (pts.getD j 0)) =
            ((insertPolyStepLists i0 d σ_g TH gPt m hm).1.getD j defVec) i) ∧
        (∀ (k : ℕ) (_ : k < pts.length + 1)
           (t : ℝ), t ∈ prefixIntervalCellNat η m pts k → ∀ i : Fin s,
          signOf ((ps i).eval t) =
            ((insertPolyStepLists i0 d σ_g TH gPt m hm).2.getD k defVec) i) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := hsingle 0
      let sL := if Even d then σ_g else Sign3.negSign σ_g
      let sR := if h : 0 < TH.r then gPt ⟨0, h⟩ else σ_g
      have hsL0 : sLeftOf d σ_g gPt 0 = sL := rfl
      have hsR0 : sRightOf σ_g gPt 0 = sR := rfl
      rw [hsL0, hsR0] at h0
      have hiv0_mem : ∀ {t : ℝ}, (∀ hlt : 0 < TH.r, t < η ⟨0, hlt⟩) → t ∈ intervalCell η 0 := by
        intro t ht
        refine ⟨fun j hj => by change j.1 < 0 at hj; omega, fun j _ => ?_⟩
        have hpos : 0 < TH.r := Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ j))
        exact lt_of_lt_of_le (ht hpos) (hTH.1.1.monotone (Nat.zero_le j.1))
      by_cases hopp : isOppositeNonzero sL sR = true
      · rw [if_pos hopp] at h0
        rcases h0 with ⟨z, hz_iv, hz_eq, hzL, hzR⟩
        have hstep_eq : insertPolyStepLists i0 d σ_g TH gPt 0 hm =
            ([Function.update (TH.ivSign 0) i0 .zero],
             [Function.update (TH.ivSign 0) i0 sL, Function.update (TH.ivSign 0) i0 sR]) := by
          unfold insertPolyStepLists
          change (if isOppositeNonzero sL sR = true then _ else _) = _
          rw [if_pos hopp]
        refine ⟨[z], by rw [hstep_eq]; rfl, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
        · intro hlt x hx
          rcases List.mem_singleton.mp hx with rfl
          exact hz_iv.2 ⟨0, hlt⟩ (Nat.zero_le _)
        · intro j hj1 i
          rw [hstep_eq]
          simp only [List.length_singleton] at hj1
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [List.getD_cons_zero]
          by_cases hi : i = i0
          · subst hi; simp [signOf_eq_zero.mpr hz_eq, g]
          · have := hTH.1.2.2 0 z hz_iv i
            simpa [Function.update, hi, hs] using this
        · intro k hk1 t ht i
          rw [hstep_eq]
          have ht_iv0 : t ∈ intervalCell η 0 := hiv0_mem ht.2.2
          have hkv : k = 0 ∨ k = 1 := by simp at hk1; omega
          rcases hkv with rfl | rfl
          · have htz : t < z := ht.2.1 0 Nat.zero_lt_one (Nat.zero_le _)
            simp only [List.getD_cons_zero]
            by_cases hi : i = i0
            · subst hi; simpa [g] using hzL t ht_iv0 htz
            · have := hTH.1.2.2 0 t ht_iv0 i
              simpa [Function.update, hi, hs] using this
          · have hzt : z < t := ht.1 0 Nat.zero_lt_one Nat.zero_lt_one
            simp only [List.getD_cons_succ, List.getD_cons_zero]
            by_cases hi : i = i0
            · subst hi; simpa [g] using hzR t ht_iv0 hzt
            · have := hTH.1.2.2 0 t ht_iv0 i
              simpa [Function.update, hi, hs] using this
      · rw [if_neg hopp] at h0
        have hstep_eq : insertPolyStepLists i0 d σ_g TH gPt 0 hm =
            ([], [Function.update (TH.ivSign 0) i0 (if sL ≠ .zero then sL else sR)]) := by
          unfold insertPolyStepLists
          change (if isOppositeNonzero sL sR = true then _ else _) = _
          rw [if_neg hopp]
        refine ⟨[], by rw [hstep_eq]; rfl, List.Pairwise.nil,
          fun _ _ hx => (List.not_mem_nil hx).elim,
          fun _ hj1 => (Nat.not_lt_zero _ hj1).elim, ?_⟩
        intro k hk1 t ht i
        rw [hstep_eq]
        have ht_iv0 : t ∈ intervalCell η 0 := hiv0_mem ht.2.2
        have hk0 : k = 0 := by simp at hk1; omega
        subst hk0
        simp only [List.getD_cons_zero]
        by_cases hi : i = i0
        · subst hi; simpa [g] using h0 t ht_iv0
        · have := hTH.1.2.2 0 t ht_iv0 i
          simpa [Function.update, hi, hs] using this
    | succ v ih =>
      intro hv
      have hv_le : v ≤ TH.r := Nat.le_of_succ_le hv
      obtain ⟨pts0, hlen0, hpw0, hbound0, hpt0, hiv0⟩ := ih hv_le
      let prev := insertPolyStepLists i0 d σ_g TH gPt v hv_le
      have hlen0' : pts0.length = prev.1.length := hlen0
      have hlen_p2 : prev.2.length = pts0.length + 1 := by
        dsimp [prev]; rw [insertPolyStepLists_len, ← hlen0]
      let u : Fin TH.r := ⟨v, hv⟩
      let vNext : Fin (TH.r + 1) := ⟨v + 1, Nat.succ_lt_succ hv⟩
      let sL := gPt u
      let sR := if h : v + 1 < TH.r then gPt ⟨v + 1, h⟩ else σ_g
      have hv1 := hsingle vNext
      have hsL1 : sLeftOf d σ_g gPt vNext = sL := by simp [sLeftOf, vNext, sL, u]
      have hsR1 : sRightOf σ_g gPt vNext = sR := rfl
      rw [hsL1, hsR1] at hv1
      have hpts0_lt_u : ∀ x ∈ pts0, x < η u := hbound0 hv
      have hivNext_mem : ∀ {t : ℝ}, η u < t → (∀ hlt : v + 1 < TH.r, t < η ⟨v + 1, hlt⟩) →
          t ∈ intervalCell η vNext := by
        intro t hut htr
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · change j.1 < v + 1 at hj
          have hle : j ≤ u := by show j.1 ≤ v; omega
          exact lt_of_le_of_lt (hTH.1.1.monotone hle) hut
        · change v + 1 ≤ j.1 at hj
          have hlt : v + 1 < TH.r := lt_of_le_of_lt hj j.2
          have hle : (⟨v + 1, hlt⟩ : Fin TH.r) ≤ j := hj
          exact lt_of_lt_of_le (htr hlt) (hTH.1.1.monotone hle)
      have hptHere_sign : ∀ i : Fin s,
          signOf ((ps i).eval (η u)) = Function.update (TH.ptSign u) i0 sL i := by
        intro i
        by_cases hi : i = i0
        · subst hi; simp [sL, hgPt u]
        · have := hTH.1.2.1 u i
          simpa [Function.update, hi, hs] using this
      by_cases hopp : isOppositeNonzero sL sR = true
      · rw [if_pos hopp] at hv1
        rcases hv1 with ⟨z, hz_iv, hz_eq, hzL, hzR⟩
        have huz : η u < z := hz_iv.1 u (Nat.lt_succ_self v)
        have hstep_eq : insertPolyStepLists i0 d σ_g TH gPt (v + 1) hv =
            (prev.1 ++ [Function.update (TH.ptSign u) i0 sL, Function.update (TH.ivSign vNext) i0 .zero],
             prev.2 ++ [Function.update (TH.ivSign vNext) i0 sL, Function.update (TH.ivSign vNext) i0 sR]) := by
          unfold insertPolyStepLists
          change (if isOppositeNonzero sL sR = true then _ else _) = _
          rw [if_pos hopp]
        let pts := pts0 ++ [η u, z]
        have hpw_pts : pts.Pairwise (· < ·) := by
          rw [List.pairwise_append]
          refine ⟨hpw0, List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩, ?_⟩
          · rcases List.mem_singleton.mp hy with rfl; exact huz
          · intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hy1
            · exact hpts0_lt_u x hx
            · rcases List.mem_singleton.mp hy1 with rfl
              exact lt_trans (hpts0_lt_u x hx) huz
        refine ⟨pts, by rw [hstep_eq]; simp [pts, hlen0'], hpw_pts, ?_, ?_, ?_⟩
        · intro hlt x hx
          rcases List.mem_append.mp hx with hx0 | hxz
          · exact lt_trans (hpts0_lt_u x hx0) (hTH.1.1 (Nat.lt_succ_self v))
          · rcases List.mem_cons.mp hxz with rfl | hxz1
            · exact hTH.1.1 (Nat.lt_succ_self v)
            · rcases List.mem_singleton.mp hxz1 with rfl
              exact hz_iv.2 ⟨v + 1, hlt⟩ le_rfl
        · intro j hj1 i
          rw [hstep_eq]
          have hj_bound : j < pts0.length + 2 := by simpa [pts] using hj1
          rcases lt_or_ge j pts0.length with hjlt | hjge
          · have hjlt' : j < prev.1.length := hlen0' ▸ hjlt
            rw [List.getD_append pts0 [η u, z] 0 j hjlt,
                List.getD_append prev.1 _ defVec j hjlt']
            exact hpt0 j hjlt i
          · have hjge' : prev.1.length ≤ j := hlen0' ▸ hjge
            have hjcases : j = pts0.length ∨ j = pts0.length + 1 := by omega
            rcases hjcases with rfl | rfl
            · rw [List.getD_append_right pts0 [η u, z] 0 pts0.length hjge,
                  List.getD_append_right prev.1 _ defVec pts0.length hjge']
              simp only [hlen0', Nat.sub_self, List.getD_cons_zero]
              exact hptHere_sign i
            · rw [List.getD_append_right pts0 [η u, z] 0 (pts0.length + 1) hjge,
                  List.getD_append_right prev.1 _ defVec (pts0.length + 1) hjge']
              have hsub0 : pts0.length + 1 - pts0.length = 1 := by omega
              have hsub1 : pts0.length + 1 - prev.1.length = 1 := by omega
              simp only [hsub0, hsub1, List.getD_cons_succ, List.getD_cons_zero]
              by_cases hi : i = i0
              · subst hi; simp [signOf_eq_zero.mpr hz_eq, g]
              · have := hTH.1.2.2 vNext z hz_iv i
                simpa [Function.update, hi, hs] using this
        · intro k hk1 t ht i
          rw [hstep_eq]
          have hk_bound : k < pts0.length + 3 := by
            simp only [pts, List.length_append, List.length_cons, List.length_nil] at hk1; omega
          have hidx_u : pts0.length < pts.length := by simp [pts]
          have hidx_z : pts0.length + 1 < pts.length := by simp [pts]
          rcases lt_or_ge k (pts0.length + 1) with hklt | hkge
          · have hklt' : k < prev.2.length := hlen_p2 ▸ hklt
            have ht_prev : t ∈ prefixIntervalCellNat η v pts0 k := by
              refine ⟨?_, ?_, ?_⟩
              · intro j hj hjk
                have hjl : j < pts.length := by simp [pts]; omega
                have := ht.1 j hjl hjk
                rwa [show pts[j] = pts0[j] from List.getElem_append_left hj] at this
              · intro j hj hkj
                have hjl : j < pts.length := by simp [pts]; omega
                have := ht.2.1 j hjl hkj
                rwa [show pts[j] = pts0[j] from List.getElem_append_left hj] at this
              · intro _
                have := ht.2.1 pts0.length hidx_u (Nat.le_of_lt_succ hklt)
                rwa [show pts[pts0.length] = η u by simp [pts]] at this
            rw [List.getD_append prev.2 _ defVec k hklt']
            exact hiv0 k hklt t ht_prev i
          · have hkge' : prev.2.length ≤ k := hlen_p2 ▸ hkge
            have hut : η u < t := by
              have := ht.1 pts0.length hidx_u (by omega)
              rwa [show pts[pts0.length] = η u by simp [pts]] at this
            have ht_ivNext : t ∈ intervalCell η vNext := hivNext_mem hut ht.2.2
            have hkcases : k = pts0.length + 1 ∨ k = pts0.length + 2 := by omega
            rcases hkcases with rfl | rfl
            · have htz : t < z := by
                have := ht.2.1 (pts0.length + 1) hidx_z le_rfl
                rwa [show pts[pts0.length + 1] = z by simp [pts]] at this
              rw [List.getD_append_right prev.2 _ defVec (pts0.length + 1) hkge']
              have hsub0 : pts0.length + 1 - prev.2.length = 0 := by omega
              simp only [hsub0, List.getD_cons_zero]
              by_cases hi : i = i0
              · subst hi; simpa [g] using hzL t ht_ivNext htz
              · have := hTH.1.2.2 vNext t ht_ivNext i
                simpa [Function.update, hi, hs] using this
            · have hzt : z < t := by
                have := ht.1 (pts0.length + 1) hidx_z (Nat.lt_succ_self _)
                rwa [show pts[pts0.length + 1] = z by simp [pts]] at this
              rw [List.getD_append_right prev.2 _ defVec (pts0.length + 2) hkge']
              have hsub1 : pts0.length + 2 - prev.2.length = 1 := by omega
              simp only [hsub1, List.getD_cons_succ, List.getD_cons_zero]
              by_cases hi : i = i0
              · subst hi; simpa [g] using hzR t ht_ivNext hzt
              · have := hTH.1.2.2 vNext t ht_ivNext i
                simpa [Function.update, hi, hs] using this
      · rw [if_neg hopp] at hv1
        have hstep_eq : insertPolyStepLists i0 d σ_g TH gPt (v + 1) hv =
            (prev.1 ++ [Function.update (TH.ptSign u) i0 sL],
             prev.2 ++ [Function.update (TH.ivSign vNext) i0 (if sL ≠ .zero then sL else sR)]) := by
          unfold insertPolyStepLists
          change (if isOppositeNonzero sL sR = true then _ else _) = _
          rw [if_neg hopp]
        let pts := pts0 ++ [η u]
        have hpw_pts : pts.Pairwise (· < ·) := by
          rw [List.pairwise_append]
          refine ⟨hpw0, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
          rcases List.mem_singleton.mp hy with rfl
          exact hpts0_lt_u x hx
        refine ⟨pts, by rw [hstep_eq]; simp [pts, hlen0'], hpw_pts, ?_, ?_, ?_⟩
        · intro hlt x hx
          rcases List.mem_append.mp hx with hx0 | hxu
          · exact lt_trans (hpts0_lt_u x hx0) (hTH.1.1 (Nat.lt_succ_self v))
          · rcases List.mem_singleton.mp hxu with rfl
            exact hTH.1.1 (Nat.lt_succ_self v)
        · intro j hj1 i
          rw [hstep_eq]
          have hj_bound : j < pts0.length + 1 := by simpa [pts] using hj1
          rcases lt_or_ge j pts0.length with hjlt | hjge
          · have hjlt' : j < prev.1.length := hlen0' ▸ hjlt
            rw [List.getD_append pts0 [η u] 0 j hjlt,
                List.getD_append prev.1 _ defVec j hjlt']
            exact hpt0 j hjlt i
          · have hjge' : prev.1.length ≤ j := hlen0' ▸ hjge
            have hjeq : j = pts0.length := by omega
            subst hjeq
            rw [List.getD_append_right pts0 [η u] 0 pts0.length hjge,
                List.getD_append_right prev.1 _ defVec pts0.length hjge']
            simp only [hlen0', Nat.sub_self, List.getD_cons_zero]
            exact hptHere_sign i
        · intro k hk1 t ht i
          rw [hstep_eq]
          have hk_bound : k < pts0.length + 2 := by
            simp only [pts, List.length_append, List.length_cons, List.length_nil] at hk1; omega
          have hidx_u : pts0.length < pts.length := by simp [pts]
          rcases lt_or_ge k (pts0.length + 1) with hklt | hkge
          · have hklt' : k < prev.2.length := hlen_p2 ▸ hklt
            have ht_prev : t ∈ prefixIntervalCellNat η v pts0 k := by
              refine ⟨?_, ?_, ?_⟩
              · intro j hj hjk
                have hjl : j < pts.length := by simp [pts]; omega
                have := ht.1 j hjl hjk
                rwa [show pts[j] = pts0[j] from List.getElem_append_left hj] at this
              · intro j hj hkj
                have hjl : j < pts.length := by simp [pts]; omega
                have := ht.2.1 j hjl hkj
                rwa [show pts[j] = pts0[j] from List.getElem_append_left hj] at this
              · intro _
                have := ht.2.1 pts0.length hidx_u (Nat.le_of_lt_succ hklt)
                rwa [show pts[pts0.length] = η u by simp [pts]] at this
            rw [List.getD_append prev.2 _ defVec k hklt']
            exact hiv0 k hklt t ht_prev i
          · have hkge' : prev.2.length ≤ k := hlen_p2 ▸ hkge
            have hkeq : k = pts0.length + 1 := by omega
            subst hkeq
            have hut : η u < t := by
              have := ht.1 pts0.length hidx_u (Nat.lt_succ_self _)
              rwa [show pts[pts0.length] = η u by simp [pts]] at this
            have ht_ivNext : t ∈ intervalCell η vNext := hivNext_mem hut ht.2.2
            rw [List.getD_append_right prev.2 _ defVec (pts0.length + 1) hkge']
            have hsub0 : pts0.length + 1 - prev.2.length = 0 := by omega
            simp only [hsub0, List.getD_cons_zero]
            by_cases hi : i = i0
            · subst hi; simpa [g] using hv1 t ht_ivNext
            · have := hTH.1.2.2 vNext t ht_ivNext i
              simpa [Function.update, hi, hs] using this
  obtain ⟨pts, hlen, hpw, _, hpt, hiv⟩ := hprefix TH.r le_rfl
  let raw := insertPolyRawTableau i0 d σ_g TH gPt
  have hraw_r : raw.r = pts.length := hlen.symm
  let ζ : Fin raw.r → ℝ := fun j => pts[j.1]'(hraw_r ▸ j.2)
  refine ⟨ζ, ?_, ?_, ?_⟩
  · intro j1 j2 hj
    exact List.pairwise_iff_get.mp hpw ⟨j1.1, hraw_r ▸ j1.2⟩ ⟨j2.1, hraw_r ▸ j2.2⟩ hj
  · intro j i
    have h1 : pts.getD j.1 0 = pts[j.1]'(hraw_r ▸ j.2) := List.getD_eq_getElem pts 0 (hraw_r ▸ j.2)
    have h2 : (insertPolyStepLists i0 d σ_g TH gPt TH.r le_rfl).1.getD j.1 defVec =
        (insertPolyStepLists i0 d σ_g TH gPt TH.r le_rfl).1[j.1]'j.2 :=
      List.getD_eq_getElem _ defVec j.2
    have := hpt j.1 (hraw_r ▸ j.2) i
    rw [h1, h2] at this
    exact this
  · intro k t ht i
    have hk2 : k.1 < (insertPolyStepLists i0 d σ_g TH gPt TH.r le_rfl).2.length := by
      rw [insertPolyStepLists_len]; exact k.2
    have ht_pref : t ∈ prefixIntervalCellNat η TH.r pts k.1 := by
      refine ⟨?_, ?_, fun hlt => (lt_irrefl _ hlt).elim⟩
      · intro j hj hjk
        exact ht.1 ⟨j, hraw_r.symm ▸ hj⟩ hjk
      · intro j hj hkj
        exact ht.2 ⟨j, hraw_r.symm ▸ hj⟩ hkj
    have h2 : (insertPolyStepLists i0 d σ_g TH gPt TH.r le_rfl).2.getD k.1 defVec =
        (insertPolyStepLists i0 d σ_g TH gPt TH.r le_rfl).2[k.1]'hk2 :=
      List.getD_eq_getElem _ defVec hk2
    have hk1 : k.1 < pts.length + 1 := by
      have : k.1 < raw.r + 1 := k.2
      omega
    have := hiv k.1 hk1 t ht_pref i
    rw [h2] at this
    exact this

def reconstructTableau {s : ℕ} (isNZ_ps isNZ_hs : Fin s → Bool)
    (i0 : Fin s) (d : ℕ) (σ_g : Sign3) (σ_rem : Fin s → Sign3)
    (T' : Tableau (s + s)) : Tableau s :=
  let rawH : Tableau s :=
    { r := T'.r
      ptSign := fun j a => T'.ptSign j (Fin.castAdd s a)
      ivSign := fun k a => T'.ivSign k (Fin.castAdd s a) }
  let idxsH : List (Fin T'.r) :=
    (List.finRange T'.r).filter (fun j =>
      (List.finRange s).any (fun a => isNZ_hs a && (rawH.ptSign j a == .zero)))
  let TH : Tableau s := compressRawTableau isNZ_hs rawH
  let gPt : Fin TH.r → Sign3 := fun u =>
    let j : Fin T'.r := idxsH[u.1]'u.2
    match (List.finRange s).find? (fun a => isNZ_hs a && (rawH.ptSign j a == .zero)) with
    | some a => Sign3.mul (σ_rem a) (T'.ptSign j (Fin.natAdd s a))
    | none => .zero
  let rawP := insertPolyRawTableau i0 d σ_g TH gPt
  compressRawTableau isNZ_ps rawP

lemma reconstructTableau_spec {s : ℕ} {ps rems : Fin s → ℝ[X]}
    {isNZ_ps isNZ_hs : Fin s → Bool}
    (i0 : Fin s) (hd : 1 ≤ (ps i0).natDegree)
    {σ_rem : Fin s → Sign3}
    (hisNZ_ps : ∀ i : Fin s, isNZ_ps i = true ↔ ps i ≠ 0)
    (hisNZ_hs : ∀ a : Fin s, isNZ_hs a = true ↔ Function.update ps i0 (ps i0).derivative a ≠ 0)
    (hrem : ∀ a : Fin s, Function.update ps i0 (ps i0).derivative a ≠ 0 →
      ∃ c : ℝ, c ≠ 0 ∧ signOf c = σ_rem a ∧
        ∀ t : ℝ, (Function.update ps i0 (ps i0).derivative a).eval t = 0 →
          c * (ps i0).eval t = (rems a).eval t)
    {T' : Tableau (s + s)} {ξ' : Fin T'.r → ℝ}
    (hT' : RealizesTableau (Fin.append (Function.update ps i0 (ps i0).derivative) rems) T' ξ') :
    let T := reconstructTableau isNZ_ps isNZ_hs i0 (ps i0).natDegree (signOf (ps i0).leadingCoeff) σ_rem T'
    ∃ ξ : Fin T.r → ℝ, RealizesTableau ps T ξ := by
  let hs := Function.update ps i0 (ps i0).derivative
  let rawH : Tableau s :=
    { r := T'.r
      ptSign := fun j a => T'.ptSign j (Fin.castAdd s a)
      ivSign := fun k a => T'.ivSign k (Fin.castAdd s a) }
  have hrawH : RealizesRawTableau hs rawH ξ' := by
    refine ⟨hT'.1.1, ?_, ?_⟩
    · intro j a
      have := hT'.1.2.1 j (Fin.castAdd s a)
      rwa [Fin.append_left] at this
    · intro k t ht a
      have := hT'.1.2.2 k t ht (Fin.castAdd s a)
      rwa [Fin.append_left] at this
  let idxsH : List (Fin T'.r) :=
    (List.finRange T'.r).filter (fun j =>
      (List.finRange s).any (fun a => isNZ_hs a && (rawH.ptSign j a == .zero)))
  let TH : Tableau s := compressRawTableau isNZ_hs rawH
  let η : Fin TH.r → ℝ := fun u => ξ' (idxsH.get u)
  have hTH : RealizesTableau hs TH η := compressRawTableau_spec hisNZ_hs hrawH
  let gPt : Fin TH.r → Sign3 := fun u =>
    let j : Fin T'.r := idxsH[u.1]'u.2
    match (List.finRange s).find? (fun a => isNZ_hs a && (rawH.ptSign j a == .zero)) with
    | some a => Sign3.mul (σ_rem a) (T'.ptSign j (Fin.natAdd s a))
    | none => .zero
  have hgPt : ∀ u : Fin TH.r, signOf ((ps i0).eval (η u)) = gPt u := by
    intro u
    let j : Fin T'.r := idxsH[u.1]'u.2
    have hj_mem : j ∈ idxsH := List.getElem_mem u.2
    have hany : (List.finRange s).any (fun a => isNZ_hs a && (rawH.ptSign j a == .zero)) = true :=
      (List.mem_filter.mp hj_mem).2
    have hη_eq : η u = ξ' j := rfl
    rw [hη_eq]
    show signOf ((ps i0).eval (ξ' j)) =
      match (List.finRange s).find? (fun a => isNZ_hs a && (rawH.ptSign j a == .zero)) with
      | some a => Sign3.mul (σ_rem a) (T'.ptSign j (Fin.natAdd s a))
      | none => .zero
    cases hfind : (List.finRange s).find? (fun a => isNZ_hs a && (rawH.ptSign j a == .zero)) with
    | none =>
      rw [List.find?_eq_none] at hfind
      rw [List.any_eq_true] at hany
      rcases hany with ⟨a, ha_mem, ha_true⟩
      exact (hfind a ha_mem ha_true).elim
    | some a =>
      dsimp only
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      have hanz : hs a ≠ 0 := (hisNZ_hs a).mp hpred.1
      have ha_eval0 : (hs a).eval (ξ' j) = 0 :=
        signOf_eq_zero.mp ((hrawH.2.1 j a).trans hpred.2)
      obtain ⟨c, hc_nz, hc_sign, hc_eq⟩ := hrem a hanz
      have hrem_sign : signOf ((rems a).eval (ξ' j)) = T'.ptSign j (Fin.natAdd s a) := by
        have := hT'.1.2.1 j (Fin.natAdd s a)
        rwa [Fin.append_right] at this
      rw [← hrem_sign, ← hc_eq (ξ' j) ha_eval0, signOf_mul, hc_sign,
        Sign3.mul_self_left (hc_sign ▸ signOf_ne_zero.mpr hc_nz)]
  obtain ⟨ζ, hrawP⟩ := insertPolyRawTableau_spec i0 hd hTH hgPt
  exact ⟨_, compressRawTableau_spec hisNZ_ps hrawP⟩

/-! ## Module 3: Parametric Hörmander Theorem, Tarski–Seidenberg, and Root Continuity -/

noncomputable def polySize {R : Type*} [Semiring R] (p : R[X]) : ℕ :=
  by classical exact if p = 0 then 0 else p.natDegree + 1

lemma polySize_zero {R : Type*} [Semiring R] : polySize (0 : R[X]) = 0 := by
  classical simp [polySize]

lemma polySize_of_ne_zero {R : Type*} [Semiring R] {p : R[X]} (hp : p ≠ 0) :
    polySize p = p.natDegree + 1 := by
  classical simp [polySize, hp]

lemma polySize_pos_iff {R : Type*} [Semiring R] {p : R[X]} :
    0 < polySize p ↔ p ≠ 0 := by
  classical
  by_cases hp : p = 0 <;> simp [polySize, hp]

lemma polySize_erase_lt {R : Type*} [CommRing R] {p : R[X]} (hp : p ≠ 0) :
    polySize (p.erase p.natDegree) < polySize p := by
  rw [polySize_of_ne_zero hp]
  by_cases he : p.erase p.natDegree = 0
  · rw [he, polySize_zero]; exact Nat.succ_pos _
  · rw [polySize_of_ne_zero he]
    by_cases hd0 : p.natDegree = 0
    · exfalso; apply he
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
      ext k; cases k <;> simp
    · exact Nat.succ_lt_succ (natDegree_erase_lead_lt (Nat.pos_of_ne_zero hd0))

lemma map_eval_erase_of_lc_zero {n : ℕ} (p : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (hlc : MvPolynomial.eval x p.leadingCoeff = 0) :
    p.map (MvPolynomial.eval x) = (p.erase p.natDegree).map (MvPolynomial.eval x) := by
  conv_lhs => rw [← erase_lead_add_monomial p]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hlc, Polynomial.C_0,
    zero_mul, zero_add]

lemma map_eval_of_lc_ne_zero {n : ℕ} {p : Polynomial (MvPolynomial (Fin n) ℝ)}
    {x : Fin n → ℝ} (hlc : MvPolynomial.eval x p.leadingCoeff ≠ 0) :
    p.map (MvPolynomial.eval x) ≠ 0 ∧
    (p.map (MvPolynomial.eval x)).natDegree = p.natDegree ∧
    (p.map (MvPolynomial.eval x)).leadingCoeff = MvPolynomial.eval x p.leadingCoeff := by
  have hcoeff : (p.map (MvPolynomial.eval x)).coeff p.natDegree ≠ 0 := by
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree]
    exact hlc
  have hnz : p.map (MvPolynomial.eval x) ≠ 0 := fun h => by simp [h] at hcoeff
  have hdeg : (p.map (MvPolynomial.eval x)).natDegree = p.natDegree :=
    le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero hcoeff)
  refine ⟨hnz, hdeg, ?_⟩
  rw [← Polynomial.coeff_natDegree, hdeg, Polynomial.coeff_map, Polynomial.coeff_natDegree]

structure HormanderPiece (n s : ℕ) where
  set : Set (Fin n → ℝ)
  tab : Tableau s
  eff : Fin s → Polynomial (MvPolynomial (Fin n) ℝ)

def ValidHormanderPiece {n s : ℕ} (ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ))
    (P : HormanderPiece n s) : Prop :=
  IsSemialgebraic P.set ∧
  (∀ i : Fin s,
    (∀ x ∈ P.set, (ps i).map (MvPolynomial.eval x) = (P.eff i).map (MvPolynomial.eval x)) ∧
    (P.eff i = 0 ∨ ∀ x ∈ P.set, MvPolynomial.eval x (P.eff i).leadingCoeff ≠ 0)) ∧
  (∀ x ∈ P.set, ∃ ξ : Fin P.tab.r → ℝ,
    RealizesTableau (fun i => (ps i).map (MvPolynomial.eval x)) P.tab ξ)

lemma ValidHormanderPiece.inter_set {n s : ℕ}
    {ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ)}
    {P : HormanderPiece n s} (hP : ValidHormanderPiece ps P)
    {Z : Set (Fin n → ℝ)} (hZ : IsSemialgebraic Z) :
    ValidHormanderPiece ps { P with set := P.set ∩ Z } := by
  refine ⟨hP.1.inter hZ, fun i => ⟨fun x hx => (hP.2.1 i).1 x hx.1, ?_⟩,
    fun x hx => hP.2.2 x hx.1⟩
  rcases (hP.2.1 i).2 with h0 | hnz
  · exact Or.inl h0
  · exact Or.inr (fun x hx => hnz x hx.1)

lemma hormander_base {n s : ℕ} (ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ))
    (hsize : ∀ i : Fin s, polySize (ps i) ≤ 1) :
    ∃ L : List (HormanderPiece n s),
      (∀ x : Fin n → ℝ, ∃ P ∈ L, x ∈ P.set) ∧
      (∀ P ∈ L, ValidHormanderPiece ps P) := by
  classical
  have hdeg0 : ∀ i : Fin s, ps i = Polynomial.C ((ps i).coeff 0) := by
    intro i
    by_cases hp0 : ps i = 0
    · simp [hp0]
    · have h1 := hsize i
      rw [polySize_of_ne_zero hp0] at h1
      exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  let sigs : List (Fin s → Sign3) := (Finset.univ : Finset (Fin s → Sign3)).toList
  let mkPiece (σ : Fin s → Sign3) : HormanderPiece n s :=
    { set := ⋂ i : Fin s, { x : Fin n → ℝ | signOf (MvPolynomial.eval x ((ps i).coeff 0)) = σ i }
      tab := { r := 0, ptSign := Fin.elim0, ivSign := fun _ => σ }
      eff := fun i => if σ i = .zero then 0 else Polynomial.C ((ps i).coeff 0) }
  refine ⟨sigs.map mkPiece, ?_, ?_⟩
  · intro x
    let σ : Fin s → Sign3 := fun i => signOf (MvPolynomial.eval x ((ps i).coeff 0))
    have hmem : σ ∈ sigs := Finset.mem_toList.mpr (Finset.mem_univ σ)
    refine ⟨mkPiece σ, List.mem_map_of_mem hmem, ?_⟩
    simp [mkPiece, σ]
  · intro P hP
    rcases List.mem_map.mp hP with ⟨σ, _, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact isSemialgebraic_iInter_fintype _ (fun i => isSemialgebraic_sign _ (σ i))
    · intro i
      have hpsi := hdeg0 i
      constructor
      · intro x hx
        have hxi : signOf (MvPolynomial.eval x ((ps i).coeff 0)) = σ i :=
          (Set.mem_iInter.mp hx i)
        dsimp [mkPiece]
        by_cases hσ0 : σ i = .zero
        · rw [if_pos hσ0, Polynomial.map_zero, hpsi, Polynomial.map_C,
            signOf_eq_zero.mp (hxi.trans hσ0), Polynomial.C_0]
        · rw [if_neg hσ0, ← hpsi]
      · dsimp [mkPiece]
        by_cases hσ0 : σ i = .zero
        · rw [if_pos hσ0]; exact Or.inl rfl
        · rw [if_neg hσ0]
          right
          intro x hx
          have hxi : signOf (MvPolynomial.eval x ((ps i).coeff 0)) = σ i :=
            (Set.mem_iInter.mp hx i)
          rw [Polynomial.leadingCoeff_C]
          exact signOf_ne_zero.mp (by rw [hxi]; exact hσ0)
    · intro x hx
      refine ⟨Fin.elim0, ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩, fun j => j.elim0⟩
      intro k t _ i
      have hxi : signOf (MvPolynomial.eval x ((ps i).coeff 0)) = σ i :=
        (Set.mem_iInter.mp hx i)
      dsimp only [mkPiece]
      rw [hdeg0 i, Polynomial.map_C, Polynomial.eval_C]
      exact hxi

theorem hormander_partition {n : ℕ} :
    ∀ (d : ℕ) {s : ℕ} (ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ)),
      (∀ i : Fin s, polySize (ps i) ≤ d + 1) →
      ∃ L : List (HormanderPiece n s),
        (∀ x : Fin n → ℝ, ∃ P ∈ L, x ∈ P.set) ∧
        (∀ P ∈ L, ValidHormanderPiece ps P) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih_d =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · intro s ps hsize
      exact hormander_base ps hsize
    · have ih_prev : ∀ {s : ℕ} (ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ)),
          (∀ i : Fin s, polySize (ps i) ≤ d) →
          ∃ L : List (HormanderPiece n s),
            (∀ x : Fin n → ℝ, ∃ P ∈ L, x ∈ P.set) ∧
            (∀ P ∈ L, ValidHormanderPiece ps P) := by
        intro s ps hsize
        have hlt : d - 1 < d := by omega
        have hsub : d - 1 + 1 = d := by omega
        exact ih_d (d - 1) hlt ps (by simpa [hsub] using hsize)
      suffices hmid : ∀ (k : ℕ) {s : ℕ} (ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ)),
          (∀ i : Fin s, polySize (ps i) ≤ d + 1) →
          (Finset.univ.filter (fun i : Fin s => polySize (ps i) = d + 1)).card ≤ k →
          ∃ L : List (HormanderPiece n s),
            (∀ x : Fin n → ℝ, ∃ P ∈ L, x ∈ P.set) ∧
            (∀ P ∈ L, ValidHormanderPiece ps P) by
        intro s ps hsize
        exact hmid s ps hsize (le_trans (Finset.card_le_univ _) (by simp))
      intro k
      induction k with
      | zero =>
        intro s ps hsize hcard
        have hle_d : ∀ i : Fin s, polySize (ps i) ≤ d := by
          intro i
          have hnot : i ∉ Finset.univ.filter (fun j : Fin s => polySize (ps j) = d + 1) := by
            rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
            exact Finset.notMem_empty i
          have hne : polySize (ps i) ≠ d + 1 := by simpa using hnot
          have := hsize i
          omega
        exact ih_prev ps hle_d
      | succ k ih_k =>
        suffices hlow : ∀ (m_low : ℕ) {s : ℕ} (ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ)),
            (∀ i : Fin s, polySize (ps i) ≤ d + 1) →
            (Finset.univ.filter (fun i : Fin s => polySize (ps i) = d + 1)).card ≤ k + 1 →
            (∑ i ∈ Finset.univ.filter (fun i : Fin s => polySize (ps i) ≤ d), polySize (ps i)) ≤ m_low →
            ∃ L : List (HormanderPiece n s),
              (∀ x : Fin n → ℝ, ∃ P ∈ L, x ∈ P.set) ∧
              (∀ P ∈ L, ValidHormanderPiece ps P) by
          intro s ps hsize hcard
          exact hlow _ ps hsize hcard le_rfl
        intro m_low
        induction m_low using Nat.strong_induction_on with
        | h m_low ih_low =>
          intro s ps hsize hcard hsum_low
          by_cases hcard_le : (Finset.univ.filter (fun i : Fin s => polySize (ps i) = d + 1)).card ≤ k
          · exact ih_k ps hsize hcard_le
          · have hcard_eq : (Finset.univ.filter (fun i : Fin s => polySize (ps i) = d + 1)).card = k + 1 := by
              omega
            have hne_top : (Finset.univ.filter (fun i : Fin s => polySize (ps i) = d + 1)).Nonempty :=
              Finset.card_pos.mp (by omega)
            obtain ⟨i0, hi0_mem⟩ := hne_top
            have hi0_size : polySize (ps i0) = d + 1 := (Finset.mem_filter.mp hi0_mem).2
            have hg_nz : ps i0 ≠ 0 := polySize_pos_iff.mp (by omega)
            have hg_deg : (ps i0).natDegree = d := by
              rw [polySize_of_ne_zero hg_nz] at hi0_size; omega
            -- Branch A: For each `i` with `ps i ≠ 0`, cover `Z_i = { x | eval x (ps i).leadingCoeff = 0 }`
            have hbranchZ : ∀ i : Fin s, ps i ≠ 0 →
                ∃ LZ : List (HormanderPiece n s),
                  (∀ x : Fin n → ℝ, MvPolynomial.eval x (ps i).leadingCoeff = 0 →
                    ∃ P ∈ LZ, x ∈ P.set) ∧
                  (∀ P ∈ LZ, ValidHormanderPiece ps P) := by
              intro i hi_nz
              let psi' := (ps i).erase (ps i).natDegree
              let ps_i := Function.update ps i psi'
              have hlt_i : polySize psi' < polySize (ps i) := polySize_erase_lt hi_nz
              have hsize_i : ∀ j : Fin s, polySize (ps_i j) ≤ d + 1 := by
                intro j
                by_cases hj : j = i
                · subst hj; simp only [ps_i, Function.update_self]; have := hsize j; omega
                · simp only [ps_i, Function.update_of_ne hj]; exact hsize j
              have hex_Li : ∃ Li : List (HormanderPiece n s),
                  (∀ x : Fin n → ℝ, ∃ P ∈ Li, x ∈ P.set) ∧
                  (∀ P ∈ Li, ValidHormanderPiece ps_i P) := by
                by_cases hi_top : polySize (ps i) = d + 1
                · have hsub_filt : Finset.univ.filter (fun j : Fin s => polySize (ps_i j) = d + 1) ⊆
                      (Finset.univ.filter (fun j : Fin s => polySize (ps j) = d + 1)).erase i := by
                    intro j hj
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                    rw [Finset.mem_erase, Finset.mem_filter]
                    by_cases hji : j = i
                    · subst hji; simp only [ps_i, Function.update_self] at hj; omega
                    · simp only [ps_i, Function.update_of_ne hji] at hj
                      exact ⟨hji, Finset.mem_univ _, hj⟩
                  have hcard_i : (Finset.univ.filter (fun j : Fin s => polySize (ps_i j) = d + 1)).card ≤ k := by
                    have hi_in : i ∈ Finset.univ.filter (fun j : Fin s => polySize (ps j) = d + 1) := by
                      simp [hi_top]
                    calc
                      _ ≤ ((Finset.univ.filter (fun j : Fin s => polySize (ps j) = d + 1)).erase i).card :=
                        Finset.card_le_card hsub_filt
                      _ = k := by rw [Finset.card_erase_of_mem hi_in, hcard_eq]; rfl
                  exact ih_k ps_i hsize_i hcard_i
                · have hi_le_d : polySize (ps i) ≤ d := by have := hsize i; omega
                  have hi'_le_d : polySize psi' ≤ d := by omega
                  have hfilt_top_eq : Finset.univ.filter (fun j : Fin s => polySize (ps_i j) = d + 1) =
                      Finset.univ.filter (fun j : Fin s => polySize (ps j) = d + 1) := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    by_cases hji : j = i
                    · subst hji; simp only [ps_i, Function.update_self]; omega
                    · simp [ps_i, Function.update_of_ne hji]
                  have hfilt_low_eq : Finset.univ.filter (fun j : Fin s => polySize (ps_i j) ≤ d) =
                      Finset.univ.filter (fun j : Fin s => polySize (ps j) ≤ d) := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    by_cases hji : j = i
                    · subst hji; simp only [ps_i, Function.update_self]; omega
                    · simp [ps_i, Function.update_of_ne hji]
                  have hi_in_low : i ∈ Finset.univ.filter (fun j : Fin s => polySize (ps j) ≤ d) := by
                    simp [hi_le_d]
                  have hsum_lt : (∑ j ∈ Finset.univ.filter (fun j : Fin s => polySize (ps_i j) ≤ d),
                      polySize (ps_i j)) <
                      (∑ j ∈ Finset.univ.filter (fun j : Fin s => polySize (ps j) ≤ d),
                      polySize (ps j)) := by
                    rw [hfilt_low_eq, ← Finset.add_sum_erase _ _ hi_in_low,
                        ← Finset.add_sum_erase _ (fun j => polySize (ps j)) hi_in_low]
                    have herase_eq : ∑ j ∈ (Finset.univ.filter (fun j : Fin s => polySize (ps j) ≤ d)).erase i,
                        polySize (ps_i j) =
                        ∑ j ∈ (Finset.univ.filter (fun j : Fin s => polySize (ps j) ≤ d)).erase i,
                        polySize (ps j) := by
                      refine Finset.sum_congr rfl fun j hj => ?_
                      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
                      simp [ps_i, Function.update_of_ne hne]
                    rw [herase_eq]
                    simp only [ps_i, Function.update_self]
                    omega
                  have hm_pos : 0 < polySize (ps i) := polySize_pos_iff.mpr hi_nz
                  exact ih_low
                    (∑ j ∈ Finset.univ.filter (fun j : Fin s => polySize (ps_i j) ≤ d), polySize (ps_i j))
                    (lt_of_lt_of_le hsum_lt hsum_low)
                    ps_i hsize_i (by rw [hfilt_top_eq]; exact hcard) le_rfl
              rcases hex_Li with ⟨Li, hcov_i, hval_i⟩
              let Zi : Set (Fin n → ℝ) := { x | MvPolynomial.eval x (ps i).leadingCoeff = 0 }
              have hZi_sa : IsSemialgebraic Zi := isSemialgebraic_eq_zero _
              refine ⟨Li.map (fun P => { P with set := P.set ∩ Zi }), ?_, ?_⟩
              · intro x hx
                obtain ⟨P, hP_mem, hxP⟩ := hcov_i x
                exact ⟨{ P with set := P.set ∩ Zi }, List.mem_map_of_mem hP_mem, ⟨hxP, hx⟩⟩
              · intro P' hP'
                rcases List.mem_map.mp hP' with ⟨P, hP_mem, rfl⟩
                have hVP := (hval_i P hP_mem).inter_set hZi_sa
                refine ⟨hVP.1, ?_, ?_⟩
                · intro j
                  refine ⟨?_, (hVP.2.1 j).2⟩
                  intro x hx
                  have heq_map : (ps j).map (MvPolynomial.eval x) = (ps_i j).map (MvPolynomial.eval x) := by
                    by_cases hji : j = i
                    · subst hji
                      simp only [ps_i, Function.update_self, psi']
                      exact map_eval_erase_of_lc_zero (ps j) x hx.2
                    · simp [ps_i, Function.update_of_ne hji]
                  exact heq_map.trans ((hVP.2.1 j).1 x hx)
                · intro x hx
                  have hfun_eq : (fun j => (ps j).map (MvPolynomial.eval x)) =
                      (fun j => (ps_i j).map (MvPolynomial.eval x)) := by
                    ext j : 1
                    by_cases hji : j = i
                    · subst hji
                      simp only [ps_i, Function.update_self, psi']
                      exact map_eval_erase_of_lc_zero (ps j) x hx.2
                    · simp [ps_i, Function.update_of_ne hji]
                  rw [hfun_eq]
                  exact hVP.2.2 x hx
            -- Branch B: On `U_allNZ = { x | ∀ i, ps i ≠ 0 → eval x (ps i).leadingCoeff ≠ 0 }`, reduce `g = ps i0`
            let g := ps i0
            have hg_deg' : g.natDegree = d := hg_deg
            let hs : Fin s → Polynomial (MvPolynomial (Fin n) ℝ) := Function.update ps i0 g.derivative
            let rems : Fin s → Polynomial (MvPolynomial (Fin n) ℝ) := fun a => (pseudoRem g (hs a)).2
            let exps : Fin s → ℕ := fun a => (pseudoRem g (hs a)).1
            let ps' : Fin (s + s) → Polynomial (MvPolynomial (Fin n) ℝ) := Fin.append hs rems
            have hderiv_size : polySize g.derivative ≤ d := by
              by_cases hgd0 : g.derivative = 0
              · rw [hgd0, polySize_zero]; omega
              · rw [polySize_of_ne_zero hgd0]
                have := Polynomial.natDegree_derivative_le g
                omega
            have hrem_size : ∀ a : Fin s, polySize (rems a) ≤ d := by
              intro a
              by_cases hha : hs a = 0
              · have hr0 : rems a = 0 := by
                  dsimp [rems, pseudoRem]; rw [if_pos hha]
                rw [hr0, polySize_zero]; omega
              · obtain ⟨_, hr_deg⟩ := pseudoRem_spec g (hs a) hha
                rcases hr_deg with hr0 | hr_lt
                · have hr0' : rems a = 0 := hr0
                  rw [hr0', polySize_zero]; omega
                · have hr_lt' : (rems a).natDegree < (hs a).natDegree := hr_lt
                  by_cases hra0 : rems a = 0
                  · rw [hra0, polySize_zero]; omega
                  · rw [polySize_of_ne_zero hra0]
                    have hh_size : polySize (hs a) ≤ d + 1 := by
                      by_cases ha0 : a = i0
                      · subst ha0; simp only [hs, Function.update_self]; omega
                      · simp only [hs, Function.update_of_ne ha0]; exact hsize a
                    rw [polySize_of_ne_zero hha] at hh_size
                    omega
            have hsize' : ∀ j : Fin (s + s), polySize (ps' j) ≤ d + 1 := by
              intro j
              refine Fin.addCases (fun a => ?_) (fun a => ?_) j
              · dsimp only [ps']
                rw [Fin.append_left]
                by_cases ha0 : a = i0
                · subst ha0; simp only [hs, Function.update_self]; omega
                · simp only [hs, Function.update_of_ne ha0]; exact hsize a
              · dsimp only [ps']
                rw [Fin.append_right]
                have := hrem_size a; omega
            have hcard' : (Finset.univ.filter (fun j : Fin (s + s) => polySize (ps' j) = d + 1)).card ≤ k := by
              let emb : Fin s ↪ Fin (s + s) := ⟨Fin.castAdd s, Fin.castAdd_injective s s⟩
              have hsub : Finset.univ.filter (fun j : Fin (s + s) => polySize (ps' j) = d + 1) ⊆
                  ((Finset.univ.filter (fun i : Fin s => polySize (ps i) = d + 1)).erase i0).map emb := by
                intro j
                refine Fin.addCases (fun a hj => ?_) (fun a hj => ?_) j
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ps', Fin.append_left] at hj
                  by_cases ha0 : a = i0
                  · subst ha0; simp only [hs, Function.update_self] at hj; omega
                  · simp only [hs, Function.update_of_ne ha0] at hj
                    rw [Finset.mem_map]
                    exact ⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, rfl⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ps', Fin.append_right] at hj
                  have := hrem_size a; omega
              calc
                _ ≤ (((Finset.univ.filter (fun i : Fin s => polySize (ps i) = d + 1)).erase i0).map emb).card :=
                  Finset.card_le_card hsub
                _ = ((Finset.univ.filter (fun i : Fin s => polySize (ps i) = d + 1)).erase i0).card :=
                  Finset.card_map _
                _ = k := by rw [Finset.card_erase_of_mem hi0_mem, hcard_eq]; rfl
            obtain ⟨L', hcov', hval'⟩ := ih_k ps' hsize' hcard'
            let validTaus : List (Fin s → Sign3) :=
              (Finset.univ : Finset (Fin s → Sign3)).toList.filter (fun τ =>
                (List.finRange s).all (fun i => decide (ps i = 0 ∨ τ i ≠ .zero)))
            let U_tau (τ : Fin s → Sign3) : Set (Fin n → ℝ) :=
              ⋂ i : Fin s, if ps i = 0 then Set.univ else
                { x : Fin n → ℝ | signOf (MvPolynomial.eval x (ps i).leadingCoeff) = τ i }
            have hU_tau_sa : ∀ τ, IsSemialgebraic (U_tau τ) := by
              intro τ
              refine isSemialgebraic_iInter_fintype _ (fun i => ?_)
              by_cases hp0 : ps i = 0
              · simp [hp0, isSemialgebraic_univ]
              · simp [hp0, isSemialgebraic_sign]
            let isNZ_ps : Fin s → Bool := fun i => decide (ps i ≠ 0)
            let isNZ_hs : Fin s → Bool := fun a => if a = i0 then true else decide (ps a ≠ 0)
            let mkMainPiece (τ : Fin s → Sign3) (P' : HormanderPiece n (s + s)) : HormanderPiece n s :=
              let σ_rem : Fin s → Sign3 := fun a =>
                if Even (exps a) then .pos else (if a = i0 then τ i0 else τ a)
              { set := P'.set ∩ U_tau τ
                tab := reconstructTableau isNZ_ps isNZ_hs i0 d (τ i0) σ_rem P'.tab
                eff := ps }
            let L_main : List (HormanderPiece n s) :=
              validTaus.flatMap (fun τ => L'.map (mkMainPiece τ))
            -- Collect `LZ` pieces across all `i` with `ps i ≠ 0`
            let nzIdxs : List (Fin s) := (List.finRange s).filter (fun i => decide (ps i ≠ 0))
            choose fLZ hfLZ_cov hfLZ_val using fun (i : { i : Fin s // ps i ≠ 0 }) => hbranchZ i.1 i.2
            let L_Z : List (HormanderPiece n s) :=
              (Finset.univ : Finset { i : Fin s // ps i ≠ 0 }).toList.flatMap fLZ
            refine ⟨L_main ++ L_Z, ?_, ?_⟩
            · intro x
              by_cases hall : ∀ i : Fin s, ps i ≠ 0 → MvPolynomial.eval x (ps i).leadingCoeff ≠ 0
              · let τ : Fin s → Sign3 := fun i =>
                  if ps i = 0 then .zero else signOf (MvPolynomial.eval x (ps i).leadingCoeff)
                have hτ_mem : τ ∈ validTaus := by
                  rw [List.mem_filter]
                  refine ⟨Finset.mem_toList.mpr (Finset.mem_univ τ), List.all_eq_true.mpr ?_⟩
                  intro i _
                  rw [decide_eq_true_eq]
                  by_cases hp0 : ps i = 0
                  · exact Or.inl hp0
                  · right
                    simp only [τ, if_neg hp0]
                    exact signOf_ne_zero.mpr (hall i hp0)
                have hx_U : x ∈ U_tau τ := by
                  rw [Set.mem_iInter]
                  intro i
                  by_cases hp0 : ps i = 0
                  · simp [hp0]
                  · simp [hp0, τ]
                obtain ⟨P', hP'_mem, hxP'⟩ := hcov' x
                refine ⟨mkMainPiece τ P', List.mem_append_left _ ?_, ⟨hxP', hx_U⟩⟩
                rw [List.mem_flatMap]
                exact ⟨τ, hτ_mem, List.mem_map_of_mem hP'_mem⟩
              · have hex_zero : ∃ i : Fin s, ps i ≠ 0 ∧ MvPolynomial.eval x (ps i).leadingCoeff = 0 := by
                  by_contra hno
                  apply hall
                  intro i hi h0
                  exact hno ⟨i, hi, h0⟩
                rcases hex_zero with ⟨i, hi_nz, hi_lc0⟩
                obtain ⟨P, hP_mem, hxP⟩ := hfLZ_cov ⟨i, hi_nz⟩ x hi_lc0
                refine ⟨P, List.mem_append_right _ ?_, hxP⟩
                rw [List.mem_flatMap]
                exact ⟨⟨i, hi_nz⟩, Finset.mem_toList.mpr (Finset.mem_univ _), hP_mem⟩
            · intro P hP
              rcases List.mem_append.mp hP with hmain | hZ
              · rw [List.mem_flatMap] at hmain
                rcases hmain with ⟨τ, hτ_mem, hP_map⟩
                rcases List.mem_map.mp hP_map with ⟨P', hP'_mem, rfl⟩
                have hVP' := hval' P' hP'_mem
                have hτ_ok : ∀ i : Fin s, ps i ≠ 0 → τ i ≠ .zero := by
                  have hall := List.all_eq_true.mp (List.mem_filter.mp hτ_mem).2
                  intro i hi
                  have := decide_eq_true_iff.mp (hall i (List.mem_finRange i))
                  exact this.resolve_left hi
                refine ⟨hVP'.1.inter (hU_tau_sa τ), ?_, ?_⟩
                · intro i
                  refine ⟨fun _ _ => rfl, ?_⟩
                  by_cases hp0 : ps i = 0
                  · exact Or.inl hp0
                  · right
                    intro x hx
                    have hxi := Set.mem_iInter.mp hx.2 i
                    simp only [if_neg hp0, Set.mem_ofPred] at hxi
                    exact signOf_ne_zero.mp (hxi.trans_ne (hτ_ok i hp0))
                · intro x hx
                  have hlc_sign : ∀ i : Fin s, ps i ≠ 0 →
                      signOf (MvPolynomial.eval x (ps i).leadingCoeff) = τ i := by
                    intro i hp0
                    have hxi := Set.mem_iInter.mp hx.2 i
                    simpa only [if_neg hp0, Set.mem_ofPred] using hxi
                  have hlc_nz : ∀ i : Fin s, ps i ≠ 0 →
                      MvPolynomial.eval x (ps i).leadingCoeff ≠ 0 :=
                    fun i hp0 => signOf_ne_zero.mp ((hlc_sign i hp0).trans_ne (hτ_ok i hp0))
                  let ps_x : Fin s → ℝ[X] := fun i => (ps i).map (MvPolynomial.eval x)
                  let rems_x : Fin s → ℝ[X] := fun a => (rems a).map (MvPolynomial.eval x)
                  have hg_x := map_eval_of_lc_ne_zero (hlc_nz i0 hg_nz)
                  have hdeg_gx : (ps_x i0).natDegree = d := hg_x.2.1.trans hg_deg
                  have hsign_gx : signOf (ps_x i0).leadingCoeff = τ i0 := by
                    rw [hg_x.2.2, hlc_sign i0 hg_nz]
                  have hisNZ_ps_x : ∀ i : Fin s, isNZ_ps i = true ↔ ps_x i ≠ 0 := by
                    intro i
                    dsimp [isNZ_ps, ps_x]
                    rw [decide_eq_true_eq]
                    constructor
                    · intro hi; exact (map_eval_of_lc_ne_zero (hlc_nz i hi)).1
                    · intro hi h0; simp [h0] at hi
                  have hhs_x_eq : Function.update ps_x i0 (ps_x i0).derivative =
                      (fun a => (hs a).map (MvPolynomial.eval x)) := by
                    ext a : 1
                    by_cases ha0 : a = i0
                    · subst ha0
                      simp only [hs, Function.update_self, ps_x, g]
                      exact Polynomial.derivative_map (ps a) (MvPolynomial.eval x)
                    · simp [hs, Function.update_of_ne ha0, ps_x]
                  -- Check `g.derivative` leadingCoeff at `x`
                  have hgd_coeff : MvPolynomial.eval x (g.derivative.coeff (d - 1)) =
                      MvPolynomial.eval x g.leadingCoeff * (d : ℝ) := by
                    rw [Polynomial.coeff_derivative]
                    have hsub : d - 1 + 1 = g.natDegree := by omega
                    rw [hsub, Polynomial.coeff_natDegree, map_mul, map_add, map_natCast, map_one]
                    have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
                      exact_mod_cast (show d - 1 + 1 = d by omega)
                    rw [hcast]
                  have hgd_val_nz : MvPolynomial.eval x g.leadingCoeff * (d : ℝ) ≠ 0 :=
                    mul_ne_zero (hlc_nz i0 hg_nz) (by positivity)
                  have hgd_coeff_nz : MvPolynomial.eval x (g.derivative.coeff (d - 1)) ≠ 0 := by
                    rw [hgd_coeff]; exact hgd_val_nz
                  have hgd_deg : g.derivative.natDegree = d - 1 := by
                    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero fun h => by simp [h] at hgd_coeff_nz)
                    have := Polynomial.natDegree_derivative_le g
                    omega
                  have hgd_lc_eval : MvPolynomial.eval x g.derivative.leadingCoeff =
                      MvPolynomial.eval x g.leadingCoeff * (d : ℝ) := by
                    rw [← Polynomial.coeff_natDegree, hgd_deg, hgd_coeff]
                  have hisNZ_hs_x : ∀ a : Fin s, isNZ_hs a = true ↔
                      Function.update ps_x i0 (ps_x i0).derivative a ≠ 0 := by
                    intro a
                    rw [hhs_x_eq]
                    dsimp [isNZ_hs]
                    by_cases ha0 : a = i0
                    · subst ha0
                      simp only [↓reduceIte, true_iff, hs, Function.update_self]
                      have h1 : MvPolynomial.eval x g.derivative.leadingCoeff ≠ 0 := by
                        rw [hgd_lc_eval]; exact hgd_val_nz
                      exact (map_eval_of_lc_ne_zero h1).1
                    · simp only [ha0, ↓reduceIte, decide_eq_true_eq, hs, Function.update_of_ne ha0]
                      constructor
                      · intro ha; exact (map_eval_of_lc_ne_zero (hlc_nz a ha)).1
                      · intro ha h0; simp [h0] at ha
                  let σ_rem : Fin s → Sign3 := fun a =>
                    if Even (exps a) then .pos else (if a = i0 then τ i0 else τ a)
                  have hrem_x : ∀ a : Fin s, Function.update ps_x i0 (ps_x i0).derivative a ≠ 0 →
                      ∃ c : ℝ, c ≠ 0 ∧ signOf c = σ_rem a ∧
                        ∀ t : ℝ, (Function.update ps_x i0 (ps_x i0).derivative a).eval t = 0 →
                          c * (ps_x i0).eval t = (rems_x a).eval t := by
                    intro a ha_x_nz
                    rw [hhs_x_eq] at ha_x_nz ⊢
                    have hha_nz : hs a ≠ 0 := fun h => by simp [h] at ha_x_nz
                    obtain ⟨⟨q_a, hqa⟩, _⟩ := pseudoRem_spec g (hs a) hha_nz
                    let lc_a := MvPolynomial.eval x (hs a).leadingCoeff
                    have hlc_a_info : lc_a ≠ 0 ∧ signOf lc_a = (if a = i0 then τ i0 else τ a) := by
                      by_cases ha0 : a = i0
                      · subst ha0
                        dsimp [lc_a]
                        simp only [hs, Function.update_self, ↓reduceIte]
                        rw [hgd_lc_eval]
                        refine ⟨hgd_val_nz, ?_⟩
                        rw [signOf_mul, hlc_sign a hg_nz, signOf_pos.mpr (by positivity : (0 : ℝ) < d)]
                        cases τ a <;> rfl
                      · dsimp [lc_a]
                        simp only [hs, Function.update_of_ne ha0, if_neg ha0]
                        have hpsa_nz : ps a ≠ 0 := by simpa [hs, Function.update_of_ne ha0] using hha_nz
                        exact ⟨hlc_nz a hpsa_nz, hlc_sign a hpsa_nz⟩
                    refine ⟨lc_a ^ (exps a), pow_ne_zero _ hlc_a_info.1, ?_, ?_⟩
                    · rw [signOf_pow hlc_a_info.1 (exps a), hlc_a_info.2]
                    · intro t ht0
                      have hmap_eq := congrArg (fun P => (P.map (MvPolynomial.eval x)).eval t) hqa
                      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
                        Polynomial.map_add, Polynomial.eval_mul, Polynomial.eval_pow,
                        Polynomial.eval_C, Polynomial.eval_add] at hmap_eq
                      change lc_a ^ (exps a) * (ps_x i0).eval t =
                        (q_a.map (MvPolynomial.eval x)).eval t * ((hs a).map (MvPolynomial.eval x)).eval t +
                        (rems_x a).eval t at hmap_eq
                      rw [ht0, mul_zero, zero_add] at hmap_eq
                      exact hmap_eq
                  obtain ⟨ξ', hT'⟩ := hVP'.2.2 x hx.1
                  have hps'_eq : (fun j => (ps' j).map (MvPolynomial.eval x)) =
                      Fin.append (Function.update ps_x i0 (ps_x i0).derivative) rems_x := by
                    ext j : 1
                    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
                    · change ((Fin.append hs rems) (Fin.castAdd s a)).map (MvPolynomial.eval x) = _
                      rw [Fin.append_left, Fin.append_left, hhs_x_eq]
                    · change ((Fin.append hs rems) (Fin.natAdd s a)).map (MvPolynomial.eval x) = _
                      rw [Fin.append_right, Fin.append_right]
                  rw [hps'_eq] at hT'
                  have hex_rec := reconstructTableau_spec i0 (by rw [hdeg_gx]; exact hd_pos)
                    hisNZ_ps_x hisNZ_hs_x hrem_x hT'
                  dsimp only at hex_rec
                  rw [hdeg_gx, hsign_gx] at hex_rec
                  exact hex_rec
              · rw [List.mem_flatMap] at hZ
                rcases hZ with ⟨i_sub, _, hP_mem⟩
                exact hfLZ_val i_sub P hP_mem

/-! ### Corollary 3A: Tarski–Seidenberg Quantifier Elimination -/

lemma isSemialgebraic_proj_basic {n : ℕ} (b : BasicCond (n + 1)) :
    IsSemialgebraic { x : Fin n → ℝ | ∃ t : ℝ, evalBasic b (Fin.snoc x t) } := by
  classical
  let s1 := b.1.length
  let s2 := b.2.length
  let ps1 : Fin s1 → Polynomial (MvPolynomial (Fin n) ℝ) := fun i => toUnivar (b.1.get i)
  let ps2 : Fin s2 → Polynomial (MvPolynomial (Fin n) ℝ) := fun i => toUnivar (b.2.get i)
  let ps : Fin (s1 + s2) → Polynomial (MvPolynomial (Fin n) ℝ) := Fin.append ps1 ps2
  let D : ℕ := Finset.univ.sup (fun i : Fin (s1 + s2) => polySize (ps i))
  obtain ⟨L, hcov, hval⟩ := hormander_partition D ps
    (fun i => le_trans (Finset.le_sup (f := fun j => polySize (ps j)) (Finset.mem_univ i)) (Nat.le_succ D))
  let satVec (v : Fin (s1 + s2) → Sign3) : Prop :=
    (∀ i : Fin s1, v (Fin.castAdd s2 i) = .zero) ∧
    (∀ i : Fin s2, v (Fin.natAdd s1 i) = .pos)
  let tabSat (T : Tableau (s1 + s2)) : Prop :=
    (∃ j : Fin T.r, satVec (T.ptSign j)) ∨ (∃ k : Fin (T.r + 1), satVec (T.ivSign k))
  let L_good := L.filter (fun P => decide (tabSat P.tab))
  have heq_basic : ∀ (x : Fin n → ℝ) (t : ℝ),
      evalBasic b (Fin.snoc x t) ↔
        satVec (fun idx => signOf (((ps idx).map (MvPolynomial.eval x)).eval t)) := by
    intro x t
    simp only [evalBasic, satVec]
    apply and_congr
    · constructor
      · intro h1 i
        have hmem : b.1.get i ∈ b.1 := List.get_mem b.1 i
        simp only [ps, Fin.append_left, ps1, eval_map_toUnivar, signOf_eq_zero]
        exact h1 _ hmem
      · intro h1 p hp
        rcases List.mem_iff_get.mp hp with ⟨i, rfl⟩
        have := h1 i
        simpa only [ps, Fin.append_left, ps1, eval_map_toUnivar, signOf_eq_zero] using this
    · constructor
      · intro h2 i
        have hmem : b.2.get i ∈ b.2 := List.get_mem b.2 i
        simp only [ps, Fin.append_right, ps2, eval_map_toUnivar, signOf_pos]
        exact h2 _ hmem
      · intro h2 q hq
        rcases List.mem_iff_get.mp hq with ⟨i, rfl⟩
        have := h2 i
        simpa only [ps, Fin.append_right, ps2, eval_map_toUnivar, signOf_pos] using this
  have hset_eq : { x : Fin n → ℝ | ∃ t : ℝ, evalBasic b (Fin.snoc x t) } =
      ⋃ P ∈ L_good, P.set := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_iUnion, exists_prop, L_good, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨P, hP_mem, hxP⟩ := hcov x
      obtain ⟨ξ, hξ⟩ := (hval P hP_mem).2.2 x hxP
      have hsat_t : satVec (fun idx => signOf (((ps idx).map (MvPolynomial.eval x)).eval t)) :=
        (heq_basic x t).mp ht
      refine ⟨P, ⟨hP_mem, ?_⟩, hxP⟩
      rcases mem_range_or_intervalCell hξ.1.1 t with ⟨j, rfl⟩ | ⟨k, hk⟩
      · left
        refine ⟨j, ?_⟩
        have hfn : P.tab.ptSign j =
            (fun idx => signOf (((ps idx).map (MvPolynomial.eval x)).eval (ξ j))) := by
          ext idx; exact (hξ.1.2.1 j idx).symm
        rwa [hfn]
      · right
        refine ⟨k, ?_⟩
        have hfn : P.tab.ivSign k =
            (fun idx => signOf (((ps idx).map (MvPolynomial.eval x)).eval t)) := by
          ext idx; exact (hξ.1.2.2 k t hk idx).symm
        rwa [hfn]
    · rintro ⟨P, ⟨hP_mem, htab⟩, hxP⟩
      obtain ⟨ξ, hξ⟩ := (hval P hP_mem).2.2 x hxP
      rcases htab with ⟨j, hj⟩ | ⟨k, hk⟩
      · refine ⟨ξ j, (heq_basic x (ξ j)).mpr ?_⟩
        have hfn : (fun idx => signOf (((ps idx).map (MvPolynomial.eval x)).eval (ξ j))) =
            P.tab.ptSign j := by
          ext idx; exact hξ.1.2.1 j idx
        rwa [hfn]
      · obtain ⟨t0, ht0⟩ := intervalCell_nonempty hξ.1.1 k
        refine ⟨t0, (heq_basic x t0).mpr ?_⟩
        have hfn : (fun idx => signOf (((ps idx).map (MvPolynomial.eval x)).eval t0)) =
            P.tab.ivSign k := by
          ext idx; exact hξ.1.2.2 k t0 ht0 idx
        rwa [hfn]
  rw [hset_eq]
  exact isSemialgebraic_biUnion_list L_good (fun P => P.set)
    (fun P hP => (hval P (List.mem_filter.mp hP).1).1)

theorem IsSemialgebraic.proj_snoc {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic { x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S } := by
  rcases hS with ⟨L, rfl⟩
  have hset_eq : { x : Fin n → ℝ | ∃ t : ℝ, evalDNF L (Fin.snoc x t) } =
      ⋃ b ∈ L, { x : Fin n → ℝ | ∃ t : ℝ, evalBasic b (Fin.snoc x t) } := by
    ext x
    simp only [Set.mem_ofPred, evalDNF, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨t, b, hb, h⟩ => ⟨b, hb, t, h⟩, fun ⟨b, hb, t, h⟩ => ⟨t, b, hb, h⟩⟩
  change IsSemialgebraic { x : Fin n → ℝ | ∃ t : ℝ, evalDNF L (Fin.snoc x t) }
  rw [hset_eq]
  exact isSemialgebraic_biUnion_list L _ (fun b _ => isSemialgebraic_proj_basic b)

theorem isSemialgebraic_exists_vec {n : ℕ} :
    ∀ (r : ℕ) {S : Set (Fin (n + r) → ℝ)}, IsSemialgebraic S →
      IsSemialgebraic { x : Fin n → ℝ | ∃ w : Fin r → ℝ, Fin.append x w ∈ S }
  | 0, S, hS => by
    let Φ : Fin (n + 0) → MvPolynomial (Fin n) ℝ := fun i => MvPolynomial.X ⟨i.1, by omega⟩
    convert hS.preimage_poly Φ using 1
    ext x
    simp only [Set.mem_ofPred, Set.mem_preimage, Φ, MvPolynomial.eval_X]
    constructor
    · rintro ⟨w, hw⟩
      convert hw using 1
      ext i
      have hi : i.1 < n := by omega
      have h_eq : i = Fin.castAdd 0 ⟨i.1, hi⟩ := Fin.ext rfl
      exact (congrArg (Fin.append x w) h_eq |>.trans (Fin.append_left x w ⟨i.1, hi⟩)).symm
    · intro hx
      refine ⟨Fin.elim0, ?_⟩
      convert hx using 1
      ext i
      have hi : i.1 < n := by omega
      have h_eq : i = Fin.castAdd 0 ⟨i.1, hi⟩ := Fin.ext rfl
      exact congrArg (Fin.append x Fin.elim0) h_eq |>.trans (Fin.append_left x Fin.elim0 ⟨i.1, hi⟩)
  | r + 1, S, hS => by
    let Φ : Fin (n + (r + 1)) → MvPolynomial (Fin ((n + r) + 1)) ℝ :=
      fun i => MvPolynomial.X ⟨i.1, by omega⟩
    have hS' : IsSemialgebraic ((fun z i => MvPolynomial.eval z (Φ i)) ⁻¹' S) :=
      hS.preimage_poly Φ
    have hproj1 := hS'.proj_snoc
    convert isSemialgebraic_exists_vec r hproj1 using 1
    ext x
    simp only [Set.mem_ofPred, Set.mem_preimage, Φ, MvPolynomial.eval_X]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Fin.init w, w (Fin.last r), ?_⟩
      convert hw using 1
      ext i
      let i' : Fin ((n + r) + 1) := ⟨i.1, by omega⟩
      let f1 : Fin ((n + r) + 1) → ℝ := Fin.snoc (Fin.append x (Fin.init w)) (w (Fin.last r))
      change f1 i' = Fin.append x w i
      rcases lt_or_ge i.1 n with hilt | hige
      · have h1 : i' = Fin.castSucc (Fin.castAdd r ⟨i.1, hilt⟩) := Fin.ext rfl
        have h2 : i = Fin.castAdd (r + 1) ⟨i.1, hilt⟩ := Fin.ext rfl
        rw [congrArg f1 h1, show f1 _ = _ from Fin.snoc_castSucc _ _ _, Fin.append_left,
            congrArg (Fin.append x w) h2, Fin.append_left]
      · rcases lt_or_eq_of_le (show i.1 - n ≤ r by omega) with hlt_r | heq_r
        · have h1 : i' = Fin.castSucc (Fin.natAdd n ⟨i.1 - n, hlt_r⟩) := Fin.ext (by simp [i']; omega)
          have h2 : i = Fin.natAdd n ⟨i.1 - n, Nat.lt_succ_of_lt hlt_r⟩ := Fin.ext (by simp; omega)
          rw [congrArg f1 h1, show f1 _ = _ from Fin.snoc_castSucc _ _ _, Fin.append_right,
              congrArg (Fin.append x w) h2, Fin.append_right]
          rfl
        · have h1 : i' = Fin.last (n + r) := Fin.ext (by simp [i']; omega)
          have h2 : i = Fin.natAdd n (Fin.last r) := Fin.ext (by simp; omega)
          rw [congrArg f1 h1, show f1 _ = _ from Fin.snoc_last _ _,
              congrArg (Fin.append x w) h2, Fin.append_right]
    · rintro ⟨w0, t, hwt⟩
      refine ⟨Fin.snoc w0 t, ?_⟩
      convert hwt using 1
      ext i
      let i' : Fin ((n + r) + 1) := ⟨i.1, by omega⟩
      let f2 : Fin ((n + r) + 1) → ℝ := Fin.snoc (Fin.append x w0) t
      change Fin.append x (Fin.snoc w0 t) i = f2 i'
      rcases lt_or_ge i.1 n with hilt | hige
      · have h1 : i' = Fin.castSucc (Fin.castAdd r ⟨i.1, hilt⟩) := Fin.ext rfl
        have h2 : i = Fin.castAdd (r + 1) ⟨i.1, hilt⟩ := Fin.ext rfl
        rw [congrArg (Fin.append x _) h2, Fin.append_left,
            congrArg f2 h1, show f2 _ = _ from Fin.snoc_castSucc _ _ _, Fin.append_left]
      · rcases lt_or_eq_of_le (show i.1 - n ≤ r by omega) with hlt_r | heq_r
        · have h1 : i' = Fin.castSucc (Fin.natAdd n ⟨i.1 - n, hlt_r⟩) := Fin.ext (by simp [i']; omega)
          have h2 : i = Fin.natAdd n (Fin.castSucc ⟨i.1 - n, hlt_r⟩) := Fin.ext (by simp; omega)
          rw [congrArg (Fin.append x _) h2, Fin.append_right, Fin.snoc_castSucc,
              congrArg f2 h1, show f2 _ = _ from Fin.snoc_castSucc _ _ _, Fin.append_right]
        · have h1 : i' = Fin.last (n + r) := Fin.ext (by simp [i']; omega)
          have h2 : i = Fin.natAdd n (Fin.last r) := Fin.ext (by simp; omega)
          rw [congrArg (Fin.append x _) h2, Fin.append_right, Fin.snoc_last,
              congrArg f2 h1, show f2 _ = _ from Fin.snoc_last _ _]

/-! ### Corollary 3B: Derivative-Closed Hörmander, Root Continuity, and Cell Semialgebraicity -/

lemma modByMonic_tendsto_coeff :
    ∀ (D : ℕ) {M : ℕ} {A B : ℕ → ℝ[X]} {A0 B0 : ℝ[X]},
      (∀ k, (A k).natDegree ≤ D) → A0.natDegree ≤ D →
      (∀ k, (B k).Monic ∧ (B k).natDegree = M) → (B0.Monic ∧ B0.natDegree = M) →
      (∀ l, Tendsto (fun k => (A k).coeff l) atTop (𝓝 (A0.coeff l))) →
      (∀ l, Tendsto (fun k => (B k).coeff l) atTop (𝓝 (B0.coeff l))) →
      ∀ l, Tendsto (fun k => (A k %ₘ B k).coeff l) atTop (𝓝 ((A0 %ₘ B0).coeff l))
  | 0, M, A, B, A0, B0, hdegA, hdegA0, hmonB, hmonB0, hA, _ => by
    intro l
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · have hB1 : ∀ k, B k = 1 := fun k =>
        Polynomial.eq_one_of_monic_natDegree_zero (hmonB k).1 (hmonB k).2
      have hB01 : B0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonB0.1 hmonB0.2
      simp [hB1, hB01, Polynomial.modByMonic_one]
    · have hself : ∀ {P Q : ℝ[X]}, P.natDegree ≤ 0 → Q.Monic → Q.natDegree = M → P %ₘ Q = P := by
        intro P Q hP hQm hQd
        apply (Polynomial.modByMonic_eq_self_iff hQm).mpr
        rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hQm), hQd]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (show P.natDegree < M by omega))
      simp_rw [hself (hdegA _) (hmonB _).1 (hmonB _).2, hself hdegA0 hmonB0.1 hmonB0.2]
      exact hA l
  | D + 1, M, A, B, A0, B0, hdegA, hdegA0, hmonB, hmonB0, hA, hB => by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · intro l
      have hB1 : ∀ k, B k = 1 := fun k =>
        Polynomial.eq_one_of_monic_natDegree_zero (hmonB k).1 (hmonB k).2
      have hB01 : B0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonB0.1 hmonB0.2
      simp [hB1, hB01, Polynomial.modByMonic_one]
    · by_cases hltM : D + 1 < M
      · intro l
        have hself : ∀ {P Q : ℝ[X]}, P.natDegree ≤ D + 1 → Q.Monic → Q.natDegree = M → P %ₘ Q = P := by
          intro P Q hP hQm hQd
          apply (Polynomial.modByMonic_eq_self_iff hQm).mpr
          rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero hQm), hQd]
          exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (show P.natDegree < M by omega))
        simp_rw [hself (hdegA _) (hmonB _).1 (hmonB _).2, hself hdegA0 hmonB0.1 hmonB0.2]
        exact hA l
      · have hleM : M ≤ D + 1 := not_lt.mp hltM
        let s := D + 1 - M
        let A' : ℕ → ℝ[X] := fun k =>
          A k - Polynomial.C ((A k).coeff (D + 1)) * Polynomial.X ^ s * B k
        let A0' : ℝ[X] :=
          A0 - Polynomial.C (A0.coeff (D + 1)) * Polynomial.X ^ s * B0
        have hstep_deg : ∀ {P Q : ℝ[X]}, P.natDegree ≤ D + 1 → Q.Monic → Q.natDegree = M →
            (P - Polynomial.C (P.coeff (D + 1)) * Polynomial.X ^ s * Q).natDegree ≤ D := by
          intro P Q hP hQm hQd
          apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
          intro l hl
          rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hl) with hgt | rfl
          · have h1 : P.coeff l = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt)
            have h2 : (if s ≤ l then Q.coeff (l - s) else 0) = 0 := by
              split_ifs with hsl
              · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              · rfl
            simp [h1, h2]
          · have hsl : s ≤ D + 1 := by omega
            have hsub : D + 1 - s = M := by omega
            rw [if_pos hsl, hsub, ← hQd, Polynomial.coeff_natDegree, hQm.leadingCoeff, mul_one, sub_self]
        have hmod_eq : ∀ {P Q : ℝ[X]}, Q.Monic →
            (P - Polynomial.C (P.coeff (D + 1)) * Polynomial.X ^ s * Q) %ₘ Q = P %ₘ Q := by
          intro P Q hQm
          apply Polynomial.modByMonic_eq_of_dvd_sub hQm
          refine ⟨-(Polynomial.C (P.coeff (D + 1)) * Polynomial.X ^ s), ?_⟩
          ring
        have hA'_tendsto : ∀ l, Tendsto (fun k => (A' k).coeff l) atTop (𝓝 (A0'.coeff l)) := by
          intro l
          have hform : ∀ (P Q : ℝ[X]),
              (P - Polynomial.C (P.coeff (D + 1)) * Polynomial.X ^ s * Q).coeff l =
                P.coeff l - P.coeff (D + 1) * (if s ≤ l then Q.coeff (l - s) else 0) := by
            intro P Q
            rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          simp_rw [A', A0', hform]
          refine (hA l).sub ((hA (D + 1)).mul ?_)
          by_cases hsl : s ≤ l
          · simp only [if_pos hsl]; exact hB (l - s)
          · simp only [if_neg hsl]; exact tendsto_const_nhds
        intro l
        have hfun_eq : (fun k => (A k %ₘ B k).coeff l) = (fun k => (A' k %ₘ B k).coeff l) :=
          funext fun k => congrArg (fun p => p.coeff l) (hmod_eq (hmonB k).1).symm
        rw [hfun_eq, ← hmod_eq hmonB0.1]
        exact modByMonic_tendsto_coeff D
          (fun k => hstep_deg (hdegA k) (hmonB k).1 (hmonB k).2)
          (hstep_deg hdegA0 hmonB0.1 hmonB0.2)
          hmonB hmonB0 hA'_tendsto hB l

lemma cauchy_root_bound {Q : ℝ[X]} (hQ : Q ≠ 0) {t : ℝ} (ht : Q.eval t = 0) :
    |t| ≤ 1 + (∑ l ∈ Finset.range Q.natDegree, |Q.coeff l|) / |Q.leadingCoeff| := by
  let D := Q.natDegree
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hlc_pos : 0 < |Q.leadingCoeff| := abs_pos.mpr hlc
  let S := ∑ l ∈ Finset.range D, |Q.coeff l|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases ht1 : |t| ≤ 1
  · linarith [div_nonneg hS_nn hlc_pos.le]
  · push Not at ht1
    have hd_pos : 1 ≤ D := by
      by_contra hd0
      have hd_eq : Q.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd_eq, Polynomial.eval_C] at ht
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd_eq, ht, Polynomial.C_0] at hQ
      exact hQ rfl
    have hsplit : Q.leadingCoeff * t ^ D = -(∑ l ∈ Finset.range D, Q.coeff l * t ^ l) := by
      have := ht
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at this
      change (∑ l ∈ Finset.range D, Q.coeff l * t ^ l) + Q.leadingCoeff * t ^ D = 0 at this
      linarith
    have habs_eq : |Q.leadingCoeff| * |t| ^ D ≤ S * |t| ^ (D - 1) := by
      calc
        |Q.leadingCoeff| * |t| ^ D = |Q.leadingCoeff * t ^ D| := by rw [abs_mul, abs_pow]
        _ = |∑ l ∈ Finset.range D, Q.coeff l * t ^ l| := by rw [hsplit, abs_neg]
        _ ≤ ∑ l ∈ Finset.range D, |Q.coeff l * t ^ l| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l ∈ Finset.range D, |Q.coeff l| * |t| ^ l := by
            refine Finset.sum_congr rfl fun l _ => by rw [abs_mul, abs_pow]
        _ ≤ ∑ l ∈ Finset.range D, |Q.coeff l| * |t| ^ (D - 1) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hle : l ≤ D - 1 := by have := Finset.mem_range.mp hl; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1.le hle) (abs_nonneg _)
        _ = S * |t| ^ (D - 1) := by rw [← Finset.sum_mul]
    have hpow_pos : 0 < |t| ^ (D - 1) := pow_pos (lt_trans zero_lt_one ht1) _
    have hpow_split : |t| ^ D = |t| * |t| ^ (D - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    rw [hpow_split, ← mul_assoc] at habs_eq
    have hmul_le : |Q.leadingCoeff| * |t| ≤ S := le_of_mul_le_mul_right habs_eq hpow_pos
    have hdiv_le : |t| ≤ S / |Q.leadingCoeff| := (le_div_iff₀' hlc_pos).mpr hmul_le
    linarith

lemma rootMultiplicity_finset_prod {α : Type*} (S : Finset α) (f : α → ℝ[X]) (a : ℝ)
    (hnz : ∀ i ∈ S, f i ≠ 0) :
    (∏ i ∈ S, f i).rootMultiplicity a = ∑ i ∈ S, (f i).rootMultiplicity a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h1 : f i ≠ 0 := hnz i (Finset.mem_insert_self i S)
    have h2 : (∏ j ∈ S, f j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j hj => hnz j (Finset.mem_insert_of_mem hj))
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2),
        ih (fun j hj => hnz j (Finset.mem_insert_of_mem hj))]

lemma prod_X_sub_C_pow_dvd_of_strictMono {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ)
    (m : Fin r → ℕ) {Q : ℝ[X]} (hQ : ∀ j : Fin r, (Polynomial.X - Polynomial.C (ξ j)) ^ (m j) ∣ Q) :
    (∏ j : Fin r, (Polynomial.X - Polynomial.C (ξ j)) ^ (m j)) ∣ Q := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    have hne : ξ i ≠ ξ j := hξ.injective.ne hij
    have hcop : IsCoprime (Polynomial.X - Polynomial.C (ξ i)) (Polynomial.X - Polynomial.C (ξ j)) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hne))
    exact hcop.pow
  · intro j _; exact hQ j

lemma roots_prod_X_sub_C_pow {r : ℕ} (η : Fin r → ℝ) (m : Fin r → ℕ) :
    (∏ j : Fin r, (Polynomial.X - Polynomial.C (η j)) ^ (m j)).roots =
      ∑ j : Fin r, (m j) • ({η j} : Multiset ℝ) := by
  classical
  have hprod_nz : ∀ (S : Finset (Fin r)),
      (∏ j ∈ S, (Polynomial.X - Polynomial.C (η j)) ^ (m j)) ≠ 0 := by
    intro S
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  suffices ∀ (S : Finset (Fin r)),
      (∏ j ∈ S, (Polynomial.X - Polynomial.C (η j)) ^ (m j)).roots =
        ∑ j ∈ S, (m j) • ({η j} : Multiset ℝ) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 : (Polynomial.X - Polynomial.C (η j)) ^ (m j) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero h1 (hprod_nz S)), ih, Polynomial.roots_pow,
        Polynomial.roots_X_sub_C]

noncomputable def derivCloseList {n s0 : ℕ}
    (ps0 : Fin s0 → Polynomial (MvPolynomial (Fin n) ℝ)) :
    List (Polynomial (MvPolynomial (Fin n) ℝ)) :=
  0 :: (List.finRange s0).flatMap (fun i =>
    (List.range ((ps0 i).natDegree + 1)).map (fun m => Polynomial.derivative^[m] (ps0 i)))

lemma derivCloseList_props {n s0 : ℕ}
    (ps0 : Fin s0 → Polynomial (MvPolynomial (Fin n) ℝ)) :
    let dlist := derivCloseList ps0
    let s := dlist.length
    let ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ) := fun i => dlist.get i
    (∃ idx : Fin s0 → Fin s, ∀ i : Fin s0, ps (idx i) = ps0 i) ∧
    (∀ i : Fin s, ∃ i' : Fin s, ps i' = (ps i).derivative) := by
  intro dlist s ps
  have h0_mem : (0 : Polynomial (MvPolynomial (Fin n) ℝ)) ∈ dlist := List.mem_cons_self
  rcases List.mem_iff_get.mp h0_mem with ⟨idx0, hidx0⟩
  constructor
  · have hmem0 : ∀ i : Fin s0, ps0 i ∈ dlist := by
      intro i
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨0, ?_, rfl⟩⟩
      exact List.mem_range.mpr (Nat.succ_pos _)
    choose idx hidx using fun i => List.mem_iff_get.mp (hmem0 i)
    exact ⟨idx, hidx⟩
  · intro i
    have hmem : ps i ∈ dlist := List.get_mem dlist i
    rcases List.mem_cons.mp hmem with hzero | hrest
    · refine ⟨idx0, ?_⟩
      dsimp only [ps] at hzero ⊢
      rw [hidx0, hzero, Polynomial.derivative_zero]
    · rw [List.mem_flatMap] at hrest
      rcases hrest with ⟨i0, _, hmap⟩
      rcases List.mem_map.mp hmap with ⟨m, hm_range, h_eq⟩
      have hm_lt : m < (ps0 i0).natDegree + 1 := List.mem_range.mp hm_range
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm_lt) with hlt_deg | heq_deg
      · have hnext_mem : Polynomial.derivative^[m + 1] (ps0 i0) ∈ dlist := by
          apply List.mem_cons_of_mem
          rw [List.mem_flatMap]
          refine ⟨i0, List.mem_finRange i0, List.mem_map.mpr ⟨m + 1, ?_, rfl⟩⟩
          exact List.mem_range.mpr (Nat.succ_lt_succ hlt_deg)
        rcases List.mem_iff_get.mp hnext_mem with ⟨i', hi'⟩
        refine ⟨i', ?_⟩
        dsimp only [ps] at h_eq ⊢
        rw [hi', ← h_eq, Function.iterate_succ_apply']
      · refine ⟨idx0, ?_⟩
        dsimp only [ps] at h_eq ⊢
        rw [hidx0, ← h_eq, heq_deg]
        calc (0 : Polynomial (MvPolynomial (Fin n) ℝ))
            = Polynomial.derivative^[(ps0 i0).natDegree + 1] (ps0 i0) :=
              (Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)).symm
          _ = (Polynomial.derivative^[(ps0 i0).natDegree] (ps0 i0)).derivative :=
              Function.iterate_succ_apply' Polynomial.derivative _ _

lemma hormander_piece_roots_continuous_and_cells_sa {n s : ℕ}
    {ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ)}
    (hderiv_closed : ∀ i : Fin s, ∃ i' : Fin s, ps i' = (ps i).derivative)
    {P : HormanderPiece n s} (hP : ValidHormanderPiece ps P)
    (ξ : (Fin n → ℝ) → Fin P.tab.r → ℝ)
    (hξ : ∀ x ∈ P.set, RealizesTableau (fun i => (ps i).map (MvPolynomial.eval x)) P.tab (ξ x)) :
    (∀ j : Fin P.tab.r, ContinuousOn (fun x => ξ x j) P.set) ∧
    (∀ C : Set (Fin n → ℝ), IsSemialgebraic C → C ⊆ P.set →
      (∀ j : Fin P.tab.r,
        IsSemialgebraic { z : Fin (n + 1) → ℝ |
          Fin.init z ∈ C ∧ z (Fin.last n) = ξ (Fin.init z) j }) ∧
      (∀ k : Fin (P.tab.r + 1),
        IsSemialgebraic { z : Fin (n + 1) → ℝ |
          Fin.init z ∈ C ∧ z (Fin.last n) ∈ intervalCell (ξ (Fin.init z)) k })) := by
  classical
  let r := P.tab.r
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · -- `r = 0`: no roots, only `k = 0` with `intervalCell = Set.univ`
    refine ⟨fun j => Fin.elim0 (hr0 ▸ j), fun C hC _ => ⟨fun j => Fin.elim0 (hr0 ▸ j), ?_⟩⟩
    intro k
    have hiv_univ : ∀ x : Fin n → ℝ, intervalCell (ξ x) k = Set.univ := by
      intro x; ext t
      simp only [intervalCell, Set.mem_ofPred, Set.mem_univ, iff_true]
      exact ⟨fun j => Fin.elim0 (hr0 ▸ j), fun j => Fin.elim0 (hr0 ▸ j)⟩
    have hset : { z : Fin (n + 1) → ℝ |
        Fin.init z ∈ C ∧ z (Fin.last n) ∈ intervalCell (ξ (Fin.init z)) k } =
        (fun z i => MvPolynomial.eval z (MvPolynomial.X (Fin.castSucc i))) ⁻¹' C := by
      ext z
      simp [hiv_univ]
      rfl
    rw [hset]
    exact hC.preimage_poly _
  · -- `0 < r`: consider `Q_poly = ∏_{P.eff i ≠ 0} P.eff i`
    let S_nz : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => P.eff i ≠ 0)
    let Q_poly : Polynomial (MvPolynomial (Fin n) ℝ) := ∏ i ∈ S_nz, P.eff i
    let Q (x : Fin n → ℝ) : ℝ[X] := Q_poly.map (MvPolynomial.eval x)
    have hQ_prod : ∀ x : Fin n → ℝ, Q x = ∏ i ∈ S_nz, (P.eff i).map (MvPolynomial.eval x) :=
      fun x => Polynomial.map_prod (MvPolynomial.eval x) _ _
    have hQ_ps_prod : ∀ x ∈ P.set, Q x = ∏ i ∈ S_nz, (ps i).map (MvPolynomial.eval x) := by
      intro x hx
      rw [hQ_prod x]
      exact Finset.prod_congr rfl fun i _ => ((hP.2.1 i).1 x hx).symm
    let D : ℕ := ∑ i ∈ S_nz, (P.eff i).natDegree
    have hQ_info : ∀ x ∈ P.set,
        Q x ≠ 0 ∧ (Q x).natDegree = D ∧
        (Q x).leadingCoeff = ∏ i ∈ S_nz, MvPolynomial.eval x (P.eff i).leadingCoeff ∧
        Set.range (ξ x) = { t : ℝ | (Q x).eval t = 0 } := by
      intro x hx
      have heff_info : ∀ i ∈ S_nz,
          (P.eff i).map (MvPolynomial.eval x) ≠ 0 ∧
          ((P.eff i).map (MvPolynomial.eval x)).natDegree = (P.eff i).natDegree ∧
          ((P.eff i).map (MvPolynomial.eval x)).leadingCoeff =
            MvPolynomial.eval x (P.eff i).leadingCoeff := by
        intro i hi
        have hne0 : P.eff i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hlc_nz := ((hP.2.1 i).2.resolve_left hne0) x hx
        exact map_eval_of_lc_ne_zero hlc_nz
      have hQnz : Q x ≠ 0 := by
        rw [hQ_prod x]
        exact Finset.prod_ne_zero_iff.mpr (fun i hi => (heff_info i hi).1)
      have hQdeg : (Q x).natDegree = D := by
        rw [hQ_prod x, Polynomial.natDegree_prod _ _ (fun i hi => (heff_info i hi).1)]
        exact Finset.sum_congr rfl fun i hi => (heff_info i hi).2.1
      have hQlc : (Q x).leadingCoeff = ∏ i ∈ S_nz, MvPolynomial.eval x (P.eff i).leadingCoeff := by
        rw [hQ_prod x, Polynomial.leadingCoeff_prod]
        exact Finset.prod_congr rfl fun i hi => (heff_info i hi).2.2
      have hQroots : Set.range (ξ x) = { t : ℝ | (Q x).eval t = 0 } := by
        rw [(hξ x hx).range_eq_roots]
        ext t
        simp only [Set.mem_ofPred]
        rw [hQ_ps_prod x hx, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
        constructor
        · rintro ⟨i, hpsi_nz, heval0⟩
          have hi_nz : P.eff i ≠ 0 := by
            intro h0
            rw [(hP.2.1 i).1 x hx, h0, Polynomial.map_zero] at hpsi_nz
            exact hpsi_nz rfl
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_nz⟩, heval0⟩
        · rintro ⟨i, hi_mem, heval0⟩
          have hi_nz : P.eff i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
          have hpsi_nz : (ps i).map (MvPolynomial.eval x) ≠ 0 := by
            rw [(hP.2.1 i).1 x hx]; exact (heff_info i hi_mem).1
          exact ⟨i, hpsi_nz, heval0⟩
      exact ⟨hQnz, hQdeg, hQlc, hQroots⟩
    -- Iterate derivative index lookup in `ps`
    choose dNext hdNext using hderiv_closed
    have hdIter : ∀ (m : ℕ) (i : Fin s), ps (dNext^[m] i) = Polynomial.derivative^[m] (ps i) := by
      intro m
      induction m with
      | zero => intro i; rfl
      | succ m ih =>
        intro i
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hdNext, ih]
    -- Part 1: Root continuity on `P.set`
    have hcont : ∀ j : Fin r, ContinuousOn (fun x => ξ x j) P.set := by
      by_cases hPempty : P.set = ∅
      · intro j; rw [hPempty]; exact continuousOn_empty _
      · obtain ⟨x_base, hx_base⟩ := Set.nonempty_iff_ne_empty.mpr hPempty
        let mult : Fin r → ℕ := fun j => (Q x_base).rootMultiplicity (ξ x_base j)
        have hmult_eq : ∀ x ∈ P.set, ∀ j : Fin r,
            (Q x).rootMultiplicity (ξ x j) = mult j := by
          intro x hx j
          dsimp [mult]
          have hprod_m : ∀ y ∈ P.set,
              (Q y).rootMultiplicity (ξ y j) =
                ∑ i ∈ S_nz, ((ps i).map (MvPolynomial.eval y)).rootMultiplicity (ξ y j) := by
            intro y hy
            rw [hQ_ps_prod y hy]
            refine rootMultiplicity_finset_prod S_nz _ _ fun i hi => ?_
            rw [(hP.2.1 i).1 y hy]
            have hne0 := (Finset.mem_filter.mp hi).2
            exact (map_eval_of_lc_ne_zero (((hP.2.1 i).2.resolve_left hne0) y hy)).1
          rw [hprod_m x hx, hprod_m x_base hx_base]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne0 := (Finset.mem_filter.mp hi).2
          have hpx_nz : (ps i).map (MvPolynomial.eval x) ≠ 0 := by
            rw [(hP.2.1 i).1 x hx]
            exact (map_eval_of_lc_ne_zero (((hP.2.1 i).2.resolve_left hne0) x hx)).1
          have hpb_nz : (ps i).map (MvPolynomial.eval x_base) ≠ 0 := by
            rw [(hP.2.1 i).1 x_base hx_base]
            exact (map_eval_of_lc_ne_zero (((hP.2.1 i).2.resolve_left hne0) x_base hx_base)).1
          have hlt_iff : ∀ k : ℕ,
              k < ((ps i).map (MvPolynomial.eval x)).rootMultiplicity (ξ x j) ↔
              k < ((ps i).map (MvPolynomial.eval x_base)).rootMultiplicity (ξ x_base j) := by
            intro k
            rw [Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hpx_nz,
                Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hpb_nz]
            refine forall_congr' fun m => imp_congr_right fun _ => ?_
            have hgen : ∀ (m' : ℕ) (y : Fin n → ℝ) (q : Polynomial (MvPolynomial (Fin n) ℝ)),
                Polynomial.derivative^[m'] (q.map (MvPolynomial.eval y)) =
                  (Polynomial.derivative^[m'] q).map (MvPolynomial.eval y) := by
              intro m'
              induction m' with
              | zero => intro _ _; rfl
              | succ m' ihm =>
                intro y q
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                    ← Polynomial.derivative_map, ihm]
            have hiter_map : ∀ (y : Fin n → ℝ),
                Polynomial.derivative^[m] ((ps i).map (MvPolynomial.eval y)) =
                  (ps (dNext^[m] i)).map (MvPolynomial.eval y) := by
              intro y
              rw [hdIter m i]
              exact hgen m y (ps i)
            rw [hiter_map x, hiter_map x_base]
            change ((ps (dNext^[m] i)).map (MvPolynomial.eval x)).eval (ξ x j) = 0 ↔
              ((ps (dNext^[m] i)).map (MvPolynomial.eval x_base)).eval (ξ x_base j) = 0
            rw [← signOf_eq_zero, ← signOf_eq_zero,
                (hξ x hx).1.2.1 j (dNext^[m] i), (hξ x_base hx_base).1.2.1 j (dNext^[m] i)]
          have h1 : ¬ ((ps i).map (MvPolynomial.eval x)).rootMultiplicity (ξ x j) <
              ((ps i).map (MvPolynomial.eval x_base)).rootMultiplicity (ξ x_base j) :=
            fun h => lt_irrefl _ ((hlt_iff _).mpr h)
          have h2 : ¬ ((ps i).map (MvPolynomial.eval x_base)).rootMultiplicity (ξ x_base j) <
              ((ps i).map (MvPolynomial.eval x)).rootMultiplicity (ξ x j) :=
            fun h => lt_irrefl _ ((hlt_iff _).mp h)
          omega
        have hmult_pos : ∀ j : Fin r, 0 < mult j := by
          intro j
          dsimp [mult]
          rw [Polynomial.rootMultiplicity_pos (hQ_info x_base hx_base).1]
          have : ξ x_base j ∈ Set.range (ξ x_base) := ⟨j, rfl⟩
          rwa [(hQ_info x_base hx_base).2.2.2] at this
        let M : ℕ := ∑ j : Fin r, mult j
        let F_poly (η : Fin r → ℝ) : ℝ[X] :=
          ∏ j : Fin r, (Polynomial.X - Polynomial.C (η j)) ^ (mult j)
        have hF_monic_deg : ∀ η : Fin r → ℝ, (F_poly η).Monic ∧ (F_poly η).natDegree = M := by
          intro η
          have hmon : (F_poly η).Monic :=
            Polynomial.monic_prod_of_monic _ _ (fun j _ => (Polynomial.monic_X_sub_C _).pow _)
          refine ⟨hmon, ?_⟩
          dsimp [F_poly, M]
          rw [Polynomial.natDegree_prod _ _ (fun j _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hQ_roots_multiset : ∀ x ∈ P.set,
            (Q x).roots = ∑ j : Fin r, (mult j) • ({ξ x j} : Multiset ℝ) := by
          intro x hx
          ext a
          rw [Polynomial.count_roots, Multiset.count_sum']
          by_cases ha : ∃ j : Fin r, a = ξ x j
          · rcases ha with ⟨j0, rfl⟩
            rw [hmult_eq x hx j0, Finset.sum_eq_single j0]
            · simp
            · intro j _ hj; have hne : ξ x j0 ≠ ξ x j := (hξ x hx).1.1.injective.ne hj.symm
              simp [hne]
            · intro h; exact (h (Finset.mem_univ j0)).elim
          · have hnot_root : ¬ (Q x).IsRoot a := by
              intro hroot
              have : a ∈ { t : ℝ | (Q x).eval t = 0 } := hroot
              rw [← (hQ_info x hx).2.2.2] at this
              rcases this with ⟨j, hj⟩
              exact ha ⟨j, hj.symm⟩
            rw [Polynomial.rootMultiplicity_eq_zero hnot_root]
            symm
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : a ≠ ξ x j := fun h => ha ⟨j, h⟩
            simp [hne]
        have hF_dvd_Q : ∀ x ∈ P.set, F_poly (ξ x) ∣ Q x := by
          intro x hx
          refine prod_X_sub_C_pow_dvd_of_strictMono (hξ x hx).1.1 mult fun j => ?_
          rw [← hmult_eq x hx j]
          exact Polynomial.pow_rootMultiplicity_dvd (Q x) (ξ x j)
        -- Sequential continuity of `x ↦ ξ x` on `P.set`
        have hcont_vec : ContinuousOn (fun x => ξ x) P.set := by
          rw [continuousOn_iff_continuous_domRestrict]
          rw [continuous_iff_seqContinuous]
          intro u x0 hu
          have hQ_coeff_cont : ∀ l : ℕ, Continuous (fun x : Fin n → ℝ => (Q x).coeff l) := by
            intro l
            simp only [Q, Polynomial.coeff_map]
            exact MvPolynomial.continuous_eval _
          have hQ_lc_tendsto : Tendsto (fun k => (Q (u k).1).leadingCoeff) atTop
              (𝓝 (Q x0.1).leadingCoeff) := by
            have hlc_eq : ∀ y : P.set, (Q y.1).leadingCoeff = (Q y.1).coeff D := by
              intro y
              rw [← Polynomial.coeff_natDegree, (hQ_info y.1 y.2).2.1]
            simp_rw [hlc_eq]
            exact (hQ_coeff_cont D).continuousAt.tendsto.comp
              (continuous_subtype_val.continuousAt.tendsto.comp hu)
          -- Uniform root bound `B` for `ξ (u k)`
          let boundFn (x : Fin n → ℝ) : ℝ :=
            1 + (∑ l ∈ Finset.range D, |(Q x).coeff l|) / |(Q x).coeff D|
          have hlc_x0_nz : |(Q x0.1).coeff D| ≠ 0 := by
            rw [← (hQ_info x0.1 x0.2).2.1, Polynomial.coeff_natDegree]
            exact abs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hQ_info x0.1 x0.2).1)
          have hbound_tendsto : Tendsto (fun k => boundFn (u k).1) atTop (𝓝 (boundFn x0.1)) := by
            have hu_val : Tendsto (fun k => (u k).1) atTop (𝓝 x0.1) :=
              continuous_subtype_val.continuousAt.tendsto.comp hu
            refine tendsto_const_nhds.add (Tendsto.div ?_ ?_ hlc_x0_nz)
            · exact tendsto_finsetSum _ (fun l _ => ((hQ_coeff_cont l).continuousAt.tendsto.comp hu_val).abs)
            · exact ((hQ_coeff_cont D).continuousAt.tendsto.comp hu_val).abs
          let B : ℝ := boundFn x0.1 + 1
          have hB_ev : ∀ᶠ k in atTop, boundFn (u k).1 ≤ B := by
            have hlt : boundFn x0.1 < B := by dsimp [B]; linarith
            exact (tendsto_order.mp hbound_tendsto).2 B hlt |>.mono fun _ hk => hk.le
          rw [Filter.eventually_atTop] at hB_ev
          rcases hB_ev with ⟨K0, hK0⟩
          by_contra hnot_tendsto
          rw [Metric.tendsto_atTop] at hnot_tendsto
          push Not at hnot_tendsto
          rcases hnot_tendsto with ⟨ε, hε, hbad⟩
          -- Extract a subsequence `φ : ℕ → ℕ` (`StrictMono φ`, `K0 ≤ φ k`, `ε ≤ dist (ξ (u (φ k)).1) (ξ x0.1)`)
          have hstep_bad : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ε ≤ dist (ξ (u m).1) (ξ x0.1) := hbad
          let φ : ℕ → ℕ := fun k =>
            Nat.recOn k (Classical.choose (hstep_bad K0))
              (fun _ prev => Classical.choose (hstep_bad (prev + 1)))
          have hφ_ge_K0 : ∀ k, K0 ≤ φ k := by
            intro k
            induction k with
            | zero => exact (Classical.choose_spec (hstep_bad K0)).1
            | succ k ih =>
              have : φ k + 1 ≤ φ (k + 1) := (Classical.choose_spec (hstep_bad (φ k + 1))).1
              omega
          have hφ_mono : StrictMono φ := by
            refine strictMono_nat_of_lt_succ fun k => ?_
            have : φ k + 1 ≤ φ (k + 1) := (Classical.choose_spec (hstep_bad (φ k + 1))).1
            omega
          have hφ_dist : ∀ k, ε ≤ dist (ξ (u (φ k)).1) (ξ x0.1) := by
            intro k
            cases k with
            | zero => exact (Classical.choose_spec (hstep_bad K0)).2
            | succ k => exact (Classical.choose_spec (hstep_bad (φ k + 1))).2
          let Kbox : Set (Fin r → ℝ) := Set.pi Set.univ (fun _ : Fin r => Set.Icc (-B) B)
          have hKbox_compact : IsCompact Kbox := isCompact_univ_pi (fun _ => isCompact_Icc)
          have hφ_in_box : ∀ k, ξ (u (φ k)).1 ∈ Kbox := by
            intro k j _
            have hQuk := hQ_info (u (φ k)).1 (u (φ k)).2
            have hroot : (Q (u (φ k)).1).eval (ξ (u (φ k)).1 j) = 0 := by
              have : ξ (u (φ k)).1 j ∈ Set.range (ξ (u (φ k)).1) := ⟨j, rfl⟩
              rwa [hQuk.2.2.2] at this
            have hcauchy := cauchy_root_bound hQuk.1 hroot
            have hbf_eq : 1 + (∑ l ∈ Finset.range (Q (u (φ k)).1).natDegree, |(Q (u (φ k)).1).coeff l|) /
                |(Q (u (φ k)).1).leadingCoeff| = boundFn (u (φ k)).1 := by
              dsimp [boundFn]
              rw [← Polynomial.coeff_natDegree, hQuk.2.1]
            rw [hbf_eq] at hcauchy
            exact abs_le.mp (le_trans hcauchy (hK0 (φ k) (hφ_ge_K0 k)))
          obtain ⟨η, _, ψ, hψ_mono, hη_lim⟩ := hKbox_compact.tendsto_subseq hφ_in_box
          let χ : ℕ → ℕ := φ ∘ ψ
          have hχ_mono : StrictMono χ := hφ_mono.comp hψ_mono
          have hu_χ : Tendsto (fun k => (u (χ k)).1) atTop (𝓝 x0.1) :=
            (continuous_subtype_val.continuousAt.tendsto.comp hu).comp hχ_mono.tendsto_atTop
          have hη_mono : Monotone η := by
            intro j1 j2 hj
            exact le_of_tendsto_of_tendsto'
              ((continuous_apply j1).continuousAt.tendsto.comp hη_lim)
              ((continuous_apply j2).continuousAt.tendsto.comp hη_lim)
              (fun k => ((hξ (u (χ k)).1 (u (χ k)).2).1.1.monotone hj))
          -- Coefficient convergence of `F_poly (ξ (u (χ k)).1) → F_poly η`
          have hF_coeff_cont : ∀ l : ℕ, Continuous (fun w : Fin r → ℝ => (F_poly w).coeff l) := by
            intro l
            have hF_eval_poly : ∀ (S : Finset (Fin r)) (l : ℕ),
                Continuous (fun w : Fin r → ℝ =>
                  (∏ j ∈ S, (Polynomial.X - Polynomial.C (w j)) ^ (mult j)).coeff l) := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro l; simp; exact continuous_const
              | @insert j S hj ihS =>
                intro l
                simp_rw [Finset.prod_insert hj, Polynomial.coeff_mul]
                refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ (ihS p.2)
                have hpow_cont : ∀ (m : ℕ) (q : ℕ),
                    Continuous (fun w : Fin r → ℝ => ((Polynomial.X - Polynomial.C (w j)) ^ m).coeff q) := by
                  intro m
                  induction m with
                  | zero => intro q; simp; exact continuous_const
                  | succ m ihm =>
                    intro q
                    simp_rw [pow_succ, Polynomial.coeff_mul]
                    refine continuous_finsetSum _ fun ab _ => (ihm ab.1).mul ?_
                    simp_rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
                    refine continuous_const.sub ?_
                    by_cases hq0 : ab.2 = 0
                    · simp only [if_pos hq0]; exact continuous_apply j
                    · simp only [if_neg hq0]; exact continuous_const
                exact hpow_cont (mult j) p.1
            exact hF_eval_poly Finset.univ l
          have hmod_lim := modByMonic_tendsto_coeff (D := D) (M := M)
            (A := fun k => Q (u (χ k)).1) (B := fun k => F_poly (ξ (u (χ k)).1))
            (A0 := Q x0.1) (B0 := F_poly η)
            (fun k => (hQ_info (u (χ k)).1 (u (χ k)).2).2.1.le)
            (hQ_info x0.1 x0.2).2.1.le
            (fun k => hF_monic_deg _) (hF_monic_deg η)
            (fun l => (hQ_coeff_cont l).continuousAt.tendsto.comp hu_χ)
            (fun l => (hF_coeff_cont l).continuousAt.tendsto.comp hη_lim)
          have hmod_zero : Q x0.1 %ₘ F_poly η = 0 := by
            ext l
            rw [Polynomial.coeff_zero]
            have hzero_seq : ∀ k, (Q (u (χ k)).1 %ₘ F_poly (ξ (u (χ k)).1)).coeff l = 0 := by
              intro k
              have hdvd := hF_dvd_Q (u (χ k)).1 (u (χ k)).2
              rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hF_monic_deg _).1).mpr hdvd,
                  Polynomial.coeff_zero]
            have hlim0 : Tendsto (fun k => (Q (u (χ k)).1 %ₘ F_poly (ξ (u (χ k)).1)).coeff l) atTop (𝓝 0) := by
              simp_rw [hzero_seq]; exact tendsto_const_nhds
            exact tendsto_nhds_unique (hmod_lim l) hlim0
          have hF0_dvd : F_poly η ∣ Q x0.1 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd (hF_monic_deg η).1).mp hmod_zero
          rcases hF0_dvd with ⟨R0, hR0⟩
          have hQ0_nz : Q x0.1 ≠ 0 := (hQ_info x0.1 x0.2).1
          have hroots_le : (F_poly η).roots ≤ (Q x0.1).roots := by
            have hFR_nz : F_poly η * R0 ≠ 0 := hR0 ▸ hQ0_nz
            rw [hR0, Polynomial.roots_mul hFR_nz]
            exact Multiset.le_add_right _ _
          have hcard_F : (F_poly η).roots.card = M := by
            rw [roots_prod_X_sub_C_pow, Multiset.card_sum]
            simp [M]
          have hcard_Q0 : (Q x0.1).roots.card = M := by
            rw [hQ_roots_multiset x0.1 x0.2, Multiset.card_sum]
            simp [M]
          have hroots_eq : (F_poly η).roots = (Q x0.1).roots :=
            Multiset.eq_of_le_of_card_le hroots_le (by rw [hcard_F, hcard_Q0])
          have hrange_sub : Set.range (ξ x0.1) ⊆ Set.range η := by
            rintro _ ⟨j, rfl⟩
            have hmemQ : ξ x0.1 j ∈ (Q x0.1).roots := by
              rw [hQ_roots_multiset x0.1 x0.2, Multiset.mem_sum]
              refine ⟨j, Finset.mem_univ j, ?_⟩
              rw [Multiset.nsmul_singleton, Multiset.mem_replicate]
              exact ⟨(hmult_pos j).ne', rfl⟩
            rw [← hroots_eq, roots_prod_X_sub_C_pow, Multiset.mem_sum] at hmemQ
            rcases hmemQ with ⟨j', _, hmem_j'⟩
            rw [Multiset.nsmul_singleton, Multiset.mem_replicate] at hmem_j'
            exact ⟨j', hmem_j'.2.symm⟩
          have himg_sub : Finset.univ.image (ξ x0.1) ⊆ Finset.univ.image η := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
            rcases hrange_sub ⟨j, rfl⟩ with ⟨j', hj'⟩
            exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hj'⟩
          have hcard_img : r ≤ (Finset.univ.image η).card := by
            calc
              r = (Finset.univ.image (ξ x0.1)).card := by
                rw [Finset.card_image_of_injective _ (hξ x0.1 x0.2).1.1.injective, Finset.card_fin]
              _ ≤ (Finset.univ.image η).card := Finset.card_le_card himg_sub
          have hcard_img_eq : (Finset.univ.image η).card = (Finset.univ : Finset (Fin r)).card :=
            le_antisymm Finset.card_image_le (by simpa using hcard_img)
          have hη_inj : Function.Injective η := fun a b hab =>
            Finset.injOn_of_card_image_eq hcard_img_eq (Finset.mem_univ a) (Finset.mem_univ b) hab
          have hη_strict : StrictMono η := hη_mono.strictMono_of_injective hη_inj
          have himg_eq : Finset.univ.image η = Finset.univ.image (ξ x0.1) :=
            (Finset.eq_of_subset_of_card_le himg_sub (by
              rw [hcard_img_eq, Finset.card_image_of_injective _ (hξ x0.1 x0.2).1.1.injective])).symm
          have hrange_eq : Set.range η = Set.range (ξ x0.1) := by
            ext y
            simpa using Finset.ext_iff.mp himg_eq y
          have hη_eq_ξ : η = ξ x0.1 :=
            (strictMono_fin_unique_of_range_eq hη_strict (hξ x0.1 x0.2).1.1 hrange_eq).2 rfl
          have hdist_lim : Tendsto (fun k => dist (ξ (u (χ k)).1) (ξ x0.1)) atTop (𝓝 0) := by
            rw [← dist_self (ξ x0.1)]
            exact (hη_eq_ξ ▸ hη_lim).dist tendsto_const_nhds
          have hge_ε : (ε : ℝ) ≤ 0 :=
            ge_of_tendsto' hdist_lim (fun k => hφ_dist (ψ k))
          linarith
        intro j
        exact (continuous_apply j).comp_continuousOn hcont_vec
    -- Part 2: Semialgebraicity of graphs and bands over any semialgebraic `C ⊆ P.set`
    refine ⟨hcont, fun C hC hCP => ?_⟩
    have huniq_w : ∀ x ∈ C, ∀ w : Fin r → ℝ,
        StrictMono w → (∀ u : Fin r, (Q x).eval (w u) = 0) → w = ξ x := by
      intro x hx w hw_mono hw_roots
      have hsub : Finset.univ.image w ⊆ Finset.univ.image (ξ x) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨u, _, rfl⟩
        have hroot : w u ∈ { t : ℝ | (Q x).eval t = 0 } := hw_roots u
        rw [← (hQ_info x (hCP hx)).2.2.2] at hroot
        rcases hroot with ⟨j, hj⟩
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
      have himg_eq : Finset.univ.image w = Finset.univ.image (ξ x) :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_image_of_injective _ (hξ x (hCP hx)).1.1.injective,
              Finset.card_image_of_injective _ hw_mono.injective])
      have hrange_eq : Set.range w = Set.range (ξ x) := by
        ext t; simpa using Finset.ext_iff.mp himg_eq t
      exact (strictMono_fin_unique_of_range_eq hw_mono (hξ x (hCP hx)).1.1 hrange_eq).2 rfl
    -- Common semialgebraic relation `W_base ⊆ Fin ((n + 1) + r) → ℝ` encoding `(x, t, w)`
    let initMap : Fin n → MvPolynomial (Fin ((n + 1) + r)) ℝ :=
      fun i => MvPolynomial.X (Fin.castAdd r (Fin.castSucc i))
    let wVar (u : Fin r) : MvPolynomial (Fin ((n + 1) + r)) ℝ :=
      MvPolynomial.X (Fin.natAdd (n + 1) u)
    let tVar : MvPolynomial (Fin ((n + 1) + r)) ℝ :=
      MvPolynomial.X (Fin.castAdd r (Fin.last n))
    let W_C : Set (Fin ((n + 1) + r) → ℝ) :=
      (fun v i => MvPolynomial.eval v (initMap i)) ⁻¹' C
    have hWC_sa : IsSemialgebraic W_C := hC.preimage_poly initMap
    let W_mono : Set (Fin ((n + 1) + r) → ℝ) :=
      ⋂ p : { p : Fin r × Fin r // p.1 < p.2 },
        { v | 0 < MvPolynomial.eval v (wVar p.1.2 - wVar p.1.1) }
    have hWmono_sa : IsSemialgebraic W_mono :=
      isSemialgebraic_iInter_fintype _ (fun _ => isSemialgebraic_pos _)
    let W_roots : Set (Fin ((n + 1) + r) → ℝ) :=
      ⋂ u : Fin r,
        (fun v (idx : Fin (n + 1)) =>
          MvPolynomial.eval v (Fin.lastCases (wVar u) initMap idx)) ⁻¹'
        { y : Fin (n + 1) → ℝ | MvPolynomial.eval y (fromUnivar Q_poly) = 0 }
    have hWroots_sa : IsSemialgebraic W_roots :=
      isSemialgebraic_iInter_fintype _ (fun _ => (isSemialgebraic_eq_zero _).preimage_poly _)
    have hWbase_iff : ∀ (z : Fin (n + 1) → ℝ) (w : Fin r → ℝ),
        Fin.append z w ∈ W_C ∩ (W_mono ∩ W_roots) ↔
          Fin.init z ∈ C ∧ StrictMono w ∧ (∀ u : Fin r, (Q (Fin.init z)).eval (w u) = 0) := by
      intro z w
      have hinit_eq : (fun i => MvPolynomial.eval (Fin.append z w) (initMap i)) = Fin.init z := by
        ext i; simp [initMap, Fin.append_left, Fin.init]
      have hw_eq : ∀ u : Fin r, MvPolynomial.eval (Fin.append z w) (wVar u) = w u := by
        intro u; simp [wVar, Fin.append_right]
      have hsnoc_eq : ∀ u : Fin r,
          (fun idx : Fin (n + 1) =>
            MvPolynomial.eval (Fin.append z w) (Fin.lastCases (wVar u) initMap idx)) =
          Fin.snoc (Fin.init z) (w u) := by
        intro u; ext idx
        refine Fin.lastCases ?_ ?_ idx
        · simp [hw_eq u]
        · intro i; simp [initMap, Fin.append_left, Fin.init]
      constructor
      · rintro ⟨hc, hmono, hroots⟩
        have hc' : Fin.init z ∈ C := by simpa only [W_C, Set.mem_preimage, hinit_eq] using hc
        have hmono' : StrictMono w := by
          intro u1 u2 hu
          have := Set.mem_iInter.mp hmono ⟨(u1, u2), hu⟩
          simp only [Set.mem_ofPred, map_sub, hw_eq] at this
          linarith
        have hroots' : ∀ u : Fin r, (Q (Fin.init z)).eval (w u) = 0 := by
          intro u
          have := Set.mem_iInter.mp hroots u
          simp only [Set.mem_preimage, Set.mem_ofPred, hsnoc_eq u, eval_fromUnivar] at this
          exact this
        exact ⟨hc', hmono', hroots'⟩
      · rintro ⟨hc', hmono', hroots'⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa only [W_C, Set.mem_preimage, hinit_eq] using hc'
        · rw [Set.mem_iInter]
          rintro ⟨⟨u1, u2⟩, hu⟩
          simp only [Set.mem_ofPred, map_sub, hw_eq]
          linarith [hmono' hu]
        · rw [Set.mem_iInter]
          intro u
          simp only [Set.mem_preimage, Set.mem_ofPred, hsnoc_eq u, eval_fromUnivar]
          exact hroots' u
    have hWbase_sa : IsSemialgebraic (W_C ∩ (W_mono ∩ W_roots)) :=
      hWC_sa.inter (hWmono_sa.inter hWroots_sa)
    constructor
    · intro j
      have hproj := isSemialgebraic_exists_vec (n := n + 1) r
        (hWbase_sa.inter (isSemialgebraic_eq_zero (tVar - wVar j)))
      convert hproj using 1
      ext z
      simp only [Set.mem_ofPred]
      constructor
      · rintro ⟨hc, htz⟩
        refine ⟨ξ (Fin.init z), (hWbase_iff z (ξ (Fin.init z))).mpr ⟨hc, (hξ _ (hCP hc)).1.1, ?_⟩, ?_⟩
        · intro u
          have : ξ (Fin.init z) u ∈ Set.range (ξ (Fin.init z)) := ⟨u, rfl⟩
          rwa [(hQ_info _ (hCP hc)).2.2.2] at this
        · simp [tVar, wVar, Fin.append_left, Fin.append_right, htz]
      · rintro ⟨w, hbase, heq⟩
        obtain ⟨hc, hmono, hroots⟩ := (hWbase_iff z w).mp hbase
        have hw_ξ := huniq_w (Fin.init z) hc w hmono hroots
        simp only [Set.mem_ofPred, map_sub, tVar, wVar, MvPolynomial.eval_X, Fin.append_left,
          Fin.append_right, sub_eq_zero] at heq
        exact ⟨hc, heq.trans (congrFun hw_ξ j)⟩
    · intro k
      let W_lt : Set (Fin ((n + 1) + r) → ℝ) :=
        (⋂ u : { u : Fin r // u.1 < k.1 }, { v | 0 < MvPolynomial.eval v (tVar - wVar u.1) }) ∩
        (⋂ u : { u : Fin r // k.1 ≤ u.1 }, { v | 0 < MvPolynomial.eval v (wVar u.1 - tVar) })
      have hWlt_sa : IsSemialgebraic W_lt :=
        (isSemialgebraic_iInter_fintype _ (fun _ => isSemialgebraic_pos _)).inter
        (isSemialgebraic_iInter_fintype _ (fun _ => isSemialgebraic_pos _))
      have hproj := isSemialgebraic_exists_vec (n := n + 1) r (hWbase_sa.inter hWlt_sa)
      convert hproj using 1
      ext z
      simp only [Set.mem_ofPred]
      constructor
      · rintro ⟨hc, htz⟩
        refine ⟨ξ (Fin.init z), (hWbase_iff z (ξ (Fin.init z))).mpr ⟨hc, (hξ _ (hCP hc)).1.1, ?_⟩, ?_⟩
        · intro u
          have : ξ (Fin.init z) u ∈ Set.range (ξ (Fin.init z)) := ⟨u, rfl⟩
          rwa [(hQ_info _ (hCP hc)).2.2.2] at this
        · refine ⟨Set.mem_iInter.mpr fun ⟨u, hu⟩ => ?_, Set.mem_iInter.mpr fun ⟨u, hu⟩ => ?_⟩
          · simp only [Set.mem_ofPred, map_sub, tVar, wVar, MvPolynomial.eval_X,
              Fin.append_left, Fin.append_right]
            linarith [htz.1 u hu]
          · simp only [Set.mem_ofPred, map_sub, tVar, wVar, MvPolynomial.eval_X,
              Fin.append_left, Fin.append_right]
            linarith [htz.2 u hu]
      · rintro ⟨w, hbase, hlt1, hlt2⟩
        obtain ⟨hc, hmono, hroots⟩ := (hWbase_iff z w).mp hbase
        have hw_ξ := huniq_w (Fin.init z) hc w hmono hroots
        subst hw_ξ
        refine ⟨hc, fun u hu => ?_, fun u hu => ?_⟩
        · have := Set.mem_iInter.mp hlt1 ⟨u, hu⟩
          simp only [Set.mem_ofPred, map_sub, tVar, wVar, MvPolynomial.eval_X,
            Fin.append_left, Fin.append_right] at this
          linarith
        · have := Set.mem_iInter.mp hlt2 ⟨u, hu⟩
          simp only [Set.mem_ofPred, map_sub, tVar, wVar, MvPolynomial.eval_X,
            Fin.append_left, Fin.append_right] at this
          linarith

/-! ## Module 4: Finite Path-Connected Semialgebraic Decomposition -/

def IsPathConnSet {X : Type*} [TopologicalSpace X] (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, JoinedIn D x y

lemma continuous_snoc_pi {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : X → Fin n → ℝ} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s => Fin.snoc (α := fun _ => ℝ) (f s) (g s)) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ ?_ i
  · have h_eq : (fun s => Fin.snoc (α := fun _ => ℝ) (f s) (g s) (Fin.last n)) = g :=
      funext fun _ => Fin.snoc_last _ _
    rw [h_eq]
    exact hg
  · intro j
    have h_eq : (fun s => Fin.snoc (α := fun _ => ℝ) (f s) (g s) (Fin.castSucc j)) =
        (fun s => f s j) :=
      funext fun _ => Fin.snoc_castSucc _ _ _
    rw [h_eq]
    exact continuous_pi_iff.mp hf j

lemma isPathConnSet_graph {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsPathConnSet C)
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f C) :
    IsPathConnSet { z : Fin (n + 1) → ℝ | Fin.init z ∈ C ∧ z (Fin.last n) = f (Fin.init z) } := by
  rintro z1 ⟨hz1C, hz1eq⟩ z2 ⟨hz2C, hz2eq⟩
  rcases hC (Fin.init z1) hz1C (Fin.init z2) hz2C with ⟨γ, hγ⟩
  have hg_cont : Continuous (fun s : unitInterval => f (γ s)) :=
    hf.comp_continuous γ.continuous hγ
  let β : Path z1 z2 :=
    { toFun := fun s => Fin.snoc (α := fun _ => ℝ) (γ s) (f (γ s))
      continuous_toFun := continuous_snoc_pi γ.continuous hg_cont
      source' := by simp [γ.source, ← hz1eq, Fin.snoc_init_self]
      target' := by simp [γ.target, ← hz2eq, Fin.snoc_init_self] }
  refine ⟨β, fun s => ?_⟩
  change Fin.init (Fin.snoc (α := fun _ => ℝ) (γ s) (f (γ s))) ∈ C ∧
    (Fin.snoc (α := fun _ => ℝ) (γ s) (f (γ s))) (Fin.last n) =
      f (Fin.init (Fin.snoc (α := fun _ => ℝ) (γ s) (f (γ s))))
  simp [Fin.init_snoc, hγ s]

lemma isPathConnSet_band {n r : ℕ} {C : Set (Fin n → ℝ)} (hC : IsPathConnSet C)
    {ξ : (Fin n → ℝ) → Fin r → ℝ} (hξ_mono : ∀ x ∈ C, StrictMono (ξ x))
    (hξ_cont : ∀ j : Fin r, ContinuousOn (fun x => ξ x j) C) (k : Fin (r + 1)) :
    IsPathConnSet { z : Fin (n + 1) → ℝ |
      Fin.init z ∈ C ∧ z (Fin.last n) ∈ intervalCell (ξ (Fin.init z)) k } := by
  rintro z1 ⟨hz1C, hz1iv⟩ z2 ⟨hz2C, hz2iv⟩
  let x1 := Fin.init z1
  let x2 := Fin.init z2
  let t1 := z1 (Fin.last n)
  let t2 := z2 (Fin.last n)
  rcases hC x1 hz1C x2 hz2C with ⟨γ, hγ⟩
  have hconv_pos : ∀ {d1 d2 : ℝ}, 0 < d1 → 0 < d2 → ∀ s : unitInterval,
      0 < (1 - (s : ℝ)) * d1 + (s : ℝ) * d2 := by
    intro d1 d2 hd1 hd2 s
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    rcases eq_or_lt_of_le hs0 with heq | hgt
    · rw [← heq]; ring_nf; exact hd1
    · have : 0 ≤ (1 - (s : ℝ)) * d1 := mul_nonneg (by linarith) hd1.le
      have : 0 < (s : ℝ) * d2 := mul_pos hgt hd2
      linarith
  have hex_g : ∃ g : unitInterval → ℝ,
      Continuous g ∧ g 0 = t1 ∧ g 1 = t2 ∧
      ∀ s : unitInterval, g s ∈ intervalCell (ξ (γ s)) k := by
    rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
    · refine ⟨fun s => (1 - (s : ℝ)) * t1 + (s : ℝ) * t2, ?_, ?_, ?_, ?_⟩
      · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      · change (1 - (0 : ℝ)) * t1 + (0 : ℝ) * t2 = t1; ring
      · change (1 - (1 : ℝ)) * t1 + (1 : ℝ) * t2 = t2; ring
      · intro s
        exact ⟨fun j => Fin.elim0 (hr0 ▸ j), fun j => Fin.elim0 (hr0 ▸ j)⟩
    · by_cases hk0 : k.1 = 0
      · let j0 : Fin r := ⟨0, hr_pos⟩
        let d1 := ξ x1 j0 - t1
        let d2 := ξ x2 j0 - t2
        have hd1 : 0 < d1 := sub_pos.mpr (hz1iv.2 j0 (by omega))
        have hd2 : 0 < d2 := sub_pos.mpr (hz2iv.2 j0 (by omega))
        refine ⟨fun s => ξ (γ s) j0 - ((1 - (s : ℝ)) * d1 + (s : ℝ) * d2), ?_, ?_, ?_, ?_⟩
        · exact ((hξ_cont j0).comp_continuous γ.continuous hγ).sub
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const))
        · change ξ (γ 0) j0 - ((1 - (0 : ℝ)) * d1 + (0 : ℝ) * d2) = t1
          rw [γ.source]; dsimp [d1]; ring
        · change ξ (γ 1) j0 - ((1 - (1 : ℝ)) * d1 + (1 : ℝ) * d2) = t2
          rw [γ.target]; dsimp [d2]; ring
        · intro s
          have hpos := hconv_pos hd1 hd2 s
          refine ⟨fun j hj => by omega, fun j _ => ?_⟩
          have h0_le : ξ (γ s) j0 ≤ ξ (γ s) j :=
            (hξ_mono (γ s) (hγ s)).monotone (Nat.zero_le j.1)
          linarith
      · by_cases hkr : k.1 < r
        · let jL : Fin r := ⟨k.1 - 1, by omega⟩
          let jR : Fin r := ⟨k.1, hkr⟩
          have hjLR : jL < jR := by show k.1 - 1 < k.1; omega
          have hgap1 : 0 < ξ x1 jR - ξ x1 jL := sub_pos.mpr (hξ_mono x1 hz1C hjLR)
          have hgap2 : 0 < ξ x2 jR - ξ x2 jL := sub_pos.mpr (hξ_mono x2 hz2C hjLR)
          let lam1 := (t1 - ξ x1 jL) / (ξ x1 jR - ξ x1 jL)
          let lam2 := (t2 - ξ x2 jL) / (ξ x2 jR - ξ x2 jL)
          have hlam1_0 : 0 < lam1 := div_pos (sub_pos.mpr (hz1iv.1 jL (by show k.1 - 1 < k.1; omega))) hgap1
          have hlam2_0 : 0 < lam2 := div_pos (sub_pos.mpr (hz2iv.1 jL (by show k.1 - 1 < k.1; omega))) hgap2
          have hlam1_1 : 0 < 1 - lam1 := by
            dsimp [lam1]
            rw [one_sub_div hgap1.ne']
            have hnum1 : (ξ x1 jR - ξ x1 jL) - (t1 - ξ x1 jL) = ξ x1 jR - t1 := by ring
            rw [hnum1]
            exact div_pos (sub_pos.mpr (hz1iv.2 jR le_rfl)) hgap1
          have hlam2_1 : 0 < 1 - lam2 := by
            dsimp [lam2]
            rw [one_sub_div hgap2.ne']
            have hnum2 : (ξ x2 jR - ξ x2 jL) - (t2 - ξ x2 jL) = ξ x2 jR - t2 := by ring
            rw [hnum2]
            exact div_pos (sub_pos.mpr (hz2iv.2 jR le_rfl)) hgap2
          let mu (s : unitInterval) : ℝ := (1 - (s : ℝ)) * lam1 + (s : ℝ) * lam2
          have hmu_cont : Continuous mu :=
            ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)
          refine ⟨fun s => (1 - mu s) * ξ (γ s) jL + mu s * ξ (γ s) jR, ?_, ?_, ?_, ?_⟩
          · exact ((continuous_const.sub hmu_cont).mul ((hξ_cont jL).comp_continuous γ.continuous hγ)).add
              (hmu_cont.mul ((hξ_cont jR).comp_continuous γ.continuous hγ))
          · dsimp only
            have hmu0 : mu 0 = lam1 := by
              change (1 - (0 : ℝ)) * lam1 + (0 : ℝ) * lam2 = lam1; ring
            rw [hmu0, γ.source]
            dsimp [lam1]
            field_simp [hgap1.ne']
            ring
          · dsimp only
            have hmu1 : mu 1 = lam2 := by
              change (1 - (1 : ℝ)) * lam1 + (1 : ℝ) * lam2 = lam2; ring
            rw [hmu1, γ.target]
            dsimp [lam2]
            field_simp [hgap2.ne']
            ring
          · intro s
            have hmu_pos : 0 < mu s := hconv_pos hlam1_0 hlam2_0 s
            have h1mu_pos : 0 < 1 - mu s := by
              have heq : 1 - mu s = (1 - (s : ℝ)) * (1 - lam1) + (s : ℝ) * (1 - lam2) := by
                dsimp [mu]; ring
              rw [heq]; exact hconv_pos hlam1_1 hlam2_1 s
            have hgap_s : ξ (γ s) jL < ξ (γ s) jR := hξ_mono (γ s) (hγ s) hjLR
            have hgtL : ξ (γ s) jL < (1 - mu s) * ξ (γ s) jL + mu s * ξ (γ s) jR := by
              nlinarith
            have hltR : (1 - mu s) * ξ (γ s) jL + mu s * ξ (γ s) jR < ξ (γ s) jR := by
              nlinarith
            refine ⟨fun j hj => ?_, fun j hj => ?_⟩
            · have hle : j ≤ jL := by show j.1 ≤ k.1 - 1; omega
              exact lt_of_le_of_lt ((hξ_mono (γ s) (hγ s)).monotone hle) hgtL
            · have hle : jR ≤ j := hj
              exact lt_of_lt_of_le hltR ((hξ_mono (γ s) (hγ s)).monotone hle)
        · let jLast : Fin r := ⟨r - 1, by omega⟩
          let d1 := t1 - ξ x1 jLast
          let d2 := t2 - ξ x2 jLast
          have hd1 : 0 < d1 := sub_pos.mpr (hz1iv.1 jLast (by show r - 1 < k.1; omega))
          have hd2 : 0 < d2 := sub_pos.mpr (hz2iv.1 jLast (by show r - 1 < k.1; omega))
          refine ⟨fun s => ξ (γ s) jLast + ((1 - (s : ℝ)) * d1 + (s : ℝ) * d2), ?_, ?_, ?_, ?_⟩
          · exact ((hξ_cont jLast).comp_continuous γ.continuous hγ).add
              (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                (continuous_subtype_val.mul continuous_const))
          · change ξ (γ 0) jLast + ((1 - (0 : ℝ)) * d1 + (0 : ℝ) * d2) = t1
            rw [γ.source]; dsimp [d1]; ring
          · change ξ (γ 1) jLast + ((1 - (1 : ℝ)) * d1 + (1 : ℝ) * d2) = t2
            rw [γ.target]; dsimp [d2]; ring
          · intro s
            have hpos := hconv_pos hd1 hd2 s
            refine ⟨fun j _ => ?_, fun j hj => by have := j.2; omega⟩
            have hle : j ≤ jLast := by show j.1 ≤ r - 1; omega
            have hmono_le := (hξ_mono (γ s) (hγ s)).monotone hle
            linarith
  rcases hex_g with ⟨g, hg_cont, hg0, hg1, hgiv⟩
  let β : Path z1 z2 :=
    { toFun := fun s => Fin.snoc (α := fun _ => ℝ) (γ s) (g s)
      continuous_toFun := continuous_snoc_pi γ.continuous hg_cont
      source' := by simp [γ.source, hg0, x1, t1, Fin.snoc_init_self]
      target' := by simp [γ.target, hg1, x2, t2, Fin.snoc_init_self] }
  refine ⟨β, fun s => ?_⟩
  change Fin.init (Fin.snoc (α := fun _ => ℝ) (γ s) (g s)) ∈ C ∧
    (Fin.snoc (α := fun _ => ℝ) (γ s) (g s)) (Fin.last n) ∈
      intervalCell (ξ (Fin.init (Fin.snoc (α := fun _ => ℝ) (γ s) (g s)))) k
  simp [Fin.init_snoc, hγ s, hgiv s]

theorem semialgebraic_pathConnected_decomp :
    ∀ (n : ℕ) {S : Set (Fin n → ℝ)}, IsSemialgebraic S →
      ∃ cells : List (Set (Fin n → ℝ)),
        S = (⋃ D ∈ cells, D) ∧
        ∀ D ∈ cells, IsSemialgebraic D ∧ IsPathConnSet D
  | 0, S, _ => by
    have huniq0 : ∀ x y : Fin 0 → ℝ, x = y := fun x y => funext fun i => i.elim0
    by_cases hmem : (Fin.elim0 : Fin 0 → ℝ) ∈ S
    · refine ⟨[Set.univ], ?_, ?_⟩
      · ext x
        simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_univ, iff_true]
        rwa [huniq0 x Fin.elim0]
      · intro D hD
        rcases List.mem_singleton.mp hD with rfl
        refine ⟨isSemialgebraic_univ, fun x hx y _ => ?_⟩
        rw [huniq0 y x]
        exact JoinedIn.refl hx
    · refine ⟨[], ?_, fun _ h => (List.not_mem_nil h).elim⟩
      ext x
      simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false,
        iff_false]
      intro hx
      rw [huniq0 x Fin.elim0] at hx
      exact hmem hx
  | n + 1, S, hS => by
    classical
    -- Suffices to decompose one basic semialgebraic set `{ z | evalBasic b z }`
    have hbasic_decomp : ∀ b : BasicCond (n + 1),
        ∃ cells : List (Set (Fin (n + 1) → ℝ)),
          { z | evalBasic b z } = (⋃ D ∈ cells, D) ∧
          ∀ D ∈ cells, IsSemialgebraic D ∧ IsPathConnSet D := by
      intro b
      let s1 := b.1.length
      let s2 := b.2.length
      let ps0 : Fin (s1 + s2) → Polynomial (MvPolynomial (Fin n) ℝ) :=
        Fin.append (fun i => toUnivar (b.1.get i)) (fun i => toUnivar (b.2.get i))
      let dlist := derivCloseList ps0
      let s := dlist.length
      let ps : Fin s → Polynomial (MvPolynomial (Fin n) ℝ) := fun i => dlist.get i
      obtain ⟨⟨idx, hidx⟩, hderiv_closed⟩ := derivCloseList_props ps0
      let Ddeg : ℕ := Finset.univ.sup (fun i : Fin s => polySize (ps i))
      obtain ⟨pieces, hcov, hval⟩ := hormander_partition Ddeg ps
        (fun i => le_trans (Finset.le_sup (f := fun j => polySize (ps j)) (Finset.mem_univ i))
          (Nat.le_succ Ddeg))
      let satVec (v : Fin (s1 + s2) → Sign3) : Prop :=
        (∀ i : Fin s1, v (Fin.castAdd s2 i) = .zero) ∧
        (∀ i : Fin s2, v (Fin.natAdd s1 i) = .pos)
      have hidx' : ∀ u : Fin (s1 + s2), ps (idx u) = ps0 u := hidx
      have heq_basic : ∀ (x : Fin n → ℝ) (t : ℝ),
          evalBasic b (Fin.snoc x t) ↔
            satVec (fun u => signOf (((ps (idx u)).map (MvPolynomial.eval x)).eval t)) := by
        intro x t
        simp only [evalBasic, satVec, hidx']
        apply and_congr
        · constructor
          · intro h1 i
            simp only [ps0, Fin.append_left, eval_map_toUnivar, signOf_eq_zero]
            exact h1 _ (List.get_mem b.1 i)
          · intro h1 p hp
            rcases List.mem_iff_get.mp hp with ⟨i, rfl⟩
            have := h1 i
            simpa only [ps0, Fin.append_left, eval_map_toUnivar, signOf_eq_zero] using this
        · constructor
          · intro h2 i
            simp only [ps0, Fin.append_right, eval_map_toUnivar, signOf_pos]
            exact h2 _ (List.get_mem b.2 i)
          · intro h2 q hq
            rcases List.mem_iff_get.mp hq with ⟨i, rfl⟩
            have := h2 i
            simpa only [ps0, Fin.append_right, eval_map_toUnivar, signOf_pos] using this
      -- For each piece `P ∈ pieces`, build path-connected lifted cells
      have hpiece_cells : ∀ P : HormanderPiece n s, ValidHormanderPiece ps P →
          ∃ pcells : List (Set (Fin (n + 1) → ℝ)),
            { z : Fin (n + 1) → ℝ | Fin.init z ∈ P.set ∧ evalBasic b z } = (⋃ D ∈ pcells, D) ∧
            ∀ D ∈ pcells, IsSemialgebraic D ∧ IsPathConnSet D := by
        intro P hP
        let ξ (x : Fin n → ℝ) : Fin P.tab.r → ℝ :=
          if hx : x ∈ P.set then Classical.choose (hP.2.2 x hx) else fun _ => 0
        have hξ : ∀ x ∈ P.set,
            RealizesTableau (fun i => (ps i).map (MvPolynomial.eval x)) P.tab (ξ x) := by
          intro x hx
          dsimp only [ξ]
          rw [dif_pos hx]
          exact Classical.choose_spec (hP.2.2 x hx)
        obtain ⟨hξ_cont, hcells_sa⟩ :=
          hormander_piece_roots_continuous_and_cells_sa hderiv_closed hP ξ hξ
        obtain ⟨baseCells, hP_eq, hbase_props⟩ := semialgebraic_pathConnected_decomp n hP.1
        let goodPts : List (Fin P.tab.r) :=
          (List.finRange P.tab.r).filter (fun j => decide (satVec (fun u => P.tab.ptSign j (idx u))))
        let goodIvs : List (Fin (P.tab.r + 1)) :=
          (List.finRange (P.tab.r + 1)).filter (fun k => decide (satVec (fun u => P.tab.ivSign k (idx u))))
        let mkGraph (C : Set (Fin n → ℝ)) (j : Fin P.tab.r) : Set (Fin (n + 1) → ℝ) :=
          { z | Fin.init z ∈ C ∧ z (Fin.last n) = ξ (Fin.init z) j }
        let mkBand (C : Set (Fin n → ℝ)) (k : Fin (P.tab.r + 1)) : Set (Fin (n + 1) → ℝ) :=
          { z | Fin.init z ∈ C ∧ z (Fin.last n) ∈ intervalCell (ξ (Fin.init z)) k }
        let pcells : List (Set (Fin (n + 1) → ℝ)) :=
          baseCells.flatMap (fun C => (goodPts.map (mkGraph C)) ++ (goodIvs.map (mkBand C)))
        refine ⟨pcells, ?_, ?_⟩
        · ext z
          simp only [Set.mem_ofPred, Set.mem_iUnion, exists_prop, pcells, List.mem_flatMap,
            List.mem_append, List.mem_map]
          constructor
          · rintro ⟨hzP, hbz⟩
            have hzP' : Fin.init z ∈ ⋃ C ∈ baseCells, C := hP_eq ▸ hzP
            simp only [Set.mem_iUnion, exists_prop] at hzP'
            rcases hzP' with ⟨C, hC_mem, hzC⟩
            have hsnoc : Fin.snoc (Fin.init z) (z (Fin.last n)) = z := Fin.snoc_init_self z
            have hsat_z : satVec (fun u =>
                signOf (((ps (idx u)).map (MvPolynomial.eval (Fin.init z))).eval (z (Fin.last n)))) :=
              (heq_basic (Fin.init z) (z (Fin.last n))).mp (by rwa [hsnoc])
            have hξz := hξ (Fin.init z) hzP
            rcases mem_range_or_intervalCell hξz.1.1 (z (Fin.last n)) with ⟨j, hj_eq⟩ | ⟨k, hk_mem⟩
            · have hsat_j : satVec (fun u => P.tab.ptSign j (idx u)) := by
                have hfn : (fun u => P.tab.ptSign j (idx u)) =
                    (fun u => signOf (((ps (idx u)).map (MvPolynomial.eval (Fin.init z))).eval (z (Fin.last n)))) := by
                  ext u; rw [hj_eq]; exact (hξz.1.2.1 j (idx u)).symm
                rwa [hfn]
              have hj_good : j ∈ goodPts :=
                List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hsat_j⟩
              exact ⟨mkGraph C j, ⟨C, hC_mem, Or.inl ⟨j, hj_good, rfl⟩⟩, ⟨hzC, hj_eq⟩⟩
            · have hsat_k : satVec (fun u => P.tab.ivSign k (idx u)) := by
                have hfn : (fun u => P.tab.ivSign k (idx u)) =
                    (fun u => signOf (((ps (idx u)).map (MvPolynomial.eval (Fin.init z))).eval (z (Fin.last n)))) := by
                  ext u; exact (hξz.1.2.2 k (z (Fin.last n)) hk_mem (idx u)).symm
                rwa [hfn]
              have hk_good : k ∈ goodIvs :=
                List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hsat_k⟩
              exact ⟨mkBand C k, ⟨C, hC_mem, Or.inr ⟨k, hk_good, rfl⟩⟩, ⟨hzC, hk_mem⟩⟩
          · rintro ⟨D, ⟨C, hC_mem, hD_case⟩, hzD⟩
            have hCP : C ⊆ P.set := by
              intro x hx
              rw [hP_eq]
              exact Set.mem_biUnion hC_mem hx
            have hsnoc : Fin.snoc (Fin.init z) (z (Fin.last n)) = z := Fin.snoc_init_self z
            rcases hD_case with ⟨j, hj_good, rfl⟩ | ⟨k, hk_good, rfl⟩
            · have hzP : Fin.init z ∈ P.set := hCP hzD.1
              have hξz := hξ (Fin.init z) hzP
              have hsat_j : satVec (fun u => P.tab.ptSign j (idx u)) :=
                of_decide_eq_true (List.mem_filter.mp hj_good).2
              refine ⟨hzP, ?_⟩
              rw [← hsnoc, heq_basic]
              have hfn : (fun u => signOf (((ps (idx u)).map (MvPolynomial.eval (Fin.init z))).eval (z (Fin.last n)))) =
                  (fun u => P.tab.ptSign j (idx u)) := by
                ext u; rw [hzD.2]; exact hξz.1.2.1 j (idx u)
              rwa [hfn]
            · have hzP : Fin.init z ∈ P.set := hCP hzD.1
              have hξz := hξ (Fin.init z) hzP
              have hsat_k : satVec (fun u => P.tab.ivSign k (idx u)) :=
                of_decide_eq_true (List.mem_filter.mp hk_good).2
              refine ⟨hzP, ?_⟩
              rw [← hsnoc, heq_basic]
              have hfn : (fun u => signOf (((ps (idx u)).map (MvPolynomial.eval (Fin.init z))).eval (z (Fin.last n)))) =
                  (fun u => P.tab.ivSign k (idx u)) := by
                ext u; exact hξz.1.2.2 k (z (Fin.last n)) hzD.2 (idx u)
              rwa [hfn]
        · intro D hD
          simp only [pcells, List.mem_flatMap, List.mem_append, List.mem_map] at hD
          rcases hD with ⟨C, hC_mem, hD_case⟩
          obtain ⟨hC_sa, hC_pc⟩ := hbase_props C hC_mem
          have hCP : C ⊆ P.set := by
            intro x hx; rw [hP_eq]; exact Set.mem_biUnion hC_mem hx
          obtain ⟨hG_sa, hB_sa⟩ := hcells_sa C hC_sa hCP
          rcases hD_case with ⟨j, _, rfl⟩ | ⟨k, _, rfl⟩
          · exact ⟨hG_sa j, isPathConnSet_graph hC_pc ((hξ_cont j).mono hCP)⟩
          · exact ⟨hB_sa k, isPathConnSet_band hC_pc (fun x hx => (hξ x (hCP hx)).1.1)
              (fun j => (hξ_cont j).mono hCP) k⟩
      choose fCells hf_eq hf_props using fun (P : { P : HormanderPiece n s // P ∈ pieces }) =>
        hpiece_cells P.1 (hval P.1 P.2)
      let allP : List { P : HormanderPiece n s // P ∈ pieces } := pieces.attach
      refine ⟨allP.flatMap fCells, ?_, ?_⟩
      · ext z
        simp only [Set.mem_ofPred, Set.mem_iUnion, exists_prop, List.mem_flatMap]
        constructor
        · intro hbz
          obtain ⟨P, hP_mem, hzP⟩ := hcov (Fin.init z)
          have hz_in : z ∈ ⋃ D ∈ fCells ⟨P, hP_mem⟩, D := by
            rw [← hf_eq ⟨P, hP_mem⟩]; exact ⟨hzP, hbz⟩
          simp only [Set.mem_iUnion, exists_prop] at hz_in
          rcases hz_in with ⟨D, hD_mem, hzD⟩
          exact ⟨D, ⟨⟨P, hP_mem⟩, List.mem_attach _ _, hD_mem⟩, hzD⟩
        · rintro ⟨D, ⟨P_sub, _, hD_mem⟩, hzD⟩
          have hz_in : z ∈ ⋃ D' ∈ fCells P_sub, D' := Set.mem_biUnion hD_mem hzD
          rw [← hf_eq P_sub] at hz_in
          exact hz_in.2
      · intro D hD
        rw [List.mem_flatMap] at hD
        rcases hD with ⟨P_sub, _, hD_mem⟩
        exact hf_props P_sub D hD_mem
    rcases hS with ⟨L, rfl⟩
    choose bCells hb_eq hb_props using hbasic_decomp
    refine ⟨L.flatMap bCells, ?_, ?_⟩
    · ext z
      simp only [Set.mem_ofPred, evalDNF, Set.mem_iUnion, exists_prop, List.mem_flatMap]
      constructor
      · rintro ⟨b, hb_mem, hbz⟩
        have hz_in : z ∈ ⋃ D ∈ bCells b, D := by rw [← hb_eq b]; exact hbz
        simp only [Set.mem_iUnion, exists_prop] at hz_in
        rcases hz_in with ⟨D, hD_mem, hzD⟩
        exact ⟨D, ⟨b, hb_mem, hD_mem⟩, hzD⟩
      · rintro ⟨D, ⟨b, hb_mem, hD_mem⟩, hzD⟩
        have hz_in : z ∈ ⋃ D' ∈ bCells b, D' := Set.mem_biUnion hD_mem hzD
        rw [← hb_eq b] at hz_in
        exact ⟨b, hb_mem, hz_in⟩
    · intro D hD
      rw [List.mem_flatMap] at hD
      rcases hD with ⟨b, _, hD_mem⟩
      exact hb_props b D hD_mem

/-! ## Module 5: Sphere-Parameterized Continuous Curve Selection -/

lemma semialgebraic_select_1d {E : Set (Fin 2 → ℝ)} (hE : IsSemialgebraic E)
    {r0 : ℝ} (hr0 : 0 < r0)
    (hfib : ∀ r ∈ Set.Ioo 0 r0, ∃ t : ℝ, Fin.snoc (fun _ : Fin 1 => r) t ∈ E) :
    ∃ (r1 : ℝ), 0 < r1 ∧ r1 ≤ r0 ∧
      ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ioo 0 r1) ∧
        IsSemialgebraic { z : Fin 2 → ℝ | z 0 ∈ Set.Ioo 0 r1 ∧ z 1 = f (z 0) } ∧
        ∀ r ∈ Set.Ioo 0 r1, Fin.snoc (fun _ : Fin 1 => r) (f r) ∈ E := by
  classical
  rcases hE with ⟨L, rfl⟩
  let plist : List (MvPolynomial (Fin 2) ℝ) := L.flatMap (fun b => b.1 ++ b.2)
  let ps0 : Fin plist.length → Polynomial (MvPolynomial (Fin 1) ℝ) :=
    fun i => toUnivar (plist.get i)
  let dlist := derivCloseList ps0
  let s := dlist.length
  let ps : Fin s → Polynomial (MvPolynomial (Fin 1) ℝ) := fun i => dlist.get i
  obtain ⟨⟨idx, hidx⟩, hderiv_closed⟩ := derivCloseList_props ps0
  let Ddeg : ℕ := Finset.univ.sup (fun i : Fin s => polySize (ps i))
  obtain ⟨pieces, hcov, hval⟩ := hormander_partition Ddeg ps
    (fun i => le_trans (Finset.le_sup (f := fun j => polySize (ps j)) (Finset.mem_univ i))
      (Nat.le_succ Ddeg))
  -- Find a piece `P ∈ pieces` containing `(0, r1)`
  have hex_piece : ∃ P ∈ pieces, ∃ r1 : ℝ, 0 < r1 ∧ r1 ≤ r0 ∧
      ∀ r ∈ Set.Ioo 0 r1, (fun _ : Fin 1 => r) ∈ P.set := by
    have hgerms : ∀ P : { P : HormanderPiece 1 s // P ∈ pieces },
        ∃ δ : ℝ, 0 < δ ∧
          ((∀ t ∈ Set.Ioo 0 δ, (fun _ : Fin 1 => t) ∈ P.1.set) ∨
           (∀ t ∈ Set.Ioo 0 δ, (fun _ : Fin 1 => t) ∉ P.1.set)) :=
      fun P => (hval P.1 P.2).1.eventually_Ioo_mem_or_not_mem
    choose fδ hfδ_pos hfδ_cases using hgerms
    by_contra hnone
    push Not at hnone
    have hall_disj : ∀ P : { P : HormanderPiece 1 s // P ∈ pieces },
        ∀ t ∈ Set.Ioo 0 (min r0 (fδ P)), (fun _ : Fin 1 => t) ∉ P.1.set := by
      intro P
      rcases hfδ_cases P with hall_in | hall_out
      · exfalso
        rcases hnone P.1 P.2 (min r0 (fδ P)) (lt_min hr0 (hfδ_pos P)) (min_le_left _ _) with ⟨r, hr, hnot⟩
        exact hnot (hall_in r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩)
      · exact fun t ht => hall_out t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
    have hex_min : ∀ Lsub : List { P : HormanderPiece 1 s // P ∈ pieces },
        ∃ δ : ℝ, 0 < δ ∧ ∀ P ∈ Lsub, δ ≤ min r0 (fδ P) := by
      intro Lsub
      induction Lsub with
      | nil => exact ⟨r0, hr0, fun _ h => (List.not_mem_nil h).elim⟩
      | cons P tl ih =>
        rcases ih with ⟨δ_tl, hδ_tl, hle_tl⟩
        refine ⟨min (min r0 (fδ P)) δ_tl, lt_min (lt_min hr0 (hfδ_pos P)) hδ_tl, ?_⟩
        intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hle_tl Q hQ)
    obtain ⟨δ_all, hδ_all, hle_all⟩ := hex_min pieces.attach
    let t0 := δ_all / 2
    have ht0 : t0 ∈ Set.Ioo 0 δ_all := ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith⟩
    obtain ⟨P, hP_mem, ht0_P⟩ := hcov (fun _ : Fin 1 => t0)
    have hleP := hle_all ⟨P, hP_mem⟩ (List.mem_attach _ _)
    exact hall_disj ⟨P, hP_mem⟩ t0 ⟨ht0.1, lt_of_lt_of_le ht0.2 hleP⟩ ht0_P
  rcases hex_piece with ⟨P, hP_mem, r1, hr1_pos, hr1_le, hP_Ioo⟩
  have hP := hval P hP_mem
  let ξ (x : Fin 1 → ℝ) : Fin P.tab.r → ℝ :=
    if hx : x ∈ P.set then Classical.choose (hP.2.2 x hx) else fun _ => 0
  have hξ : ∀ x ∈ P.set,
      RealizesTableau (fun i => (ps i).map (MvPolynomial.eval x)) P.tab (ξ x) := by
    intro x hx; dsimp only [ξ]; rw [dif_pos hx]; exact Classical.choose_spec (hP.2.2 x hx)
  obtain ⟨hξ_cont, hcells_sa⟩ :=
    hormander_piece_roots_continuous_and_cells_sa hderiv_closed hP ξ hξ
  let C : Set (Fin 1 → ℝ) :=
    { x | 0 < MvPolynomial.eval x (MvPolynomial.X 0) } ∩
    { x | 0 < MvPolynomial.eval x (MvPolynomial.C r1 - MvPolynomial.X 0) }
  have hC_sa : IsSemialgebraic C := (isSemialgebraic_pos _).inter (isSemialgebraic_pos _)
  have hC_eq : ∀ x : Fin 1 → ℝ, x ∈ C ↔ x 0 ∈ Set.Ioo 0 r1 := by
    intro x; simp [C, Set.Ioo, sub_pos]
  have hCP : C ⊆ P.set := by
    intro x hx
    have hx_eq : x = (fun _ : Fin 1 => x 0) := by ext i; fin_cases i; rfl
    rw [hx_eq]
    exact hP_Ioo (x 0) ((hC_eq x).mp hx)
  obtain ⟨hG_sa, _⟩ := hcells_sa C hC_sa hCP
  have hidx' : ∀ u : Fin plist.length, ps (idx u) = ps0 u := hidx
  -- Truth of `evalDNF L (Fin.snoc x t)` depends only on the sign vector of `ps`
  have heq_dnf : ∀ (x1 x2 : Fin 1 → ℝ) (t1 t2 : ℝ),
      (∀ i : Fin s,
        signOf (((ps i).map (MvPolynomial.eval x1)).eval t1) =
        signOf (((ps i).map (MvPolynomial.eval x2)).eval t2)) →
      (evalDNF L (Fin.snoc x1 t1) ↔ evalDNF L (Fin.snoc x2 t2)) := by
    intro x1 x2 t1 t2 hsigns
    simp only [evalDNF, evalBasic]
    refine exists_congr fun b => and_congr_right fun hb => and_congr ?_ ?_
    · refine forall_congr' fun p => imp_congr_right fun hp => ?_
      have hp_mem : p ∈ plist := by
        rw [List.mem_flatMap]; exact ⟨b, hb, List.mem_append_left _ hp⟩
      rcases List.mem_iff_get.mp hp_mem with ⟨u, rfl⟩
      have hs_eq := hsigns (idx u)
      simp only [hidx', ps0, eval_map_toUnivar] at hs_eq
      rw [← signOf_eq_zero, ← signOf_eq_zero, hs_eq]
    · refine forall_congr' fun q => imp_congr_right fun hq => ?_
      have hq_mem : q ∈ plist := by
        rw [List.mem_flatMap]; exact ⟨b, hb, List.mem_append_right _ hq⟩
      rcases List.mem_iff_get.mp hq_mem with ⟨u, rfl⟩
      have hs_eq := hsigns (idx u)
      simp only [hidx', ps0, eval_map_toUnivar] at hs_eq
      rw [← signOf_pos, ← signOf_pos, hs_eq]
  have hconst_vec_cont : Continuous (fun r : ℝ => (fun _ : Fin 1 => r)) :=
    continuous_pi fun _ => continuous_id
  have hξ_1d_cont : ∀ j : Fin P.tab.r,
      ContinuousOn (fun r : ℝ => ξ (fun _ : Fin 1 => r) j) (Set.Ioo 0 r1) := by
    intro j
    exact (hξ_cont j).comp hconst_vec_cont.continuousOn (fun r hr => hP_Ioo r hr)
  have hinit_z : ∀ z : Fin 2 → ℝ, Fin.init z = (fun _ : Fin 1 => z 0) := by
    intro z; ext i; fin_cases i; rfl
  -- Test at `rmid = r1 / 2`
  let rmid := r1 / 2
  have hrmid : rmid ∈ Set.Ioo 0 r1 := ⟨by dsimp [rmid]; linarith, by dsimp [rmid]; linarith⟩
  obtain ⟨tmid, htmid⟩ := hfib rmid ⟨hrmid.1, lt_of_lt_of_le hrmid.2 hr1_le⟩
  have hξ_mid := hξ (fun _ => rmid) (hP_Ioo rmid hrmid)
  rcases mem_range_or_intervalCell hξ_mid.1.1 tmid with ⟨j, rfl⟩ | ⟨k, hk_mid⟩
  · -- Case A: select root graph `j`
    refine ⟨r1, hr1_pos, hr1_le, fun r => ξ (fun _ => r) j, hξ_1d_cont j, ?_, ?_⟩
    · convert hG_sa j using 1
      ext z
      simp only [Set.mem_ofPred, hinit_z z, hC_eq, Fin.last]
      rfl
    · intro r hr
      have hξ_r := hξ (fun _ => r) (hP_Ioo r hr)
      exact (heq_dnf (fun _ => rmid) (fun _ => r) _ _
        (fun i => (hξ_mid.1.2.1 j i).trans (hξ_r.1.2.1 j i).symm)).mp htmid
  · -- Case B: select a continuous section inside `intervalCell _ k`
    have hall_iv : ∀ r ∈ Set.Ioo 0 r1, ∀ t ∈ intervalCell (ξ (fun _ => r)) k,
        evalDNF L (Fin.snoc (fun _ : Fin 1 => r) t) := by
      intro r hr t ht
      have hξ_r := hξ (fun _ => r) (hP_Ioo r hr)
      exact (heq_dnf (fun _ => rmid) (fun _ => r) tmid t
        (fun i => (hξ_mid.1.2.2 k tmid hk_mid i).trans (hξ_r.1.2.2 k t ht i).symm)).mp htmid
    rcases Nat.eq_zero_or_pos P.tab.r with hr_zero | hr_pos
    · refine ⟨r1, hr1_pos, hr1_le, fun _ => 0, continuousOn_const, ?_, ?_⟩
      · have hset : { z : Fin 2 → ℝ | z 0 ∈ Set.Ioo 0 r1 ∧ z 1 = 0 } =
            ((fun z : Fin 2 → ℝ => fun i : Fin 1 => MvPolynomial.eval z (MvPolynomial.X 0)) ⁻¹' C) ∩
            { z : Fin 2 → ℝ | MvPolynomial.eval z (MvPolynomial.X 1) = 0 } := by
          ext z; simp [hC_eq]
        rw [hset]
        exact (hC_sa.preimage_poly _).inter (isSemialgebraic_eq_zero _)
      · intro r hr
        exact hall_iv r hr 0 ⟨fun j => Fin.elim0 (hr_zero ▸ j), fun j => Fin.elim0 (hr_zero ▸ j)⟩
    · by_cases hk0 : k.1 = 0
      · let j0 : Fin P.tab.r := ⟨0, hr_pos⟩
        refine ⟨r1, hr1_pos, hr1_le, fun r => ξ (fun _ => r) j0 - 1,
          (hξ_1d_cont j0).sub continuousOn_const, ?_, ?_⟩
        · let Φ : Fin 2 → MvPolynomial (Fin 2) ℝ :=
            fun i => if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 + MvPolynomial.C 1
          convert (hG_sa j0).preimage_poly Φ using 1
          ext z
          have hinit_Φ : Fin.init (fun i : Fin 2 => MvPolynomial.eval z (Φ i)) = (fun _ : Fin 1 => z 0) := by
            ext i; fin_cases i; simp [Fin.init, Φ]
          simp only [Set.mem_ofPred, Set.mem_preimage, hinit_Φ, hC_eq, Φ]
          have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
          rw [h1]
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, map_add, MvPolynomial.eval_X,
            MvPolynomial.eval_C]
          exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
        · intro r hr
          have hξ_r := hξ (fun _ => r) (hP_Ioo r hr)
          refine hall_iv r hr _ ⟨fun j hj => by omega, fun j _ => ?_⟩
          have hle : ξ (fun _ => r) j0 ≤ ξ (fun _ => r) j :=
            hξ_r.1.1.monotone (show j0 ≤ j from Nat.zero_le j.1)
          linarith
      · by_cases hkr : k.1 < P.tab.r
        · let jL : Fin P.tab.r := ⟨k.1 - 1, by omega⟩
          let jR : Fin P.tab.r := ⟨k.1, hkr⟩
          refine ⟨r1, hr1_pos, hr1_le,
            fun r => (ξ (fun _ => r) jL + ξ (fun _ => r) jR) / 2,
            ((hξ_1d_cont jL).add (hξ_1d_cont jR)).div_const 2, ?_, ?_⟩
          · -- Graph of `(ξ jL + ξ jR) / 2` is `{ z | ∃ u, (z 0, u) ∈ G_{jL} ∧ (z 0, 2 * z 1 - u) ∈ G_{jR} }`
            let ΦL : Fin 2 → MvPolynomial (Fin 3) ℝ :=
              fun i => if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 2
            let ΦR : Fin 2 → MvPolynomial (Fin 3) ℝ :=
              fun i => if i = 0 then MvPolynomial.X 0 else
                MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.X 2
            have hW3 : IsSemialgebraic
                (((fun v i => MvPolynomial.eval v (ΦL i)) ⁻¹'
                  { z : Fin 2 → ℝ | Fin.init z ∈ C ∧ z (Fin.last 1) = ξ (Fin.init z) jL }) ∩
                 ((fun v i => MvPolynomial.eval v (ΦR i)) ⁻¹'
                  { z : Fin 2 → ℝ | Fin.init z ∈ C ∧ z (Fin.last 1) = ξ (Fin.init z) jR })) :=
              ((hG_sa jL).preimage_poly ΦL).inter ((hG_sa jR).preimage_poly ΦR)
            convert hW3.proj_snoc using 1
            ext z
            have hinitL : ∀ u : ℝ,
                Fin.init (fun i : Fin 2 => MvPolynomial.eval (Fin.snoc z u) (ΦL i)) =
                  (fun _ : Fin 1 => z 0) := by
              intro u; ext i; fin_cases i
              change MvPolynomial.eval (Fin.snoc z u) (ΦL 0) = z 0
              simp [ΦL]
            have hinitR : ∀ u : ℝ,
                Fin.init (fun i : Fin 2 => MvPolynomial.eval (Fin.snoc z u) (ΦR i)) =
                  (fun _ : Fin 1 => z 0) := by
              intro u; ext i; fin_cases i
              change MvPolynomial.eval (Fin.snoc z u) (ΦR 0) = z 0
              simp [ΦR]
            have hlastL : ∀ u : ℝ, MvPolynomial.eval (Fin.snoc z u) (ΦL (Fin.last 1)) = u := by
              intro u
              have h1 : (Fin.last 1 : Fin 2) ≠ 0 := by decide
              simp only [ΦL, if_neg h1, MvPolynomial.eval_X]
              change Fin.snoc (α := fun _ => ℝ) z u (Fin.last 2) = u
              rw [Fin.snoc_last]
            have hlastR : ∀ u : ℝ, MvPolynomial.eval (Fin.snoc z u) (ΦR (Fin.last 1)) = 2 * z 1 - u := by
              intro u
              have h1 : (Fin.last 1 : Fin 2) ≠ 0 := by decide
              simp only [ΦR, if_neg h1, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
              have hsn1 : Fin.snoc (α := fun _ => ℝ) z u (1 : Fin 3) = z 1 := by
                change Fin.snoc (α := fun _ => ℝ) z u (Fin.castSucc (1 : Fin 2)) = z 1
                rw [Fin.snoc_castSucc]
              have hsn2 : Fin.snoc (α := fun _ => ℝ) z u (2 : Fin 3) = u := by
                change Fin.snoc (α := fun _ => ℝ) z u (Fin.last 2) = u
                rw [Fin.snoc_last]
              rw [hsn1, hsn2]
            simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage,
              hinitL, hinitR, hC_eq, hlastL, hlastR]
            constructor
            · rintro ⟨hz0, hz1⟩
              refine ⟨ξ (fun _ => z 0) jL, ⟨hz0, rfl⟩, ⟨hz0, ?_⟩⟩
              linarith
            · rintro ⟨u, ⟨hz0, rfl⟩, ⟨_, h2z⟩⟩
              exact ⟨hz0, by linarith⟩
          · intro r hr
            have hξ_r := hξ (fun _ => r) (hP_Ioo r hr)
            have hltLR : ξ (fun _ => r) jL < ξ (fun _ => r) jR :=
              hξ_r.1.1 (by show k.1 - 1 < k.1; omega)
            refine hall_iv r hr _ ⟨fun j hj => ?_, fun j hj => ?_⟩
            · have hle : ξ (fun _ => r) j ≤ ξ (fun _ => r) jL :=
                hξ_r.1.1.monotone (show j ≤ jL by change j.1 ≤ k.1 - 1; omega)
              linarith
            · have hle : ξ (fun _ => r) jR ≤ ξ (fun _ => r) j :=
                hξ_r.1.1.monotone (show jR ≤ j from hj)
              linarith
        · let jLast : Fin P.tab.r := ⟨P.tab.r - 1, by omega⟩
          refine ⟨r1, hr1_pos, hr1_le, fun r => ξ (fun _ => r) jLast + 1,
            (hξ_1d_cont jLast).add continuousOn_const, ?_, ?_⟩
          · let Φ : Fin 2 → MvPolynomial (Fin 2) ℝ :=
              fun i => if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 - MvPolynomial.C 1
            convert (hG_sa jLast).preimage_poly Φ using 1
            ext z
            have hinit_Φ : Fin.init (fun i : Fin 2 => MvPolynomial.eval z (Φ i)) = (fun _ : Fin 1 => z 0) := by
              ext i; fin_cases i; simp [Fin.init, Φ]
            simp only [Set.mem_ofPred, Set.mem_preimage, hinit_Φ, hC_eq, Φ]
            have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
            rw [h1]
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, map_sub, MvPolynomial.eval_X,
              MvPolynomial.eval_C]
            exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
          · intro r hr
            have hξ_r := hξ (fun _ => r) (hP_Ioo r hr)
            refine hall_iv r hr _ ⟨fun j _ => ?_, fun j hj => by have := j.2; omega⟩
            have hle : ξ (fun _ => r) j ≤ ξ (fun _ => r) jLast :=
              hξ_r.1.1.monotone (show j ≤ jLast by change j.1 ≤ P.tab.r - 1; omega)
            linarith

theorem semialgebraic_curve_selection {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsSemialgebraic D) {x0 : Fin n → ℝ} (hx0 : x0 ∈ closure D) :
    ∃ γ : ℝ → (Fin n → ℝ),
      ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = x0 ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, γ s ∈ D := by
  classical
  by_cases hx0_mem : x0 ∈ D
  · exact ⟨fun _ => x0, continuousOn_const, rfl, fun _ _ => hx0_mem⟩
  · -- Sphere relation `W_sphere ⊆ Fin (1 + n) → ℝ`
    let rPoly : MvPolynomial (Fin (1 + n)) ℝ := MvPolynomial.X 0
    let zPoly (i : Fin n) : MvPolynomial (Fin (1 + n)) ℝ := MvPolynomial.X (Fin.natAdd 1 i)
    let sqDistPoly : MvPolynomial (Fin (1 + n)) ℝ :=
      (∑ i : Fin n, (zPoly i - MvPolynomial.C (x0 i)) ^ 2) - rPoly ^ 2
    let W_sphere : Set (Fin (1 + n) → ℝ) :=
      { v | 0 < MvPolynomial.eval v rPoly } ∩
      (((fun v (i : Fin n) => MvPolynomial.eval v (zPoly i)) ⁻¹' D) ∩
       { v | MvPolynomial.eval v sqDistPoly = 0 })
    have hWsph_sa : IsSemialgebraic W_sphere :=
      (isSemialgebraic_pos _).inter ((hD.preimage_poly _).inter (isSemialgebraic_eq_zero _))
    have hrPoly_ev : ∀ (r : ℝ) (z : Fin n → ℝ),
        MvPolynomial.eval (Fin.append (fun _ : Fin 1 => r) z) rPoly = r := by
      intro r z
      simp only [rPoly, MvPolynomial.eval_X]
      have h0 : (0 : Fin (1 + n)) = Fin.castAdd n 0 := rfl
      rw [h0, Fin.append_left]
    have hWsph_iff : ∀ (r : ℝ) (z : Fin n → ℝ),
        Fin.append (fun _ : Fin 1 => r) z ∈ W_sphere ↔
          0 < r ∧ z ∈ D ∧ ∑ i : Fin n, (z i - x0 i) ^ 2 = r ^ 2 := by
      intro r z
      have hz_ev : ∀ i : Fin n, MvPolynomial.eval (Fin.append (fun _ : Fin 1 => r) z) (zPoly i) = z i := by
        intro i; simp [zPoly, Fin.append_right]
      simp only [W_sphere, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_preimage, sqDistPoly,
        map_sub, map_sum, map_pow, MvPolynomial.eval_C, hrPoly_ev r z, hz_ev, sub_eq_zero]
    -- Projection of `W_sphere` onto `r > 0` contains `(0, r_init)`
    let R_set : Set (Fin 1 → ℝ) :=
      { r_vec | ∃ z : Fin n → ℝ, Fin.append r_vec z ∈ W_sphere }
    have hR_sa : IsSemialgebraic R_set := isSemialgebraic_exists_vec (n := 1) n hWsph_sa
    obtain ⟨r_init, hr_init_pos, hR_cases⟩ := hR_sa.eventually_Ioo_mem_or_not_mem
    have hR_all : ∀ r ∈ Set.Ioo 0 r_init, (fun _ : Fin 1 => r) ∈ R_set := by
      rcases hR_cases with hin | hout
      · exact hin
      · exfalso
        -- Pick `z ∈ D` close enough to `x0` so `0 < √(∑ (z_i - x0_i)^2) < r_init`
        have hden_pos : (0 : ℝ) < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        let δ := r_init / (2 * Real.sqrt ((n : ℝ) + 1))
        have hδ_pos : 0 < δ := by dsimp [δ]; positivity
        obtain ⟨z, hzD, hz_dist⟩ := Metric.mem_closure_iff.mp hx0 δ hδ_pos
        have hzne : z ≠ x0 := fun h => hx0_mem (h ▸ hzD)
        let Ssq : ℝ := ∑ i : Fin n, (z i - x0 i) ^ 2
        have hSsq_pos : 0 < Ssq := by
          have : ∃ i : Fin n, z i ≠ x0 i := by
            by_contra hall; apply hzne; ext i; exact not_not.mp fun h => hall ⟨i, h⟩
          rcases this with ⟨i0, hi0⟩
          refine lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi0)) ?_
          exact Finset.single_le_sum (fun i _ => sq_nonneg (z i - x0 i)) (Finset.mem_univ i0)
        have hSsq_lt : Ssq < r_init ^ 2 := by
          have hcoord : ∀ i : Fin n, (z i - x0 i) ^ 2 ≤ dist z x0 ^ 2 := by
            intro i
            have hle : |z i - x0 i| ≤ dist z x0 := by
              simpa [Real.dist_eq] using dist_le_pi_dist z x0 i
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          calc
            Ssq ≤ ∑ _i : Fin n, dist z x0 ^ 2 := Finset.sum_le_sum (fun i _ => hcoord i)
            _ = (n : ℝ) * dist z x0 ^ 2 := by simp
            _ ≤ ((n : ℝ) + 1) * δ ^ 2 := by
                rw [dist_comm] at hz_dist
                have h1 : dist z x0 ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ dist_nonneg hz_dist.le 2
                nlinarith
            _ = r_init ^ 2 / 4 := by
                dsimp [δ]
                rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
                field_simp
                ring
            _ < r_init ^ 2 := by nlinarith [sq_pos_of_pos hr_init_pos]
        let r := Real.sqrt Ssq
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hSsq_pos
        have hr_lt : r < r_init := by
          rw [← Real.sqrt_sq hr_init_pos.le]
          exact Real.sqrt_lt_sqrt hSsq_pos.le hSsq_lt
        have hr_mem : (fun _ : Fin 1 => r) ∈ R_set := by
          refine ⟨z, (hWsph_iff r z).mpr ⟨hr_pos, hzD, ?_⟩⟩
          exact (Real.sq_sqrt hSsq_pos.le).symm
        exact hout r ⟨hr_pos, hr_lt⟩ hr_mem
    -- Coordinate-by-coordinate selection for `m = 0, ..., n` inside `Fin (1 + n) → ℝ`
    have hselect_m : ∀ (m : ℕ), m ≤ n →
        ∃ (rm : ℝ), 0 < rm ∧
          ∃ (g_m : Fin m → (ℝ → ℝ)) (W_m : Set (Fin (1 + n) → ℝ)),
            IsSemialgebraic W_m ∧
            (∀ j : Fin m, ContinuousOn (g_m j) (Set.Ioo 0 rm)) ∧
            (∀ (r : ℝ) (z : Fin n → ℝ),
              Fin.append (fun _ : Fin 1 => r) z ∈ W_m →
                r ∈ Set.Ioo 0 rm ∧ Fin.append (fun _ : Fin 1 => r) z ∈ W_sphere ∧
                ∀ (j : Fin m) (hjn : j.1 < n), z ⟨j.1, hjn⟩ = g_m j r) ∧
            (∀ r ∈ Set.Ioo 0 rm, ∃ z : Fin n → ℝ, Fin.append (fun _ : Fin 1 => r) z ∈ W_m) := by
      intro m
      induction m with
      | zero =>
        intro _
        let W_0 : Set (Fin (1 + n) → ℝ) :=
          ({ v | 0 < MvPolynomial.eval v rPoly } ∩
           { v | 0 < MvPolynomial.eval v (MvPolynomial.C r_init - rPoly) }) ∩ W_sphere
        have hW0_sa : IsSemialgebraic W_0 :=
          ((isSemialgebraic_pos _).inter (isSemialgebraic_pos _)).inter hWsph_sa
        refine ⟨r_init, hr_init_pos, Fin.elim0, W_0, hW0_sa, fun j => j.elim0, ?_, ?_⟩
        · intro r z hmem
          rcases hmem with ⟨⟨h1, h2⟩, hsph⟩
          simp only [Set.mem_ofPred, map_sub, MvPolynomial.eval_C, hrPoly_ev r z, sub_pos] at h1 h2
          exact ⟨⟨h1, h2⟩, hsph, fun j => j.elim0⟩
        · intro r hr
          rcases hR_all r hr with ⟨z, hz⟩
          refine ⟨z, ⟨⟨?_, ?_⟩, hz⟩⟩
          · simp [hrPoly_ev r z, hr.1]
          · simp [hrPoly_ev r z, sub_pos, hr.2]
      | succ m ih =>
        intro hm1
        obtain ⟨rm, hrm_pos, g_m, W_m, hWm_sa, hgm_cont, hWm_spec, hWm_fib⟩ :=
          ih (Nat.le_of_succ_le hm1)
        let im : Fin n := ⟨m, hm1⟩
        -- Project `W_m` to `(r, z im) ∈ Fin 2 → ℝ`
        let Ψ : Fin (1 + n) → MvPolynomial (Fin (2 + n)) ℝ :=
          fun idx => Fin.addCases
            (fun _ : Fin 1 => MvPolynomial.X 0)
            (fun i : Fin n => MvPolynomial.X (Fin.natAdd 2 i)) idx
        let W_lift : Set (Fin (2 + n) → ℝ) :=
          ((fun u idx => MvPolynomial.eval u (Ψ idx)) ⁻¹' W_m) ∩
          { u | MvPolynomial.eval u
              (MvPolynomial.X (Fin.castAdd n (Fin.last 1)) - MvPolynomial.X (Fin.natAdd 2 im)) = 0 }
        have hWlift_sa : IsSemialgebraic W_lift :=
          (hWm_sa.preimage_poly Ψ).inter (isSemialgebraic_eq_zero _)
        let E_m : Set (Fin 2 → ℝ) :=
          { p | ∃ z : Fin n → ℝ, Fin.append p z ∈ W_lift }
        have hEm_sa : IsSemialgebraic E_m := isSemialgebraic_exists_vec (n := 2) n hWlift_sa
        have hΨ_eval : ∀ (p : Fin 2 → ℝ) (z : Fin n → ℝ),
            (fun idx => MvPolynomial.eval (Fin.append p z) (Ψ idx)) =
              Fin.append (fun _ : Fin 1 => p 0) z := by
          intro p z; ext idx
          refine Fin.addCases (fun i0 => ?_) (fun i => ?_) idx
          · fin_cases i0
            change MvPolynomial.eval (Fin.append p z) (Ψ (Fin.castAdd n 0)) =
              Fin.append (fun _ : Fin 1 => p 0) z (Fin.castAdd n 0)
            rw [Fin.append_left]
            simp only [Ψ, Fin.addCases_left, MvPolynomial.eval_X]
            exact Fin.append_left p z 0
          · simp [Ψ, Fin.addCases_right, Fin.append_right]
        have hEm_iff : ∀ (r t : ℝ),
            Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => r) t ∈ E_m ↔
              ∃ z : Fin n → ℝ, Fin.append (fun _ : Fin 1 => r) z ∈ W_m ∧ z im = t := by
          intro r t
          simp only [E_m, W_lift, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage, hΨ_eval,
            map_sub, MvPolynomial.eval_X, sub_eq_zero]
          refine exists_congr fun z => ?_
          have hp0 : Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => r) t 0 = r := by
            have h0 : (0 : Fin 2) = Fin.castSucc 0 := rfl
            rw [h0, Fin.snoc_castSucc]
          have hp1 : Fin.append (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => r) t) z
              (Fin.castAdd n (Fin.last 1)) = t := by
            rw [Fin.append_left, Fin.snoc_last]
          have hpz : Fin.append (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => r) t) z
              (Fin.natAdd 2 im) = z im :=
            Fin.append_right _ _ im
          rw [hp0, hp1, hpz]
          exact and_congr_right fun _ => eq_comm
        have hEm_fib : ∀ r ∈ Set.Ioo 0 rm,
            ∃ t : ℝ, Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => r) t ∈ E_m := by
          intro r hr
          obtain ⟨z, hz⟩ := hWm_fib r hr
          exact ⟨z im, (hEm_iff r (z im)).mpr ⟨z, hz, rfl⟩⟩
        obtain ⟨rm1, hrm1_pos, hrm1_le, f, hf_cont, hGf_sa, hf_mem⟩ :=
          semialgebraic_select_1d hEm_sa hrm_pos hEm_fib
        let Φ_proj2 : Fin 2 → MvPolynomial (Fin (1 + n)) ℝ :=
          fun k => if k = 0 then rPoly else zPoly im
        let W_m1 : Set (Fin (1 + n) → ℝ) :=
          W_m ∩ ((fun v k => MvPolynomial.eval v (Φ_proj2 k)) ⁻¹'
            { p : Fin 2 → ℝ | p 0 ∈ Set.Ioo 0 rm1 ∧ p 1 = f (p 0) })
        have hWm1_sa : IsSemialgebraic W_m1 := hWm_sa.inter (hGf_sa.preimage_poly Φ_proj2)
        let g_m1 : Fin (m + 1) → (ℝ → ℝ) := Fin.snoc g_m f
        refine ⟨rm1, hrm1_pos, g_m1, W_m1, hWm1_sa, ?_, ?_, ?_⟩
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simpa only [g_m1, Fin.snoc_last] using hf_cont
          · intro j0
            simpa only [g_m1, Fin.snoc_castSucc] using
              (hgm_cont j0).mono (Set.Ioo_subset_Ioo_right hrm1_le)
        · intro r z hmem
          rcases hmem with ⟨hmem_m, hmem_f⟩
          obtain ⟨_, hsph, hcoords⟩ := hWm_spec r z hmem_m
          have hr_ev : MvPolynomial.eval (Fin.append (fun _ : Fin 1 => r) z) (Φ_proj2 0) = r :=
            hrPoly_ev r z
          have hz_ev : MvPolynomial.eval (Fin.append (fun _ : Fin 1 => r) z) (Φ_proj2 1) = z im := by
            have h1 : (1 : Fin 2) ≠ 0 := by decide
            simp [Φ_proj2, h1, zPoly, Fin.append_right]
          simp only [Set.mem_preimage, Set.mem_ofPred, hr_ev, hz_ev] at hmem_f
          refine ⟨hmem_f.1, hsph, ?_⟩
          intro j
          refine Fin.lastCases ?_ ?_ j
          · intro _
            simp only [g_m1, Fin.snoc_last]
            exact hmem_f.2
          · intro j0 hjn
            simp only [g_m1, Fin.snoc_castSucc]
            exact hcoords j0 hjn
        · intro r hr
          have hex_z := (hEm_iff r (f r)).mp (hf_mem r hr)
          rcases hex_z with ⟨z, hz_Wm, hzim⟩
          refine ⟨z, hz_Wm, ?_⟩
          have hr_ev : MvPolynomial.eval (Fin.append (fun _ : Fin 1 => r) z) (Φ_proj2 0) = r :=
            hrPoly_ev r z
          have hz_ev : MvPolynomial.eval (Fin.append (fun _ : Fin 1 => r) z) (Φ_proj2 1) = z im := by
            have h1 : (1 : Fin 2) ≠ 0 := by decide
            simp [Φ_proj2, h1, zPoly, Fin.append_right]
          simp only [Set.mem_preimage, Set.mem_ofPred, hr_ev, hz_ev]
          exact ⟨hr, hzim⟩
    obtain ⟨rn, hrn_pos, g_n, W_n, _, hgn_cont, hWn_spec, hWn_fib⟩ := hselect_m n le_rfl
    let g (r : ℝ) : Fin n → ℝ := fun i => g_n i r
    have hg_props : ∀ r ∈ Set.Ioo 0 rn, g r ∈ D ∧ dist (g r) x0 ≤ r := by
      intro r hr
      obtain ⟨z, hzWn⟩ := hWn_fib r hr
      obtain ⟨_, hsph, hcoords⟩ := hWn_spec r z hzWn
      have hzg : z = g r := by
        ext i; exact hcoords i i.2
      rw [hzg] at hsph
      obtain ⟨_, hgD, hsum_sq⟩ := (hWsph_iff r (g r)).mp hsph
      refine ⟨hgD, ?_⟩
      rw [dist_pi_le_iff hr.1.le]
      intro i
      rw [Real.dist_eq]
      have hle_sq : (g r i - x0 i) ^ 2 ≤ r ^ 2 := by
        rw [← hsum_sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (g r j - x0 j)) (Finset.mem_univ i)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hle_sq hr.1.le)
    have hg_cont : ContinuousOn g (Set.Ioo 0 rn) :=
      continuousOn_pi.mpr hgn_cont
    let γ (s : ℝ) : Fin n → ℝ := if s ≤ 0 then x0 else g ((rn / 2) * s)
    refine ⟨γ, ?_, ?_, ?_⟩
    · intro s0 hs0
      rcases eq_or_lt_of_le hs0.1 with rfl | hs0_pos
      · -- Continuity at `s0 = 0` via `dist (γ s) x0 ≤ (rn / 2) * s`
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hrn2_pos : 0 < rn / 2 := by linarith
        refine ⟨ε / (rn / 2), div_pos hε hrn2_pos, ?_⟩
        intro s hs hdist_s
        have hγ0 : γ 0 = x0 := by simp [γ]
        rw [hγ0]
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · simp [hγ0, hε]
        · have hγs : γ s = g ((rn / 2) * s) := if_neg (not_le.mpr hs_pos)
          rw [hγs]
          have hrs_mem : (rn / 2) * s ∈ Set.Ioo 0 rn :=
            ⟨mul_pos hrn2_pos hs_pos, by nlinarith [hs.2]⟩
          have hd_le : dist (g ((rn / 2) * s)) x0 ≤ (rn / 2) * s := (hg_props _ hrs_mem).2
          have hs_lt : s < ε / (rn / 2) := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hdist_s
            exact hdist_s
          have hmul_lt : (rn / 2) * s < ε := by
            have := (lt_div_iff₀' hrn2_pos).mp hs_lt
            linarith
          exact lt_of_le_of_lt hd_le hmul_lt
      · -- Continuity at `s0 > 0`
        have hrn2_pos : 0 < rn / 2 := by linarith
        have hrs0_mem : (rn / 2) * s0 ∈ Set.Ioo 0 rn :=
          ⟨mul_pos hrn2_pos hs0_pos, by nlinarith [hs0.2]⟩
        have hcomp_cont : ContinuousAt (fun s : ℝ => g ((rn / 2) * s)) s0 := by
          have hg_at : ContinuousAt g ((rn / 2) * s0) :=
            hg_cont.continuousAt (isOpen_Ioo.mem_nhds hrs0_mem)
          exact hg_at.comp ((continuous_const.mul continuous_id).continuousAt)
        have hev_eq : γ =ᶠ[𝓝 s0] (fun s : ℝ => g ((rn / 2) * s)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hs0_pos] with s hs
          exact if_neg (not_le.mpr hs)
        exact (hcomp_cont.congr hev_eq.symm).continuousWithinAt
    · simp [γ]
    · intro s hs
      have hrn2_pos : 0 < rn / 2 := by linarith
      have hrs_mem : (rn / 2) * s ∈ Set.Ioo 0 rn :=
        ⟨mul_pos hrn2_pos hs.1, by nlinarith [hs.2]⟩
      rw [show γ s = g ((rn / 2) * s) from if_neg (not_le.mpr hs.1)]
      exact (hg_props _ hrs_mem).1

/-! ## Module 6: Local Path-Connectivity of Semialgebraic Sets -/

theorem semialgebraic_locally_pathConnected {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) {x0 : Fin n → ℝ} (hx0 : x0 ∈ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, dist y x0 < δ → JoinedIn S x0 y := by
  classical
  obtain ⟨cells, hS_eq, hcells_props⟩ := semialgebraic_pathConnected_decomp n hS
  have hcell_case : ∀ D ∈ cells,
      (∀ y ∈ D, JoinedIn S x0 y) ∨ (∃ δD : ℝ, 0 < δD ∧ ∀ y ∈ D, δD ≤ dist y x0) := by
    intro D hD_mem
    obtain ⟨hD_sa, hD_pc⟩ := hcells_props D hD_mem
    have hD_sub : D ⊆ S := by
      intro z hz; rw [hS_eq]; exact Set.mem_biUnion hD_mem hz
    by_cases hx0_cl : x0 ∈ closure D
    · left
      obtain ⟨γ, hγ_cont, hγ0, hγ_in⟩ := semialgebraic_curve_selection hD_sa hx0_cl
      have hγ1_D : γ 1 ∈ D := hγ_in 1 ⟨zero_lt_one, le_rfl⟩
      let p01 : Path x0 (γ 1) :=
        { toFun := fun s : unitInterval => γ s.1
          continuous_toFun := hγ_cont.comp_continuous continuous_subtype_val (fun s => s.2)
          source' := hγ0
          target' := rfl }
      have hp01_S : JoinedIn S x0 (γ 1) := by
        refine ⟨p01, fun s => ?_⟩
        rcases eq_or_lt_of_le s.2.1 with h0 | hpos
        · show γ s.1 ∈ S
          rw [← h0, hγ0]; exact hx0
        · exact hD_sub (hγ_in s.1 ⟨hpos, s.2.2⟩)
      intro y hy
      exact hp01_S.trans ((hD_pc (γ 1) hγ1_D y hy).mono hD_sub)
    · right
      rw [Metric.mem_closure_iff] at hx0_cl
      push Not at hx0_cl
      rcases hx0_cl with ⟨δD, hδD_pos, hfar⟩
      exact ⟨δD, hδD_pos, fun y hy => by rw [dist_comm]; exact hfar y hy⟩
  have hcombine : ∀ Lsub : List (Set (Fin n → ℝ)),
      (∀ D ∈ Lsub, (∀ y ∈ D, JoinedIn S x0 y) ∨ (∃ δD : ℝ, 0 < δD ∧ ∀ y ∈ D, δD ≤ dist y x0)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ D ∈ Lsub, ∀ y ∈ D, dist y x0 < δ → JoinedIn S x0 y := by
    intro Lsub
    induction Lsub with
    | nil =>
      intro _
      exact ⟨1, zero_lt_one, fun _ h => (List.not_mem_nil h).elim⟩
    | cons D tl ih =>
      intro hcases
      obtain ⟨δ_tl, hδ_tl, htl⟩ := ih (fun D' hD' => hcases D' (List.mem_cons_of_mem D hD'))
      rcases hcases D List.mem_cons_self with hjoin | ⟨δD, hδD, hfar⟩
      · refine ⟨δ_tl, hδ_tl, fun D' hD' y hy hdist => ?_⟩
        rcases List.mem_cons.mp hD' with rfl | hD'
        · exact hjoin y hy
        · exact htl D' hD' y hy hdist
      · refine ⟨min δD δ_tl, lt_min hδD hδ_tl, fun D' hD' y hy hdist => ?_⟩
        rcases List.mem_cons.mp hD' with rfl | hD'
        · exfalso
          exact not_le_of_gt (lt_of_lt_of_le hdist (min_le_left _ _)) (hfar y hy)
        · exact htl D' hD' y hy (lt_of_lt_of_le hdist (min_le_right _ _))
  obtain ⟨δ, hδ_pos, hjoin_all⟩ := hcombine cells hcell_case
  refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
  have hy' : y ∈ ⋃ D ∈ cells, D := hS_eq ▸ hy
  simp only [Set.mem_iUnion, exists_prop] at hy'
  rcases hy' with ⟨D, hD_mem, hyD⟩
  exact hjoin_all D hD_mem y hyD hdist

/-! ## Module 7: Bridge to `OMA.R_fixed_angle_ring_nonacute_flat_connected_R1.H1` -/

section Bridge

open OMA.S_fixed_angle_ring_nonacute_flat_connected

def toFlat {m : ℕ} (y : Fin m → E3) : Fin (m * 3) → ℝ :=
  fun k => (y (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2

def fromFlat {m : ℕ} (z : Fin (m * 3) → ℝ) : Fin m → E3 :=
  fun i => WithLp.toLp 2 (fun b => z (finProdFinEquiv (i, b)))

lemma fromFlat_toFlat {m : ℕ} (y : Fin m → E3) : fromFlat (toFlat y) = y := by
  ext i b
  simp [fromFlat, toFlat]

lemma toFlat_fromFlat {m : ℕ} (z : Fin (m * 3) → ℝ) : toFlat (fromFlat z) = z := by
  ext k
  dsimp only [fromFlat, toFlat]
  change z (finProdFinEquiv (finProdFinEquiv.symm k)) = z k
  rw [Equiv.apply_symm_apply]

lemma continuous_toFlat {m : ℕ} : Continuous (@toFlat m) := by
  refine continuous_pi fun k => ?_
  exact ((continuous_apply (finProdFinEquiv.symm k).2).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ))).comp
    (continuous_apply (finProdFinEquiv.symm k).1)

lemma continuous_fromFlat {m : ℕ} : Continuous (@fromFlat m) := by
  refine continuous_pi fun i => ?_
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun b => continuous_apply (finProdFinEquiv (i, b)))

lemma e3_dist_sq_eq_sum {u v : E3} :
    dist u v ^ 2 = ∑ b : Fin 3, (u.ofLp b - v.ofLp b) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Real.dist_eq, sq_abs]

end Bridge

end FixedAngleH1Proof

open FixedAngleH1Proof OMA.S_fixed_angle_ring_nonacute_flat_connected in
theorem OMA.solution : OMA.R_fixed_angle_ring_nonacute_flat_connected_R1.H1 := by
  intro m _hm x _hx_pos r F ε hε
  let coordPoly (i : Fin m) (b : Fin 3) : MvPolynomial (Fin (m * 3)) ℝ :=
    MvPolynomial.X (finProdFinEquiv (i, b))
  let distSqPoly (i j : Fin m) : MvPolynomial (Fin (m * 3)) ℝ :=
    ∑ b : Fin 3, (coordPoly i b - coordPoly j b) ^ 2
  let edgePoly (i : Fin m) : MvPolynomial (Fin (m * 3)) ℝ :=
    distSqPoly i (r i) - MvPolynomial.C (dist (x i) (x (r i)) ^ 2)
  let diagPoly (i : Fin m) : MvPolynomial (Fin (m * 3)) ℝ :=
    distSqPoly (r.symm i) (r i) - MvPolynomial.C (dist (x (r.symm i)) (x (r i)) ^ 2)
  let ballPoly (i : Fin m) : MvPolynomial (Fin (m * 3)) ℝ :=
    MvPolynomial.C (ε ^ 2) - ∑ b : Fin 3, (coordPoly i b - MvPolynomial.C ((x i).ofLp b)) ^ 2
  let S_flat : Set (Fin (m * 3) → ℝ) :=
    (⋂ i : Fin m, { z | MvPolynomial.eval z (edgePoly i) = 0 } ∩
                  { z | MvPolynomial.eval z (diagPoly i) = 0 }) ∩
    (⋂ i : Fin m, { z | 0 < MvPolynomial.eval z (ballPoly i) })
  have hS_sa : IsSemialgebraic S_flat :=
    (isSemialgebraic_iInter_fintype _ fun _ =>
      (isSemialgebraic_eq_zero _).inter (isSemialgebraic_eq_zero _)).inter
    (isSemialgebraic_iInter_fintype _ fun _ => isSemialgebraic_pos _)
  have heval_coord : ∀ (z : Fin (m * 3) → ℝ) (i : Fin m) (b : Fin 3),
      MvPolynomial.eval z (coordPoly i b) = (fromFlat z i).ofLp b := by
    intro z i b
    simp [coordPoly, fromFlat]
  have heval_distSq : ∀ (z : Fin (m * 3) → ℝ) (i j : Fin m),
      MvPolynomial.eval z (distSqPoly i j) = dist (fromFlat z i) (fromFlat z j) ^ 2 := by
    intro z i j
    rw [e3_dist_sq_eq_sum]
    simp [distSqPoly, map_sum, map_pow, map_sub, heval_coord]
  have hS_iff : ∀ z : Fin (m * 3) → ℝ, z ∈ S_flat ↔ fromFlat z ∈ F ∩ Metric.ball x ε := by
    intro z
    simp only [S_flat, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred, F, Metric.mem_ball,
      dist_pi_lt_iff hε]
    apply and_congr
    · refine forall_congr' fun i => and_congr ?_ ?_
      · simp only [edgePoly, map_sub, MvPolynomial.eval_C, heval_distSq, sub_eq_zero]
        exact sq_eq_sq₀ dist_nonneg dist_nonneg
      · simp only [diagPoly, map_sub, MvPolynomial.eval_C, heval_distSq, sub_eq_zero]
        exact sq_eq_sq₀ dist_nonneg dist_nonneg
    · refine forall_congr' fun i => ?_
      simp only [ballPoly, map_sub, map_sum, map_pow, MvPolynomial.eval_C, heval_coord, sub_pos,
        ← e3_dist_sq_eq_sum]
      exact sq_lt_sq₀ dist_nonneg hε.le
  have hx_in_FB : x ∈ F ∩ Metric.ball x ε :=
    ⟨fun _ => ⟨rfl, rfl⟩, Metric.mem_ball_self hε⟩
  have hx_flat : toFlat x ∈ S_flat := by
    rw [hS_iff, fromFlat_toFlat]; exact hx_in_FB
  obtain ⟨δ_flat, hδ_flat, hjoin_flat⟩ :=
    semialgebraic_locally_pathConnected hS_sa hx_flat
  obtain ⟨δ_cont, hδ_cont, htoFlat_near⟩ :=
    Metric.continuousAt_iff.mp (continuous_toFlat.continuousAt (x := x)) δ_flat hδ_flat
  let δ := min ε δ_cont
  have hδ_pos : 0 < δ := lt_min hε hδ_cont
  refine ⟨δ, hδ_pos, fun y hyF hy_dist => ?_⟩
  have hy_in_FB : y ∈ F ∩ Metric.ball x ε :=
    ⟨hyF, Metric.mem_ball.mpr (lt_of_lt_of_le hy_dist (min_le_left _ _))⟩
  have hy_flat : toFlat y ∈ S_flat := by
    rw [hS_iff, fromFlat_toFlat]; exact hy_in_FB
  have hdist_flat : dist (toFlat y) (toFlat x) < δ_flat :=
    htoFlat_near (lt_of_lt_of_le hy_dist (min_le_right _ _))
  rcases hjoin_flat (toFlat y) hy_flat hdist_flat with ⟨γ, hγ⟩
  let β : Path x y :=
    { toFun := fun s => fromFlat (γ s)
      continuous_toFun := continuous_fromFlat.comp γ.continuous
      source' := by simp [γ.source, fromFlat_toFlat]
      target' := by simp [γ.target, fromFlat_toFlat] }
  exact ⟨β, fun s => (hS_iff (γ s)).mp (hγ s)⟩

