import OMAStatements.S_mo_171968_c2

namespace OMA.P_mo_171968_c2
open OMA.S_mo_171968_c2

/-! ### Upper bound -/

theorem mulInj (n : ℕ) : Function.Injective
    (fun S : Semigroup (Fin n) => (fun x y : Fin n => @HMul.hMul _ _ _ (@instHMul _ S.toMul) x y)) := by
  intro S T h
  apply Semigroup.ext
  exact h

instance finSem (n : ℕ) : Finite (Semigroup (Fin n)) := Finite.of_injective _ (mulInj n)

theorem data_inj {n k : ℕ} (S T : Semigroup (Fin n)) (g : Fin k → Fin n)
    (hS : @Subsemigroup.closure (Fin n) S.toMul (Set.range g) = ⊤)
    (h : ∀ i x, S.mul x (g i) = T.mul x (g i)) : S = T := by
  apply mulInj n
  funext x y
  have hy : y ∈ @Subsemigroup.closure (Fin n) S.toMul (Set.range g) := by
    rw [hS]; exact @Subsemigroup.mem_top _ S.toMul y
  revert x
  change ∀ x, S.mul x y = T.mul x y
  refine @Subsemigroup.closure_induction (Fin n) S.toMul (Set.range g)
    (fun y _ => ∀ x, S.mul x y = T.mul x y) ?_ ?_ y hy
  · rintro _ ⟨i, rfl⟩ x
    exact h i x
  · intro a b _ _ ha hb x
    change S.mul x (S.mul a b) = T.mul x (S.mul a b)
    have e1 : S.mul (S.mul x a) b = S.mul x (S.mul a b) := S.mul_assoc x a b
    have e2 : T.mul (T.mul x a) b = T.mul x (T.mul a b) := T.mul_assoc x a b
    rw [← e1, hb, ha, e2, hb a]

theorem upper (k n : ℕ) (hn : 0 < n) : (atMost k n).ncard ≤ n ^ (k + n * k) := by
  classical
  have key : ∀ S : atMost k n, ∃ g : Fin k → Fin n,
      @Subsemigroup.closure (Fin n) S.1.toMul (Set.range g) = ⊤ := by
    rintro ⟨S, X, hX, hc⟩
    have hne : X.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have h0 : (⟨0, hn⟩ : Fin n) ∈ @Subsemigroup.closure (Fin n) S.toMul
          ((∅ : Finset (Fin n)) : Set (Fin n)) := by
        rw [hc]; exact @Subsemigroup.mem_top _ S.toMul _
      rw [Finset.coe_empty, @Subsemigroup.closure_empty _ S.toMul] at h0
      exact @Subsemigroup.notMem_bot _ S.toMul _ h0
    obtain ⟨x0, hx0⟩ := hne
    let e := X.equivFin
    refine ⟨fun i => if h : i.1 < X.card then (e.symm ⟨i.1, h⟩).1 else x0, ?_⟩
    have : Set.range (fun i : Fin k => if h : i.1 < X.card then (e.symm ⟨i.1, h⟩).1 else x0)
        = (X : Set (Fin n)) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        dsimp only
        split_ifs with h
        · exact (e.symm ⟨i.1, h⟩).2
        · exact hx0
      · intro hy
        refine ⟨⟨(e ⟨y, hy⟩).1, lt_of_lt_of_le (e ⟨y, hy⟩).2 hX⟩, ?_⟩
        simp
    rw [this]; exact hc
  choose g hg using key
  have inj : Function.Injective (fun S : atMost k n =>
      ((g S, fun i x => S.1.mul x (g S i)) : (Fin k → Fin n) × (Fin k → Fin n → Fin n))) := by
    intro S T h
    simp only [Prod.mk.injEq] at h
    apply Subtype.ext
    refine data_inj S.1 T.1 (g S) (hg S) ?_
    intro i x
    have := congrFun (congrFun h.2 i) x
    rw [this, h.1]
  have := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_coe_set_eq] at this
  refine this.trans (le_of_eq ?_)
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, ← pow_add]

/-! ### Marked families -/

theorem indec {α : Type} [Semigroup α] (X : Set α) (hX : Subsemigroup.closure X = ⊤) (y : α)
    (hy : ∀ a b : α, a * b ≠ y) : y ∈ X := by
  have h : y ∈ Subsemigroup.closure X := by rw [hX]; trivial
  have : ∀ z ∈ Subsemigroup.closure X, z = y → y ∈ X := by
    intro z hz
    induction hz using Subsemigroup.closure_induction with
    | mem x hx => rintro rfl; exact hx
    | mul a b _ _ _ _ => intro h; exact absurd h (hy a b)
  exact this y h rfl

theorem map_gen {E F : Type} [Semigroup E] [Semigroup F] (e : E ≃ F)
    (he : ∀ x y, e (x * y) = e x * e y) (X : Set E) (h : Subsemigroup.closure X = ⊤) :
    Subsemigroup.closure (e '' X) = ⊤ := by
  let ε : E →ₙ* F := { toFun := e, map_mul' := he }
  have h1 := congrArg (Subsemigroup.map ε) h
  rw [MulHom.map_mclosure] at h1
  refine h1.trans ?_
  rw [eq_top_iff]
  intro y _
  exact ⟨e.symm y, trivial, e.apply_symm_apply y⟩

theorem iso_equiv {n : ℕ} (S T : Semigroup (Fin n)) (h : (isoSetoid n) S T) :
    ∃ ψ : Fin n ≃ Fin n, ∀ x y, ψ (S.mul x y) = T.mul (ψ x) (ψ y) := by
  obtain ⟨m⟩ := h
  exact ⟨@MulEquiv.toEquiv _ _ S.toMul T.toMul m, @MulEquiv.map_mul' _ _ S.toMul T.toMul m⟩

theorem marked {E P : Type} [Fintype P] {k n : ℕ} (e : E ≃ Fin n) (F : P → Semigroup E)
    (g : Fin k → E) (hg : Function.Injective g)
    (hgen : ∀ p, @Subsemigroup.closure E (F p).toMul (Set.range g) = ⊤)
    (hind : ∀ p i a b, (F p).mul a b ≠ g i)
    (hrig : ∀ p q, ∀ φ : E ≃ E, (∀ x y, φ ((F p).mul x y) = (F q).mul (φ x) (φ y)) →
      (∀ i, φ (g i) = g i) → p = q) :
    Fintype.card P ≤ n ^ k * upToIso (exactly k n) := by
  classical
  let G : P → Semigroup (Fin n) := fun p => @Equiv.semigroup _ _ e.symm (F p)
  have hε : ∀ p x y, e ((F p).mul x y) = (G p).mul (e x) (e y) := by
    intro p x y
    change e ((F p).mul x y) = e ((F p).mul (e.symm (e x)) (e.symm (e y)))
    simp
  have hG : ∀ p, G p ∈ exactly k n := by
    intro p
    constructor
    · refine ⟨Finset.univ.image (fun i => e (g i)), ?_, ?_⟩
      · exact Finset.card_image_le.trans (by simp)
      · have h2 : (((Finset.univ.image (fun i => e (g i)) : Finset (Fin n))) : Set (Fin n))
            = e '' Set.range g := by
          rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
          rfl
        rw [h2]
        exact @map_gen E (Fin n) (F p) (G p) e (hε p) _ (hgen p)
    · rintro j hj ⟨X, hX, hc⟩
      have hsub : Finset.univ.image (fun i => e (g i)) ⊆ X := by
        intro y hy
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        refine @indec _ (G p) (X : Set (Fin n)) hc (e (g i)) ?_
        intro a b hab
        change e ((F p).mul (e.symm a) (e.symm b)) = _ at hab
        exact hind p i _ _ (e.injective hab)
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (show Function.Injective (fun i => e (g i)) from
        e.injective.comp hg)] at this
      simp at this
      omega
  let Q := (Quotient.mk (isoSetoid n) '' exactly k n)
  have hiso : ∀ p, ∃ ψ : Fin n ≃ Fin n, ∀ x y, ψ ((G p).mul x y) =
      (@Quotient.out _ (isoSetoid n) (Quotient.mk (isoSetoid n) (G p))).mul (ψ x) (ψ y) := by
    intro p
    exact iso_equiv _ _ ((isoSetoid n).symm (@Quotient.mk_out _ (isoSetoid n) (G p)))
  choose ψ hψ using hiso
  let f : P → Q × (Fin k → Fin n) := fun p =>
    (⟨Quotient.mk (isoSetoid n) (G p), Set.mem_image_of_mem _ (hG p)⟩,
      fun i => ψ p (e (g i)))
  have hf : Function.Injective f := by
    intro p q h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have gen : ∀ (R R' : Semigroup (Fin n)) (hR : R = R')
        (a b : Fin n ≃ Fin n) (ha : ∀ x y, a ((G p).mul x y) = R.mul (a x) (a y))
        (hb : ∀ x y, b ((G q).mul x y) = R'.mul (b x) (b y)),
        (∀ i, a (e (g i)) = b (e (g i))) → p = q := by
      intro R R' hR a b ha hb hab
      subst hR
      refine hrig p q (((e.trans a).trans b.symm).trans e.symm) ?_ ?_
      · intro x y
        simp only [Equiv.trans_apply]
        apply e.injective
        apply b.injective
        rw [hε q, hb, hε p, ha]
        simp
      · intro i
        simp [hab i]
    exact gen _ _ (by rw [h1]) (ψ p) (ψ q) (hψ p) (hψ q) (fun i => congrFun h2 i)
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_coe_set_eq] at this
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at this
  rw [mul_comm]
  exact this

/-! ### Words -/

section words
variable {α : Type} [DecidableEq α] (D A J : Finset (List α))

/-- Nonzero elements: words in `D` outside `A`; `none` is the zero. -/
abbrev El := Option {w : List α // w ∈ D \ A}

variable {D A J} (hJ : J ⊆ D \ A)

/-- Value of a word. -/
def rho (p : A → J) (w : List α) : El D A :=
  if hD : w ∈ D then
    if hA : w ∈ A then some ⟨(p ⟨w, hA⟩).1, hJ (p ⟨w, hA⟩).2⟩
    else some ⟨w, Finset.mem_sdiff.2 ⟨hD, hA⟩⟩
  else none

/-- The product. -/
def op (p : A → J) : El D A → El D A → El D A
  | some u, some v => rho hJ p (u.1 ++ v.1)
  | _, _ => none

variable (h0 : [] ∉ D)
  (hfac : ∀ u v, u ++ v ∈ D → u ≠ [] → v ≠ [] → u ∈ D ∧ v ∈ D)
  (hA1 : ∀ w u, w ∈ A ∨ w ∈ J → u ≠ [] → w ++ u ∉ D)
  (hA2 : ∀ w u, w ∈ A ∨ w ∈ J → u ≠ [] → u ++ w ∉ D)

include hA1 hfac in
theorem op_left (p : A → J) (a : List α) (ha : a ≠ []) (w : {w : List α // w ∈ D \ A})
    (hw : w.1 ≠ []) : op hJ p (rho hJ p a) (some w) = rho hJ p (a ++ w.1) := by
  by_cases hD : a ∈ D
  · by_cases hA : a ∈ A
    · have h1 : a ++ w.1 ∉ D := hA1 a w.1 (Or.inl hA) hw
      have h2 := hA1 (p ⟨a, hA⟩).1 w.1 (Or.inr (p ⟨a, hA⟩).2) hw
      simp [rho, op, hD, hA, h1, h2]
    · simp [rho, op, hD, hA]
  · have h1 : a ++ w.1 ∉ D := fun h => hD (hfac _ _ h ha hw).1
    simp [rho, op, hD, h1]

include hA2 hfac in
theorem op_right (p : A → J) (a : List α) (ha : a ≠ []) (w : {w : List α // w ∈ D \ A})
    (hw : w.1 ≠ []) : op hJ p (some w) (rho hJ p a) = rho hJ p (w.1 ++ a) := by
  by_cases hD : a ∈ D
  · by_cases hA : a ∈ A
    · have h1 : w.1 ++ a ∉ D := hA2 a w.1 (Or.inl hA) hw
      have h2 := hA2 (p ⟨a, hA⟩).1 w.1 (Or.inr (p ⟨a, hA⟩).2) hw
      simp [rho, op, hD, hA, h1, h2]
    · simp [rho, op, hD, hA]
  · have h1 : w.1 ++ a ∉ D := fun h => hD (hfac _ _ h hw ha).2
    simp [rho, op, hD, h1]

include h0 in
theorem el_ne (w : {w : List α // w ∈ D \ A}) : w.1 ≠ [] := by
  intro h
  have := (Finset.mem_sdiff.1 w.2).1
  rw [h] at this
  exact h0 this

/-- The semigroup attached to `p`. -/
def sg (p : A → J) : Semigroup (El D A) where
  mul := op hJ p
  mul_assoc := by
    intro x y z
    change op hJ p (op hJ p x y) z = op hJ p x (op hJ p y z)
    rcases x with _ | u
    · simp [op]
    rcases y with _ | v
    · simp [op]
    rcases z with _ | w
    · have : ∀ x : El D A, op hJ p x none = none := by intro x; cases x <;> rfl
      rw [this, this, this]
    · have hu := el_ne h0 u
      have hv := el_ne h0 v
      have hw := el_ne h0 w
      change op hJ p (rho hJ p (u.1 ++ v.1)) (some w) = op hJ p (some u) (rho hJ p (v.1 ++ w.1))
      rw [op_left hJ hfac hA1 p _ (by simp [hu]) w hw,
        op_right hJ hfac hA2 p _ (by simp [hv]) u hu, List.append_assoc]

include hA1 hA2 h0 hfac in
theorem words_bound {k : ℕ} (l : Fin k → α) (hl : Function.Injective l)
    (hsurj : ∀ a, ∃ i, l i = a) (hJ : J ⊆ D \ A)
    (hs : ∀ a, [a] ∈ D \ A) (hAD : A ⊆ D) (hne : J.Nonempty) (hlJ : ∀ w ∈ J, 2 ≤ w.length) :
    J.card ^ A.card ≤ ((D \ A).card + 1) ^ k * upToIso (exactly k ((D \ A).card + 1)) := by
  classical
  let g : Fin k → El D A := fun i => some ⟨[l i], hs (l i)⟩
  have step : ∀ (a : α) (w : List α), w ≠ [] → a :: w ∈ D → ∃ h : w ∈ D \ A,
      ∀ p : A → J, op hJ p (some ⟨[a], hs a⟩) (some ⟨w, h⟩) = rho hJ p (a :: w) := by
    intro a w hw haw
    have h1 : w ∈ D := (hfac [a] w (by simpa using haw) (by simp) hw).2
    have h2 : w ∉ A := fun h => hA2 w [a] (Or.inl h) (by simp) (by simpa using haw)
    exact ⟨Finset.mem_sdiff.2 ⟨h1, h2⟩, fun p => rfl⟩
  have e : El D A ≃ Fin ((D \ A).card + 1) :=
    Fintype.equivFinOfCardEq (by simp [El])
  have key := marked e (fun p : A → J => sg hJ h0 hfac hA1 hA2 p) g ?_ ?_ ?_ ?_
  · simpa using key
  · intro i j h
    simp only [g, Option.some.injEq, Subtype.mk.injEq, List.cons.injEq, and_true] at h
    exact hl h
  · intro p
    let _ := sg hJ h0 hfac hA1 hA2 p
    have hw : ∀ (w : List α) (h : w ∈ D \ A),
        (some ⟨w, h⟩ : El D A) ∈ Subsemigroup.closure (Set.range g) := by
      intro w
      induction w with
      | nil => intro h; exact absurd (Finset.mem_sdiff.1 h).1 h0
      | cons a w ih =>
        intro h
        have ha : (some ⟨[a], hs a⟩ : El D A) ∈ Subsemigroup.closure (Set.range g) := by
          obtain ⟨i, rfl⟩ := hsurj a
          exact Subsemigroup.subset_closure ⟨i, rfl⟩
        by_cases hw : w = []
        · subst hw; exact ha
        · obtain ⟨h1, h2⟩ := step a w hw (Finset.mem_sdiff.1 h).1
          have h3 := Subsemigroup.mul_mem _ ha (ih h1)
          have h4 : (some ⟨[a], hs a⟩ : El D A) * some ⟨w, h1⟩ = some ⟨a :: w, h⟩ := by
            refine (h2 p).trans ?_
            simp [rho, (Finset.mem_sdiff.1 h).1, (Finset.mem_sdiff.1 h).2]
          rwa [h4] at h3
    rw [eq_top_iff]
    rintro (_ | w) -
    · obtain ⟨j, hj⟩ := hne
      have h3 := Subsemigroup.mul_mem _ (hw j (hJ hj)) (hw j (hJ hj))
      have h4 : (some ⟨j, hJ hj⟩ : El D A) * some ⟨j, hJ hj⟩ = none := by
        have : j ++ j ∉ D := hA1 j j (Or.inr hj) (el_ne h0 ⟨j, hJ hj⟩)
        change rho hJ p (j ++ j) = none
        simp [rho, this]
      rwa [h4] at h3
    · exact hw w.1 w.2
  · intro p i a b h
    change op hJ p a b = g i at h
    rcases a with _ | u
    · simp [op, g] at h
    rcases b with _ | v
    · simp [op, g] at h
    have hu := el_ne h0 u
    have hv := el_ne h0 v
    have hlen : 2 ≤ (u.1 ++ v.1).length := by
      have := List.length_pos_iff.2 hu
      have := List.length_pos_iff.2 hv
      simp; omega
    change rho hJ p (u.1 ++ v.1) = g i at h
    unfold rho at h
    split_ifs at h with h1 h2
    · simp only [g, Option.some.injEq, Subtype.mk.injEq] at h
      have h5 := hlJ _ (p ⟨_, h2⟩).2
      rw [h] at h5
      simp at h5
    · simp only [g, Option.some.injEq, Subtype.mk.injEq] at h
      rw [h] at hlen
      simp at hlen
  · intro p q φ hφm hφ
    have hmul : ∀ x y, φ (op hJ p x y) = op hJ q (φ x) (φ y) :=
      fun x y => hφm x y
    have hφ' : ∀ a, φ (some ⟨[a], hs a⟩) = some ⟨[a], hs a⟩ := by
      intro a
      obtain ⟨i, rfl⟩ := hsurj a
      exact hφ i
    have hw : ∀ (w : List α) (h : w ∈ D \ A), φ (some ⟨w, h⟩) = some ⟨w, h⟩ := by
      intro w
      induction w with
      | nil => intro h; exact absurd (Finset.mem_sdiff.1 h).1 h0
      | cons a w ih =>
        intro h
        by_cases hw : w = []
        · subst hw; exact hφ' a
        · obtain ⟨h1, h2⟩ := step a w hw (Finset.mem_sdiff.1 h).1
          have h3 := hmul (some ⟨[a], hs a⟩) (some ⟨w, h1⟩)
          rw [hφ', ih h1, h2, h2] at h3
          simpa [rho, (Finset.mem_sdiff.1 h).1, (Finset.mem_sdiff.1 h).2] using h3
    funext ⟨w, hwA⟩
    have hwD : w ∈ D := by
      exact hAD hwA
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (fun h => h0 (h ▸ hwD) : w ≠ [])
    have ht : t ≠ [] := by
      rintro rfl
      exact (Finset.mem_sdiff.1 (hs a)).2 hwA
    obtain ⟨h1, h2⟩ := step a t ht hwD
    have h3 := hmul (some ⟨[a], hs a⟩) (some ⟨t, h1⟩)
    rw [hφ', hw, h2, h2] at h3
    have h4 : ∀ r : A → J, rho hJ r (a :: t) = some ⟨(r ⟨_, hwA⟩).1, hJ (r ⟨_, hwA⟩).2⟩ := by
      intro r; simp [rho, hwD, hwA]
    rw [h4, h4, hw] at h3
    simp only [Option.some.injEq, Subtype.mk.injEq] at h3
    exact Subtype.ext h3

end words

/-! ### The word set -/

section dset
variable {k : ℕ} (β : Bool → Fin k)

/-- Words of length `l` in the two letters `β false`, `β true`. -/
def lev (l : ℕ) : Finset (List (Fin k)) :=
  Finset.univ.image (fun f : Fin l → Bool => (List.ofFn f).map β)

theorem mem_lev (l : ℕ) (w : List (Fin k)) : w ∈ lev β l ↔ w.length = l ∧ ∀ x ∈ w, ∃ b, β b = x := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 h
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨b, -, hb⟩ := List.mem_map.1 hx
    exact ⟨b, hb⟩
  · rintro ⟨rfl, h⟩
    have : ∃ u : List Bool, u.map β = w := by
      induction w with
      | nil => exact ⟨[], rfl⟩
      | cons a w ih =>
        obtain ⟨u, hu⟩ := ih (fun x hx => h x (by simp [hx]))
        obtain ⟨b, hb⟩ := h a (by simp)
        exact ⟨b :: u, by simp [hu, hb]⟩
    obtain ⟨u, rfl⟩ := this
    have hl : u.length = (u.map β).length := by simp
    refine Finset.mem_image.2 ⟨fun i => u.get (Fin.cast hl.symm i), Finset.mem_univ _, ?_⟩
    congr 1
    apply List.ext_get
    · simp
    · intro i h1 h2; simp

theorem card_lev_le (l : ℕ) : (lev β l).card ≤ 2 ^ l :=
  Finset.card_image_le.trans (by simp)

theorem card_lev (hβ : Function.Injective β) (l : ℕ) : (lev β l).card = 2 ^ l := by
  unfold lev
  rw [Finset.card_image_of_injective]
  · simp
  · intro f g h
    exact List.ofFn_injective (List.map_injective_iff.2 hβ h)

/-- Single letters, short words in two letters, powers of `β false`. -/
def DD (m M : ℕ) : Finset (List (Fin k)) :=
  ((Finset.univ.image (fun i : Fin k => [i])) ∪ (Finset.Icc 1 m).biUnion (lev β)) ∪
    (Finset.Icc 1 M).image (fun i => List.replicate i (β false))

theorem mem_DD (m M : ℕ) (w : List (Fin k)) : w ∈ DD β m M ↔
    w.length = 1 ∨ (1 ≤ w.length ∧ w.length ≤ m ∧ ∀ x ∈ w, ∃ b, β b = x) ∨
    (1 ≤ w.length ∧ w.length ≤ M ∧ ∀ x ∈ w, x = β false) := by
  unfold DD
  rw [Finset.mem_union, Finset.mem_union, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, List.length_eq_one_iff]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  · simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_lev]
    constructor
    · rintro ⟨l, ⟨h1, h2⟩, rfl, h⟩; exact ⟨h1, h2, h⟩
    · rintro ⟨h1, h2, h⟩; exact ⟨_, ⟨h1, h2⟩, rfl, h⟩
  · simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      refine ⟨by simpa using h1, by simpa using h2, fun x hx => (List.mem_replicate.1 hx).2⟩
    · rintro ⟨h1, h2, h⟩
      exact ⟨w.length, ⟨h1, h2⟩, (List.eq_replicate_iff.2 ⟨rfl, h⟩).symm⟩

theorem DD_zero (m : ℕ) : (DD β m 0).card ≤ k + 2 ^ (m + 1) := by
  have h1 : (Finset.univ.image (fun i : Fin k => [i])).card ≤ k :=
    Finset.card_image_le.trans (by simp)
  have h2 : ((Finset.Icc 1 m).biUnion (lev β)).card ≤ 2 ^ (m + 1) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum (fun l _ => card_lev_le β l)).trans ?_
    refine (Finset.sum_le_sum_of_subset (t := Finset.range (m + 1)) ?_).trans ?_
    · intro x hx; simp at hx ⊢; omega
    · have := Nat.geomSum_lt (m := 2) (n := m + 1) (s := Finset.range (m + 1)) le_rfl
        (by intro x hx; simpa using hx)
      exact this.le
  unfold DD
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (Finset.univ.image (fun i : Fin k => [i]))
    ((Finset.Icc 1 m).biUnion (lev β))
  simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.image_empty, Finset.card_empty]
  omega

theorem DD_succ (m M : ℕ) : (DD β m (M + 1)).card ≤ (DD β m M).card + 1 := by
  have : DD β m (M + 1) ⊆ insert (List.replicate (M + 1) (β false)) (DD β m M) := by
    intro w hw
    rw [Finset.mem_insert, mem_DD]
    rw [mem_DD] at hw
    rcases hw with h | h | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · by_cases h4 : w.length = M + 1
      · exact Or.inl (List.eq_replicate_iff.2 ⟨h4, h3⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h1, by omega, h3⟩))
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

theorem DD_ge (m M : ℕ) : M ≤ (DD β m M).card := by
  have h : ((Finset.Icc 1 M).image (fun i => List.replicate i (β false))).card = M := by
    rw [Finset.card_image_of_injective _ (List.replicate_left_injective _)]; simp
  calc M = _ := h.symm
    _ ≤ _ := Finset.card_le_card Finset.subset_union_right

theorem DD_ivt (m t : ℕ) (h : (DD β m 0).card ≤ t) : ∃ M, (DD β m M).card = t := by
  classical
  have hex : ∃ M, t ≤ (DD β m M).card := ⟨t, DD_ge β m t⟩
  have h1 := Nat.find_spec hex
  rcases hM : Nat.find hex with _ | M
  · rw [hM] at h1; exact ⟨0, by omega⟩
  · have h2 := Nat.find_min hex (m := M) (by omega)
    rw [hM] at h1
    have := DD_succ β m M
    exact ⟨M + 1, by omega⟩

/-- Words `b z c` with `b = β true` and `z` of length `l` in the two letters. -/
def ends (l : ℕ) (c : Fin k) : Finset (List (Fin k)) :=
  (lev β l).image (fun z => β true :: (z ++ [c]))

theorem ends_card (hβ : Function.Injective β) (l : ℕ) (c : Fin k) :
    (ends β l c).card = 2 ^ l := by
  unfold ends
  rw [Finset.card_image_of_injective, card_lev β hβ]
  intro u v h
  simpa using h

theorem ends_prop (l : ℕ) (b : Bool) (w : List (Fin k)) (hw : w ∈ ends β l (β b)) :
    w.length = l + 2 ∧ β true ∈ w ∧ w.getLast? = some (β b) ∧ ∀ x ∈ w, ∃ b, β b = x := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
  rw [mem_lev] at hz
  refine ⟨by simp [hz.1], by simp, by simp [List.getLast?_cons], ?_⟩
  intro x hx
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl
  · exact ⟨_, rfl⟩
  · exact hz.2 x hx
  · exact ⟨_, rfl⟩

theorem lower_words (hβ : Function.Injective β) (l n : ℕ) (hn : k + 2 ^ (l + 3) ≤ n) :
    (2 ^ l) ^ (2 ^ l) ≤ n ^ k * upToIso (exactly k n) := by
  have hp : 0 < 2 ^ l := by positivity
  have hp3 : 0 < 2 ^ (l + 3) := by positivity
  obtain ⟨M, hM⟩ := DD_ivt β (l + 2) (n - 1 + 2 ^ l) ((DD_zero β (l + 2)).trans (by
    have : l + 2 + 1 = l + 3 := rfl
    rw [this]; omega))
  have hft : β true ≠ β false := fun h => by simpa using hβ h
  let A := ends β l (β true)
  let J := ends β l (β false)
  have hsub : ∀ b, ends β l (β b) ⊆ DD β (l + 2) M := by
    intro b w hw
    obtain ⟨h1, h2, h3, h4⟩ := ends_prop β l b w hw
    rw [mem_DD]
    exact Or.inr (Or.inl ⟨by omega, by omega, h4⟩)
  have hAJ : ∀ w, w ∈ A ∨ w ∈ J → w.length = l + 2 ∧ β true ∈ w := by
    rintro w (h | h)
    · exact ⟨(ends_prop β l _ w h).1, (ends_prop β l _ w h).2.1⟩
    · exact ⟨(ends_prop β l _ w h).1, (ends_prop β l _ w h).2.1⟩
  have hbig : ∀ w : List (Fin k), l + 2 < w.length → β true ∈ w → w ∉ DD β (l + 2) M := by
    intro w h1 h2 h3
    rw [mem_DD] at h3
    rcases h3 with h | h | h
    · omega
    · omega
    · exact hft (h.2.2 _ h2)
  have hcard : (DD β (l + 2) M \ A).card + 1 = n := by
    rw [Finset.card_sdiff_of_subset (hsub true), hM, ends_card β hβ]
    omega
  have key := words_bound (D := DD β (l + 2) M) (A := A) (J := J)
    (by rw [mem_DD]; simp)
    (by
      intro u v h hu hv
      have hu' := List.length_pos_iff.2 hu
      have hv' := List.length_pos_iff.2 hv
      rw [mem_DD, List.length_append] at h
      rw [mem_DD, mem_DD]
      rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · omega
      · exact ⟨Or.inr (Or.inl ⟨hu', by omega, fun x hx => h3 x (by simp [hx])⟩),
          Or.inr (Or.inl ⟨hv', by omega, fun x hx => h3 x (by simp [hx])⟩)⟩
      · exact ⟨Or.inr (Or.inr ⟨hu', by omega, fun x hx => h3 x (by simp [hx])⟩),
          Or.inr (Or.inr ⟨hv', by omega, fun x hx => h3 x (by simp [hx])⟩)⟩)
    (by
      intro w u hw hu
      have hu' := List.length_pos_iff.2 hu
      obtain ⟨h1, h2⟩ := hAJ w hw
      exact hbig _ (by simp; omega) (by simp [h2]))
    (by
      intro w u hw hu
      have hu' := List.length_pos_iff.2 hu
      obtain ⟨h1, h2⟩ := hAJ w hw
      exact hbig _ (by simp; omega) (by simp [h2]))
    (k := k) id Function.injective_id (fun a => ⟨a, rfl⟩)
    (by
      intro w hw
      refine Finset.mem_sdiff.2 ⟨hsub false hw, fun h => ?_⟩
      have h1 := (ends_prop β l _ w hw).2.2.1
      have h2 := (ends_prop β l _ w h).2.2.1
      rw [h1] at h2
      exact hft (Option.some.inj h2).symm)
    (by
      intro a
      refine Finset.mem_sdiff.2 ⟨by rw [mem_DD]; simp, fun h => ?_⟩
      have := (ends_prop β l _ _ h).1
      simp at this)
    (hsub true)
    (by rw [← Finset.card_pos, ends_card β hβ]; exact hp)
    (by intro w hw; rw [(ends_prop β l _ w hw).1]; omega)
  rw [hcard, ends_card β hβ, ends_card β hβ] at key
  exact key

end dset

/-! ### Asymptotics -/

theorem lower_real (k : ℕ) (hk : 1 < k) (n : ℕ) (h1 : 1024 ≤ n) (h2 : 128 * k ≤ n) :
    (n : ℝ) ^ ((1 / 128 : ℝ) * n) ≤ (upToIso (exactly k n) : ℝ) := by
  let β : Bool → Fin k := fun b => if b then ⟨1, hk⟩ else ⟨0, by omega⟩
  have hβ : Function.Injective β := by
    intro a b h
    cases a <;> cases b <;> simp [β] at h ⊢
  set L := Nat.log 2 n with hL
  have hL1 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hL2 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hL3 : 10 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact h1)
  obtain ⟨l, hl⟩ : ∃ l, L = l + 4 := ⟨L - 4, by omega⟩
  rw [hl] at hL1 hL2
  have e1 : 2 ^ (l + 4) = 16 * 2 ^ l := by ring
  have e2 : 2 ^ (l + 4 + 1) = 32 * 2 ^ l := by ring
  have e3 : 2 ^ (l + 3) = 8 * 2 ^ l := by ring
  have hw := lower_words β hβ l n (by omega)
  set K := 2 ^ l with hK
  have hKn : n < 32 * K := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hKR : (n : ℝ) < 32 * K := by exact_mod_cast hKn
  have hsq : (n : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : (1024 : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hhalf : (n : ℝ) ^ (1 / 2 : ℝ) ≤ K := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨hK0, hsq⟩
  have hw' : (K : ℝ) ^ K ≤ (n : ℝ) ^ k * (upToIso (exactly k n) : ℝ) := by exact_mod_cast hw
  have h5 : (n : ℝ) ^ ((1 / 2 : ℝ) * K) ≤ (K : ℝ) ^ K := by
    rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hhalf _
  have h6 : (n : ℝ) ^ ((1 / 128 : ℝ) * n) * (n : ℝ) ^ k ≤ (n : ℝ) ^ ((1 / 2 : ℝ) * K) := by
    rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have : (128 : ℝ) * k ≤ n := by exact_mod_cast h2
    linarith
  have h7 : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have h8 := (h6.trans h5).trans hw'
  rw [mul_comm ((n : ℝ) ^ k)] at h8
  exact le_of_mul_le_mul_right h8 h7

theorem growth_of (k : ℕ) (hk : 1 < k) (f : ℕ → ℕ)
    (h1 : ∀ n, upToIso (exactly k n) ≤ f n) (h2 : ∀ n, f n ≤ (atMost k n).ncard) : Growth f := by
  have hlow : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ ((1 / 128 : ℝ) * n) ≤ (f n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1024, Filter.eventually_ge_atTop (128 * k)]
      with n a b
    exact (lower_real k hk n a b).trans (by exact_mod_cast h1 n)
  refine ⟨?_, 1 / 128, 2 * k, by norm_num, ?_⟩
  · intro B
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 128 : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlow, ht.eventually_gt_atTop |B|, Filter.eventually_ge_atTop 1] with n a b c
    refine lt_of_lt_of_le ?_ a
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    calc B ^ n ≤ |B ^ n| := le_abs_self _
      _ = |B| ^ n := abs_pow B n
      _ < _ := pow_lt_pow_left₀ b (abs_nonneg _) (by omega)
  · filter_upwards [hlow, Filter.eventually_ge_atTop 1] with n a c
    refine ⟨a, ?_⟩
    have h3 : (f n : ℝ) ≤ (n : ℝ) ^ (k + n * k) := by
      exact_mod_cast (h2 n).trans (upper k n c)
    refine h3.trans ?_
    rw [← Real.rpow_natCast]
    have c' : (1 : ℝ) ≤ n := by exact_mod_cast c
    apply Real.rpow_le_rpow_of_exponent_le c'
    push_cast
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith

theorem upToIso_le {n : ℕ} (A : Set (Semigroup (Fin n))) : upToIso A ≤ A.ncard :=
  Set.ncard_image_le (Set.toFinite A)

theorem ex_sub (k n : ℕ) : exactly k n ⊆ atMost k n := fun _ h => h.1

theorem upToIso_mono {n : ℕ} {A B : Set (Semigroup (Fin n))} (h : A ⊆ B) :
    upToIso A ≤ upToIso B :=
  Set.ncard_le_ncard (Set.image_mono h) ((Set.toFinite B).image _)

end OMA.P_mo_171968_c2

theorem OMA.solution : type_of% @OMA.S_mo_171968_c2.main := by
  intro k hk
  open OMA.S_mo_171968_c2 OMA.P_mo_171968_c2 in
  exact ⟨growth_of k hk _ (fun n => upToIso_mono (ex_sub k n)) (fun n => upToIso_le _),
    growth_of k hk _ (fun n => (upToIso_mono (ex_sub k n)).trans (upToIso_le _)) (fun n => le_rfl),
    growth_of k hk _ (fun n => le_rfl) (fun n => (upToIso_mono (ex_sub k n)).trans (upToIso_le _)),
    growth_of k hk _ (fun n => upToIso_le _)
      (fun n => Set.ncard_le_ncard (ex_sub k n) (Set.toFinite _))⟩
