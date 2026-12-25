import OMAStatements.S_mo_176900
import Mathlib

-- Reduction mo-176900.R1 of The (global) theory of Borel equivalence relations
-- Credit: @SirMacke

/-!
# Undecidability of the Borel reducibility order from a uniform coding of finite digraphs

H1 is the descriptive set theoretic part: finite digraphs are coded in the degrees by fixed
first-order formulas with parameters. H2 is the classical theorem of Trakhtenbrot and Church for one
binary relation. The file proves the rest: a first-order interpretation with parameters gives a
translation of sentences that is computable on the codes used in the statement.
-/

namespace OMA.R_mo_176900_R1

open FirstOrder OMA.S_mo_176900

/-- Coding of finite digraphs in the Borel reducibility order, uniformly in finitely many parameters. -/
def H1 : Prop :=
  letI : Language.order.Structure Degree := Language.orderStructure Degree
  ∃ (k d : ℕ) (δ : Language.order.Formula (Fin k ⊕ Fin d))
    (η ε : Language.order.Formula (Fin k ⊕ (Fin d ⊕ Fin d))),
    ∀ (n : ℕ) (R : Fin (n + 1) → Fin (n + 1) → Prop),
      ∃ (p : Fin k → Degree)
        (π : {x : Fin d → Degree // δ.Realize (Sum.elim p x)} → Fin (n + 1)),
        Function.Surjective π ∧ ∀ x y,
          (η.Realize (Sum.elim p (Sum.elim x.1 y.1)) ↔ π x = π y) ∧
          (ε.Realize (Sum.elim p (Sum.elim x.1 y.1)) ↔ R (π x) (π y))

/-- Trakhtenbrot and Church: sentences on one binary relation that hold in every nonempty structure
cannot be computably separated from those that fail in some finite one. -/
def H2 : Prop :=
  ¬ ∃ S : ℕ → Prop, ComputablePred S ∧
    (∀ φ : Language.order.Sentence,
      (∀ (V : Type) [Nonempty V] (R : V → V → Prop),
        @Language.Sentence.Realize Language.order V (@Language.orderStructure V ⟨R⟩) φ) →
      S (sentenceCode φ)) ∧
    (∀ (φ : Language.order.Sentence) (n : ℕ) (R : Fin (n + 1) → Fin (n + 1) → Prop),
      ¬ @Language.Sentence.Realize Language.order (Fin (n + 1)) (@Language.orderStructure _ ⟨R⟩) φ →
      ¬ S (sentenceCode φ))

/-- Redirecting tuples outside the domain formula to a default tuple. -/
lemma total {k d : ℕ} (δ : Language.order.Formula (Fin k ⊕ Fin d))
    (ρ : Language.order.Formula (Fin k ⊕ (Fin d ⊕ Fin d))) :
    ∃ ρ' : Language.order.Formula (Fin (k + d) ⊕ (Fin d ⊕ Fin d)),
      ∀ (M : Type) [Language.order.Structure M] (p : Fin k → M) (z x y x' y' : Fin d → M),
        (δ.Realize (Sum.elim p x) → x' = x) → (¬ δ.Realize (Sum.elim p x) → x' = z) →
        (δ.Realize (Sum.elim p y) → y' = y) → (¬ δ.Realize (Sum.elim p y) → y' = z) →
        (ρ'.Realize (Sum.elim (Fin.append p z) (Sum.elim x y)) ↔
          ρ.Realize (Sum.elim p (Sum.elim x' y'))) := by
  classical
  let P (a b : Fin d → Fin (k + d) ⊕ (Fin d ⊕ Fin d)) :=
    ρ.relabel (Sum.elim (fun i => Sum.inl (Fin.castAdd d i)) (Sum.elim a b))
  let D (a : Fin d → Fin (k + d) ⊕ (Fin d ⊕ Fin d)) :=
    δ.relabel (Sum.elim (fun i => Sum.inl (Fin.castAdd d i)) a)
  let X : Fin d → Fin (k + d) ⊕ (Fin d ⊕ Fin d) := fun r => Sum.inr (Sum.inl r)
  let Y : Fin d → Fin (k + d) ⊕ (Fin d ⊕ Fin d) := fun r => Sum.inr (Sum.inr r)
  let Z : Fin d → Fin (k + d) ⊕ (Fin d ⊕ Fin d) := fun r => Sum.inl (Fin.natAdd k r)
  refine ⟨(D X ⊓ D Y ⊓ P X Y) ⊔ (D X ⊓ ∼(D Y) ⊓ P X Z) ⊔ (∼(D X) ⊓ D Y ⊓ P Z Y) ⊔
    (∼(D X) ⊓ ∼(D Y) ⊓ P Z Z), ?_⟩
  intro M _ p z x y x' y' h1 h2 h3 h4
  have hP : ∀ a b, (P a b).Realize (Sum.elim (Fin.append p z) (Sum.elim x y)) ↔
      ρ.Realize (Sum.elim p (Sum.elim
        (fun r => Sum.elim (Fin.append p z) (Sum.elim x y) (a r))
        (fun r => Sum.elim (Fin.append p z) (Sum.elim x y) (b r)))) := by
    intro a b
    rw [Language.Formula.realize_relabel]
    apply iff_of_eq; congr 1
    ext (i | i | i) <;> simp
  have hD : ∀ a, (D a).Realize (Sum.elim (Fin.append p z) (Sum.elim x y)) ↔
      δ.Realize (Sum.elim p
        (fun r => Sum.elim (Fin.append p z) (Sum.elim x y) (a r))) := by
    intro a
    rw [Language.Formula.realize_relabel]
    apply iff_of_eq; congr 1
    ext (i | i) <;> simp
  simp only [Language.Formula.realize_sup, Language.Formula.realize_inf,
    Language.Formula.realize_not, hP, hD]
  simp only [X, Y, Z, Sum.elim_inr, Sum.elim_inl, Fin.append_right]
  by_cases hx : δ.Realize (Sum.elim p x) <;> by_cases hy : δ.Realize (Sum.elim p y)
  · rw [h1 hx, h3 hy]; simp [hx, hy]
  · rw [h1 hx, h4 hy]; simp [hx, hy]
  · rw [h2 hx, h3 hy]; simp [hx, hy]
  · rw [h2 hx, h4 hy]; simp [hx, hy]

/-- The parameters code a nonempty digraph. -/
lemma guard {k d : ℕ} (η ε : Language.order.Formula (Fin (k + d) ⊕ (Fin d ⊕ Fin d))) :
    ∃ χ : Language.order.Formula (Fin (k + d)),
      ∀ (M : Type) [Language.order.Structure M] (q : Fin (k + d) → M),
        χ.Realize q ↔ ∀ x y x' y' : Fin d → M,
          η.Realize (Sum.elim q (Sum.elim x x)) ∧
          (η.Realize (Sum.elim q (Sum.elim x y)) → η.Realize (Sum.elim q (Sum.elim y x))) ∧
          (η.Realize (Sum.elim q (Sum.elim x y)) → η.Realize (Sum.elim q (Sum.elim y x')) →
            η.Realize (Sum.elim q (Sum.elim x x'))) ∧
          (η.Realize (Sum.elim q (Sum.elim x x')) → η.Realize (Sum.elim q (Sum.elim y y')) →
            ε.Realize (Sum.elim q (Sum.elim x y)) → ε.Realize (Sum.elim q (Sum.elim x' y'))) := by
  classical
  let P (ρ : Language.order.Formula (Fin (k + d) ⊕ (Fin d ⊕ Fin d))) (a b : Fin 4) :
      Language.order.Formula (Fin (k + d) ⊕ (Fin 4 × Fin d)) :=
    ρ.relabel (Sum.elim Sum.inl (Sum.elim (fun r => Sum.inr (a, r)) (fun r => Sum.inr (b, r))))
  refine ⟨Language.Formula.iAlls (Fin 4 × Fin d) (P η 0 0 ⊓ ((P η 0 1).imp (P η 1 0)) ⊓
    ((P η 0 1).imp ((P η 1 2).imp (P η 0 2))) ⊓
    ((P η 0 2).imp ((P η 1 3).imp ((P ε 0 1).imp (P ε 2 3))))), ?_⟩
  intro M _ q
  have hP : ∀ ρ a b (t : Fin 4 × Fin d → M), (P ρ a b).Realize (Sum.elim q t) ↔
      ρ.Realize (Sum.elim q (Sum.elim (fun r => t (a, r)) (fun r => t (b, r)))) := by
    intro ρ a b t
    rw [Language.Formula.realize_relabel]
    apply iff_of_eq; congr 1
    ext (i | i | i) <;> simp
  rw [Language.Formula.realize_iAlls]
  constructor
  · intro h x y x' y'
    have := h (fun s => (![x, y, x', y'] s.1) s.2)
    simp only [Language.Formula.realize_inf, Language.Formula.realize_imp, hP] at this
    simpa [and_assoc] using this
  · intro h t
    have := h (fun r => t (0, r)) (fun r => t (1, r)) (fun r => t (2, r)) (fun r => t (3, r))
    simp only [Language.Formula.realize_inf, Language.Formula.realize_imp, hP]
    simpa [and_assoc] using this

lemma snoc_upd {M : Type} (n : ℕ) (w : ℕ → M) (x : M) :
    (Fin.snoc (fun i : Fin n => w i) x : Fin (n + 1) → M) =
      fun i : Fin (n + 1) => Function.update w n x i := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · have : (i : ℕ) ≠ n := by have := i.2; omega
    simp [Function.update_of_ne this]

/-- A block of universal quantifiers. -/
lemma alls [Encodable (Σ n, Language.order.Functions n)] [Encodable (Σ n, Language.order.Relations n)]
    (N d : ℕ) (θ : Language.order.BoundedFormula Empty (N + d)) :
    ∃ θ' : Language.order.BoundedFormula Empty N,
      θ'.listEncode.map Encodable.encode =
        List.replicate d 7 ++ θ.listEncode.map Encodable.encode ∧
      ∀ (M : Type) [Language.order.Structure M] (w : ℕ → M),
        θ'.Realize default (fun i : Fin N => w i) ↔
          ∀ w' : ℕ → M, (∀ i < N, w' i = w i) → θ.Realize default (fun i : Fin (N + d) => w' i) := by
  induction d with
  | zero =>
    refine ⟨θ, by simp, fun M _ w => ⟨fun h w' hw => ?_, fun h => h w fun _ _ => rfl⟩⟩
    have : (fun i : Fin (N + 0) => w' i) = fun i : Fin N => w i := funext fun i => hw i i.2
    rw [this]; exact h
  | succ d ih =>
    obtain ⟨θ', hc, hr⟩ := ih (Language.BoundedFormula.all θ)
    refine ⟨θ', ?_, fun M _ w => ?_⟩
    · rw [hc, List.replicate_succ']
      simp [Language.BoundedFormula.listEncode, Encodable.encode_inr]
    · rw [hr]
      constructor
      · intro h w' hw
        have := (Language.BoundedFormula.realize_all.1 (h w' hw)) (w' (N + d))
        rw [snoc_upd, Function.update_eq_self] at this
        exact this
      · intro h w' hw
        refine Language.BoundedFormula.realize_all.2 fun x => ?_
        rw [snoc_upd]
        exact h (Function.update w' (N + d) x) (fun i hi => by
          rw [Function.update_of_ne (by omega)]; exact hw i hi)


/-- Codes of variable tokens. -/
lemma tcode [Encodable (Σ n, Language.order.Functions n)] [Encodable (Σ n, Language.order.Relations n)]
    (m : ℕ) (i : Fin m) :
    Encodable.encode (Sum.inl ⟨m, Language.Term.var (Sum.inr i)⟩ :
      (Σ k, Language.order.Term (Empty ⊕ Fin k)) ⊕ ((Σ n, Language.order.Relations n) ⊕ ℕ)) =
      2 * Nat.pair m (Nat.pair (2 * (2 * (i : ℕ) + 1)) 0 + 1) := by
  rfl

lemma tvar {A α : Type} [Primcodable A] (N : A → ℕ) (hN : Primrec N) (g : A → α → ℕ)
    (hg : ∀ i, Primrec fun a => g a i) {n : ℕ} (t : Language.order.Term (α ⊕ Fin n)) :
    ∃ u : A → ℕ, Primrec u ∧ ∀ a, (∀ i, g a i < N a) → u a < N a + n ∧
      ∀ (M : Type) [Language.order.Structure M] (w : ℕ → M),
        t.realize (Sum.elim (fun i => w (g a i)) (fun i : Fin n => w (N a + i))) = w (u a) := by
  cases t with
  | var x =>
    rcases x with i | j
    · exact ⟨fun a => g a i, hg i, fun a h => ⟨Nat.lt_add_right _ (h i), fun M _ w => rfl⟩⟩
    · exact ⟨fun a => N a + j, Primrec.nat_add.comp hN (Primrec.const _),
        fun a h => ⟨Nat.add_lt_add_left j.2 _, fun M _ w => rfl⟩⟩
  | func f ts => exact isEmptyElim f

/-- Substituting computable variable indices in a fixed formula gives computable codes. -/
lemma inst [Encodable (Σ n, Language.order.Functions n)] [Encodable (Σ n, Language.order.Relations n)]
    {A α : Type} [Primcodable A] (N : A → ℕ) (hN : Primrec N) (g : A → α → ℕ)
    (hg : ∀ i, Primrec fun a => g a i) {n : ℕ} (ρ : Language.order.BoundedFormula α n) :
    ∃ c : A → List ℕ, Primrec c ∧ ∀ a, (∀ i, g a i < N a) →
      ∃ f : Language.order.BoundedFormula Empty (N a + n),
        f.listEncode.map Encodable.encode = c a ∧
        ∀ (M : Type) [Language.order.Structure M] (w : ℕ → M),
          f.Realize default (fun i : Fin (N a + n) => w i) ↔
            ρ.Realize (fun i => w (g a i)) (fun i : Fin n => w (N a + i)) := by
  have hT : ∀ (n : ℕ) (u : A → ℕ), Primrec u → Primrec fun a =>
      2 * Nat.pair (N a + n) (Nat.pair (2 * (2 * u a + 1)) 0 + 1) := by
    intro n u hu
    exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp
      (Primrec.nat_add.comp hN (Primrec.const n)) (Primrec.succ.comp (Primrec₂.natPair.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp
          (Primrec.nat_mul.comp (Primrec.const 2) hu))) (Primrec.const 0))))
  have hL : ∀ (n c : ℕ), Primrec fun a => 2 * (2 * (N a + n + c) + 1) + 1 := by
    intro n c
    exact Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp
        (Primrec.nat_add.comp hN (Primrec.const n)) (Primrec.const c)))))
  induction ρ with
  | @falsum n =>
    refine ⟨fun a => [2 * (2 * (N a + n + 2) + 1) + 1],
      Primrec.list_cons.comp (hL n 2) (Primrec.const []), fun a _ => ⟨.falsum, rfl, ?_⟩⟩
    intro M _ w
    exact Iff.rfl
  | @equal n t₁ t₂ =>
    obtain ⟨u₁, hu₁, h₁⟩ := tvar N hN g hg t₁
    obtain ⟨u₂, hu₂, h₂⟩ := tvar N hN g hg t₂
    refine ⟨_, Primrec.list_cons.comp (hT n u₁ hu₁) (Primrec.list_cons.comp (hT n u₂ hu₂)
      (Primrec.const [])), fun a h => ⟨.equal (.var (.inr ⟨u₁ a, (h₁ a h).1⟩))
        (.var (.inr ⟨u₂ a, (h₂ a h).1⟩)), rfl, fun M _ w => ?_⟩⟩
    have e₁ := (h₁ a h).2 M w
    have e₂ := (h₂ a h).2 M w
    simp only [Language.BoundedFormula.Realize, e₁, e₂]
    rfl
  | @rel n l R ts =>
    choose u hu h using fun i => tvar N hN g hg (ts i)
    cases R
    refine ⟨_, Primrec.list_cons.comp (Primrec.const (Encodable.encode (Sum.inr (Sum.inl
        ⟨2, Language.orderRel.le⟩) : (Σ k, Language.order.Term (Empty ⊕ Fin k)) ⊕
          ((Σ n, Language.order.Relations n) ⊕ ℕ))))
      (Primrec.list_cons.comp (hL n 0) (Primrec.list_cons.comp (hT n (u 0) (hu 0))
        (Primrec.list_cons.comp (hT n (u 1) (hu 1)) (Primrec.const [])))),
      fun a ha => ⟨.rel Language.orderRel.le (fun i => .var (.inr ⟨u i a, (h i a ha).1⟩)),
        rfl, fun M _ w => ?_⟩⟩
    have e := fun i => (h i a ha).2 M w
    simp only [Language.BoundedFormula.Realize, e]
    rfl
  | imp f₁ f₂ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih₁
    obtain ⟨c₂, hc₂, h₂⟩ := ih₂
    refine ⟨_, Primrec.list_cons.comp (Primrec.const 3) (Primrec.list_append.comp hc₁ hc₂),
      fun a h => ?_⟩
    obtain ⟨g₁, e₁, r₁⟩ := h₁ a h
    obtain ⟨g₂, e₂, r₂⟩ := h₂ a h
    refine ⟨g₁.imp g₂, ?_, fun M _ w => ?_⟩
    · simp [Language.BoundedFormula.listEncode, ← e₁, ← e₂, Encodable.encode_inr]
    · simp only [Language.BoundedFormula.realize_imp, r₁, r₂]
  | @all n f ih =>
    obtain ⟨c, hc, h'⟩ := ih
    refine ⟨_, Primrec.list_cons.comp (Primrec.const 7) hc, fun a h => ?_⟩
    obtain ⟨g₁, e₁, r₁⟩ := h' a h
    refine ⟨Language.BoundedFormula.all g₁, ?_, fun M _ w => ?_⟩
    · simp [Language.BoundedFormula.listEncode, ← e₁, Encodable.encode_inr]
    · rw [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_all]
      refine forall_congr' fun x => ?_
      have key := r₁ M (Function.update w (N a + n) x)
      rw [snoc_upd (N a + n) w x]
      refine key.trans ?_
      have k1 : (fun i => Function.update w (N a + n) x (g a i)) = fun i => w (g a i) := by
        funext i
        exact Function.update_of_ne (by have := h i; omega) _ _
      have k2 : (fun i : Fin (n + 1) => Function.update w (N a + n) x (N a + i)) =
          Fin.snoc (fun i : Fin n => w (N a + i)) x := by
        rw [snoc_upd n (fun i => w (N a + i)) x]
        funext i
        by_cases hi : (i : ℕ) = n
        · simp [hi]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne hi]
      rw [k1, k2]

lemma recast [Encodable (Σ n, Language.order.Functions n)] [Encodable (Σ n, Language.order.Relations n)]
    {a b : ℕ} (h : a = b) (g : Language.order.BoundedFormula Empty a) :
    ∃ g' : Language.order.BoundedFormula Empty b,
      g'.listEncode.map Encodable.encode = g.listEncode.map Encodable.encode ∧
      ∀ (M : Type) [Language.order.Structure M] (w : ℕ → M),
        g'.Realize default (fun i : Fin b => w i) ↔ g.Realize default (fun i : Fin a => w i) := by
  subst h
  exact ⟨g, rfl, fun _ _ _ => Iff.rfl⟩

/-- The translation along an interpretation, computed token by token. -/
lemma trans [Encodable (Σ n, Language.order.Functions n)] [Encodable (Σ n, Language.order.Relations n)]
    (K₀ K d : ℕ) (hK : K₀ ≤ K) (step : List ℕ × List ℕ → List ℕ × List ℕ) (E H : ℕ × ℕ × ℕ → List ℕ)
    (η ε : Language.order.Formula (Fin K₀ ⊕ (Fin d ⊕ Fin d)))
    (h0 : ∀ l acc, step (3 :: l, acc) = (l, acc ++ [3]))
    (h1 : ∀ l acc, step (7 :: l, acc) = (l, acc ++ List.replicate d 7))
    (hf : ∀ m l acc, step ((2 * (2 * (m + 2) + 1) + 1) :: l, acc) =
      (l, acc ++ [2 * (2 * (K + d * m + 2) + 1) + 1]))
    (he : ∀ m i j l acc, step (2 * Nat.pair m (Nat.pair (2 * (2 * i + 1)) 0 + 1) ::
      2 * Nat.pair m (Nat.pair (2 * (2 * j + 1)) 0 + 1) :: l, acc) = (l, acc ++ H (m, i, j)))
    (hr : ∀ r s m i j l acc, step ((2 * (2 * r) + 1) :: s ::
      2 * Nat.pair m (Nat.pair (2 * (2 * i + 1)) 0 + 1) ::
      2 * Nat.pair m (Nat.pair (2 * (2 * j + 1)) 0 + 1) :: l, acc) = (l, acc ++ E (m, i, j)))
    (hH : ∀ m i j, i < m → j < m → ∃ f : Language.order.BoundedFormula Empty (K + d * m),
      f.listEncode.map Encodable.encode = H (m, i, j) ∧
      ∀ (M : Type) [Language.order.Structure M] (w : ℕ → M),
        f.Realize default (fun i : Fin (K + d * m) => w i) ↔
          η.Realize (Sum.elim (fun s : Fin K₀ => w s)
            (Sum.elim (fun r : Fin d => w (K + d * i + r)) (fun r : Fin d => w (K + d * j + r)))))
    (hE : ∀ m i j, i < m → j < m → ∃ f : Language.order.BoundedFormula Empty (K + d * m),
      f.listEncode.map Encodable.encode = E (m, i, j) ∧
      ∀ (M : Type) [Language.order.Structure M] (w : ℕ → M),
        f.Realize default (fun i : Fin (K + d * m) => w i) ↔
          ε.Realize (Sum.elim (fun s : Fin K₀ => w s)
            (Sum.elim (fun r : Fin d => w (K + d * i + r)) (fun r : Fin d => w (K + d * j + r)))))
    {m : ℕ} (φ : Language.order.BoundedFormula Empty m) :
    ∃ ψ : Language.order.BoundedFormula Empty (K + d * m),
      (∀ l acc, ∃ j ≤ φ.listEncode.length,
        step^[j] (φ.listEncode.map Encodable.encode ++ l, acc) =
          (l, acc ++ ψ.listEncode.map Encodable.encode)) ∧
      ∀ (M V : Type) [Language.order.Structure M] [Language.order.Structure V]
        (σ : (Fin d → M) → V), Function.Surjective σ → ∀ w : ℕ → M,
        (∀ x y, η.Realize (Sum.elim (fun s : Fin K₀ => w s) (Sum.elim x y)) ↔ σ x = σ y) →
        (∀ x y, ε.Realize (Sum.elim (fun s : Fin K₀ => w s) (Sum.elim x y)) ↔
          Language.Structure.RelMap (L := Language.order) Language.orderRel.le ![σ x, σ y]) →
        (ψ.Realize default (fun i : Fin (K + d * m) => w i) ↔
          φ.Realize default (fun i : Fin m => σ (fun r : Fin d => w (K + d * i + r)))) := by
  have hv : ∀ {m : ℕ} (t : Language.order.Term (Empty ⊕ Fin m)), ∃ i, t = .var (.inr i) := by
    intro m t
    cases t with
    | var x => rcases x with x | i
               · exact x.elim
               · exact ⟨i, rfl⟩
    | func f ts => exact isEmptyElim f
  induction φ with
  | @falsum m =>
    refine ⟨.falsum, fun l acc => ⟨1, le_rfl, ?_⟩, fun M V _ _ σ _ w _ _ => Iff.rfl⟩
    exact hf m l acc
  | @equal m t₁ t₂ =>
    obtain ⟨i, rfl⟩ := hv t₁
    obtain ⟨j, rfl⟩ := hv t₂
    obtain ⟨f, hfc, hfr⟩ := hH m i j i.2 j.2
    refine ⟨f, fun l acc => ⟨1, by simp [Language.BoundedFormula.listEncode], ?_⟩,
      fun M V _ _ σ _ w h₁ _ => ?_⟩
    · rw [hfc]; exact he m i j l acc
    · rw [hfr, h₁]; exact Iff.rfl
  | @rel m l R ts =>
    cases R
    obtain ⟨i, hi⟩ := hv (ts 0)
    obtain ⟨j, hj⟩ := hv (ts 1)
    obtain rfl : ts = ![.var (.inr i), .var (.inr j)] := by
      funext s; fin_cases s
      · exact hi
      · exact hj
    obtain ⟨f, hfc, hfr⟩ := hE m i j i.2 j.2
    refine ⟨f, fun l acc => ⟨1, by simp [Language.BoundedFormula.listEncode], ?_⟩,
      fun M V _ _ σ _ w _ h₂ => ?_⟩
    · rw [hfc]; exact hr _ _ m i j l acc
    · rw [hfr, h₂]
      apply iff_of_eq
      change _ = Language.Structure.RelMap _ _
      congr 1
      funext s; fin_cases s <;> rfl
  | imp f₁ f₂ ih₁ ih₂ =>
    obtain ⟨g₁, s₁, r₁⟩ := ih₁
    obtain ⟨g₂, s₂, r₂⟩ := ih₂
    refine ⟨g₁.imp g₂, fun l acc => ?_, fun M V _ _ σ hσ w h₁ h₂ => ?_⟩
    · obtain ⟨j₁, hj₁, e₁⟩ := s₁ (f₂.listEncode.map Encodable.encode ++ l) (acc ++ [3])
      obtain ⟨j₂, hj₂, e₂⟩ := s₂ l (acc ++ [3] ++ g₁.listEncode.map Encodable.encode)
      refine ⟨j₂ + (j₁ + 1), by simp [Language.BoundedFormula.listEncode]; omega, ?_⟩
      have e0 : (f₁.imp f₂).listEncode.map Encodable.encode ++ l =
          3 :: (f₁.listEncode.map Encodable.encode ++ (f₂.listEncode.map Encodable.encode ++ l)) := by
        simp [Language.BoundedFormula.listEncode, Encodable.encode_inr]
      rw [e0, Function.iterate_add_apply, Function.iterate_succ_apply, h0, e₁, e₂]
      simp [Language.BoundedFormula.listEncode, Encodable.encode_inr]
    · rw [Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_imp,
        r₁ M V σ hσ w h₁ h₂, r₂ M V σ hσ w h₁ h₂]
  | @all m f ih =>
    obtain ⟨g, s, r⟩ := ih
    obtain ⟨g₀, hc₀, hr₀⟩ := recast (show K + d * (m + 1) = K + d * m + d by ring) g
    obtain ⟨g', hc, hr'⟩ := alls (K + d * m) d g₀
    rw [hc₀] at hc
    refine ⟨g', fun l acc => ?_, fun M V _ _ σ hσ w h₁ h₂ => ?_⟩
    · obtain ⟨j, hj, e⟩ := s l (acc ++ List.replicate d 7)
      refine ⟨j + 1, by simp [Language.BoundedFormula.listEncode]; omega, ?_⟩
      have e0 : f.all.listEncode.map Encodable.encode ++ l =
          7 :: (f.listEncode.map Encodable.encode ++ l) := by
        simp [Language.BoundedFormula.listEncode, Encodable.encode_inr]
      rw [e0, Function.iterate_succ_apply, h1, e, hc, List.append_assoc]
    · have agree : ∀ w' : ℕ → M, (∀ i < K + d * m, w' i = w i) →
          (g₀.Realize default (fun i : Fin (K + d * m + d) => w' i) ↔
            f.Realize default (Fin.snoc (fun i : Fin m => σ (fun r : Fin d => w (K + d * i + r)))
              (σ (fun r : Fin d => w' (K + d * m + r))) : Fin (m + 1) → V)) := by
        intro w' hw
        have hq : (fun s : Fin K₀ => w' s) = fun s : Fin K₀ => w s :=
          funext fun s => hw s (by have := s.2; omega)
        refine ((hr₀ M w').trans (r M V σ hσ w' (by rw [hq]; exact h₁) (by rw [hq]; exact h₂))).trans ?_
        apply iff_of_eq; congr 1
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          congr 1; funext r
          refine hw _ ?_
          have h3 : d * (i + 1) ≤ d * m := Nat.mul_le_mul_left d i.2
          have h4 := r.2
          rw [Nat.mul_succ] at h3
          omega
      rw [hr', Language.BoundedFormula.realize_all]
      constructor
      · intro h v
        obtain ⟨x, rfl⟩ := hσ v
        let w' : ℕ → M := fun i => if hi : i - (K + d * m) < d ∧ K + d * m ≤ i then
          x ⟨i - (K + d * m), hi.1⟩ else w i
        have hw : ∀ i < K + d * m, w' i = w i := fun i hi => dif_neg (by omega)
        have hx : (fun r : Fin d => w' (K + d * m + r)) = x := by
          funext r
          have : K + d * m + (r : ℕ) - (K + d * m) = r := by omega
          simp [w', this]
        have := (agree w' hw).1 (h w' hw)
        rwa [hx] at this
      · intro h w' hw
        exact (agree w' hw).2 (h _)


/-- The token transducer. -/
lemma step_exists (K d : ℕ) (E H : ℕ × ℕ × ℕ → List ℕ) (hE : Primrec E) (hH : Primrec H) :
    ∃ step : List ℕ × List ℕ → List ℕ × List ℕ, Primrec step ∧ (∀ acc, step ([], acc) = ([], acc)) ∧
    (∀ l acc, step (3 :: l, acc) = (l, acc ++ [3])) ∧
    (∀ l acc, step (7 :: l, acc) = (l, acc ++ List.replicate d 7)) ∧
    (∀ m l acc, step ((2 * (2 * (m + 2) + 1) + 1) :: l, acc) =
      (l, acc ++ [2 * (2 * (K + d * m + 2) + 1) + 1])) ∧
    (∀ m i j l acc, step (2 * Nat.pair m (Nat.pair (2 * (2 * i + 1)) 0 + 1) ::
      2 * Nat.pair m (Nat.pair (2 * (2 * j + 1)) 0 + 1) :: l, acc) = (l, acc ++ H (m, i, j))) ∧
    (∀ r s m i j l acc, step ((2 * (2 * r) + 1) :: s ::
      2 * Nat.pair m (Nat.pair (2 * (2 * i + 1)) 0 + 1) ::
      2 * Nat.pair m (Nat.pair (2 * (2 * j + 1)) 0 + 1) :: l, acc) = (l, acc ++ E (m, i, j))) := by
  let dm : ℕ → ℕ := fun t => (t / 2).unpair.1
  let di : ℕ → ℕ := fun t => (((t / 2).unpair.2 - 1).unpair.1) / 4
  have hdm : Primrec dm := Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
  have hdi : Primrec di := Primrec.nat_div.comp (Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))) (Primrec.const 1)))) (Primrec.const 4)
  have dmT : ∀ m i, dm (2 * Nat.pair m (Nat.pair (2 * (2 * i + 1)) 0 + 1)) = m := by
    intro m i; simp [dm]
  have diT : ∀ m i, di (2 * Nat.pair m (Nat.pair (2 * (2 * i + 1)) 0 + 1)) = i := by
    intro m i; simp [di]; omega
  let l1 : List ℕ × List ℕ → List ℕ := fun p => p.1.tail
  let l2 : List ℕ × List ℕ → List ℕ := fun p => (l1 p).tail
  let l3 : List ℕ × List ℕ → List ℕ := fun p => (l2 p).tail
  have hl1 : Primrec l1 := Primrec.list_tail.comp Primrec.fst
  have hl2 : Primrec l2 := Primrec.list_tail.comp hl1
  have hl3 : Primrec l3 := Primrec.list_tail.comp hl2
  let c : List ℕ × List ℕ → ℕ := fun p => p.1.headI
  have hc : Primrec c := Primrec.list_headI.comp Primrec.fst
  have hc4 : Primrec fun p => c p % 4 := Primrec.nat_mod.comp hc (Primrec.const 4)
  have app : ∀ {t r : List ℕ × List ℕ → List ℕ}, Primrec t → Primrec r →
      Primrec fun p => (t p, p.2 ++ r p) :=
    fun ht hr => Primrec.pair ht (Primrec.list_append.comp Primrec.snd hr)
  refine ⟨fun p => if p.1 = [] then p else if c p = 3 then (l1 p, p.2 ++ [3])
    else if c p = 7 then (l1 p, p.2 ++ List.replicate d 7)
    else if c p % 4 = 1 then
      ((l3 p).tail, p.2 ++ E (dm (l2 p).headI, di (l2 p).headI, di (l3 p).headI))
    else if c p % 4 = 3 then
      (l1 p, p.2 ++ [2 * (2 * (K + d * (c p / 4 - 2) + 2) + 1) + 1])
    else (l2 p, p.2 ++ H (dm (c p), di (c p), di (l1 p).headI)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const [])) Primrec.id ?_
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 3)) (app hl1 (Primrec.const _)) ?_
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 7)) (app hl1 (Primrec.const _)) ?_
    refine Primrec.ite (Primrec.eq.comp hc4 (Primrec.const 1)) (app (Primrec.list_tail.comp hl3)
      (hE.comp (Primrec.pair (hdm.comp (Primrec.list_headI.comp hl2))
        (Primrec.pair (hdi.comp (Primrec.list_headI.comp hl2))
          (hdi.comp (Primrec.list_headI.comp hl3)))))) ?_
    refine Primrec.ite (Primrec.eq.comp hc4 (Primrec.const 3)) (app hl1 ?_) (app hl2
      (hH.comp (Primrec.pair (hdm.comp hc) (Primrec.pair (hdi.comp hc)
        (hdi.comp (Primrec.list_headI.comp hl1))))))
    refine Primrec.list_cons.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const K) (Primrec.nat_mul.comp (Primrec.const d)
          (Primrec.nat_sub.comp (Primrec.nat_div.comp hc (Primrec.const 4)) (Primrec.const 2))))
        (Primrec.const 2)))))) (Primrec.const [])
  · intro acc; simp
  · intro l acc; simp [c, l1]
  · intro l acc; simp [c, l1]
  · intro m l acc
    have a1 : ¬ (2 * (2 * (m + 2) + 1) + 1 = 3) := by omega
    have a2 : ¬ (2 * (2 * (m + 2) + 1) + 1 = 7) := by omega
    have a3 : ¬ ((2 * (2 * (m + 2) + 1) + 1) % 4 = 1) := by omega
    have a4 : (2 * (2 * (m + 2) + 1) + 1) % 4 = 3 := by omega
    have a5 : (2 * (2 * (m + 2) + 1) + 1) / 4 - 2 = m := by omega
    simp only [c, l1, List.headI_cons, List.tail_cons, reduceCtorEq, if_false, if_neg a1, if_neg a2, if_neg a3,
      if_pos a4, a5]
  · intro m i j l acc
    have a0 := dmT m i
    have a0' := diT m i
    have a0'' := diT m j
    generalize 2 * Nat.pair m (Nat.pair (2 * (2 * j + 1)) 0 + 1) = y at *
    have ev : (2 * Nat.pair m (Nat.pair (2 * (2 * i + 1)) 0 + 1)) % 2 = 0 := by omega
    generalize 2 * Nat.pair m (Nat.pair (2 * (2 * i + 1)) 0 + 1) = x at *
    have a1 : ¬ (x = 3) := by omega
    have a2 : ¬ (x = 7) := by omega
    have a3 : ¬ (x % 4 = 1) := by omega
    have a4 : ¬ (x % 4 = 3) := by omega
    simp only [c, l1, l2, List.headI_cons, List.tail_cons, reduceCtorEq, if_false, a1, a2, a3, a4,
      a0, a0', a0'']
  · intro r s m i j l acc
    have a1 : ¬ (2 * (2 * r) + 1 = 3) := by omega
    have a2 : ¬ (2 * (2 * r) + 1 = 7) := by omega
    have a3 : (2 * (2 * r) + 1) % 4 = 1 := by omega
    simp only [c, l1, l2, l3, List.headI_cons, List.tail_cons, reduceCtorEq, if_false, a1, a2, a3,
      if_true, dmT, diT]

lemma encode_map {A : Type} [Encodable A] (l : List A) :
    Encodable.encode l = Encodable.encode (l.map Encodable.encode : List ℕ) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, Encodable.encode_list_cons, ih, Encodable.encode_nat]

/-- A first-order interpretation with parameters gives a computable translation of sentences. -/
lemma interp [Encodable (Σ n, Language.order.Functions n)] [Encodable (Σ n, Language.order.Relations n)]
    {k d : ℕ} (δ : Language.order.Formula (Fin k ⊕ Fin d))
    (η ε : Language.order.Formula (Fin k ⊕ (Fin d ⊕ Fin d))) :
    ∃ F : ℕ → ℕ, Computable F ∧ ∀ φ : Language.order.Sentence, ∃ ψ : Language.order.Sentence,
      Encodable.encode (Language.BoundedFormula.listEncode ψ) =
        F (Encodable.encode (Language.BoundedFormula.listEncode φ)) ∧
      ∀ (M : Type) [Nonempty M] [Language.order.Structure M],
        ((∀ (V : Type) [Nonempty V] (R : V → V → Prop),
          @Language.Sentence.Realize Language.order V (@Language.orderStructure V ⟨R⟩) φ) → M ⊨ ψ) ∧
        ∀ (p : Fin k → M) (V : Type) [Nonempty V] [Language.order.Structure V]
          (π : {x : Fin d → M // δ.Realize (Sum.elim p x)} → V), Function.Surjective π →
          (∀ x y, (η.Realize (Sum.elim p (Sum.elim x.1 y.1)) ↔ π x = π y) ∧
            (ε.Realize (Sum.elim p (Sum.elim x.1 y.1)) ↔
              Language.Structure.RelMap (L := Language.order) Language.orderRel.le ![π x, π y])) →
          M ⊨ ψ → V ⊨ φ := by
  classical
  obtain ⟨η', hη⟩ := total δ η
  obtain ⟨ε', hε⟩ := total δ ε
  obtain ⟨χ, hχ⟩ := guard η' ε'
  let K := 0 + (k + d)
  have hK : k + d ≤ K := by simp [K]
  obtain ⟨cχ, -, hcχ⟩ := inst (A := ℕ) (fun _ => K) (Primrec.const K)
    (fun _ (i : Fin (k + d)) => (i : ℕ)) (fun i => Primrec.const _) χ
  obtain ⟨χ', hχc, hχr⟩ := hcχ 0 (fun i => by have := i.2; omega)
  have hN : Primrec fun a : ℕ × ℕ × ℕ => K + d * a.1 :=
    Primrec.nat_add.comp (Primrec.const K) (Primrec.nat_mul.comp (Primrec.const d) Primrec.fst)
  let g : ℕ × ℕ × ℕ → (Fin (k + d) ⊕ (Fin d ⊕ Fin d)) → ℕ := fun a =>
    Sum.elim (fun s => s) (Sum.elim (fun r => K + d * a.2.1 + r) (fun r => K + d * a.2.2 + r))
  have hg : ∀ i, Primrec fun a => g a i := by
    rintro (s | r | r)
    · exact Primrec.const _
    · exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const K) (Primrec.nat_mul.comp
        (Primrec.const d) (Primrec.fst.comp Primrec.snd))) (Primrec.const _)
    · exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const K) (Primrec.nat_mul.comp
        (Primrec.const d) (Primrec.snd.comp Primrec.snd))) (Primrec.const _)
  have hgb : ∀ m i j, i < m → j < m → ∀ s, g (m, i, j) s < K + d * m := by
    intro m i j hi hj s
    have h1 : d * (i + 1) ≤ d * m := Nat.mul_le_mul_left d hi
    have h2 : d * (j + 1) ≤ d * m := Nat.mul_le_mul_left d hj
    rw [Nat.mul_succ] at h1 h2
    rcases s with s | r | r
    · have := s.2; simp only [g, Sum.elim_inl]; omega
    · have := r.2; simp only [g, Sum.elim_inl, Sum.elim_inr]; omega
    · have := r.2; simp only [g, Sum.elim_inr]; omega
  have leaf : ∀ ρ : Language.order.Formula (Fin (k + d) ⊕ (Fin d ⊕ Fin d)),
      ∃ H : ℕ × ℕ × ℕ → List ℕ, Primrec H ∧ ∀ m i j, i < m → j < m →
        ∃ f : Language.order.BoundedFormula Empty (K + d * m),
        f.listEncode.map Encodable.encode = H (m, i, j) ∧
        ∀ (M : Type) [Language.order.Structure M] (w : ℕ → M),
          f.Realize default (fun i : Fin (K + d * m) => w i) ↔
            ρ.Realize (Sum.elim (fun s : Fin (k + d) => w s)
              (Sum.elim (fun r : Fin d => w (K + d * i + r))
                (fun r : Fin d => w (K + d * j + r)))) := by
    intro ρ
    obtain ⟨H, hH, h⟩ := inst (fun a : ℕ × ℕ × ℕ => K + d * a.1) hN g hg ρ
    refine ⟨H, hH, fun m i j hi hj => ?_⟩
    obtain ⟨f, hf, hr⟩ := h (m, i, j) (hgb m i j hi hj)
    refine ⟨f, hf, fun M _ w => (hr M w).trans ?_⟩
    apply iff_of_eq
    change Language.BoundedFormula.Realize ρ _ _ = Language.BoundedFormula.Realize ρ _ _
    congr 1
    · funext s; rcases s with s | r | r <;> rfl
    · exact Subsingleton.elim _ _
  obtain ⟨H, hHp, hH⟩ := leaf η'
  obtain ⟨E, hEp, hE⟩ := leaf ε'
  obtain ⟨step, hstep, hnil, s0, s1, sf, se, sr⟩ := step_exists K d E H hEp hHp
  let F : ℕ → ℕ := fun n =>
    let L : List ℕ := (Encodable.decode (α := List ℕ) n).getD []
    Encodable.encode (List.replicate (k + d) 7 ++ (3 :: cχ 0) ++ (step^[L.length] (L, [])).2)
  have hL : Primrec fun n : ℕ => (Encodable.decode (α := List ℕ) n).getD [] :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have hF : Primrec F := Primrec.encode.comp (Primrec.list_append.comp (Primrec.const _)
    (Primrec.snd.comp (Primrec.nat_iterate (Primrec.list_length.comp hL)
      (Primrec.pair hL (Primrec.const [])) (hstep.comp Primrec.snd).to₂)))
  refine ⟨F, hF.to_comp, fun φ => ?_⟩
  obtain ⟨φ', hs, hsem⟩ := trans (k + d) K d hK step E H η' ε' s0 s1 sf se sr hH hE φ
  obtain ⟨ψ, hψc, hψr⟩ := alls 0 (k + d) (Language.BoundedFormula.imp χ' φ')
  refine ⟨ψ, ?_, fun M _ _ => ?_⟩
  · obtain ⟨j, hj, e⟩ := hs [] []
    have hfin : step^[(Language.BoundedFormula.listEncode φ).length]
        ((Language.BoundedFormula.listEncode φ).map Encodable.encode, []) =
        ([], φ'.listEncode.map Encodable.encode) := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hj
      simp only [List.append_nil, List.nil_append] at e
      rw [ht, Function.iterate_add_apply, e]
      exact Function.iterate_fixed (hnil _) t
    rw [encode_map, hψc, encode_map (Language.BoundedFormula.listEncode φ)]
    simp only [F, Encodable.encodek, Option.getD_some, List.length_map, hfin]
    congr 1
    simp [Language.BoundedFormula.listEncode, hχc, Encodable.encode_inr]
  have hψM : ∀ w : ℕ → M, (M ⊨ ψ) ↔ ∀ w' : ℕ → M,
      (χ.Realize (fun i : Fin (k + d) => w' i) → φ'.Realize default (fun i : Fin (K + d * 0) => w' i)) := by
    intro w
    have h1 : (M ⊨ ψ) ↔ Language.BoundedFormula.Realize ψ default (fun i : Fin 0 => w i) := by
      apply iff_of_eq
      change Language.BoundedFormula.Realize ψ _ _ = _
      congr 1; exact Subsingleton.elim _ _
    rw [h1, hψr]
    refine forall_congr' fun w' => ?_
    rw [Language.BoundedFormula.realize_imp]
    have h2 : χ'.Realize default (fun i : Fin (0 + (k + d)) => w' i) ↔
        χ.Realize (fun i : Fin (k + d) => w' i) := by
      refine (hχr M w').trans (iff_of_eq ?_)
      change Language.BoundedFormula.Realize χ _ _ = Language.BoundedFormula.Realize χ _ _
      congr 1; exact Subsingleton.elim _ _
    rw [h2]
    exact ⟨fun h => h (fun i hi => absurd hi (Nat.not_lt_zero i)), fun h _ => h⟩
  have fin0 : ∀ (V : Type) [Language.order.Structure V] (v : Fin 0 → V),
      Language.BoundedFormula.Realize φ default v ↔ V ⊨ φ := by
    intro V _ v
    apply iff_of_eq
    change _ = Language.BoundedFormula.Realize φ _ _
    congr 1; exact Subsingleton.elim _ _
  obtain ⟨m₀⟩ := (inferInstance : Nonempty M)
  constructor
  · intro hval
    refine (hψM fun _ => m₀).2 fun w' hw => ?_
    rw [hχ] at hw
    let S : Setoid (Fin d → M) :=
      { r := fun x y => η'.Realize (Sum.elim (fun i : Fin (k + d) => w' i) (Sum.elim x y))
        iseqv := ⟨fun x => (hw x x x x).1, fun {x y} h => (hw x y x x).2.1 h,
          fun {x y z} h h' => (hw x y z x).2.2.1 h h'⟩ }
    let R : Quotient S → Quotient S → Prop := fun a b =>
      ε'.Realize (Sum.elim (fun i : Fin (k + d) => w' i) (Sum.elim a.out b.out))
    let _ : Language.order.Structure (Quotient S) := @Language.orderStructure _ ⟨R⟩
    have hout : ∀ x, S.r x (Quotient.mk S x).out := fun x => S.symm (Quotient.mk_out x)
    have := hsem M (Quotient S) (Quotient.mk S) Quotient.mk_surjective w'
      (fun x y => (Quotient.eq (r := S)).symm)
      (fun x y => ⟨fun h => (hw x y _ _).2.2.2 (hout x) (hout y) h,
        fun h => (hw _ _ x y).2.2.2 (S.symm (hout x)) (S.symm (hout y)) h⟩)
    refine this.2 ((fin0 _ _).2 ?_)
    have : Nonempty (Quotient S) := ⟨Quotient.mk S fun _ => m₀⟩
    exact hval (Quotient S) R
  · intro p V _ _ π hπ hc hM
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨⟨z, hz⟩, -⟩ := hπ v₀
    have hex : ∀ x : Fin d → M, ∃ x' : {x : Fin d → M // δ.Realize (Sum.elim p x)},
        (δ.Realize (Sum.elim p x) → x'.1 = x) ∧ (¬ δ.Realize (Sum.elim p x) → x'.1 = z) := by
      intro x
      by_cases hx : δ.Realize (Sum.elim p x)
      · exact ⟨⟨x, hx⟩, fun _ => rfl, fun h => absurd hx h⟩
      · exact ⟨⟨z, hz⟩, fun h => absurd h hx, fun _ => rfl⟩
    choose f hf1 hf2 using hex
    let w : ℕ → M := fun i => if h : i < k + d then Fin.append p z ⟨i, h⟩ else m₀
    have hw : (fun i : Fin (k + d) => w i) = Fin.append p z := by
      funext i; simp [w]
    have hE' : ∀ x y, η'.Realize (Sum.elim (Fin.append p z) (Sum.elim x y)) ↔ π (f x) = π (f y) :=
      fun x y => (hη M p z x y _ _ (hf1 x) (hf2 x) (hf1 y) (hf2 y)).trans (hc _ _).1
    have hR' : ∀ x y, ε'.Realize (Sum.elim (Fin.append p z) (Sum.elim x y)) ↔
        Language.Structure.RelMap (L := Language.order) Language.orderRel.le ![π (f x), π (f y)] :=
      fun x y => (hε M p z x y _ _ (hf1 x) (hf2 x) (hf1 y) (hf2 y)).trans (hc _ _).2
    have hsur : Function.Surjective fun x => π (f x) := by
      intro v
      obtain ⟨x, rfl⟩ := hπ v
      exact ⟨x.1, congrArg π (Subtype.ext (hf1 x.1 x.2))⟩
    have h1 := (hψM fun _ => m₀).1 hM w (by
      rw [hw, hχ]
      intro x y x' y'
      simp only [hE', hR']
      exact ⟨trivial, fun h => h.symm, fun h h' => h.trans h',
        fun h h' h'' => by rwa [← h, ← h']⟩)
    exact (fin0 _ _).1 ((hsem M V _ hsur w (by rw [hw]; exact hE') (by rw [hw]; exact hR')).1 h1)

lemma sentenceCode_injective : Function.Injective sentenceCode := by
  intro φ ψ h
  unfold sentenceCode at h
  have h1 := @Encodable.encode_injective _ (_) _ _ h
  have h2 := @Language.BoundedFormula.listEncode_sigma_injective Language.order Empty
    ⟨0, φ⟩ ⟨0, ψ⟩ h1
  simpa using h2

lemma degree_nonempty : Nonempty Degree := by
  refine ⟨toAntisymmetrization (· ≤ ·) (⟨⊤, ?_⟩ : BorelEquivalence)⟩
  have h : {p : Cantor × Cantor | (⊤ : Setoid Cantor).r p.1 p.2} = Set.univ :=
    Set.eq_univ_of_forall fun _ => trivial
  rw [h]
  exact MeasurableSet.univ

theorem main : H1 → H2 → type_of% @OMA.S_mo_176900.main := by
  intro h1 h2 hc
  obtain ⟨k, d, δ, η, ε, h1⟩ := h1
  let _ : Language.order.Structure Degree := Language.orderStructure Degree
  have := degree_nonempty
  obtain ⟨F, hF, hψ⟩ := @interp (_) (_) k d δ η ε
  refine h2 ⟨_, ComputablePred.computable_of_manyOneReducible ⟨F, hF, fun _ => Iff.rfl⟩ hc, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨ψ, hcode, hreal⟩ := hψ φ
    exact ⟨ψ, (hreal Degree).1 hφ, hcode⟩
  · rintro φ n R hφ ⟨θ, hθ, hcode'⟩
    obtain ⟨ψ, hcode, hreal⟩ := hψ φ
    obtain rfl : θ = ψ := sentenceCode_injective (hcode'.trans hcode.symm)
    obtain ⟨p, π, hs, hπ⟩ := h1 n R
    exact hφ (@(hreal Degree).2 p (Fin (n + 1)) ⟨0⟩ (@Language.orderStructure _ ⟨R⟩) π hs hπ hθ)

end OMA.R_mo_176900_R1
