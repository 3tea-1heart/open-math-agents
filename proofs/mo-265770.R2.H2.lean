import OMAReductions.R_mo_265770_R2
import Mathlib

/-
Adapted for this reduction from the Lean formalization of
Bartholdi, Ionin, Kuzminskiy and Mikhailov, On the Whitehead asphericity conjecture.
https://github.com/madoka-wizard/whitehead-conjecture (0f0d9d3b44e71c25cb39fe931a04236a1318f486)
IdentitySystem and OAI/GroupTheory/Kervaire, including material from OpenAI Math
https://github.com/openai/math (0a7d702ba75db81ba09de7600adeefcd637588c1).
Apache License 2.0. Adapted module boundaries, API calls and proofs for Lean 4.33.1.
-/

-- IdentitySystem
section
/-!
# Group equations with identity exponent matrix

This module defines the coefficient map and the assertion `target`.
The proof of `identity_target` is in `IdentitySystem.Main`.
-/


namespace IdentitySystem
noncomputable section

universe u v

abbrev Word (G : Type u) [Group G] (m : Nat) :=
  Monoid.Coprod G (FreeGroup (Fin m))

variable {G : Type u} [Group G] {m : Nat}

def exponent (w : Word G m) (j : Fin m) : Int :=
  Multiplicative.toAdd
    (FreeGroup.lift (fun k : Fin m =>
      Multiplicative.ofAdd (if k = j then (1 : Int) else 0))
      (Monoid.Coprod.snd w))

@[simp] theorem exponent_one (j : Fin m) :
    exponent (1 : Word G m) j = 0 := by
  simp [exponent]

@[simp] theorem exponent_mul (x y : Word G m) (j : Fin m) :
    exponent (x * y) j = exponent x j + exponent y j := by
  simp [exponent]

@[simp] theorem exponent_inv (x : Word G m) (j : Fin m) :
    exponent x⁻¹ j = -exponent x j := by
  simp [exponent]

@[simp] theorem exponent_coefficient (g : G) (j : Fin m) :
    exponent (Monoid.Coprod.inl g : Word G m) j = 0 := by
  simp [exponent]

@[simp] theorem exponent_generator (i j : Fin m) :
    exponent (Monoid.Coprod.inr (FreeGroup.of i) : Word G m) j =
      if i = j then 1 else 0 := by
  simp [exponent]

theorem exponent_conj (a x : Word G m) (j : Fin m) :
    exponent (a * x * a⁻¹) j = exponent x j := by
  simp only [exponent_mul, exponent_inv]
  omega

/-- The assertion of the identity-matrix theorem. -/
def target (w : Fin m -> Word G m) : Prop :=
  (forall i j : Fin m, exponent (w i) j = if i = j then 1 else 0) ->
  Function.Injective (fun g : G =>
    QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))
      (Monoid.Coprod.inl g))

def coefficientMap (w : Fin m -> Word G m) :
    G →* (Word G m ⧸ Subgroup.normalClosure (Set.range w)) :=
  (QuotientGroup.mk' (Subgroup.normalClosure (Set.range w))).comp Monoid.Coprod.inl

/-- Section 2. Injectivity is equivalent to triviality of the kernel. -/
theorem injective_iff (w : Fin m -> Word G m) :
    Function.Injective (coefficientMap w) ↔
      ∀ g : G, Monoid.Coprod.inl g ∈ Subgroup.normalClosure (Set.range w) → g = 1 := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  constructor
  · intro h g hg
    apply h
    change QuotientGroup.mk _ = 1
    exact (QuotientGroup.eq_one_iff _).mpr hg
  · intro h g hg
    change g = 1
    apply h g
    change (QuotientGroup.mk (Monoid.Coprod.inl g) :
      Word G m ⧸ Subgroup.normalClosure (Set.range w)) = 1 at hg
    exact (QuotientGroup.eq_one_iff _).mp hg

/-- Unfolding the target leaves precisely the kernel condition. -/
theorem target_iff (w : Fin m → Word G m) :
    target w ↔
      ((∀ i j, exponent (w i) j = if i = j then 1 else 0) →
        ∀ g : G, Monoid.Coprod.inl g ∈ Subgroup.normalClosure (Set.range w) → g = 1) := by
  unfold target
  rw [← injective_iff]
  rfl

theorem target_empty (w : Fin 0 → Word G 0) : target w := by
  apply (target_iff w).mpr
  intro _ g hg
  have hn : Subgroup.normalClosure (Set.range w) ≤ ⊥ := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact Fin.elim0 i
  have h : (Monoid.Coprod.inl g : Word G 0) = 1 := hn hg
  simpa using congrArg (Monoid.Coprod.fst : Word G 0 →* G) h

/-- Count the disks with a specified row and orientation. -/
def diskCount {D : Type v} [Fintype D]
    (row : D → Fin m) (sign : D → Int) (i : Fin m) (s : Int) : Nat :=
  (Finset.univ.filter fun d => row d = i ∧ sign d = s).card

/-- Zero total exponent in each variable balances each row separately. -/
theorem disk_balance {D : Type v} [Fintype D]
    (w : Fin m → Word G m) (row : D → Fin m) (sign : D → Int)
    (hs : ∀ d, sign d = 1 ∨ sign d = -1)
    (hw : ∀ i j, exponent (w i) j = if i = j then 1 else 0)
    (hz : ∀ j, ∑ d, sign d * exponent (w (row d)) j = 0)
    (i : Fin m) :
    diskCount row sign i 1 = diskCount row sign i (-1) := by
  have term (d : D) : sign d * exponent (w (row d)) i =
      (if row d = i ∧ sign d = 1 then 1 else 0) -
      (if row d = i ∧ sign d = -1 then 1 else 0) := by
    rw [hw]
    rcases hs d with h | h <;> by_cases he : row d = i <;> simp [h, he]
  have h := hz i
  simp only [term, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, sub_eq_zero] at h
  exact Int.ofNat_inj.mp h

/-- The sum of the signed occurrences vanishes by the band pairing. -/
theorem sum_opposite {D : Type v} [Fintype D]
    (pair : Equiv.Perm D) (a : D → Int) (h : ∀ d, a (pair d) = -a d) :
    ∑ d, a d = 0 := by
  have he := Equiv.sum_comp pair a
  simp only [h, Finset.sum_neg_distrib] at he
  omega

/-- Section 4. The sum of the signed occurrences on each disk is the exponent
    vector of the signed row read around it. The pairing cancels the total. -/
theorem paired_disk_balance {V D : Type v} [Fintype V] [Fintype D] [DecidableEq V]
    (w : Fin m → Word G m) (row : V → Fin m) (sign : V → Int)
    (hs : ∀ v, sign v = 1 ∨ sign v = -1)
    (hw : ∀ i j, exponent (w i) j = if i = j then 1 else 0)
    (disk : D → V) (pair : Equiv.Perm D) (occ : D → Fin m → Int)
    (hop : ∀ d j, occ (pair d) j = -occ d j)
    (hread : ∀ v j, sign v * exponent (w (row v)) j =
      ∑ d, if disk d = v then occ d j else 0)
    (i : Fin m) :
    diskCount row sign i 1 = diskCount row sign i (-1) := by
  apply disk_balance w row sign hs hw _ i
  intro j
  simp only [hread]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (sum_opposite pair (fun d => occ d j) (fun d => hop d j))
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [Finset.sum_eq_single (disk d)]
  · simp
  · intro v _ h
    simp [Ne.symm h]
  · simp

end
end IdentitySystem
end

-- IdentitySystem.Normalize
section
/-!
# Reading words as lists of signed variables

A letter records a single occurrence and the coefficient following it.
The leading coefficient of a nonempty reading can be moved to the end by
conjugation, which preserves the exponent matrix and the normal closure.
-/


namespace IdentitySystem
noncomputable section

open Monoid

universe u

variable {G : Type u} [Group G] {m : ℕ}

namespace Normalize

structure Letter (G : Type u) (m : ℕ) where
  color : Fin m
  sign : ℤ
  coeff : G
  unit : sign = 1 ∨ sign = -1

def Letter.value (d : Letter G m) : Word G m :=
  (Coprod.inr (FreeGroup.of d.color) : Word G m) ^ d.sign * Coprod.inl d.coeff

def readLetters (l : List (Letter G m)) : Word G m :=
  (l.map Letter.value).prod

@[simp] theorem read_nil : readLetters ([] : List (Letter G m)) = 1 := rfl

@[simp] theorem read_cons (d : Letter G m) (l : List (Letter G m)) :
    readLetters (d :: l) = d.value * readLetters l := by
  simp only [readLetters, List.map_cons, List.prod_cons]

/-- Prepending a free word preserves the initial-coefficient convention. -/
private theorem prepend_free (f : FreeGroup (Fin m)) (x : Word G m)
    (hx : ∃ (g : G) (l : List (Letter G m)), x = Coprod.inl g * readLetters l) :
    ∃ (g : G) (l : List (Letter G m)), Coprod.inr f * x = Coprod.inl g * readLetters l := by
  induction f using FreeGroup.induction_on generalizing x with
  | C1 => simpa using hx
  | of j =>
    obtain ⟨g, l, rfl⟩ := hx
    exact ⟨1, ⟨j, 1, g, Or.inl rfl⟩ :: l, by simp [Letter.value, mul_assoc]⟩
  | inv_of j _ =>
    obtain ⟨g, l, rfl⟩ := hx
    exact ⟨1, ⟨j, -1, g, Or.inr rfl⟩ :: l, by simp [Letter.value, mul_assoc]⟩
  | mul a b ha hb =>
    rw [map_mul, mul_assoc]
    exact ha _ (hb x hx)

theorem exists_reading (x : Word G m) :
    ∃ (g : G) (l : List (Letter G m)), x = Coprod.inl g * readLetters l := by
  induction x using Coprod.induction_on' with
  | one => exact ⟨1, [], by simp⟩
  | inl_mul g x ih =>
    obtain ⟨h, l, rfl⟩ := ih
    exact ⟨g * h, l, by rw [map_mul, mul_assoc]⟩
  | inr_mul f x ih => exact prepend_free f x ih

theorem reading_ne_nil {x : Word G m} {g : G} {l : List (Letter G m)}
    (he : x = Coprod.inl g * readLetters l) {j : Fin m} (h : exponent x j ≠ 0) : l ≠ [] := by
  rintro rfl
  exact h (by simp [he])

/-- Absorb a final coefficient in the last letter without inserting new variables. -/
theorem append_coefficient (l : List (Letter G m)) (hl : l ≠ []) (g : G) :
    ∃ r : List (Letter G m), r ≠ [] ∧ readLetters r = readLetters l * Coprod.inl g := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons d l ih =>
    by_cases h : l = []
    · subst l
      exact ⟨[{ d with coeff := d.coeff * g }], by simp, by simp [Letter.value, mul_assoc]⟩
    · obtain ⟨r, _, hr⟩ := ih h
      exact ⟨d :: r, by simp, by rw [read_cons, hr, read_cons, mul_assoc]⟩

/-- Move the leading coefficient to the end. The resulting word begins with a variable. -/
theorem exists_cyclic_reading (x : Word G m) {j : Fin m} (h : exponent x j ≠ 0) :
    ∃ (g : G) (l : List (Letter G m)), l ≠ [] ∧
      readLetters l = (Coprod.inl g)⁻¹ * x * Coprod.inl g := by
  obtain ⟨g, l, he⟩ := exists_reading x
  obtain ⟨r, hr, hv⟩ := append_coefficient l (reading_ne_nil he h) g
  exact ⟨g, r, hr, by rw [he, inv_mul_cancel_left, hv]⟩

/-- The order on the positions is the list order, including repeated letters. -/
theorem read_finRange (l : List (Letter G m)) :
    ((List.finRange l.length).map (fun i => (l.get i).value)).prod = readLetters l := by
  change ((List.finRange l.length).map (Letter.value ∘ l.get)).prod = _
  rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
  rfl

end Normalize

/-- Each row may be conjugated independently. -/
theorem normalClosure_conj (w a : Fin m → Word G m) :
    Subgroup.normalClosure (Set.range (fun i => a i * w i * (a i)⁻¹)) =
      Subgroup.normalClosure (Set.range w) := by
  have le (r t : Fin m → Word G m) :
      Subgroup.normalClosure (Set.range (fun i => t i * r i * (t i)⁻¹)) ≤
        Subgroup.normalClosure (Set.range r) := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    have hi : r i ∈ Subgroup.normalClosure (Set.range r) :=
      Subgroup.subset_normalClosure ⟨i, rfl⟩
    exact Subgroup.normalClosure_normal.conj_mem (r i) hi (t i)
  apply le_antisymm (le w a)
  have he : (fun i => (a i)⁻¹ * (a i * w i * (a i)⁻¹) * ((a i)⁻¹)⁻¹) = w := by
    funext i
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_inv, mul_assoc,
      inv_mul_cancel, mul_one]
  simpa only [he] using le (fun i => a i * w i * (a i)⁻¹) (fun i => (a i)⁻¹)

theorem target_conj_iff (w a : Fin m → Word G m) :
    target (fun i => a i * w i * (a i)⁻¹) ↔ target w := by
  simp only [target_iff, exponent_conj, normalClosure_conj]

end
end IdentitySystem
end

-- IdentitySystem.Colored
section
/-! Finite colored diagrams for a family of words of unequal lengths. -/

noncomputable section
namespace IdentitySystem.Diagrams

universe u
variable {G : Type u} [Group G] {m : ℕ} {D V : Type}

/-- A row has at least one letter. Position zero starts its chosen reading. -/
structure Row (G : Type u) (m : ℕ) where
  n : ℕ
  color : Fin (n+1) → Fin m
  sign : Fin (n+1) → ℤ
  coeff : Fin (n+1) → G
  unit : ∀ i, sign i = 1 ∨ sign i = -1

abbrev Row.Pos (r : Row G m) := Fin (r.n + 1)

def Row.next (r : Row G m) (i : r.Pos) : r.Pos :=
  Fin.lastCases (motive := fun _ => r.Pos) 0 Fin.succ i

def Row.prev (r : Row G m) (i : r.Pos) : r.Pos :=
  Fin.cases (motive := fun _ => r.Pos) (Fin.last r.n) Fin.castSucc i

def readList (color : D → Fin m) (sign : D → ℤ) (coeff : D → G) (l : List D) :
    Word G m :=
  (l.map fun d => (Monoid.Coprod.inr (FreeGroup.of (color d)) : Word G m) ^ sign d *
    Monoid.Coprod.inl (coeff d)).prod

def Row.word (r : Row G m) : Word G m :=
  readList r.color r.sign r.coeff (List.finRange (r.n+1))

theorem exponent_readList (col : D → Fin m) (s : D → ℤ) (c : D → G)
    (hs : ∀ d, s d = 1 ∨ s d = -1) (l : List D) (j : Fin m) :
    exponent (readList col s c l) j =
      (l.map fun d => if col d = j then s d else 0).sum := by
  induction l with
  | nil => simp [readList]
  | cons d l ih =>
    unfold readList at *
    rcases hs d with hd | hd <;> by_cases h : col d = j <;> simp [hd, h, ih]

theorem Row.exponent_word (r : Row G m) (j : Fin m) :
    exponent r.word j = ∑ i : r.Pos, if r.color i = j then r.sign i else 0 := by
  rw [word, exponent_readList _ _ _ r.unit, ← List.sum_toFinset _ (List.nodup_finRange _)]
  have h : (List.finRange (r.n+1)).toFinset = Finset.univ := by
    ext i
    simp
  rw [h]

/-- Sign zero is reserved for the outside marker and isolated deleted darts. -/
structure Ribbon (G : Type u) (m : ℕ) (D : Type) where
  σ : Equiv.Perm D
  θ : Equiv.Perm D
  color : D → Fin m
  sign : D → ℤ
  coeff : D → G
  involutive : ∀ d, θ (θ d) = d
  sameColor : ∀ d, color (θ d) = color d
  opposite : ∀ d, sign (θ d) = -sign d

def orbit (p : Equiv.Perm D) : Setoid D :=
  Relation.EqvGen.setoid (fun d e => p d = e)

def Ribbon.face (r : Ribbon G m D) : Equiv.Perm D := r.σ * r.θ
def Ribbon.components (r : Ribbon G m D) : Setoid D := orbit r.σ ⊔ orbit r.θ
def Ribbon.Connected (r : Ribbon G m D) : Prop := r.components = ⊤

/-- Euler equality including fixed points of the pairing and inactive components. -/
def Ribbon.Planar (r : Ribbon G m D) : Prop :=
  Nat.card (Quotient (orbit r.σ)) + Nat.card (Quotient (orbit r.θ)) +
    Nat.card (Quotient (orbit r.face)) = Nat.card D + 2 * Nat.card (Quotient r.components)

def Ribbon.walk (r : Ribbon G m D) (d : D) : ℕ → G
  | 0 => 1
  | n+1 => r.coeff (r.θ d) * r.walk (r.face d) n

def Ribbon.TrivialAt (r : Ribbon G m D) (d : D) : Prop :=
  ∀ n : ℕ, (r.face ^ n) d = d → r.walk d n = 1

theorem Ribbon.walk_potential (r : Ribbon G m D) (u : D → G)
    (hu : ∀ d, r.coeff d = u (r.θ d) * (u (r.σ d))⁻¹) (d : D) (n : ℕ) :
    r.walk d n = u d * (u ((r.face ^ n) d))⁻¹ := by
  induction n generalizing d with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, ih, hu, r.involutive, pow_succ, Equiv.Perm.mul_apply, mul_assoc]
    change u d * ((u (r.face d))⁻¹ * (u (r.face d) * _)) = _
    rw [inv_mul_cancel_left]

/-- A disk of orientation `-1` is read backwards, inverting the preceding corner. -/
structure DiskAtlas (rows : Fin m → Row G m) (V : Type) (r : Ribbon G m D) where
  row : V → Fin m
  orient : V → ℤ
  polarity : ∀ v, orient v = 1 ∨ orient v = -1
  disk : (Σ v, (rows (row v)).Pos) ↪ D
  next : ∀ v i, r.σ (disk ⟨v,i⟩) = disk ⟨v, if orient v = 1 then
    (rows (row v)).next i else (rows (row v)).prev i⟩
  color : ∀ v i, r.color (disk ⟨v,i⟩) = (rows (row v)).color i
  sign : ∀ v i, r.sign (disk ⟨v,i⟩) = orient v * (rows (row v)).sign i
  corner : ∀ v i, r.coeff (disk ⟨v,i⟩) = if orient v = 1 then
    (rows (row v)).coeff i else ((rows (row v)).coeff ((rows (row v)).prev i))⁻¹

structure ClosedDiagram (rows : Fin m → Row G m) (D V : Type) where
  ribbon : Ribbon G m D
  atlas : DiskAtlas rows V ribbon
  cover : Function.Surjective atlas.disk

/-- All faces have trivial product, witnessed by a single corner potential. -/
structure MarkedDiagram (rows : Fin m → Row G m) (D V : Type) where
  ribbon : Ribbon G m D
  atlas : DiskAtlas rows V ribbon
  marker : D
  outer : List D
  fixed : ribbon.θ marker = marker
  nodup : (marker :: outer).Nodup
  circle : (marker :: (outer ++ [marker])).IsChain (fun d e => ribbon.σ d = e)
  unit : ∀ d ∈ outer, ribbon.sign d = 1 ∨ ribbon.sign d = -1
  disjoint : ∀ a, atlas.disk a ∉ marker :: outer
  cover : ∀ d, (∃ a, atlas.disk a = d) ∨ d ∈ marker :: outer ∨
    (ribbon.σ d = d ∧ ribbon.θ d = d)
  planar : ribbon.Planar
  potential : D → G
  corners : ∀ d, ribbon.coeff d =
    potential (ribbon.θ d) * (potential (ribbon.σ d))⁻¹

variable {rows : Fin m → Row G m}

def MarkedDiagram.value (M : MarkedDiagram rows D V) : Word G m :=
  Monoid.Coprod.inl (M.ribbon.coeff M.marker) *
    readList M.ribbon.color M.ribbon.sign M.ribbon.coeff M.outer

theorem MarkedDiagram.trivialAt (M : MarkedDiagram rows D V) (d : D) :
    M.ribbon.TrivialAt d := by
  intro n hn
  rw [M.ribbon.walk_potential M.potential M.corners, hn, mul_inv_cancel]

theorem MarkedDiagram.value_empty (M : MarkedDiagram rows D V) (h : M.outer = []) :
    M.value = 1 := by
  have hσ : M.ribbon.σ M.marker = M.marker := by simpa [h] using M.circle
  simp [value, readList, h, M.corners, M.fixed, hσ]

theorem ClosedDiagram.sign_unit (C : ClosedDiagram rows D V) (d : D) :
    C.ribbon.sign d = 1 ∨ C.ribbon.sign d = -1 := by
  obtain ⟨⟨v,i⟩, rfl⟩ := C.cover d
  rw [C.atlas.sign]
  rcases C.atlas.polarity v with hv | hv <;>
    rcases (rows (C.atlas.row v)).unit i with hi | hi <;> simp [hv, hi]

theorem ClosedDiagram.no_fixed (C : ClosedDiagram rows D V) (d : D) :
    C.ribbon.θ d ≠ d := by
  intro hd
  have hop := C.ribbon.opposite d
  rw [hd] at hop
  rcases C.sign_unit d with h | h <;> omega

/-- The boundary lemma is a separate proposition, not a diagram field. -/
def Boundary (rows : Fin m → Row G m) : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] (C : ClosedDiagram rows D V),
    C.ribbon.Connected → C.ribbon.Planar → ∀ p : D,
      (∀ d, ¬ orbit C.ribbon.face p d → C.ribbon.TrivialAt d) → C.ribbon.TrivialAt p

/-- The actual corner-by-corner reading provides the local sum hypothesis
needed for the balance argument; it need not be assumed separately. -/
theorem ClosedDiagram.balance [Fintype D] [Fintype V] (C : ClosedDiagram rows D V)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0) (i : Fin m) :
    diskCount C.atlas.row C.atlas.orient i 1 = diskCount C.atlas.row C.atlas.orient i (-1) := by
  apply disk_balance (fun k => (rows k).word) C.atlas.row C.atlas.orient C.atlas.polarity hw _ i
  intro j
  let a : D → ℤ := fun d => if C.ribbon.color d = j then C.ribbon.sign d else 0
  have hop : ∀ d, a (C.ribbon.θ d) = -a d := by
    intro d
    by_cases hc : C.ribbon.color d = j <;> simp [a, C.ribbon.sameColor, C.ribbon.opposite, hc]
  let E := Equiv.ofBijective C.atlas.disk ⟨C.atlas.disk.injective, C.cover⟩
  have he := E.sum_comp a
  rw [Fintype.sum_sigma, sum_opposite _ _ hop] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro v _
  rw [Row.exponent_word, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = if C.ribbon.color (C.atlas.disk ⟨v,k⟩) = j then
    C.ribbon.sign (C.atlas.disk ⟨v,k⟩) else 0
  rw [C.atlas.color, C.atlas.sign]
  split <;> simp

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.NormalizeRows
section
/-!
# From arbitrary systems to indexed rows

Each word with a nonzero exponent is represented by a cyclic reading with
an explicit path to its first letter. The construction uses only coefficient
conjugation and preserves the exponent of every variable.
-/


namespace IdentitySystem.Diagrams
noncomputable section

open Monoid Normalize

universe u

variable {G : Type u} [Group G] {m : ℕ}

/-- Turn a nonempty list of signed occurrences into an indexed disk. -/
theorem exists_row_of_list (l : List (Letter G m)) (hl : l ≠ []) :
    ∃ r : Row G m, r.word = readLetters l := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons d t =>
    let l := d :: t
    let r : Row G m := {
      n := t.length
      color := fun i => (l.get i).color
      sign := fun i => (l.get i).sign
      coeff := fun i => (l.get i).coeff
      unit := fun i => (l.get i).unit }
    exact ⟨r, read_finRange l⟩

theorem exists_row (x : Word G m) {j : Fin m} (h : exponent x j ≠ 0) :
    ∃ (r : Row G m) (g : G), r.word = (Coprod.inl g)⁻¹ * x * Coprod.inl g := by
  obtain ⟨g, l, hl, he⟩ := exists_cyclic_reading x h
  obtain ⟨r, hr⟩ := exists_row_of_list l hl
  exact ⟨r, g, hr.trans he⟩

/-- Choose one cyclic reading of each relator. -/
theorem exists_rows (w : Fin m → Word G m)
    (hw : ∀ i j, exponent (w i) j = if i = j then 1 else 0) :
    ∃ (rows : Fin m → Row G m) (a : Fin m → G), ∀ i,
      (rows i).word = (Coprod.inl (a i))⁻¹ * w i * Coprod.inl (a i) := by
  have hn (i : Fin m) : exponent (w i) i ≠ 0 := by simp [hw]
  choose rows a ha using fun i => exists_row (w i) (hn i)
  exact ⟨rows, a, ha⟩

/-- The diagram theorem for rows suffices for arbitrary words. -/
theorem target_of_rows
    (h : ∀ rows : Fin m → Row G m, target (fun i => (rows i).word))
    (w : Fin m → Word G m) : target w := by
  intro hw
  obtain ⟨rows, a, ha⟩ := exists_rows w hw
  have he : (fun i => (rows i).word) =
      fun i => (Coprod.inl (a i))⁻¹ * w i * ((Coprod.inl (a i))⁻¹)⁻¹ := by
    funext i
    rw [inv_inv, ha]
  have hr := h rows
  rw [he] at hr
  exact ((target_conj_iff w (fun i => (Coprod.inl (a i))⁻¹)).mp hr) hw

end
end IdentitySystem.Diagrams
end

-- IdentitySystem.Euler
section
/-! Counting the vertices and bands directly from the permutations. -/

noncomputable section
namespace IdentitySystem.Diagrams

universe u
variable {G : Type u} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

theorem orbit_invariant (p : Equiv.Perm D) (f : D → V)
    (h : ∀ d, f (p d) = f d) {x y : D} (hxy : orbit p x y) : f x = f y := by
  change Relation.EqvGen (fun d e => p d = e) x y at hxy
  induction hxy with
  | rel a b hab => exact (h a).symm.trans (congrArg f hab)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

def orbitEquiv (p : Equiv.Perm D) (f : D → V) (s : V → D)
    (h : ∀ d, f (p d) = f d) (hs : ∀ v, f (s v) = v)
    (ho : ∀ d, orbit p d (s (f d))) : Quotient (orbit p) ≃ V where
  toFun := Quotient.lift f (fun _ _ hxy => orbit_invariant p f h hxy)
  invFun v := Quotient.mk _ (s v)
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun d => ?_
    exact (Quotient.sound (ho d)).symm
  right_inv := hs

namespace ClosedDiagram
variable (C : ClosedDiagram rows D V)

private theorem consecutive (v : V) (i : Fin (rows (C.atlas.row v)).n) :
    orbit C.ribbon.σ (C.atlas.disk ⟨v,i.succ⟩) (C.atlas.disk ⟨v,i.castSucc⟩) := by
  by_cases h : C.atlas.orient v = 1
  · apply (orbit C.ribbon.σ).symm
    apply Relation.EqvGen.rel
    rw [C.atlas.next, if_pos h]
    simp [Row.next]
  · apply Relation.EqvGen.rel
    rw [C.atlas.next, if_neg h]
    simp [Row.prev]

/-- Every cycle around a disk is determined by its vertex. -/
theorem vertex_count :
    Nat.card (Quotient (orbit C.ribbon.σ)) = Nat.card V := by
  let e := Equiv.ofBijective C.atlas.disk ⟨C.atlas.disk.injective, C.cover⟩
  let f (d : D) := (e.symm d).1
  let s (v : V) := C.atlas.disk ⟨v,0⟩
  have hf (v : V) (i : (rows (C.atlas.row v)).Pos) : f (C.atlas.disk ⟨v,i⟩) = v :=
    congrArg Sigma.fst (e.symm_apply_apply ⟨v,i⟩)
  refine Nat.card_congr (orbitEquiv _ f s ?_ (fun v => hf v 0) ?_)
  · intro d
    obtain ⟨⟨v,i⟩, rfl⟩ := C.cover d
    rw [C.atlas.next, hf, hf]
  · intro d
    obtain ⟨⟨v,i⟩, rfl⟩ := C.cover d
    rw [hf]
    induction i using Fin.induction with
    | zero => exact (orbit C.ribbon.σ).refl _
    | succ i ih => exact (orbit C.ribbon.σ).trans' (C.consecutive v i) ih

/-- A band contains exactly one positive and one negative dart. -/
theorem band_count [Fintype D] :
    2 * Nat.card (Quotient (orbit C.ribbon.θ)) = Nat.card D := by
  let P := {d : D // C.ribbon.sign d = 1}
  let f (d : D) : P :=
    if h : C.ribbon.sign d = 1 then ⟨d,h⟩ else
      ⟨C.ribbon.θ d, by rw [C.ribbon.opposite, (C.sign_unit d).resolve_left h]; decide⟩
  have hf (d : D) : f (C.ribbon.θ d) = f d := by
    apply Subtype.ext
    rcases C.sign_unit d with h | h <;> simp [f, C.ribbon.opposite, h, C.ribbon.involutive]
  have hs (v : P) : f v.val = v := by simp [f, v.property]
  have ho (d : D) : orbit C.ribbon.θ d (f d).val := by
    dsimp [f]
    split
    · exact (orbit C.ribbon.θ).refl _
    · exact Relation.EqvGen.rel _ _ rfl
  have hq := Nat.card_congr (orbitEquiv _ f Subtype.val hf hs ho)
  let e : D ≃ P ⊕ P :=
    { toFun := fun d => if C.ribbon.sign d = 1 then Sum.inl (f d) else Sum.inr (f d)
      invFun := Sum.elim Subtype.val (fun v => C.ribbon.θ v.val)
      left_inv := by
        intro d
        rcases C.sign_unit d with h | h <;> simp [f,h,C.ribbon.involutive]
      right_inv := by
        rintro (v|v) <;> simp [C.ribbon.opposite, v.property, hf, hs] }
  rw [hq, Nat.card_congr e, Nat.card_sum, two_mul]

/-- Euler's equality in naturals, without truncated subtraction. -/
theorem euler [Fintype D] [Fintype V] [Nonempty D]
    (hc : C.ribbon.Connected) (hp : C.ribbon.Planar) :
    Nat.card (Quotient (orbit C.ribbon.θ)) + 2 =
      Nat.card V + Nat.card (Quotient (orbit C.ribbon.face)) := by
  have h : Nat.card (Quotient C.ribbon.components) = 1 := by
    unfold Ribbon.Connected at hc
    rw [hc]
    let : Subsingleton (Quotient (⊤ : Setoid D)) :=
      ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ => Quotient.sound trivial⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,⟨Quotient.mk _ (Classical.arbitrary D)⟩⟩
  unfold Ribbon.Planar at hp
  rw [C.vertex_count,h,← C.band_count] at hp
  omega

/-- The two orientations of each row contribute equally many vertices. -/
theorem signed_vertex_count [Fintype D] [Fintype V]
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0) :
    Nat.card V = 2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) := by
  classical
  have count (s : ℤ) :
      ∑ i, diskCount C.atlas.row C.atlas.orient i s =
        ∑ v, if C.atlas.orient v = s then 1 else (0 : ℕ) := by
    have hrow (i : Fin m) : diskCount C.atlas.row C.atlas.orient i s =
        ∑ v, if C.atlas.row v = i ∧ C.atlas.orient v = s then 1 else (0 : ℕ) := by
      rw [← Finset.sum_filter]
      simp [diskCount]
    simp only [hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_eq_single (C.atlas.row v)]
    · simp
    · intro i hi
      simp [Ne.symm hi]
  have hsum : ∑ i, diskCount C.atlas.row C.atlas.orient i 1 =
      ∑ i, diskCount C.atlas.row C.atlas.orient i (-1) :=
    Finset.sum_congr rfl fun i _ => C.balance hw i
  rw [two_mul]
  calc
    Nat.card V = ∑ _v : V, (1 : ℕ) := by simp [Nat.card_eq_fintype_card]
    _ = _ := by
      conv_rhs => rhs; rw [hsum]
      rw [count, count, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by
        rcases C.atlas.polarity v with h | h <;> simp [h]

theorem euler_balance [Fintype D] [Fintype V] [Nonempty D]
    (hc : C.ribbon.Connected) (hp : C.ribbon.Planar)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0) :
    Nat.card (Quotient (orbit C.ribbon.θ)) + 2 =
      2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) +
        Nat.card (Quotient (orbit C.ribbon.face)) := by
  rw [C.euler hc hp, C.signed_vertex_count hw]

end ClosedDiagram
end IdentitySystem.Diagrams
end
end

-- IdentitySystem.Rigidity
section
/-! From the boundary lemma to the one exceptional corner used in cap surgery. -/

noncomputable section
namespace IdentitySystem.Diagrams

variable {G : Type*} [Group G] {m : ℕ} {D V : Type}

private theorem return_exists [Finite D] (f : Equiv.Perm D) (d : D) :
    ∃ n : ℕ, (f ^ (n + 1)) d = d := by
  by_contra hn
  have hlt : ∀ a b : ℕ, a < b → (f ^ a) d ≠ (f ^ b) d := by
    intro a b hab he
    have hb : b = a + (b - a - 1 + 1) := by omega
    rw [hb, pow_add, Equiv.Perm.mul_apply] at he
    exact hn ⟨b - a - 1, ((f ^ a).injective he).symm⟩
  apply (Infinite.not_finite (α := ℕ))
  apply Finite.of_injective (fun n : ℕ => (f ^ n) d)
  intro a b he
  exact le_antisymm (le_of_not_gt (fun h => hlt b a h he.symm))
    (le_of_not_gt (fun h => hlt a b h he))

private theorem orbit_pow (f : Equiv.Perm D) (d : D) (n : ℕ) :
    orbit f d ((f ^ n) d) := by
  induction n with
  | zero => exact (orbit f).refl d
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (orbit f).trans' ih (Relation.EqvGen.rel _ _ rfl)

/-- Telescope along a segment whose steps avoid the exceptional dart. -/
theorem Ribbon.walk_avoiding (r : Ribbon G m D) (u : D → G) (q : D)
    (hu : ∀ d, d ≠ q → r.coeff (r.θ d) = u d * (u (r.face d))⁻¹)
    (d : D) (n : ℕ) (havoid : ∀ k : ℕ, k < n → (r.face ^ k) d ≠ q) :
    r.walk d n = u d * (u ((r.face ^ n) d))⁻¹ := by
  induction n generalizing d with
  | zero => simp [walk]
  | succ n ih =>
    have hd : d ≠ q := havoid 0 (Nat.zero_lt_succ n)
    have ht (k : ℕ) (hk : k < n) : (r.face ^ k) (r.face d) ≠ q := by
      simpa only [pow_succ, Equiv.Perm.mul_apply] using havoid (k+1) (by omega)
    rw [walk, ih _ ht, hu d hd, pow_succ, Equiv.Perm.mul_apply, mul_assoc,
      inv_mul_cancel_left]

/-- All corner equations except one imply the last. The exceptional face
starts at the partner of the exceptional corner, not at the corner itself. -/
theorem ClosedDiagram.corner_rigidity [Fintype D] [Fintype V] {rows : Fin m → Row G m}
    (C : ClosedDiagram rows D V) (hb : Boundary rows)
    (hc : C.ribbon.Connected) (hp : C.ribbon.Planar) (u : D → G) (p : D)
    (hu : ∀ d, d ≠ p → C.ribbon.coeff d =
      u (C.ribbon.θ d) * (u (C.ribbon.σ d))⁻¹) :
    C.ribbon.coeff p = u (C.ribbon.θ p) * (u (C.ribbon.σ p))⁻¹ := by
  classical
  let r := C.ribbon
  let q := r.θ p
  have hq : r.θ q = p := r.involutive p
  have hstep : ∀ d, d ≠ q → r.coeff (r.θ d) = u d * (u (r.face d))⁻¹ := by
    intro d hd
    have hne : r.θ d ≠ p := fun h => hd (r.θ.injective (h.trans hq.symm))
    exact (hu _ hne).trans (by change u (r.θ (r.θ d)) * _ = _; rw [r.involutive]; rfl)
  have hface : r.TrivialAt q := by
    apply hb D V C hc hp q
    intro d hout n hn
    have ha (k : ℕ) (_ : k < n) : (r.face ^ k) d ≠ q := by
      intro he
      have h := orbit_pow r.face d k
      rw [he] at h
      exact hout ((orbit r.face).symm' h)
    change (r.face ^ n) d = d at hn
    change r.walk d n = 1
    rw [r.walk_avoiding u q hstep d n ha, hn, mul_inv_cancel]
  have hret := return_exists r.face q
  let n := Nat.find hret
  have hn : (r.face ^ (n+1)) q = q := Nat.find_spec hret
  have ha (k : ℕ) (hk : k < n) : (r.face ^ k) (r.face q) ≠ q := by
    simpa only [pow_succ, Equiv.Perm.mul_apply] using Nat.find_min hret hk
  have h := hface _ hn
  rw [pow_succ, Equiv.Perm.mul_apply] at hn
  rw [Ribbon.walk, r.walk_avoiding u q hstep _ n ha, hn, hq] at h
  have he : r.face q = r.σ p := by rw [Ribbon.face, Equiv.Perm.mul_apply, hq]
  rw [he] at h
  simpa only [mul_inv_rev, inv_inv] using (eq_inv_iff_mul_eq_one.mpr h)

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.Reduction
section
/-!
# Reduction to finite products of conjugates

A nonempty expression starts with a signed row. It can be multiplied with
another such expression, or conjugated by a coefficient or a signed letter.
The identity is handled separately, so a diagram attached to an expression
always contains at least one disk.
-/


namespace IdentitySystem
noncomputable section

open Monoid

universe u

variable {G : Type u} [Group G] {m : Nat}

/-- The elementary operations needed to realize a product by a marked diagram. -/
inductive NonemptyProduct (w : Fin m → Word G m) : Word G m → Prop where
  | pos (i : Fin m) : NonemptyProduct w (w i)
  | neg (i : Fin m) : NonemptyProduct w (w i)⁻¹
  | mul {x y} : NonemptyProduct w x → NonemptyProduct w y → NonemptyProduct w (x * y)
  | conjCoefficient {x} (g : G) : NonemptyProduct w x →
      NonemptyProduct w (Coprod.inl g * x * (Coprod.inl g)⁻¹)
  | conjGenerator {x} (j : Fin m) : NonemptyProduct w x →
      NonemptyProduct w (Coprod.inr (FreeGroup.of j) * x * (Coprod.inr (FreeGroup.of j))⁻¹)
  | conjInverse {x} (j : Fin m) : NonemptyProduct w x →
      NonemptyProduct w ((Coprod.inr (FreeGroup.of j))⁻¹ * x * Coprod.inr (FreeGroup.of j))

variable {w : Fin m → Word G m} {x : Word G m}

namespace NonemptyProduct

/-- Inverting a product reverses its factors and changes the signs of its rows. -/
theorem inv (h : NonemptyProduct w x) : NonemptyProduct w x⁻¹ := by
  induction h with
  | pos i => exact neg i
  | neg i => simpa only [inv_inv] using pos (w := w) i
  | mul _ _ hx hy => rw [mul_inv_rev]; exact hy.mul hx
  | conjCoefficient g _ ih =>
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using ih.conjCoefficient g
  | conjGenerator j _ ih =>
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using ih.conjGenerator j
  | conjInverse j _ ih =>
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using ih.conjInverse j

/-- A conjugating word can be introduced one coefficient or signed letter at a time. -/
theorem conj (h : NonemptyProduct w x) (a : Word G m) :
    NonemptyProduct w (a * x * a⁻¹) := by
  induction a using Coprod.induction_on generalizing x with
  | inl g => exact h.conjCoefficient g
  | inr y =>
    induction y using FreeGroup.induction_on generalizing x with
    | C1 => simpa using h
    | of j => exact h.conjGenerator j
    | inv_of j _ => simpa only [map_inv, inv_inv] using h.conjInverse j
    | mul a b ha hb =>
      simpa only [map_mul, mul_inv_rev, mul_assoc] using ha (hb h)
  | mul a b ha hb =>
    simpa only [mul_inv_rev, mul_assoc] using ha (hb h)

/-- Every nonempty expression lies in the normal closure. -/
theorem mem (h : NonemptyProduct w x) :
    x ∈ Subgroup.normalClosure (Set.range w) := by
  let N := Subgroup.normalClosure (Set.range w)
  have hc {y : Word G m} (hy : y ∈ N) (a : Word G m) : a * y * a⁻¹ ∈ N :=
    Subgroup.normalClosure_normal.conj_mem y hy a
  induction h with
  | pos i => exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  | neg i => exact N.inv_mem (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  | mul _ _ hx hy => exact N.mul_mem hx hy
  | conjCoefficient g _ ih => exact hc ih (Coprod.inl g)
  | conjGenerator j _ ih => exact hc ih (Coprod.inr (FreeGroup.of j))
  | conjInverse j _ ih =>
    simpa only [inv_inv] using hc ih (Coprod.inr (FreeGroup.of j))⁻¹

end NonemptyProduct

/-- The extra disjunct accounts for the empty product, including when there are no rows. -/
theorem mem_normalClosure_iff :
    x ∈ Subgroup.normalClosure (Set.range w) ↔ x = 1 ∨ NonemptyProduct w x := by
  let H : Subgroup (Word G m) := {
    carrier := {y | y = 1 ∨ NonemptyProduct w y}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro a b (rfl | ha) hb
      · simpa only [one_mul] using hb
      · rcases hb with rfl | hb
        · rw [mul_one]; exact Or.inr ha
        · exact Or.inr (ha.mul hb)
    inv_mem' := by
      rintro a (rfl | ha)
      · exact Or.inl inv_one
      · exact Or.inr ha.inv }
  have : H.Normal := by
    constructor
    rintro a (rfl | ha) b
    · exact Or.inl (by simp)
    · exact Or.inr (ha.conj b)
  constructor
  · have hle : Subgroup.normalClosure (Set.range w) ≤ H := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      exact Or.inr (.pos i)
    exact fun h => hle h
  · rintro (rfl | h)
    · exact Subgroup.one_mem _
    · exact h.mem

/-- It suffices to rule out nontrivial coefficients on the outside of a
nonempty expression. No realization of an empty diagram is required. -/
theorem target_iff_nonemptyProduct (w : Fin m → Word G m) :
    target w ↔
      ((∀ i j, exponent (w i) j = if i = j then 1 else 0) →
        ∀ g : G, NonemptyProduct w (Coprod.inl g) → g = 1) := by
  rw [target_iff]
  constructor
  · exact fun h hw g hg => h hw g hg.mem
  · intro h hw g hg
    rcases mem_normalClosure_iff.mp hg with he | hp
    · simpa using congrArg (Coprod.fst : Word G m →* G) he
    · exact h hw g hp

/-- One oriented occurrence of a row and a path to its disk. -/
structure SignedConjugate (G : Type u) [Group G] (m : Nat) where
  path : Word G m
  row : Fin m
  positive : Bool

namespace SignedConjugate

def value (w : Fin m → Word G m) (d : SignedConjugate G m) : Word G m :=
  d.path * (if d.positive then w d.row else (w d.row)⁻¹) * d.path⁻¹

/-- Prepending the same path to every disk conjugates their ordered product. -/
theorem prepend (w : Fin m → Word G m) (a : Word G m) (l : List (SignedConjugate G m)) :
    ((l.map (fun d => { d with path := a * d.path })).map (value w)).prod =
      a * (l.map (value w)).prod * a⁻¹ := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    simp only [value, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem realized (w : Fin m → Word G m) (d : SignedConjugate G m) :
    NonemptyProduct w (value w d) := by
  apply NonemptyProduct.conj
  split
  · exact .pos _
  · exact .neg _

end SignedConjugate

/-- Explicit list form of the elementary construction. -/
theorem nonemptyProduct_iff_list :
    NonemptyProduct w x ↔
      ∃ l : List (SignedConjugate G m), l ≠ [] ∧ (l.map (SignedConjugate.value w)).prod = x := by
  have shift {y : Word G m} (a : Word G m)
      (h : ∃ l : List (SignedConjugate G m), l ≠ [] ∧ (l.map (SignedConjugate.value w)).prod = y) :
      ∃ l : List (SignedConjugate G m), l ≠ [] ∧
        (l.map (SignedConjugate.value w)).prod = a * y * a⁻¹ := by
    obtain ⟨l, hl, rfl⟩ := h
    exact ⟨l.map (fun d => { d with path := a * d.path }),
      fun he => hl (List.map_eq_nil_iff.mp he), SignedConjugate.prepend w a l⟩
  constructor
  · intro h
    induction h with
    | pos i => exact ⟨[⟨1, i, true⟩], by simp, by simp [SignedConjugate.value]⟩
    | neg i => exact ⟨[⟨1, i, false⟩], by simp, by simp [SignedConjugate.value]⟩
    | mul _ _ hx hy =>
      obtain ⟨l, hl, rfl⟩ := hx
      obtain ⟨r, _, rfl⟩ := hy
      exact ⟨l ++ r, fun he => hl (List.append_eq_nil_iff.mp he).1, by simp⟩
    | conjCoefficient g _ ih => exact shift (Coprod.inl g) ih
    | conjGenerator j _ ih => exact shift (Coprod.inr (FreeGroup.of j)) ih
    | conjInverse j _ ih =>
      simpa only [inv_inv] using shift (Coprod.inr (FreeGroup.of j))⁻¹ ih
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact False.elim (hl rfl)
    | cons d l ih =>
      rw [List.map_cons, List.prod_cons]
      by_cases h : l = []
      · subst l
        simpa using d.realized w
      · exact (d.realized w).mul (ih h)

/-- The coefficient test expressed entirely using nonempty lists of signed conjugates. -/
theorem target_iff_list (w : Fin m → Word G m) :
    target w ↔
      ((∀ i j, exponent (w i) j = if i = j then 1 else 0) →
        ∀ (g : G) (l : List (SignedConjugate G m)), l ≠ [] →
          (l.map (SignedConjugate.value w)).prod = Coprod.inl g → g = 1) := by
  rw [target_iff_nonemptyProduct]
  constructor
  · exact fun h hw g l hl he => h hw g (nonemptyProduct_iff_list.mpr ⟨l, hl, he⟩)
  · intro h hw g hg
    obtain ⟨l, hl, he⟩ := nonemptyProduct_iff_list.mp hg
    exact h hw g l hl he

end
end IdentitySystem
end

-- IdentitySystem.Pinch
section
/-!
# An adjacent cancellable pair in a coefficient-valued outer word

Tag every variable by its integer index. A permutation representation
of the tagged free product records the suffix coefficient of each letter
as a free generator. Free reduction then locates an actual adjacent pair.
This argument needs no normal-form theorem for HNN extensions.
-/


namespace IdentitySystem.Pinch
open Monoid Multiplicative

variable {G D : Type*} [Group G] {m : ℕ}

abbrev Tagged (G : Type*) := G × Multiplicative ℤ

abbrev AuxWord (G : Type*) [Group G] := Coprod (Tagged G) (Multiplicative ℤ)

def code (j : Fin m) : Multiplicative ℤ := ofAdd (j.val : ℤ)

lemma code_injective : Function.Injective (code (m := m)) := by
  intro i j h
  exact Fin.ext (Int.ofNat_inj.mp (ofAdd.injective h))

/-- The homomorphism sends the jth generator to its tagged conjugate of t. -/
def tagging : Word G m →* AuxWord G :=
  Coprod.lift (Coprod.inl.comp (MonoidHom.inl G (Multiplicative ℤ)))
    (FreeGroup.lift fun j =>
      Coprod.inl ((1 : G),code j) * Coprod.inr (ofAdd (1 : ℤ)) *
        (Coprod.inl ((1 : G),code j))⁻¹)

@[simp] theorem tagging_inl (g : G) :
    tagging (m := m) (Coprod.inl g) = Coprod.inl (g,1) := by
  simp [tagging]

@[simp] theorem tagging_generator (j : Fin m) :
    tagging (G := G) (Coprod.inr (FreeGroup.of j)) =
      Coprod.inl ((1 : G),code j) * Coprod.inr (ofAdd (1 : ℤ)) *
        (Coprod.inl ((1 : G),code j))⁻¹ := by
  simp [tagging]

section Recorder
variable {A : Type*} [Group A]

/-- Coefficients act by left translation on the first coordinate. -/
def shift : A →* Equiv.Perm (A × FreeGroup A) where
  toFun a :=
    { toFun := fun p => (a * p.1, p.2)
      invFun := fun p => (a⁻¹ * p.1, p.2)
      left_inv := fun p => Prod.ext (inv_mul_cancel_left a p.1) rfl
      right_inv := fun p => Prod.ext (mul_inv_cancel_left a p.1) rfl }
  map_one' := Equiv.Perm.ext fun p => Prod.ext (one_mul p.1) rfl
  map_mul' a b := Equiv.Perm.ext fun p => Prod.ext (mul_assoc a b p.1) rfl

/-- Each application of t records the current coefficient as a free letter. -/
def writeLetter (A : Type*) : Equiv.Perm (A × FreeGroup A) where
  toFun p := (p.1, FreeGroup.of p.1 * p.2)
  invFun p := (p.1, (FreeGroup.of p.1)⁻¹ * p.2)
  left_inv _ := Prod.ext rfl (inv_mul_cancel_left _ _)
  right_inv _ := Prod.ext rfl (mul_inv_cancel_left _ _)

def recorder : Coprod A (Multiplicative ℤ) →* Equiv.Perm (A × FreeGroup A) :=
  Coprod.lift shift (zpowersHom _ (writeLetter A))

@[simp] lemma recorder_t :
    recorder (A := A) (Coprod.inr (ofAdd (1 : ℤ))) = writeLetter A := by
  simp [recorder]

@[simp] lemma recorder_coeff (a : A) :
    recorder (Coprod.inl a) = shift a := by
  simp [recorder]

end Recorder

theorem read_generator (j : Fin m) (g : G) (w : FreeGroup (Tagged G)) :
    recorder (A := Tagged G) (tagging (G := G) (Coprod.inr (FreeGroup.of j))) ((g,1),w) =
      ((g,1), FreeGroup.of (g,(code j)⁻¹) * w) := by
  rw [tagging_generator, map_mul, map_mul, map_inv, recorder_coeff, recorder_t]
  simp only [Equiv.Perm.mul_apply]
  change ((1 * ((1 : G)⁻¹ * g),code j * ((code j)⁻¹ * 1)),
    FreeGroup.of ((1 : G)⁻¹ * g,(code j)⁻¹ * 1) * w) = _
  simp

theorem read_generator_inv (j : Fin m) (g : G) (w : FreeGroup (Tagged G)) :
    recorder (A := Tagged G) (tagging (G := G) (Coprod.inr (FreeGroup.of j))⁻¹) ((g,1),w) =
      ((g,1), (FreeGroup.of (g,(code j)⁻¹))⁻¹ * w) := by
  rw [map_inv, map_inv, tagging_generator, map_mul, map_mul, map_inv, recorder_coeff,
      recorder_t, mul_inv_rev, mul_inv_rev, inv_inv]
  simp only [Equiv.Perm.mul_apply]
  change ((1 * ((1 : G)⁻¹ * g),code j * ((code j)⁻¹ * 1)),
    (FreeGroup.of ((1 : G)⁻¹ * g,(code j)⁻¹ * 1))⁻¹ * w) = _
  simp

def eval (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D) : Word G m :=
  (l.map (fun d => (Coprod.inr (FreeGroup.of (col d)) : Word G m) ^ (s d) *
      Coprod.inl (c d))).prod

def coeff (c : D → G) (l : List D) : G := (l.map c).prod

def recorded (col : D → Fin m) (s : D → ℤ) (c : D → G) :
    List D → List (Tagged G × Bool)
  | [] => []
  | d :: l => ((c d * coeff c l,(code (col d))⁻¹),decide (s d = 1)) :: recorded col s c l

lemma eval_cons (col : D → Fin m) (s : D → ℤ) (c : D → G) (d : D) (l : List D) :
    eval col s c (d :: l) =
      ((Coprod.inr (FreeGroup.of (col d)) : Word G m) ^ (s d) * Coprod.inl (c d)) *
        eval col s c l := rfl

theorem read_eval (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D)
    (hs : ∀ d ∈ l, s d = 1 ∨ s d = -1) :
    recorder (A := Tagged G) (tagging (G := G) (m := m) (eval col s c l)) ((1,1),1) =
      ((coeff c l,1),FreeGroup.mk (recorded col s c l)) := by
  induction l with
  | nil =>
    simp [eval,coeff,recorded,← FreeGroup.one_eq_mk]
  | cons d l ih =>
    have h := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    rw [eval_cons, map_mul, map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, h,
      Equiv.Perm.mul_apply, tagging_inl, recorder_coeff]
    have hsh : shift (c d,(1 : Multiplicative ℤ))
        ((coeff c l,1),FreeGroup.mk (recorded col s c l)) =
        ((c d * coeff c l,1),FreeGroup.mk (recorded col s c l)) := by
      exact Prod.ext (Prod.ext rfl (one_mul _)) rfl
    rw [hsh,recorded]
    rcases hs d (List.mem_cons_self) with hd | hd
    · rw [hd,zpow_one,read_generator]
      rfl
    · rw [hd,zpow_neg_one,read_generator_inv]
      rfl

lemma reduced_of_no_pair (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D)
    (hs : ∀ d ∈ l, s d = 1 ∨ s d = -1)
    (hn : ¬ ∃ pre post x y, l = pre ++ x :: y :: post ∧
        col x = col y ∧ c x = 1 ∧ s y = -s x) :
    FreeGroup.IsReduced (recorded col s c l) := by
  induction l with
  | nil => exact FreeGroup.IsReduced.nil
  | cons x l ih =>
    have htail := ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)) (by
      rintro ⟨pre,post,d,e,hde,hh⟩
      exact hn ⟨x :: pre,post,d,e,by rw [hde]; rfl,hh⟩)
    cases l with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons y l =>
      rw [recorded,recorded,FreeGroup.isReduced_cons_cons]
      refine ⟨?_,htail⟩
      intro heq
      have hcol : col x = col y := code_injective (inv_inj.mp (congrArg Prod.snd heq))
      have hc : c x = 1 :=
        (mul_eq_right (a := c x) (b := coeff c (y :: l))).mp (congrArg Prod.fst heq)
      have hsame : s x = s y := by
        by_contra hne
        apply hn
        refine ⟨[],l,x,y,rfl,hcol,hc,?_⟩
        rcases hs x (by simp) with h | h <;> rcases hs y (by simp) with k | k <;> omega
      change decide (s x = 1) = decide (s y = 1)
      rw [hsame]

/-- A nonempty coefficient-valued outer word contains a genuine adjacent
cancellation with matching color and identity intervening coefficient. -/
theorem colored_pinch (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D)
    (hl : l ≠ []) (hs : ∀ d ∈ l, s d = 1 ∨ s d = -1) (g : G)
    (he : eval col s c l = Coprod.inl g) :
    ∃ pre post x y, l = pre ++ x :: y :: post ∧
      col x = col y ∧ c x = 1 ∧ s y = -s x := by
  have hh := read_eval col s c l hs
  rw [he, tagging_inl, recorder_coeff] at hh
  have heq : FreeGroup.mk (recorded col s c l) = FreeGroup.mk [] :=
    congrArg Prod.snd hh.symm
  obtain ⟨u,hu,hu'⟩ := FreeGroup.Red.exact.mp heq
  by_contra hn
  have hred := reduced_of_no_pair col s c l hs hn
  have hnil := (hred.red_iff_eq.mp hu).symm.trans (FreeGroup.Red.nil_iff.mp hu')
  cases l with
  | nil => exact hl rfl
  | cons d l => simp [recorded] at hnil

/-- An outer marker may contribute an arbitrary initial coefficient. -/
theorem marked_pinch (col : D → Fin m) (s : D → ℤ) (c : D → G) (l : List D)
    (hl : l ≠ []) (hs : ∀ d ∈ l, s d = 1 ∨ s d = -1) (a g : G)
    (he : Coprod.inl a * eval col s c l = Coprod.inl g) :
    ∃ pre post x y, l = pre ++ x :: y :: post ∧
      col x = col y ∧ c x = 1 ∧ s y = -s x := by
  apply colored_pinch col s c l hl hs (a⁻¹ * g)
  rw [map_mul,map_inv,← he,inv_mul_cancel_left]

end IdentitySystem.Pinch
end

-- IdentitySystem.Marked
section
/-! Conditional reduction of the theorem to finite ribbon constructions and
the boundary lemma. The constructions and surgery are explicit hypotheses. -/


noncomputable section
namespace IdentitySystem.Diagrams
open Monoid

variable {G : Type*} [Group G] {m : ℕ} {rows : Fin m → Row G m}

/-- A word realized before cancellation still has a nonempty outer list. -/
def Realized (rows : Fin m → Row G m) (x : Word G m) : Prop :=
  ∃ (D V : Type) (_ : Fintype D) (_ : Fintype V) (M : MarkedDiagram rows D V),
    M.outer ≠ [] ∧ M.value = x

/-- The six operations needed to read the inductive normal-closure witness. -/
structure Constructions (rows : Fin m → Row G m) : Prop where
  pos : ∀ i, Realized rows (rows i).word
  neg : ∀ i, Realized rows (rows i).word⁻¹
  mul : ∀ {x y}, Realized rows x → Realized rows y → Realized rows (x * y)
  conjCoefficient : ∀ (a : G) {x}, Realized rows x →
    Realized rows (Coprod.inl a * x * (Coprod.inl a)⁻¹)
  conjGenerator : ∀ (j : Fin m) {x}, Realized rows x →
    Realized rows (Coprod.inr (FreeGroup.of j) * x * (Coprod.inr (FreeGroup.of j))⁻¹)
  conjInverse : ∀ (j : Fin m) {x}, Realized rows x →
    Realized rows ((Coprod.inr (FreeGroup.of j))⁻¹ * x * Coprod.inr (FreeGroup.of j))

theorem Constructions.realize (ops : Constructions rows) {x : Word G m}
    (h : NonemptyProduct (fun i => (rows i).word) x) : Realized rows x := by
  induction h with
  | pos i => exact ops.pos i
  | neg i => exact ops.neg i
  | mul _ _ hx hy => exact ops.mul hx hy
  | conjCoefficient a _ ih => exact ops.conjCoefficient a ih
  | conjGenerator j _ ih => exact ops.conjGenerator j ih
  | conjInverse j _ ih => exact ops.conjInverse j ih

/-- This is the only consequence of the boundary theorem needed for surgery. -/
def OneCorner (rows : Fin m → Row G m) : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] (C : ClosedDiagram rows D V),
    C.ribbon.Connected → C.ribbon.Planar → ∀ (u : D → G) (p : D),
      (∀ d, d ≠ p → C.ribbon.coeff d = u (C.ribbon.θ d) * (u (C.ribbon.σ d))⁻¹) →
      C.ribbon.coeff p = u (C.ribbon.θ p) * (u (C.ribbon.σ p))⁻¹

theorem Boundary.oneCorner (hb : Boundary rows) : OneCorner rows := by
  intro D V _ _ C hc hp u p hu
  exact C.corner_rigidity hb hc hp u p hu

/-- A local surgery, on the same finite types. The two erased darts may
remain isolated. No assumption on the value being a coefficient is made. -/
def Cap (rows : Fin m → Row G m) : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] (M : MarkedDiagram rows D V)
    (pre post : List D) (x y : D), M.outer = pre ++ x :: y :: post →
      M.ribbon.σ x = y → M.ribbon.color x = M.ribbon.color y →
      M.ribbon.coeff x = 1 → M.ribbon.sign y = -M.ribbon.sign x →
      ∃ N : MarkedDiagram rows D V, N.outer = pre ++ post ∧ N.value = M.value

variable {D V : Type}

theorem MarkedDiagram.adjacent (M : MarkedDiagram rows D V)
    {pre post : List D} {x y : D} (h : M.outer = pre ++ x :: y :: post) :
    M.ribbon.σ x = y := by
  have hc := M.circle
  rw [h] at hc
  simp only [List.append_assoc, List.cons_append] at hc
  change ((M.marker :: pre) ++ x :: y :: (post ++ [M.marker])).IsChain _ at hc
  exact (List.isChain_append_cons_cons.mp hc).2.1

/-- The cancellation induction depends only on the local cap operation. -/
theorem MarkedDiagram.coefficient_eq_one [Fintype D] [Fintype V]
    (M : MarkedDiagram rows D V) (cap : Cap rows) (g : G) (he : M.value = Coprod.inl g) :
    g = 1 := by
  suffices ∀ n : ℕ, ∀ N : MarkedDiagram rows D V,
      N.outer.length = n → N.value = Coprod.inl g → g = 1 from this _ M rfl he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro N hn hv
    by_cases h : N.outer = []
    · apply (Coprod.inl_injective (N := FreeGroup (Fin m)))
      rw [map_one, ← hv, N.value_empty h]
    obtain ⟨pre, post, x, y, hl, hcol, hx, hy⟩ :=
      Pinch.marked_pinch N.ribbon.color N.ribbon.sign N.ribbon.coeff N.outer h N.unit
        (N.ribbon.coeff N.marker) g hv
    obtain ⟨N', hl', hv'⟩ := cap D V N pre post x y hl (N.adjacent hl) hcol hx hy
    refine ih N'.outer.length ?_ N' rfl (hv'.trans hv)
    simp only [hl, hl', List.length_append, List.length_cons] at hn ⊢
    omega

/-- The theorem for explicit row representatives, conditional on exactly
the realization operations, cap construction and boundary theorem. -/
theorem target_of_boundary (rows : Fin m → Row G m) (ops : Constructions rows)
    (surgery : OneCorner rows → Cap rows)
    (boundary : (∀ i j, exponent (rows i).word j = if i = j then 1 else 0) →
      Boundary rows) :
    target (fun i => (rows i).word) := by
  apply (target_iff_nonemptyProduct _).mpr
  intro hw g hg
  obtain ⟨D, V, fD, fV, M, _, he⟩ := ops.realize hg
  exact M.coefficient_eq_one (surgery (boundary hw).oneCorner) g he

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.CapValue
section
/-!
# Outer-word equality for the cap operation

Removing adjacent inverse letters appends the coefficient following the
second letter to the preceding corner. The preceding corner can be the
marker. We use its zero sign to include it in the same list calculation.
-/


namespace IdentitySystem.Pinch
open Monoid

variable {G D : Type*} [Group G] {m : ℕ}

theorem eval_congr (col col' : D → Fin m) (s s' : D → ℤ) (c c' : D → G)
    (l : List D) (hcol : ∀ z ∈ l, col' z = col z)
    (hs : ∀ z ∈ l, s' z = s z) (hc : ∀ z ∈ l, c' z = c z) :
    eval col' s' c' l = eval col s c l := by
  unfold eval
  apply congrArg List.prod
  apply List.map_congr_left
  intro z hz
  simp only [hcol z hz,hs z hz,hc z hz]

theorem eval_append (col : D → Fin m) (s : D → ℤ) (c : D → G) (l r : List D) :
    eval col s c (l ++ r) = eval col s c l * eval col s c r := by
  simp only [eval,List.map_append,List.prod_append]

theorem eval_cancel_pair (col : D → Fin m) (s : D → ℤ) (c : D → G)
    (x y : D) (post : List D)
    (hcol : col x = col y) (hc : c x = 1) (hs : s y = -s x) :
    eval col s c (x :: y :: post) = Coprod.inl (c y) * eval col s c post := by
  rw [eval_cons,eval_cons,hcol,hc,hs,map_one,mul_one,zpow_neg]
  simp only [mul_assoc,mul_inv_cancel_left]

/-- At the predecessor d, merge the trailing coefficient of y into c d. -/
theorem cap_at [DecidableEq D] (σ : Equiv.Perm D) (col : D → Fin m)
    (s s' : D → ℤ) (c c' : D → G) (pre post : List D) (d x y : D)
    (hn : (pre ++ d :: x :: y :: post).Nodup) (hd : σ d = x)
    (hcol : col x = col y) (hc : c x = 1) (hs : s y = -s x)
    (hs' : ∀ z ∈ pre ++ d :: post, s' z = s z)
    (hc' : ∀ z ∈ pre ++ d :: post, c' z = if σ z = x then c z * c y else c z) :
    eval col s' c' (pre ++ d :: post) = eval col s c (pre ++ d :: x :: y :: post) := by
  obtain ⟨_,hn',hsep⟩ := List.nodup_append.mp hn
  have hdpre : d ∉ pre := fun h => hsep d h d (by simp) rfl
  have hdpost : d ∉ post := fun h => (List.nodup_cons.mp hn').1 (by simp [h])
  have unchanged (l : List D) (hmem : ∀ z ∈ l, z ∈ pre ++ d :: post) (hnot : d ∉ l) :
      eval col s' c' l = eval col s c l := by
    refine eval_congr col col s s' c c' l (fun _ _ => rfl) (fun z hz => hs' z (hmem z hz)) ?_
    intro z hz
    have hne : σ z ≠ x := fun he => hnot ((σ.injective (he.trans hd.symm)) ▸ hz)
    rw [hc' z (hmem z hz),if_neg hne]
  rw [eval_append,eval_append,unchanged pre (by intro z hz; simp [hz]) hdpre,
    eval_cons,eval_cons,unchanged post (by intro z hz; simp [hz]) hdpost,
    eval_cancel_pair col s c x y post hcol hc hs,hs' d (by simp),hc' d (by simp),
    if_pos hd,map_mul]
  simp only [mul_assoc]

/-- The outer marker need not be distinct from the predecessor of x. -/
theorem cap_value [DecidableEq D] (σ : Equiv.Perm D) (col : D → Fin m)
    (s s' : D → ℤ) (c c' : D → G) (o : D) (pre post : List D) (x y : D)
    (hn : (o :: (pre ++ x :: y :: post)).Nodup)
    (hchain : (o :: ((pre ++ x :: y :: post) ++ [o])).IsChain (fun d e => σ d = e))
    (ho : s o = 0) (hcol : col x = col y) (hc : c x = 1) (hs : s y = -s x)
    (hs' : ∀ z ∈ o :: (pre ++ post), s' z = s z)
    (hc' : ∀ z ∈ o :: (pre ++ post), c' z = if σ z = x then c z * c y else c z) :
    Coprod.inl (c' o) * eval col s' c' (pre ++ post) =
      Coprod.inl (c o) * eval col s c (pre ++ x :: y :: post) := by
  let d := (o :: pre).getLast (List.cons_ne_nil _ _)
  let prefixList := (o :: pre).dropLast
  have hprefix : prefixList ++ [d] = o :: pre := List.dropLast_concat_getLast _
  have rejoin (l : List D) : prefixList ++ d :: l = o :: (pre ++ l) := by
    calc
      _ = (prefixList ++ [d]) ++ l := by simp
      _ = _ := by rw [hprefix]; rfl
  have hadj : (prefixList ++ d :: x :: y :: (post ++ [o])).IsChain (fun a b => σ a = b) := by
    rw [rejoin]
    simpa only [List.append_assoc,List.cons_append] using hchain
  have hd : σ d = x := (List.isChain_append_cons_cons.mp hadj).2.1
  have h := cap_at σ col s s' c c' prefixList post d x y
    (by rw [rejoin]; exact hn) hd hcol hc hs
    (by rw [rejoin]; exact hs') (by rw [rejoin]; exact hc')
  rw [rejoin,rejoin,eval_cons,eval_cons,hs' o List.mem_cons_self,ho,zpow_zero,one_mul] at h
  exact h

end IdentitySystem.Pinch
end

-- IdentitySystem.MarkedOps
section
/-! Transport on the outer circle, conjugation by coefficients and the
interface between a geometric cap and its algebraic cancellation. -/

noncomputable section
namespace IdentitySystem.Diagrams
open Monoid
open scoped Classical

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

/-- Potential factors at the two ends of a band. -/
def Ribbon.transport (r : Ribbon G m D) (u : D → G) (l : List D) : Word G m :=
  (l.map fun d => (Coprod.inl (u d))⁻¹ *
    (Coprod.inr (FreeGroup.of (r.color d)) : Word G m) ^ r.sign d *
    Coprod.inl (u (r.θ d))).prod

theorem Ribbon.transport_path (r : Ribbon G m D) (u : D → G)
    (hu : ∀ d, r.coeff d = u (r.θ d) * (u (r.σ d))⁻¹) (o a : D) (l : List D)
    (hc : (a :: (l ++ [o])).IsChain (fun d e => r.σ d = e)) :
    (Coprod.inl (u (r.σ a)))⁻¹ * readList r.color r.sign r.coeff l =
      r.transport u l * (Coprod.inl (u o))⁻¹ := by
  induction l generalizing a with
  | nil =>
    have h : r.σ a = o := by simpa using hc
    simp [readList, transport, h]
  | cons d l ih =>
    obtain ⟨ha, ht⟩ := List.isChain_cons_cons.mp hc
    have h := ih d ht
    unfold readList transport at h ⊢
    simp only [List.map_cons, List.prod_cons, ha, hu d, map_mul, map_inv, mul_assoc]
    rw [h]
    simp only [mul_assoc]

theorem MarkedDiagram.value_transport (M : MarkedDiagram rows D V) :
    M.value = Coprod.inl (M.potential M.marker) * M.ribbon.transport M.potential M.outer *
      (Coprod.inl (M.potential M.marker))⁻¹ := by
  have h := M.ribbon.transport_path M.potential M.corners M.marker M.marker M.outer M.circle
  rw [value, M.corners, M.fixed, map_mul, map_inv, mul_assoc, h, mul_assoc]

def Ribbon.relabel (r : Ribbon G m D) (u : D → G) : Ribbon G m D :=
  { r with coeff := fun d => u (r.θ d) * (u (r.σ d))⁻¹ }

theorem MarkedDiagram.partner_ne (M : MarkedDiagram rows D V) {d : D}
    (hd : d ≠ M.marker) : M.ribbon.θ d ≠ M.marker :=
  fun h => hd (M.ribbon.θ.injective (h.trans M.fixed.symm))

/-- Change only the potential at the marker. In particular no disk sees
either endpoint of the changed potential in one of its corners. -/
def MarkedDiagram.conjCoefficient (M : MarkedDiagram rows D V) (a : G) :
    MarkedDiagram rows D V := by
  let u := Function.update M.potential M.marker (a * M.potential M.marker)
  let r := M.ribbon.relabel u
  have hd (p) : M.atlas.disk p ≠ M.marker :=
    fun h => M.disjoint p (List.mem_cons.mpr (Or.inl h))
  let A : DiskAtlas rows V r :=
    { M.atlas with
      corner := by
        intro v i
        have hσ : M.ribbon.σ (M.atlas.disk ⟨v,i⟩) ≠ M.marker := by
          rw [M.atlas.next]
          exact hd _
        rw [← M.atlas.corner]
        change u (M.ribbon.θ _) * (u (M.ribbon.σ _))⁻¹ = M.ribbon.coeff _
        rw [M.corners]
        simp only [u, Function.update_of_ne (M.partner_ne (hd _)), Function.update_of_ne hσ] }
  exact { M with ribbon := r, atlas := A, potential := u, corners := fun _ => rfl }

theorem MarkedDiagram.value_conjCoefficient (M : MarkedDiagram rows D V) (a : G) :
    (M.conjCoefficient a).value = Coprod.inl a * M.value * (Coprod.inl a)⁻¹ := by
  let u := Function.update M.potential M.marker (a * M.potential M.marker)
  have ht : M.ribbon.transport u M.outer = M.ribbon.transport M.potential M.outer := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro d hd
    have hn : d ≠ M.marker := fun h => (List.nodup_cons.mp M.nodup).1 (h ▸ hd)
    simp only [u, Function.update_of_ne hn, Function.update_of_ne (M.partner_ne hn)]
  rw [value_transport, value_transport]
  change Coprod.inl (u M.marker) * M.ribbon.transport u M.outer * (Coprod.inl (u M.marker))⁻¹ = _
  rw [ht]
  simp only [u, Function.update_self, map_mul, mul_inv_rev, mul_assoc]

theorem Realized.conjCoefficient {x : Word G m} (h : Realized rows x) (g : G) :
    Realized rows (Coprod.inl g * x * (Coprod.inl g)⁻¹) := by
  obtain ⟨D, V, fD, fV, M, hl, rfl⟩ := h
  exact ⟨D, V, fD, fV, M.conjCoefficient g, hl, M.value_conjCoefficient g⟩

/-- Required local changes at a cap. No word equation is postulated. -/
def CapGeometry (rows : Fin m → Row G m) : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] [DecidableEq D] (M : MarkedDiagram rows D V)
    (pre post : List D) (x y : D), M.outer = pre ++ x :: y :: post →
      M.ribbon.σ x = y → M.ribbon.color x = M.ribbon.color y →
      M.ribbon.coeff x = 1 → M.ribbon.sign y = -M.ribbon.sign x →
      ∃ N : MarkedDiagram rows D V, N.marker = M.marker ∧ N.outer = pre ++ post ∧
        N.ribbon.color = M.ribbon.color ∧
        (∀ z ∈ M.marker :: (pre ++ post), N.ribbon.sign z = M.ribbon.sign z) ∧
        (∀ z ∈ M.marker :: (pre ++ post), N.ribbon.coeff z =
          if M.ribbon.σ z = x then M.ribbon.coeff z * M.ribbon.coeff y else M.ribbon.coeff z)

theorem CapGeometry.cap (h : CapGeometry rows) : Cap rows := by
  intro D V _ _ M pre post x y hl hσ hc hx hy
  obtain ⟨N, ho, hl', hcolor, hs, hcoeff⟩ := h D V M pre post x y hl hσ hc hx hy
  refine ⟨N, hl', ?_⟩
  have hop := M.ribbon.opposite M.marker
  rw [M.fixed] at hop
  have hz : M.ribbon.sign M.marker = 0 := by omega
  have hn := M.nodup
  have hchain := M.circle
  rw [hl] at hn hchain
  unfold MarkedDiagram.value
  rw [ho, hl', hl, hcolor]
  exact Pinch.cap_value M.ribbon.σ M.ribbon.color M.ribbon.sign N.ribbon.sign
    M.ribbon.coeff N.ribbon.coeff M.marker pre post x y hn hchain hz hc hx hy hs hcoeff

structure RemainingConstructions (rows : Fin m → Row G m) : Prop where
  pos : ∀ i, Realized rows (rows i).word
  neg : ∀ i, Realized rows (rows i).word⁻¹
  mul : ∀ {x y}, Realized rows x → Realized rows y → Realized rows (x * y)
  conjGenerator : ∀ (j : Fin m) {x}, Realized rows x →
    Realized rows (Coprod.inr (FreeGroup.of j) * x * (Coprod.inr (FreeGroup.of j))⁻¹)
  conjInverse : ∀ (j : Fin m) {x}, Realized rows x →
    Realized rows ((Coprod.inr (FreeGroup.of j))⁻¹ * x * Coprod.inr (FreeGroup.of j))

theorem RemainingConstructions.complete (h : RemainingConstructions rows) :
    Constructions rows where
  pos := h.pos
  neg := h.neg
  mul := h.mul
  conjCoefficient := fun g _ hx => hx.conjCoefficient g
  conjGenerator := h.conjGenerator
  conjInverse := h.conjInverse

theorem target_of_geometry (rows : Fin m → Row G m) (ops : RemainingConstructions rows)
    (surgery : OneCorner rows → CapGeometry rows)
    (boundary : (∀ i j, exponent (rows i).word j = if i = j then 1 else 0) →
      Boundary rows) :
    target (fun i => (rows i).word) :=
  target_of_boundary rows ops.complete (fun h => (surgery h).cap) boundary

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.OneRow
section
/-! A marked annulus realizes either orientation of a single colored row.
The vertices, bands, faces and components are counted by explicit orbit
representatives. The potential at the marker is the identity. -/

noncomputable section
namespace IdentitySystem.Diagrams
open Monoid

variable {G : Type*} [Group G] {m : ℕ}

namespace Annulus
variable {I : Type}

private abbrev Darts (I : Type) := (I ⊕ I) ⊕ Unit
private abbrev inside (x : I) : Darts I := .inl (.inl x)
private abbrev outside (x : I) : Darts I := .inl (.inr x)
private abbrev mark : Darts I := .inr ()

private def pair : Equiv.Perm (Darts I) :=
  (Equiv.sumComm I I).sumCongr (1 : Equiv.Perm Unit)

variable [DecidableEq I] (p : Equiv.Perm I) (a : I)

private def turn : Equiv.Perm (Darts I) :=
  Equiv.swap (outside a) mark * ((p.symm.sumCongr p).sumCongr (1 : Equiv.Perm Unit))

private theorem turn_mark : turn p a mark = outside a := by
  simp [turn, mark]

private theorem turn_inside (j : I) : turn p a (inside j) = inside (p.symm j) := by
  simp [turn, inside, outside, mark, Equiv.swap_apply_def]

private theorem turn_outside (j : I) : turn p a (outside j) =
    if p j = a then mark else outside (p j) := by
  simp [turn, outside, mark, Equiv.swap_apply_def]

private theorem circle (t : List I) (hn : (a :: t).Nodup)
    (hc : ((a :: t) ++ [a]).IsChain (fun i j => p i = j)) :
    (mark :: ((a :: t).map outside ++ [mark])).IsChain (fun i j => turn p a i = j) := by
  refine List.isChain_cons_cons.mpr ⟨turn_mark p a, ?_⟩
  suffices ∀ (x : I) (l : List I), a ∉ l →
      (x :: (l ++ [a])).IsChain (fun i j => p i = j) →
      (outside x :: (l.map outside ++ [mark])).IsChain (fun i j => turn p a i = j) from
    this a t (List.nodup_cons.mp hn).1 hc
  intro x l
  induction l generalizing x with
  | nil =>
    intro _ h
    have hx : p x = a := by simpa using h
    simp [turn_outside, hx]
  | cons y l ih =>
    intro h hxy
    obtain ⟨hy, ht⟩ := List.isChain_cons_cons.mp hxy
    have hne : y ≠ a := fun e => h (by simp [e])
    refine List.isChain_cons_cons.mpr ⟨?_, ih y (fun he => h (List.mem_cons_of_mem _ he)) ht⟩
    simp [turn_outside, hy, hne]

omit [DecidableEq I] in
private theorem along (q : Equiv.Perm (Darts I)) (f : I → Darts I)
    (step : ∀ i, orbit q (f (p i)) (f i))
    (t : List I) (hc : (a :: t).IsChain (fun i j => p i = j))
    (j : I) (hj : j ∈ a :: t) : orbit q (f j) (f a) := by
  induction t generalizing a with
  | nil =>
    have : j = a := by simpa using hj
    rw [this]
  | cons k t ih =>
    obtain ⟨e, ht⟩ := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hj with rfl | h
    · exact (orbit q).refl _
    · exact (orbit q).trans' (ih k ht h) (e ▸ step a)

omit [DecidableEq I] in
private theorem band_count : Nat.card (Quotient (orbit (pair (I := I)))) =
    Nat.card (I ⊕ Unit) := by
  let f : Darts I → I ⊕ Unit := Sum.elim (Sum.elim Sum.inl Sum.inl) Sum.inr
  let s : I ⊕ Unit → Darts I := Sum.elim inside Sum.inr
  refine Nat.card_congr (orbitEquiv _ f s ?_ ?_ ?_)
  · rintro ((j|j)|j) <;> rfl
  · rintro (j|j) <;> rfl
  · rintro ((j|j)|j)
    · exact (orbit pair).refl _
    · exact Relation.EqvGen.rel _ _ rfl
    · exact (orbit pair).refl _

private theorem face_count : Nat.card (Quotient (orbit (turn p a * pair))) = Nat.card I := by
  let f : Darts I → I := Sum.elim (Sum.elim id p.symm) (fun _ => p.symm a)
  let q := turn p a * pair
  have ho (j : I) : orbit q (outside j) (inside (p.symm j)) :=
    Relation.EqvGen.rel _ _ (turn_inside p a j)
  refine Nat.card_congr (orbitEquiv q f inside ?_ (fun _ => rfl) ?_)
  · rintro ((j|j)|_)
    · change f (turn p a (outside j)) = j
      rw [turn_outside]
      split
      · next h => change p.symm a = j; rw [← h, p.symm_apply_apply]
      · exact p.symm_apply_apply j
    · change f (turn p a (inside j)) = p.symm j
      rw [turn_inside]
      rfl
    · change f (turn p a mark) = p.symm a
      rw [turn_mark]
      rfl
  · rintro ((j|j)|_)
    · exact (orbit q).refl _
    · exact ho j
    · exact (orbit q).trans' (Relation.EqvGen.rel _ _ (turn_mark p a)) (ho a)

private theorem planar [Fintype I] (t : List I)
    (hc : (a :: t).IsChain (fun i j => p i = j)) (he : ∀ i, i ∈ a :: t) :
    Nat.card (Quotient (orbit (turn p a))) + Nat.card (Quotient (orbit (pair (I := I)))) +
      Nat.card (Quotient (orbit (turn p a * pair))) =
        Nat.card (Darts I) + 2 * Nat.card (Quotient (orbit (turn p a) ⊔ orbit pair)) := by
  let q := turn p a
  have hi (j : I) : orbit q (inside j) (inside a) := by
    refine along p a q inside ?_ t hc j (he j)
    intro k
    apply Relation.EqvGen.rel
    rw [show q = turn p a from rfl, turn_inside, p.symm_apply_apply]
  have hm : orbit q mark (outside a) := Relation.EqvGen.rel _ _ (turn_mark p a)
  have ho (j : I) : orbit q (outside j) (outside a) := by
    refine along p a q outside ?_ t hc j (he j)
    intro k
    apply (orbit q).symm'
    by_cases h : p k = a
    · rw [h]
      exact (orbit q).trans' (Relation.EqvGen.rel _ _ (by
        change turn p a (outside k) = mark
        simp [turn_outside, h])) hm
    · apply Relation.EqvGen.rel
      change turn p a (outside k) = outside (p k)
      simp [turn_outside, h]
  have hv : Nat.card (Quotient (orbit q)) = Nat.card Bool := by
    let f : Darts I → Bool := Sum.elim (Sum.elim (fun _ => false) (fun _ => true)) (fun _ => true)
    let s (b : Bool) := if b then outside a else inside a
    refine Nat.card_congr (orbitEquiv q f s ?_ ?_ ?_)
    · rintro ((j|j)|_)
      · change f (turn p a (inside j)) = false
        rw [turn_inside]
        rfl
      · change f (turn p a (outside j)) = true
        rw [turn_outside]
        split <;> rfl
      · change f (turn p a mark) = true
        rw [turn_mark]
        rfl
    · rintro (_|_) <;> rfl
    · rintro ((j|j)|_)
      · exact hi j
      · exact ho j
      · exact hm
  have hcomp : Nat.card (Quotient (orbit q ⊔ orbit pair)) = 1 := by
    let S := orbit q ⊔ orbit pair
    have l : orbit q ≤ S := le_sup_left
    have r : orbit pair ≤ S := le_sup_right
    have hx : ∀ d, S d (outside a) := by
      rintro ((j|j)|_)
      · exact S.trans' (l (hi j)) (r (Relation.EqvGen.rel _ _ rfl))
      · exact l (ho j)
      · exact l hm
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨Quotient.mk _ mark⟩⟩
    intro x y
    exact Quotient.inductionOn₂ x y fun u v =>
      Quotient.sound (S.trans' (hx u) (S.symm' (hx v)))
  unfold q at hv hcomp
  rw [hv, hcomp, band_count, face_count]
  simp [Darts, Nat.card_eq_fintype_card]
  omega

private theorem realize (rows : Fin m → Row G m) (i : Fin m)
    (ρ : Equiv.Perm (rows i).Pos) (ε : ℤ)
    (s : (rows i).Pos → ℤ) (u v : (rows i).Pos → G)
    (hε : ε = 1 ∨ ε = -1)
    (hp : ∀ j, ρ.symm j = if ε = 1 then (rows i).next j else (rows i).prev j)
    (hs : ∀ j, -s j = ε * (rows i).sign j)
    (hv : ∀ j, v j * (u (ρ.symm j))⁻¹ = if ε = 1 then
      (rows i).coeff j else ((rows i).coeff ((rows i).prev j))⁻¹)
    (l : List (rows i).Pos) (x : (rows i).Pos) (t : List (rows i).Pos)
    (hl : l = x :: t) (hn : l.Nodup) (he : ∀ j, j ∈ l)
    (hc : (l ++ [x]).IsChain (fun j k => ρ j = k)) :
    Realized rows (l.map fun j => (Coprod.inl (v j))⁻¹ *
      (Coprod.inr (FreeGroup.of ((rows i).color j)) : Word G m) ^ s j *
      Coprod.inl (u j)).prod := by
  subst l
  let w : Darts (rows i).Pos → G := Sum.elim (Sum.elim u v) (fun _ => 1)
  let r : Ribbon G m (Darts (rows i).Pos) := {
    σ := turn ρ x
    θ := pair
    color := Sum.elim (Sum.elim (rows i).color (rows i).color) (fun _ => (rows i).color x)
    sign := Sum.elim (Sum.elim (fun j => -s j) s) (fun _ => 0)
    coeff := fun d => w (pair d) * (w (turn ρ x d))⁻¹
    involutive := by rintro ((j|j)|j) <;> rfl
    sameColor := by rintro ((j|j)|j) <;> rfl
    opposite := by rintro ((j|j)|j) <;> simp [pair] }
  let A : DiskAtlas rows Unit r := {
    row := fun _ => i
    orient := fun _ => ε
    polarity := fun _ => hε
    disk := ⟨fun z => inside z.2, by
      rintro ⟨⟨⟩,j⟩ ⟨⟨⟩,k⟩ e
      have h := Sum.inl.inj (Sum.inl.inj e)
      cases h
      rfl⟩
    next := by
      intro _ j
      exact (turn_inside ρ x j).trans (congrArg inside (hp j))
    color := fun _ _ => rfl
    sign := fun _ j => hs j
    corner := by
      intro _ j
      change v j * (w (turn ρ x (inside j)))⁻¹ = _
      rw [turn_inside]
      exact hv j }
  let M : MarkedDiagram rows (Darts (rows i).Pos) Unit := {
    ribbon := r
    atlas := A
    marker := mark
    outer := (x :: t).map outside
    fixed := rfl
    nodup := by
      refine List.nodup_cons.mpr ⟨by simp [List.mem_map, mark, outside], hn.map ?_⟩
      exact fun _ _ e => Sum.inr.inj (Sum.inl.inj e)
    circle := circle ρ x t hn hc
    unit := by
      intro d hd
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
      change s j = 1 ∨ s j = -1
      have h := hs j
      rcases hε with h' | h' <;> rcases (rows i).unit j with h'' | h'' <;>
        simp only [h', h'', one_mul, neg_one_mul] at h <;> omega
    disjoint := by
      rintro ⟨_, j⟩
      change inside j ∉ mark :: (x :: t).map outside
      simp [List.mem_map, inside, outside, mark]
    cover := by
      rintro ((j|j)|_)
      · exact Or.inl ⟨⟨(), j⟩, rfl⟩
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, he j, rfl⟩)))
      · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl rfl)))
    planar := planar ρ x t (List.isChain_append.mp hc).1 he
    potential := w
    corners := fun _ => rfl }
  refine ⟨_, _, inferInstance, inferInstance, M, List.cons_ne_nil _ _, ?_⟩
  rw [M.value_transport]
  change Coprod.inl (1 : G) * r.transport w ((x :: t).map outside) *
    (Coprod.inl (1 : G))⁻¹ = _
  rw [map_one, inv_one, one_mul, mul_one]
  unfold Ribbon.transport
  rw [List.map_map]
  rfl

private def cycle (r : Row G m) : Equiv.Perm r.Pos where
  toFun := r.next
  invFun := r.prev
  left_inv := by
    intro j
    induction j using Fin.lastCases <;> simp [Row.next, Row.prev]
  right_inv := by
    intro j
    induction j using Fin.cases <;> simp [Row.next, Row.prev]

omit [Group G] in
private theorem chain (r : Row G m) :
    (List.finRange (r.n + 1)).IsChain (fun j k => cycle r j = k) := by
  apply List.isChain_iff_getElem.mpr
  intro j hj
  simp only [List.length_finRange] at hj
  let i : Fin r.n := ⟨j, by omega⟩
  have h₁ : (List.finRange (r.n + 1))[j] = i.castSucc := by
    apply Fin.ext
    rw [List.getElem_finRange]
    rfl
  have h₂ : (List.finRange (r.n + 1))[j+1] = i.succ := by
    apply Fin.ext
    rw [List.getElem_finRange]
    rfl
  rw [h₁, h₂]
  simp [cycle, Row.next]

omit [Group G] in
private theorem forward (r : Row G m) :
    (List.finRange (r.n + 1) ++ [0]).IsChain (fun j k => cycle r j = k) := by
  refine List.isChain_append.mpr ⟨chain r, List.isChain_singleton _, ?_⟩
  simp [List.finRange_succ_last, cycle, Row.next]

omit [Group G] in
private theorem backward (r : Row G m) :
    ((List.finRange (r.n + 1)).reverse ++ [Fin.last r.n]).IsChain
      (fun j k => (cycle r).symm j = k) := by
  refine List.isChain_append.mpr ⟨List.isChain_reverse.mpr ?_, List.isChain_singleton _, ?_⟩
  · exact (chain r).imp (fun _ _ h => (cycle r).symm_apply_eq.mpr h.symm)
  · simp [List.finRange_succ, cycle, Row.prev]

end Annulus

open Annulus

/-- Read the outer circle in the given order, with a negative disk inside. -/
theorem Realized.row_pos (rows : Fin m → Row G m) (i : Fin m) :
    Realized rows (rows i).word := by
  have h := realize rows i (cycle (rows i)) (-1) (rows i).sign (rows i).coeff (fun _ => 1)
    (Or.inr rfl) (by intro j; simp [cycle]) (by intro j; simp)
    (by intro j; simp [cycle]) (List.finRange ((rows i).n + 1)) 0 _
    List.finRange_succ (List.nodup_finRange _) (by simp) (forward (rows i))
  simpa only [Row.word, readList, map_one, inv_one, one_mul] using h

/-- Reading in reverse order puts each inverse coefficient before its letter. -/
theorem Realized.row_neg (rows : Fin m → Row G m) (i : Fin m) :
    Realized rows (rows i).word⁻¹ := by
  have h := realize rows i (cycle (rows i)).symm 1 (fun j => -(rows i).sign j)
    (fun _ => 1) (rows i).coeff (Or.inl rfl) (by intro j; simp [cycle])
    (by intro j; simp) (by intro j; simp) (List.finRange ((rows i).n + 1)).reverse
    (Fin.last (rows i).n) ((List.finRange (rows i).n).map Fin.castSucc).reverse
    (by rw [List.finRange_succ_last]; simp) (by simp [List.nodup_finRange])
    (by simp) (backward (rows i))
  unfold Row.word readList
  rw [List.prod_inv_reverse, List.map_map]
  simpa only [List.map_reverse, Function.comp_def, map_one, mul_one, zpow_neg,
    mul_inv_rev] using h

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.Splice
section
/-!
# Multiplication of marked diagrams

The permutation facts about joining two circles are separated from the
colored disk atlas. The second potential is translated on the right so
that the potentials of the two markers agree.
-/


noncomputable section
namespace IdentitySystem.Diagrams
open Monoid Equiv
open scoped Classical

variable {G : Type*} [Group G] {m : ℕ} {D E V W : Type} {rows : Fin m → Row G m}

theorem Ribbon.transport_append (r : Ribbon G m D) (u : D → G) (l k : List D) :
    r.transport u (l ++ k) = r.transport u l * r.transport u k := by
  simp only [transport,List.map_append,List.prod_append]

theorem Ribbon.transport_gauge (r : Ribbon G m D) (q : Ribbon G m E)
    (u : D → G) (v : E → G) (f : D → E) (g : G)
    (hb : ∀ d, q.θ (f d) = f (r.θ d))
    (hc : ∀ d, q.color (f d) = r.color d)
    (hs : ∀ d, q.sign (f d) = r.sign d)
    (hg : ∀ d, v (f d) = u d * g) (l : List D) :
    q.transport v (l.map f) = (Coprod.inl g)⁻¹ * r.transport u l * Coprod.inl g := by
  induction l with
  | nil => simp [transport]
  | cons d l ih =>
    simp only [transport,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    simp only [hb,hc,hs,hg,map_mul,mul_inv_rev,mul_assoc,mul_inv_cancel_left]

namespace MarkedDiagram
variable (M : MarkedDiagram rows D V) (N : MarkedDiagram rows E W)

def spliceOffset : G := (N.potential N.marker)⁻¹ * M.potential M.marker

def splicePotential : D ⊕ E → G :=
  Sum.elim M.potential (fun d => N.potential d * M.spliceOffset N)

def spliceRibbon (σ : Perm (D ⊕ E)) : Ribbon G m (D ⊕ E) where
  σ := σ
  θ := M.ribbon.θ.sumCongr N.ribbon.θ
  color := Sum.elim M.ribbon.color N.ribbon.color
  sign := Sum.elim M.ribbon.sign N.ribbon.sign
  coeff := fun d =>
    M.splicePotential N ((M.ribbon.θ.sumCongr N.ribbon.θ) d) * (M.splicePotential N (σ d))⁻¹
  involutive := by
    rintro (d | d)
    · exact congrArg Sum.inl (M.ribbon.involutive d)
    · exact congrArg Sum.inr (N.ribbon.involutive d)
  sameColor := by
    rintro (d | d)
    · exact M.ribbon.sameColor d
    · exact N.ribbon.sameColor d
  opposite := by
    rintro (d | d)
    · exact M.ribbon.opposite d
    · exact N.ribbon.opposite d

def spliceList : List (D ⊕ E) := M.outer.map Sum.inl ++ N.outer.map Sum.inr

/-- Only facts about the uncolored permutations and the two outside cycles. -/
structure SpliceData where
  σ : Perm (D ⊕ E)
  left : ∀ d, M.ribbon.σ d ≠ M.marker → σ (.inl d) = .inl (M.ribbon.σ d)
  right : ∀ d, d ≠ N.marker → N.ribbon.σ d ≠ N.marker → σ (.inr d) = .inr (N.ribbon.σ d)
  deleted : σ (.inr N.marker) = .inr N.marker
  circle : (Sum.inl M.marker :: (M.spliceList N ++ [.inl M.marker])).IsChain
    (fun d e => σ d = e)
  planar : (M.spliceRibbon N σ).Planar

def spliceRow : V ⊕ W → Fin m := Sum.elim M.atlas.row N.atlas.row

def spliceDisk : (Σ v, (rows (M.spliceRow N v)).Pos) → D ⊕ E
  | ⟨.inl v,i⟩ => .inl (M.atlas.disk ⟨v,i⟩)
  | ⟨.inr w,i⟩ => .inr (N.atlas.disk ⟨w,i⟩)

theorem spliceDisk_inj : Function.Injective (M.spliceDisk N) := by
  rintro ⟨v,i⟩ ⟨w,j⟩ he
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      have h := M.atlas.disk.injective (Sum.inl.inj he)
      exact congrArg (fun z : Σ v, (rows (M.atlas.row v)).Pos =>
        (⟨Sum.inl z.1,z.2⟩ : Σ v, (rows (M.spliceRow N v)).Pos)) h
    | inr w => exact False.elim (Sum.inl_ne_inr he)
  | inr v =>
    cases w with
    | inl w => exact False.elim (Sum.inr_ne_inl he)
    | inr w =>
      have h := N.atlas.disk.injective (Sum.inr.inj he)
      exact congrArg (fun z : Σ w, (rows (N.atlas.row w)).Pos =>
        (⟨Sum.inr z.1,z.2⟩ : Σ v, (rows (M.spliceRow N v)).Pos)) h

lemma disk_ne_marker (a : Σ v, (rows (M.atlas.row v)).Pos) :
    M.atlas.disk a ≠ M.marker :=
  fun h => M.disjoint a (List.mem_cons.mpr (Or.inl h))

lemma next_ne_marker (v : V) (i : (rows (M.atlas.row v)).Pos) :
    M.ribbon.σ (M.atlas.disk ⟨v,i⟩) ≠ M.marker := by
  rw [M.atlas.next]
  exact M.disk_ne_marker _

def spliceAtlas (p : M.SpliceData N) :
    DiskAtlas rows (V ⊕ W) (M.spliceRibbon N p.σ) where
  row := M.spliceRow N
  orient := Sum.elim M.atlas.orient N.atlas.orient
  polarity := by
    rintro (v|w)
    · exact M.atlas.polarity v
    · exact N.atlas.polarity w
  disk := ⟨M.spliceDisk N,M.spliceDisk_inj N⟩
  next := by
    rintro (v | w) i
    · exact (p.left _ (M.next_ne_marker v i)).trans (congrArg Sum.inl (M.atlas.next v i))
    · exact (p.right _ (N.disk_ne_marker _) (N.next_ne_marker w i)).trans
        (congrArg Sum.inr (N.atlas.next w i))
  color := by
    rintro (v|w) i
    · exact M.atlas.color v i
    · exact N.atlas.color w i
  sign := by
    rintro (v|w) i
    · exact M.atlas.sign v i
    · exact N.atlas.sign w i
  corner := by
    rintro (v|w) i
    · refine Eq.trans ?_ (M.atlas.corner v i)
      rw [M.corners]
      change M.potential (M.ribbon.θ _) *
        (M.splicePotential N (p.σ (.inl (M.atlas.disk ⟨v,i⟩))))⁻¹ = _
      rw [p.left _ (M.next_ne_marker v i)]
      rfl
    · refine Eq.trans ?_ (N.atlas.corner w i)
      rw [N.corners]
      change N.potential (N.ribbon.θ _) * M.spliceOffset N *
        (M.splicePotential N (p.σ (.inr (N.atlas.disk ⟨w,i⟩))))⁻¹ = _
      rw [p.right _ (N.disk_ne_marker _) (N.next_ne_marker w i)]
      simp only [splicePotential, Sum.elim_inr, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

def splice (p : M.SpliceData N) : MarkedDiagram rows (D ⊕ E) (V ⊕ W) where
  ribbon := M.spliceRibbon N p.σ
  atlas := M.spliceAtlas N p
  marker := .inl M.marker
  outer := M.spliceList N
  fixed := congrArg Sum.inl M.fixed
  circle := p.circle
  planar := p.planar
  potential := M.splicePotential N
  corners := fun _ => rfl
  nodup := by
    change ((M.marker :: M.outer).map Sum.inl ++ N.outer.map Sum.inr : List (D ⊕ E)).Nodup
    refine List.nodup_append.mpr ⟨M.nodup.map Sum.inl_injective,
      N.nodup.of_cons.map Sum.inr_injective,?_⟩
    intro x hx y hy he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    exact Sum.inl_ne_inr he
  unit := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · obtain ⟨d,hin,rfl⟩ := List.mem_map.mp h
      exact M.unit d hin
    · obtain ⟨d,hin,rfl⟩ := List.mem_map.mp h
      exact N.unit d hin
  disjoint := by
    rintro ⟨v|w,i⟩ he
    · change Sum.inl (M.atlas.disk ⟨v,i⟩) ∈ (Sum.inl M.marker :: M.spliceList N) at he
      exact M.disjoint ⟨v,i⟩ (by simpa [spliceList,List.mem_map] using he)
    · change Sum.inr (N.atlas.disk ⟨w,i⟩) ∈ (Sum.inl M.marker :: M.spliceList N) at he
      have hh : N.atlas.disk ⟨w,i⟩ ∈ N.outer := by simpa [spliceList,List.mem_map] using he
      exact N.disjoint ⟨w,i⟩ (List.mem_cons_of_mem _ hh)
  cover := by
    rintro (d | d)
    · rcases M.cover d with ⟨⟨v,i⟩,hi⟩ | hi | ⟨hd,hθ⟩
      · exact Or.inl ⟨⟨.inl v,i⟩,congrArg Sum.inl hi⟩
      · exact Or.inr (Or.inl (by simp [spliceList,List.mem_map]; simpa using hi))
      · by_cases he : d = M.marker
        · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl (congrArg Sum.inl he))))
        exact Or.inr (Or.inr ⟨(p.left d (by rw [hd]; exact he)).trans (congrArg Sum.inl hd),
          congrArg Sum.inl hθ⟩)
    · rcases N.cover d with ⟨⟨w,i⟩,hi⟩ | hi | ⟨hd,hθ⟩
      · exact Or.inl ⟨⟨.inr w,i⟩,congrArg Sum.inr hi⟩
      · rcases List.mem_cons.mp hi with he | he
        · subst d
          exact Or.inr (Or.inr ⟨p.deleted,congrArg Sum.inr N.fixed⟩)
        · exact Or.inr (Or.inl (by simp [spliceList,List.mem_map,he]))
      · by_cases he : d = N.marker
        · subst d
          exact Or.inr (Or.inr ⟨p.deleted,congrArg Sum.inr N.fixed⟩)
        exact Or.inr (Or.inr ⟨(p.right d he (by rw [hd]; exact he)).trans (congrArg Sum.inr hd),
          congrArg Sum.inr hθ⟩)

theorem splice_value (p : M.SpliceData N) :
    (M.splice N p).value = M.value * N.value := by
  rw [value_transport,value_transport,value_transport]
  change Coprod.inl (M.potential M.marker) *
    (M.spliceRibbon N p.σ).transport (M.splicePotential N)
      (M.outer.map Sum.inl ++ N.outer.map Sum.inr) *
    (Coprod.inl (M.potential M.marker))⁻¹ = _
  rw [Ribbon.transport_append,
    M.ribbon.transport_gauge _ M.potential _ Sum.inl 1 (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun d => (mul_one _).symm),
    N.ribbon.transport_gauge _ N.potential _ Sum.inr (M.spliceOffset N)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  simp only [spliceOffset,map_mul,map_inv,map_one,inv_one,one_mul,mul_one,
    mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel]

theorem splice_outer (p : M.SpliceData N) (hn : M.outer ≠ []) :
    (M.splice N p).outer ≠ [] := by
  change M.outer.map (Sum.inl : D → D ⊕ E) ++ N.outer.map Sum.inr ≠ []
  intro he
  exact hn (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1)

end MarkedDiagram

theorem Realized.mul_of_splice
    (join : ∀ (D E V W : Type) [Fintype D] [Fintype E]
        (M : MarkedDiagram rows D V) (N : MarkedDiagram rows E W),
        Nonempty (M.SpliceData N))
    {x y : Word G m} (hx : Realized rows x) (hy : Realized rows y) :
    Realized rows (x * y) := by
  obtain ⟨D,V,fD,fV,M,hm,rfl⟩ := hx
  obtain ⟨E,W,fE,fW,N,_,rfl⟩ := hy
  obtain ⟨p⟩ := join D E V W M N
  exact ⟨D ⊕ E,V ⊕ W,inferInstance,inferInstance,M.splice N p,
    M.splice_outer N p hm,M.splice_value N p⟩

end IdentitySystem.Diagrams
end
end

-- OAI.GroupTheory.Kervaire.PermutationCycles
section
-- Standalone import for the finite permutation lemmas.


namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev Cycles (σ : Equiv.Perm D) := Quotient (SameCycle.setoid σ)
def numCycles (σ : Equiv.Perm D) : ℕ := Fintype.card (Cycles σ)
def cycleList (σ : Equiv.Perm D) (x : D) : List D :=
  if σ x = x then [x] else σ.toList x

lemma cycleList_ne_nil (σ : Equiv.Perm D) (x : D) : cycleList σ x ≠ [] := by
  by_cases hx : σ x = x
  · simp [cycleList,hx]
  · simp [cycleList,hx,Equiv.Perm.toList_eq_nil_iff,Equiv.Perm.mem_support]
lemma cycleList_nodup (σ : Equiv.Perm D) (x : D) : (cycleList σ x).Nodup := by
  by_cases hx : σ x = x
  · simp [cycleList,hx]
  · simpa only [cycleList,if_neg hx] using σ.nodup_toList x
lemma mem_cycleList (σ : Equiv.Perm D) (x y : D) : y ∈ cycleList σ x ↔ σ.SameCycle x y := by
  by_cases hx : σ x = x
  · simp only [cycleList,if_pos hx,List.mem_singleton]
    exact ⟨fun h ↦ h ▸ SameCycle.rfl,fun h ↦ (h.eq_of_left hx).symm⟩
  · simp [cycleList,hx,Equiv.Perm.mem_toList_iff,Equiv.Perm.mem_support]
lemma cycleList_next (σ : Equiv.Perm D) (x y : D) (hy : y ∈ cycleList σ x) :
    (cycleList σ x).next y hy = σ y := by
  by_cases hx : σ x = x
  · have he : y = x := by simpa [cycleList,hx] using hy
    subst y
    simp [cycleList,hx,List.next]
  · simp only [cycleList,if_neg hx] at hy ⊢
    exact σ.next_toList_eq_apply x y hy

lemma class_mem_cycleList (σ : Equiv.Perm D) (z : Cycles σ) (x : D) :
    x ∈ cycleList σ z.out ↔ Quotient.mk _ x = z := by
  rw [mem_cycleList]
  exact ⟨fun h ↦ (Quotient.sound h.symm).trans z.out_eq,
    fun h ↦ (Quotient.exact (h.trans z.out_eq.symm)).symm⟩

def cycleEquiv (σ : Equiv.Perm D) : (Σ z : Cycles σ, Fin (cycleList σ z.out).length) ≃ D :=
  Equiv.ofBijective (fun p ↦ (cycleList σ p.1.out)[p.2.val]) (by
    constructor
    · rintro ⟨z,i⟩ ⟨w,j⟩ h
      have hi : Quotient.mk _ ((cycleList σ z.out)[i.val]) = z :=
        (class_mem_cycleList σ z _).mp (List.getElem_mem i.isLt)
      have hj : Quotient.mk _ ((cycleList σ w.out)[j.val]) = w :=
        (class_mem_cycleList σ w _).mp (List.getElem_mem j.isLt)
      have hz : z = w := hi.symm.trans ((congrArg (Quotient.mk _) h).trans hj)
      subst w
      have hij : i = j := (List.nodup_iff_injective_getElem.mp (cycleList_nodup σ z.out)) h
      subst j
      rfl
    · intro x
      let z : Cycles σ := Quotient.mk _ x
      have hx : x ∈ cycleList σ z.out := (class_mem_cycleList σ z x).mpr rfl
      obtain ⟨i,hi,hix⟩ := List.getElem_of_mem hx
      exact ⟨⟨z,⟨i,hi⟩⟩,hix⟩)

lemma cycleEquiv_rotate (σ : Equiv.Perm D) (z : Cycles σ)
    (i : Fin (cycleList σ z.out).length) :
    σ (cycleEquiv σ ⟨z,i⟩) = cycleEquiv σ ⟨z,finRotate _ i⟩ := by
  have hn : 0 < (cycleList σ z.out).length := List.length_pos_iff.mpr (cycleList_ne_nil σ _)
  have hx := cycleList_next σ z.out ((cycleList σ z.out)[i.val]) (List.getElem_mem i.isLt)
  rw [List.next_getElem _ (cycleList_nodup σ z.out)] at hx
  change σ ((cycleList σ z.out)[i.val]) = (cycleList σ z.out)[(finRotate _ i).val]
  rw [← hx]
  congr 1
  let _ : NeZero (cycleList σ z.out).length := ⟨hn.ne'⟩
  simp [finRotate_apply,Fin.val_add,Nat.add_mod]

/-- Every finite permutation has a literal decomposition into nonempty cyclic
lists, including its fixed points. -/
lemma exists_cycle_coordinates (σ : Equiv.Perm D) :
    ∃ (n : Cycles σ → ℕ) (e : (Σ z, Fin (n z+1)) ≃ D),
      ∀ z i, σ (e ⟨z,i⟩) = e ⟨z,finRotate (n z+1) i⟩ := by
  let n : Cycles σ → ℕ := fun z ↦ (cycleList σ z.out).length - 1
  have hn (z : Cycles σ) : n z + 1 = (cycleList σ z.out).length := by
    have hh := List.length_pos_iff.mpr (cycleList_ne_nil σ z.out)
    dsimp [n]
    omega
  let E := Equiv.sigmaCongrRight (fun z ↦ finCongr (hn z))
  refine ⟨n,E.trans (cycleEquiv σ),?_⟩
  intro z i
  change σ (cycleEquiv σ ⟨z,finCongr (hn z) i⟩) =
    cycleEquiv σ ⟨z,finCongr (hn z) (finRotate _ i)⟩
  rw [cycleEquiv_rotate]
  apply congrArg (cycleEquiv σ)
  apply congrArg (fun j : Fin (cycleList σ z.out).length ↦ (⟨z,j⟩ : Σ z : Cycles σ, Fin (cycleList σ z.out).length))
  apply Fin.ext
  simp [finRotate_apply,Fin.val_add,hn]

lemma sameCycle_map_eq {B : Type*} (σ : Equiv.Perm D) (f : D → B)
    (hf : ∀ d, f (σ d) = f d) {x y : D} (h : σ.SameCycle x y) : f x = f y := by
  obtain ⟨n,_,_,rfl⟩ := h.exists_pow_eq σ
  suffices ∀ n : ℕ, f ((σ^n) x) = f x from (this n).symm
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa only [pow_succ',mul_apply,hf] using ih

omit [Fintype D] in
lemma formPerm_cut (x y : D) (l m : List D) (h : (x :: (l ++ y :: m)).Nodup) :
    swap x y * (x :: (l ++ y :: m)).formPerm = (x :: l).formPerm * (y :: m).formPerm := by
  induction l generalizing x with
  | nil => simp [List.formPerm_cons_cons]
  | cons a l ih =>
    have hyx : y ≠ x := fun he ↦ h.notMem (by simp [he])
    have hya : y ≠ a := fun he ↦ h.of_cons.notMem (by simp [he])
    have hc : swap x y * swap x a = swap x a * swap a y := by
      rw [swap_mul_eq_mul_swap]
      simp only [swap_inv,swap_apply_left,swap_apply_of_ne_of_ne hyx hya]
    change swap x y * (swap x a * (a :: (l ++ y :: m)).formPerm) =
      (swap x a * (a :: l).formPerm) * (y :: m).formPerm
    rw [← mul_assoc,hc,mul_assoc,ih a h.of_cons,mul_assoc]

omit [Fintype D] [DecidableEq D] in
lemma mem_formPerm_of_fixed (l : List D) (σ : Equiv.Perm D)
    (h : ∀ x ∈ l, σ x = x) (x : D) : σ x ∈ l ↔ x ∈ l := by
  constructor
  · intro hx
    have he := h (σ x) hx
    have hh : σ x = x := σ.injective he
    rwa [hh] at hx
  · intro hx
    rwa [h x hx]

lemma sameCycle_swap_separates (σ : Equiv.Perm D) {x y : D}
    (hne : x ≠ y) (hxy : σ.SameCycle x y) :
    ¬ (swap x y * σ).SameCycle x y := by
  have hx : σ x ≠ x := fun hx ↦ hne (hxy.eq_of_left hx)
  have hs : x ∈ σ.support := Equiv.Perm.mem_support.mpr hx
  have hl : σ.toList x ≠ [] := fun he ↦ (Equiv.Perm.toList_eq_nil_iff.mp he) hs
  obtain ⟨a,t,ht⟩ := List.exists_cons_of_ne_nil hl
  have ha : a = x := by
    have hh := σ.toList_getElem_zero x hs
    simpa only [ht,List.getElem_cons_zero] using hh
  subst a
  have hy : y ∈ t := by
    have hh : y ∈ σ.toList x := Equiv.Perm.mem_toList_iff.mpr ⟨hxy,hs⟩
    simpa only [ht,List.mem_cons,or_iff_right (Ne.symm hne)] using hh
  obtain ⟨l,m,hm⟩ := List.mem_iff_append.mp hy
  subst t
  have hd : (x :: (l ++ y :: m)).Nodup := ht ▸ σ.nodup_toList x
  have hcut := formPerm_cut x y l m hd
  have hL : (x::l).Disjoint (y::m) := by
    intro a ha hb
    exact (List.nodup_append.mp (show ((x::l)++(y::m)).Nodup from hd)).2.2 a ha a hb rfl
  let f : D → Prop := fun d ↦ d ∈ x::l
  have hmem (d : D) : (x::l).formPerm ((y::m).formPerm d) ∈ x::l ↔ d ∈ x::l := by
    rw [List.formPerm_mem_iff_mem]
    exact mem_formPerm_of_fixed (x::l) (y::m).formPerm
      (fun z hz ↦ List.formPerm_apply_of_notMem (fun hzz ↦ hL hz hzz)) d
  have hi (d : D) : f ((swap x y * σ) d) = f d := by
    apply propext
    change (swap x y * σ) d ∈ x::l ↔ d ∈ x::l
    by_cases hc : d ∈ σ.toList x
    · have he : σ d = (x :: (l ++ y :: m)).formPerm d := by
        rw [← ht,σ.formPerm_toList]
        exact (SameCycle.cycleOf_apply (Equiv.Perm.mem_toList_iff.mp hc).1).symm
      change swap x y (σ d) ∈ x::l ↔ _
      rw [he,← Equiv.Perm.mul_apply,hcut]
      exact hmem d
    · have hx' : σ d ≠ x := by
        intro he
        apply hc
        rw [Equiv.Perm.mem_toList_iff]
        exact ⟨(sameCycle_apply_right.mp (he ▸ SameCycle.rfl)),hs⟩
      have hy' : σ d ≠ y := by
        intro he
        apply hc
        rw [Equiv.Perm.mem_toList_iff]
        exact ⟨sameCycle_apply_right.mp (he ▸ hxy),hs⟩
      rw [mul_apply,swap_apply_of_ne_of_ne hx' hy']
      have hdn : d ∉ x::l := fun hd' ↦ hc (ht ▸ (List.mem_append_left (y::m) hd'))
      have hσn : σ d ∉ x::l := by
        intro hh
        apply hc
        rw [Equiv.Perm.mem_toList_iff]
        have hm' : σ d ∈ σ.toList x := ht ▸ (List.mem_append_left (y::m) hh)
        exact ⟨sameCycle_apply_right.mp (Equiv.Perm.mem_toList_iff.mp hm').1,hs⟩
      simp only [hdn,hσn]
  intro hn
  have he := sameCycle_map_eq (swap x y * σ) f hi hn
  have hfx : f x := by simp [f]
  have hfy : ¬ f y := fun hy ↦ hL hy (by simp)
  exact hfy (he ▸ hfx)
end
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

lemma sameCycle_swap_merges (σ : Equiv.Perm D) {x y : D}
    (hxy : ¬ σ.SameCycle x y) : (swap x y * σ).SameCycle x y := by
  have hne : x ≠ y := fun he ↦ hxy (he ▸ SameCycle.rfl)
  have hex : ∃ n : ℕ, 0 < n ∧ (σ^n) x = x :=
    ⟨orderOf σ,orderOf_pos σ,by rw [pow_orderOf_eq_one]; rfl⟩
  let n := Nat.find hex
  have hn : 0 < n ∧ (σ^n) x = x := Nat.find_spec hex
  have hmin (i : ℕ) (hi : i < n) (hi0 : 0 < i) : (σ^i) x ≠ x := by
    intro he
    exact Nat.find_min hex hi ⟨hi0,he⟩
  have hyp (i : ℕ) : (σ^i) x ≠ y := fun he ↦ hxy ⟨i,by simpa using he⟩
  have hp (i : ℕ) (hi : i < n) : ((swap x y * σ)^i) x = (σ^i) x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',mul_apply,ih (by omega)]
      change swap x y (σ ((σ^i) x)) = _
      have he : σ ((σ^i) x) = (σ^(i+1)) x := by rw [pow_succ',mul_apply]
      rw [he,swap_apply_of_ne_of_ne (hmin (i+1) hi (by omega)) (hyp (i+1))]
  have hlast : ((swap x y * σ)^n) x = y := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.1.ne'
    rw [hm,pow_succ',mul_apply,hp m (by omega)]
    change swap x y (σ ((σ^m) x)) = y
    have he : σ ((σ^m) x) = x := by simpa only [hm,pow_succ',mul_apply] using hn.2
    rw [he,swap_apply_left]
  exact ⟨n,by simpa using hlast⟩

omit [Fintype D] in
lemma map_swap_eq {B : Type*} (f : D → B) {x y : D} (hxy : f x = f y) (d : D) :
    f (swap x y d) = f d := by
  by_cases hx : d = x
  · subst d; simpa using hxy.symm
  by_cases hy : d = y
  · subst d; simpa using hxy
  rw [swap_apply_of_ne_of_ne hx hy]

lemma sameCycle_transfer (σ : Equiv.Perm D) {x y : D}
    (hxy : (swap x y * σ).SameCycle x y) {d e : D} (hde : σ.SameCycle d e) :
    (swap x y * σ).SameCycle d e := by
  let τ := swap x y * σ
  let f : D → Cycles τ := Quotient.mk _
  have hfτ (a : D) : f (τ a) = f a := Quotient.sound (SameCycle.rfl.apply_left)
  have hfxy : f x = f y := Quotient.sound hxy
  apply Quotient.exact (s := SameCycle.setoid τ)
  exact sameCycle_map_eq σ f (fun a ↦ by
    have he : σ a = swap x y (τ a) := by simp [τ]
    rw [he,map_swap_eq f hfxy,hfτ]) hde

omit [DecidableEq D] in
lemma numCycles_eq_card {B : Type*} [Fintype B] (σ : Equiv.Perm D) (f : D → B)
    (hfs : Function.Surjective f) (hf : ∀ x y, σ.SameCycle x y ↔ f x = f y) :
    numCycles σ = Fintype.card B := by
  let E : Cycles σ ≃ B := Equiv.ofBijective
    (Quotient.lift f (fun x y h ↦ (hf x y).mp h)) (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with | h x =>
          induction y using Quotient.inductionOn with | h y =>
            exact fun he ↦ Quotient.sound ((hf x y).mpr he)
      · intro b
        obtain ⟨d,rfl⟩ := hfs b
        exact ⟨Quotient.mk _ d,rfl⟩)
  exact Fintype.card_congr E

lemma numCycles_swap_merge (σ : Equiv.Perm D) {x y : D}
    (hxy : ¬ σ.SameCycle x y) : numCycles (swap x y * σ) + 1 = numCycles σ := by
  let τ := swap x y * σ
  let C := Cycles σ
  let q : D → C := Quotient.mk _
  have hq : q x ≠ q y := fun he ↦ hxy (Quotient.exact he)
  let B := {z : C // z ≠ q y}
  let f : D → B := fun d ↦ if hd : q d = q y then ⟨q x,hq⟩ else ⟨q d,hd⟩
  have hfval (d : D) : (f d).val = if q d = q y then q x else q d := by
    dsimp [f]
    split <;> simp_all
  have hfq (d e : D) (he : q d = q e) : f d = f e := by
    apply Subtype.ext
    simp only [hfval,he]
  have hfσ (d : D) : f (σ d) = f d := hfq _ _ (Quotient.sound SameCycle.rfl.apply_left)
  have hfxy : f x = f y := by
    apply Subtype.ext
    simp [hfval,hq]
  have hfs : Function.Surjective f := by
    intro ⟨z,hz⟩
    refine ⟨z.out,?_⟩
    apply Subtype.ext
    simp only [hfval]
    have he : q z.out = z := z.out_eq
    rw [he,if_neg hz]
  have hτ : τ.SameCycle x y := sameCycle_swap_merges σ hxy
  have hf (d e : D) : τ.SameCycle d e ↔ f d = f e := by
    constructor
    · exact sameCycle_map_eq τ f (fun a ↦ by
        change f (swap x y (σ a)) = f a
        rw [map_swap_eq f hfxy,hfσ])
    · intro he
      have hv := congrArg Subtype.val he
      simp only [hfval] at hv
      by_cases hd : q d = q y <;> by_cases he : q e = q y
      · exact sameCycle_transfer σ hτ (Quotient.exact (hd.trans he.symm))
      · simp only [if_pos hd,if_neg he] at hv
        exact (sameCycle_transfer σ hτ (Quotient.exact hd)).trans
          (hτ.symm.trans (sameCycle_transfer σ hτ (Quotient.exact hv)))
      · simp only [if_neg hd,if_pos he] at hv
        exact (sameCycle_transfer σ hτ (Quotient.exact hv)).trans
          (hτ.trans (sameCycle_transfer σ hτ (Quotient.exact he.symm)))
      · simp only [if_neg hd,if_neg he] at hv
        exact sameCycle_transfer σ hτ (Quotient.exact hv)
  rw [numCycles_eq_card τ f hfs hf]
  change Fintype.card {z : C // z ≠ q y} + 1 = Fintype.card C
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_unique]
  have hc : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨q x⟩
  omega

lemma numCycles_swap_split (σ : Equiv.Perm D) {x y : D} (hne : x ≠ y)
    (hxy : σ.SameCycle x y) : numCycles (swap x y * σ) = numCycles σ + 1 := by
  have h := numCycles_swap_merge (swap x y * σ) (sameCycle_swap_separates σ hne hxy)
  simpa only [← mul_assoc,swap_mul_self,one_mul] using h.symm
end KervaireRibbon

end

end OAI
end

-- OAI.GroupTheory.Kervaire.Components
section
namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

def classes (r : Setoid D) : ℕ := Fintype.card (Quotient r)
def joinPair (r : Setoid D) (x y : D) : Setoid D := r ⊔ SameCycle.setoid (swap x y)

lemma cycle_le_of_step (σ : Equiv.Perm D) (r : Setoid D) (h : ∀ d, r (σ d) d) :
    SameCycle.setoid σ ≤ r := by
  intro x y hxy
  apply Quotient.exact (s := r)
  exact sameCycle_map_eq σ (Quotient.mk r) (fun d ↦ Quotient.sound (h d)) hxy

lemma cycle_swap_le (r : Setoid D) (x y : D) (hxy : r x y) :
    SameCycle.setoid (swap x y) ≤ r := by
  apply cycle_le_of_step
  intro d
  by_cases hx : d = x
  · subst d; simpa using r.symm' hxy
  by_cases hy : d = y
  · subst d; simpa using hxy
  rw [swap_apply_of_ne_of_ne hx hy]

lemma joinPair_eq (r : Setoid D) {x y : D} (h : r x y) : joinPair r x y = r :=
  sup_eq_left.mpr (cycle_swap_le r x y h)
omit [Fintype D] in
lemma le_joinPair (r : Setoid D) (x y : D) : r ≤ joinPair r x y := le_sup_left
omit [Fintype D] in
lemma joinPair_rel (r : Setoid D) (x y : D) : joinPair r x y x y := by
  apply (le_sup_right : SameCycle.setoid (swap x y) ≤ joinPair r x y)
  have h : (swap x y).SameCycle x (swap x y x) := SameCycle.rfl.apply_right
  change (swap x y).SameCycle x y
  simpa only [swap_apply_left] using h

lemma classes_joinPair (r : Setoid D) {x y : D} (hxy : ¬ r x y) :
    classes (joinPair r x y) + 1 = classes r := by
  let q : D → Quotient r := Quotient.mk r
  have hq : q x ≠ q y := fun he ↦ hxy (Quotient.exact he)
  let B := {z : Quotient r // z ≠ q y}
  let f : D → B := fun d ↦ if hd : q d = q y then ⟨q x,hq⟩ else ⟨q d,hd⟩
  have hfval (d : D) : (f d).val = if q d = q y then q x else q d := by
    dsimp [f]; split <;> simp_all
  have hfr : r ≤ Setoid.ker f := by
    intro d e h
    apply Subtype.ext
    simp only [hfval,show q d = q e from Quotient.sound h]
  have hfxy : f x = f y := by apply Subtype.ext; simp [hfval,hq]
  have hle : joinPair r x y ≤ Setoid.ker f :=
    sup_le hfr (cycle_swap_le _ x y hfxy)
  have hge : Setoid.ker f ≤ joinPair r x y := by
    intro d e he
    have hv := congrArg Subtype.val he
    simp only [hfval] at hv
    have hr (d e : D) (h : q d = q e) : joinPair r x y d e :=
      le_joinPair r x y (Quotient.exact h)
    have hh := joinPair_rel r x y
    by_cases hd : q d = q y <;> by_cases he : q e = q y
    · exact hr _ _ (hd.trans he.symm)
    · simp only [if_pos hd,if_neg he] at hv
      exact (joinPair r x y).trans' (hr _ _ hd)
        ((joinPair r x y).trans' ((joinPair r x y).symm' hh) (hr _ _ hv))
    · simp only [if_neg hd,if_pos he] at hv
      exact (joinPair r x y).trans' (hr _ _ hv)
        ((joinPair r x y).trans' hh (hr _ _ he.symm))
    · simp only [if_neg hd,if_neg he] at hv
      exact hr _ _ hv
  have hfs : Function.Surjective f := by
    intro ⟨z,hz⟩
    refine ⟨z.out,?_⟩
    apply Subtype.ext
    simp only [hfval]
    have he : q z.out = z := z.out_eq
    rw [he,if_neg hz]
  have hc : classes (joinPair r x y) = Fintype.card B := by
    rw [le_antisymm hle hge]
    exact Fintype.card_congr (Setoid.quotientKerEquivOfSurjective f hfs)
  rw [hc]
  change Fintype.card {z : Quotient r // z ≠ q y} + 1 = Fintype.card (Quotient r)
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_unique]
  have hc : 0 < Fintype.card (Quotient r) := Fintype.card_pos_iff.mpr ⟨q x⟩
  omega

lemma cycles_swap_le (σ : Equiv.Perm D) (r : Setoid D) (h : SameCycle.setoid σ ≤ r)
    (x y : D) : SameCycle.setoid (swap x y * σ) ≤ joinPair r x y := by
  apply cycle_le_of_step
  intro d
  exact (joinPair r x y).trans'
    ((le_sup_right : SameCycle.setoid (swap x y) ≤ joinPair r x y)
      (SameCycle.rfl.apply_left : (swap x y).SameCycle (swap x y (σ d)) (σ d)))
    (le_joinPair r x y (h SameCycle.rfl.apply_left))

lemma numCycles_swap_le (σ : Equiv.Perm D) (x y : D) :
    numCycles (swap x y * σ) ≤ numCycles σ + 1 := by
  by_cases he : x = y
  · subst y
    rw [swap_self]
    change numCycles σ ≤ numCycles σ + 1
    omega
  by_cases hc : σ.SameCycle x y
  · rw [numCycles_swap_split σ he hc]
  · have h := numCycles_swap_merge σ hc
    omega

/-- Successively attach the edges, retaining the component equivalence relation. -/
def attachEdges (r : Setoid D) (l : List (D × D)) : Setoid D :=
  l.foldl (fun r p ↦ joinPair r p.1 p.2) r
def edgePerm (σ : Equiv.Perm D) (l : List (D × D)) : Equiv.Perm D :=
  l.foldl (fun σ p ↦ swap p.1 p.2 * σ) σ

lemma euler_edges (σ : Equiv.Perm D) (r : Setoid D) (h : SameCycle.setoid σ ≤ r)
    (l : List (D × D)) :
    numCycles (edgePerm σ l) + 2*classes r ≤
      numCycles σ + l.length + 2*classes (attachEdges r l) := by
  induction l generalizing σ r with
  | nil => simp [attachEdges,edgePerm]
  | cons p l ih =>
    have hh := ih (swap p.1 p.2 * σ) (joinPair r p.1 p.2) (cycles_swap_le σ r h _ _)
    change numCycles (edgePerm (swap p.1 p.2 * σ) l) + 2*classes r ≤
      numCycles σ + (l.length+1) + 2*classes (attachEdges (joinPair r p.1 p.2) l)
    by_cases hp : r p.1 p.2
    · rw [joinPair_eq r hp] at hh ⊢
      have hn := numCycles_swap_le σ p.1 p.2
      omega
    · have hc := classes_joinPair r hp
      have hn := numCycles_swap_merge σ (fun he ↦ hp (h he))
      omega

lemma euler_edges_connected (σ : Equiv.Perm D) (l : List (D × D))
    (hc : attachEdges (SameCycle.setoid σ) l = ⊤) [Nonempty D] :
    numCycles (edgePerm σ l) + numCycles σ ≤ l.length + 2 := by
  have hh := euler_edges σ (SameCycle.setoid σ) le_rfl l
  rw [hc] at hh
  have hcl : classes (⊤ : Setoid D) = 1 := by
    let _ : Subsingleton (Quotient (⊤ : Setoid D)) := Quotient.subsingleton_iff.mpr rfl
    exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ (Classical.arbitrary D),fun _ ↦ Subsingleton.elim _ _⟩
  change numCycles (edgePerm σ l) + 2*numCycles σ ≤
    numCycles σ + l.length + 2*classes (⊤ : Setoid D) at hh
  rw [hcl] at hh
  omega
end
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
lemma numCycles_one : numCycles (1 : Equiv.Perm D) = Fintype.card D := by
  exact numCycles_eq_card 1 id Function.surjective_id (fun _ _ ↦ sameCycle_one)

omit [DecidableEq D] in
lemma numCycles_conj (σ e : Equiv.Perm D) : numCycles (e*σ*e⁻¹) = numCycles σ := by
  apply numCycles_eq_card (e*σ*e⁻¹) (fun d ↦ (Quotient.mk _ (e⁻¹ d) : Cycles σ))
  · intro z
    exact ⟨e z.out,by simp⟩
  · intro x y
    rw [sameCycle_conj]
    exact @Quotient.eq D (SameCycle.setoid σ) _ _ |>.symm

omit [DecidableEq D] in
lemma numCycles_mul_comm (σ θ : Equiv.Perm D) : numCycles (σ*θ) = numCycles (θ*σ) := by
  have h := numCycles_conj (θ*σ) σ
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using h

lemma cycles_swap_sup (σ : Equiv.Perm D) (x y : D) :
    SameCycle.setoid (swap x y * σ) ⊔ SameCycle.setoid (swap x y) =
      SameCycle.setoid σ ⊔ SameCycle.setoid (swap x y) := by
  apply le_antisymm
  · exact sup_le (cycles_swap_le σ _ le_rfl x y) le_sup_right
  · apply sup_le _ le_sup_right
    have h := cycles_swap_le (swap x y * σ) (SameCycle.setoid (swap x y * σ)) le_rfl x y
    simpa only [← mul_assoc,swap_mul_self,one_mul,joinPair] using h

omit [Fintype D] in
lemma edgePerm_append (σ : Equiv.Perm D) (l m : List (D × D)) :
    edgePerm σ (l++m) = edgePerm (edgePerm σ l) m := by simp [edgePerm,List.foldl_append]
omit [Fintype D] in
lemma attachEdges_append (r : Setoid D) (l m : List (D × D)) :
    attachEdges r (l++m) = attachEdges (attachEdges r l) m := by simp [attachEdges,List.foldl_append]

omit [Fintype D] in
lemma edgePerm_mul (σ τ : Equiv.Perm D) (l : List (D × D)) :
    edgePerm (σ*τ) l = edgePerm σ l * τ := by
  induction l generalizing σ with
  | nil => rfl
  | cons p l ih =>
    change edgePerm (swap p.1 p.2 * (σ*τ)) l = edgePerm (swap p.1 p.2 * σ) l * τ
    rw [← mul_assoc,ih]

lemma exists_minimal_edges (θ : Equiv.Perm D) :
    ∃ l : List (D × D), edgePerm 1 l = θ ∧ l.length + numCycles θ = Fintype.card D ∧
      ∀ r : Setoid D, attachEdges r l = r ⊔ SameCycle.setoid θ := by
  generalize hn : θ.support.card = n
  induction n using Nat.strong_induction_on generalizing θ with
  | h n ih =>
    by_cases hθ : θ = 1
    · subst θ
      refine ⟨[],rfl,by simpa only [List.length_nil,zero_add] using numCycles_one,?_⟩
      intro r
      have he : SameCycle.setoid (1 : Equiv.Perm D) = ⊥ := by ext x y; exact sameCycle_one
      simp [attachEdges,he]
    · obtain ⟨x,hx⟩ : ∃ x, θ x ≠ x := by
        by_contra! h
        apply hθ
        ext x
        exact h x
      let τ := swap x (θ x) * θ
      have hτ : τ.support.card < n := hn ▸ card_support_swap_mul hx
      obtain ⟨l,hl,hcard,hjoin⟩ := ih τ.support.card hτ τ rfl
      refine ⟨l++[(x,θ x)],?_,?_,?_⟩
      · rw [edgePerm_append,hl]
        simp [edgePerm,τ,← mul_assoc]
      · have hc := numCycles_swap_split θ (Ne.symm hx) (SameCycle.rfl.apply_right)
        change numCycles τ = numCycles θ + 1 at hc
        simp only [List.length_append,List.length_singleton]
        omega
      · intro r
        rw [attachEdges_append,hjoin]
        change joinPair (r ⊔ SameCycle.setoid τ) x (θ x) = _
        rw [joinPair,sup_assoc,show SameCycle.setoid τ ⊔ SameCycle.setoid (swap x (θ x)) =
          SameCycle.setoid θ ⊔ SameCycle.setoid (swap x (θ x)) from cycles_swap_sup θ _ _]
        have hs : SameCycle.setoid (swap x (θ x)) ≤ SameCycle.setoid θ :=
          cycle_swap_le _ _ _ SameCycle.rfl.apply_right
        rw [sup_eq_left.mpr hs]

/-- The finite combinatorial Euler inequality, including all fixed points and
all components. No surface classification or topological assertion is assumed. -/
lemma euler_inequality (σ θ : Equiv.Perm D) :
    numCycles σ + numCycles θ + numCycles (σ*θ) ≤
      Fintype.card D + 2*classes (SameCycle.setoid σ ⊔ SameCycle.setoid θ) := by
  obtain ⟨l,hl,hcard,hjoin⟩ := exists_minimal_edges θ
  have he : edgePerm σ l = θ*σ := by
    have hh := edgePerm_mul 1 σ l
    simpa only [one_mul,hl] using hh
  have h := euler_edges σ (SameCycle.setoid σ) le_rfl l
  rw [he,hjoin,← numCycles_mul_comm σ θ] at h
  change numCycles (σ*θ) + 2*numCycles σ ≤
    numCycles σ + l.length + 2*classes (SameCycle.setoid σ ⊔ SameCycle.setoid θ) at h
  omega
end KervaireRibbon

end

end OAI
end

-- OAI.GroupTheory.Kervaire.Suppression
section
namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

def erase (σ : Equiv.Perm D) (x : D) : Equiv.Perm D := swap x (σ x) * σ

omit [Fintype D] in
lemma erase_fixed (σ : Equiv.Perm D) (x : D) : erase σ x x = x := by simp [erase]

omit [Fintype D] in
lemma erase_apply (σ : Equiv.Perm D) (x d : D) (hd : d ≠ x) :
    erase σ x d = if σ d = x then σ x else σ d := by
  change swap x (σ x) (σ d) = _
  split_ifs with he
  · rw [he,swap_apply_left]
  · exact swap_apply_of_ne_of_ne he (fun hh ↦ hd (σ.injective hh))

lemma numCycles_erase (σ : Equiv.Perm D) {x : D} (hx : σ x ≠ x) :
    numCycles (erase σ x) = numCycles σ + 1 :=
  numCycles_swap_split σ hx.symm SameCycle.rfl.apply_right

lemma cycles_erase_le (σ : Equiv.Perm D) (x : D) :
    SameCycle.setoid (erase σ x) ≤ SameCycle.setoid σ := by
  have h := cycles_swap_le σ (SameCycle.setoid σ) le_rfl x (σ x)
  rw [joinPair_eq _ SameCycle.rfl.apply_right] at h
  exact h

lemma sameCycle_erase (σ : Equiv.Perm D) {x d e : D} (hx : σ x ≠ x)
    (hd : d ≠ x) (he : e ≠ x) :
    (erase σ x).SameCycle d e ↔ σ.SameCycle d e := by
  refine ⟨fun h ↦ cycles_erase_le σ x h,?_⟩
  intro h
  let τ := erase σ x
  let f : D → Cycles τ := fun a ↦ Quotient.mk _ (if a = x then σ x else a)
  have hf (a : D) : f (σ a) = f a := by
    by_cases ha : a = x
    · subst a
      simp [f,hx]
    by_cases hs : σ a = x
    · have ht : τ a = σ x := by simp only [τ,erase_apply σ x a ha,if_pos hs]
      change Quotient.mk _ (if σ a = x then σ x else σ a) = Quotient.mk _ (if a = x then σ x else a)
      rw [if_pos hs,if_neg ha,← ht]
      exact Quotient.sound SameCycle.rfl.apply_left
    · have ht : τ a = σ a := by simp only [τ,erase_apply σ x a ha,if_neg hs]
      change Quotient.mk _ (if σ a = x then σ x else σ a) = Quotient.mk _ (if a = x then σ x else a)
      rw [if_neg hs,if_neg ha,← ht]
      exact Quotient.sound SameCycle.rfl.apply_left
  have hh := sameCycle_map_eq σ f hf h
  apply Quotient.exact (s := SameCycle.setoid τ)
  simpa only [f,if_neg hd,if_neg he] using hh

omit [DecidableEq D] in
lemma classes_le_of_le {r s : Setoid D} (h : r ≤ s) : classes s ≤ classes r := by
  apply Fintype.card_le_of_surjective (Quotient.map id (fun _ _ hh ↦ h hh))
  intro z
  induction z using Quotient.inductionOn with | h d => exact ⟨Quotient.mk _ d,rfl⟩

lemma classes_joinPair_le (r : Setoid D) (x y : D) : classes r ≤ classes (joinPair r x y) + 1 := by
  by_cases h : r x y
  · rw [joinPair_eq r h]; omega
  · rw [classes_joinPair r h]

def components (σ θ : Equiv.Perm D) : Setoid D := SameCycle.setoid σ ⊔ SameCycle.setoid θ

def planar (σ θ : Equiv.Perm D) : Prop :=
  numCycles σ + numCycles θ + numCycles (σ*θ) = Fintype.card D + 2*classes (components σ θ)

lemma components_swap_sup (σ θ : Equiv.Perm D) (x y : D) :
    joinPair (components (swap x y * σ) θ) x y = joinPair (components σ θ) x y := by
  unfold joinPair components
  have h := cycles_swap_sup σ x y
  simpa only [sup_right_comm] using congrArg (fun r : Setoid D ↦ r ⊔ SameCycle.setoid θ) h

/-- Splitting a vertex of a planar ribbon permutation preserves planarity.
The proof uses only the finite Euler inequality and the exact cycle split/merge count. -/
lemma planar_vertex_split (σ θ : Equiv.Perm D) {x y : D} (hne : x ≠ y)
    (hxy : σ.SameCycle x y) (hp : planar σ θ) : planar (swap x y * σ) θ := by
  let r := components (swap x y * σ) θ
  have hr : joinPair r x y = components σ θ := by
    dsimp [r]
    rw [components_swap_sup]
    exact joinPair_eq (components σ θ) ((le_sup_left : SameCycle.setoid σ ≤ components σ θ) hxy)
  have hv := numCycles_swap_split σ hne hxy
  by_cases hc : r x y
  · have hre : r = components σ θ := by simpa only [joinPair_eq _ hc] using hr
    have hi := euler_inequality (swap x y * σ) θ
    change _ ≤ _ + 2*classes r at hi
    rw [hre,hv,mul_assoc] at hi
    have hf : ¬ (σ*θ).SameCycle x y := by
      intro hh
      have hn := numCycles_swap_split (σ*θ) hne hh
      unfold planar at hp
      omega
    have hf' := numCycles_swap_merge (σ*θ) hf
    unfold planar at hp ⊢
    change numCycles (swap x y * σ) + numCycles θ + numCycles ((swap x y * σ)*θ) = _ + 2*classes r
    rw [hv,hre,mul_assoc]
    omega
  · have hφle : SameCycle.setoid ((swap x y * σ)*θ) ≤ r := by
      apply cycle_le_of_step
      intro d
      exact r.trans' ((le_sup_left : SameCycle.setoid (swap x y * σ) ≤ r) SameCycle.rfl.apply_left)
        ((le_sup_right : SameCycle.setoid θ ≤ r) SameCycle.rfl.apply_left)
    have hf' := numCycles_swap_merge ((swap x y * σ)*θ) (fun h ↦ hc (hφle h))
    have he : swap x y * ((swap x y * σ)*θ) = σ*θ := by simp [← mul_assoc]
    rw [he] at hf'
    have hcr := classes_joinPair r hc
    rw [hr] at hcr
    unfold planar at hp ⊢
    change _ = _ + 2*classes r
    omega
end
section
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

lemma cycles_mul_le (σ θ : Equiv.Perm D) (r : Setoid D)
    (hs : SameCycle.setoid σ ≤ r) (ht : SameCycle.setoid θ ≤ r) :
    SameCycle.setoid (σ*θ) ≤ r := by
  apply cycle_le_of_step
  intro d
  exact r.trans' (hs SameCycle.rfl.apply_left) (ht SameCycle.rfl.apply_left)

lemma components_fixed_le (σ θ : Equiv.Perm D) {x : D} (hs : σ x = x) (ht : θ x = x) :
    components σ θ ≤ Setoid.ker (fun d ↦ d = x) := by
  apply sup_le
  · apply cycle_le_of_step
    intro d
    change (σ d = x) = (d = x)
    exact propext ⟨fun h ↦ σ.injective (h.trans hs.symm),fun h ↦ h ▸ hs⟩
  · apply cycle_le_of_step
    intro d
    change (θ d = x) = (d = x)
    exact propext ⟨fun h ↦ θ.injective (h.trans ht.symm),fun h ↦ h ▸ ht⟩

lemma components_eq_of_fixed (σ θ : Equiv.Perm D) {x d : D}
    (hs : σ x = x) (ht : θ x = x) (h : components σ θ x d) : x = d := by
  have hh := components_fixed_le σ θ hs ht h
  change (x = x) = (d = x) at hh
  exact (hh ▸ rfl : d = x).symm

lemma planar_vertex_split_separates (σ θ : Equiv.Perm D) {x y : D} (hne : x ≠ y)
    (hxy : σ.SameCycle x y) (hφ : (σ*θ).SameCycle x y) (hp : planar σ θ) :
    ¬ components (swap x y * σ) θ x y := by
  intro hc
  have hr : components (swap x y * σ) θ = components σ θ := by
    have hh := components_swap_sup σ θ x y
    rw [joinPair_eq _ hc] at hh
    have he := joinPair_eq (components σ θ) ((le_sup_left : SameCycle.setoid σ ≤ components σ θ) hxy)
    exact hh.trans he
  have hv := numCycles_swap_split σ hne hxy
  have hf := numCycles_swap_split (σ*θ) hne hφ
  have he := planar_vertex_split σ θ hne hxy hp
  unfold planar at he hp
  rw [mul_assoc,hv,hf,hr] at he
  omega

/-- Suppress a two-valent vertex, retaining its two darts as isolated markers. -/
def suppress (θ : Equiv.Perm D) (x y : D) : Equiv.Perm D :=
  swap x y * (swap y (θ x) * θ * swap y (θ x))

omit [Fintype D] in
lemma suppress_apply (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hxy' : θ x ≠ y) (hy : θ y ≠ y) :
    suppress θ x y x = x ∧ suppress θ x y y = y ∧
    suppress θ x y (θ x) = θ y ∧ suppress θ x y (θ y) = θ x := by
  have hyx : θ y ≠ x := fun he ↦ hxy' (by simpa only [hθ] using (congrArg θ he).symm)
  have hpq : θ x ≠ θ y := fun he ↦ hxy (θ.injective he)
  simp only [suppress,mul_apply,swap_apply_of_ne_of_ne hxy hx.symm,
    swap_apply_left,swap_apply_right,hθ,swap_apply_of_ne_of_ne hy hpq.symm,
    swap_apply_of_ne_of_ne hyx hy,swap_apply_of_ne_of_ne hx hxy',true_and]

omit [Fintype D] in
lemma suppress_other (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y d : D} (hdx : d ≠ x) (hdy : d ≠ y) (hdp : d ≠ θ x) (hdq : d ≠ θ y) :
    suppress θ x y d = θ d := by
  have htx : θ d ≠ x := fun h ↦ hdp (by simpa only [hθ] using congrArg θ h)
  have hty : θ d ≠ y := fun h ↦ hdq (by simpa only [hθ] using congrArg θ h)
  have htp : θ d ≠ θ x := fun h ↦ hdx (θ.injective h)
  simp only [suppress,mul_apply,swap_apply_of_ne_of_ne hdy hdp,
    swap_apply_of_ne_of_ne hty htp,swap_apply_of_ne_of_ne htx hty]

omit [Fintype D] in
lemma suppress_involutive (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hxy' : θ x ≠ y) (hy : θ y ≠ y) :
    ∀ d, suppress θ x y (suppress θ x y d) = d := by
  have hh := suppress_apply θ hθ hxy hx hxy' hy
  intro d
  by_cases hdx : d = x
  · subst d; rw [hh.1,hh.1]
  by_cases hdy : d = y
  · subst d; rw [hh.2.1,hh.2.1]
  by_cases hdp : d = θ x
  · subst d; rw [hh.2.2.1,hh.2.2.2]
  by_cases hdq : d = θ y
  · subst d; rw [hh.2.2.2,hh.2.2.1]
  rw [suppress_other θ hθ hdx hdy hdp hdq]
  have htx : θ d ≠ x := fun h ↦ hdp (by simpa only [hθ] using (congrArg θ h))
  have hty : θ d ≠ y := fun h ↦ hdq (by simpa only [hθ] using (congrArg θ h))
  rw [suppress_other θ hθ htx hty (fun h ↦ hdx (θ.injective h)) (fun h ↦ hdy (θ.injective h)),hθ]

lemma numCycles_suppress (θ : Equiv.Perm D)
    {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) :
    numCycles (suppress θ x y) = numCycles θ + 1 := by
  let δ := swap y (θ x)
  have ht : (δ*θ*δ⁻¹) x = y := by
    simp only [δ,swap_inv,mul_apply,swap_apply_of_ne_of_ne hxy hx.symm,swap_apply_right]
  have hc := numCycles_swap_split (δ*θ*δ⁻¹) hxy (ht ▸ SameCycle.rfl.apply_right)
  rw [numCycles_conj] at hc
  exact hc

omit [Fintype D] in
lemma suppress_faces (σ θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hsx : σ x = y) (hsy : σ y = x)
    (hx : θ x ≠ x) (hxy' : θ x ≠ y) (hy : θ y ≠ y) :
    (swap x y * σ) * suppress θ x y = erase (erase (σ*θ) x) y := by
  have hyx : θ y ≠ x := fun he ↦ hxy' (by simpa only [hθ] using (congrArg θ he).symm)
  have hpq : θ x ≠ θ y := fun he ↦ hxy (θ.injective he)
  have hpy : σ (θ x) ≠ y := fun he ↦ hx (σ.injective (he.trans hsx.symm))
  have hqx : σ (θ y) ≠ x := fun he ↦ hy (σ.injective (he.trans hsy.symm))
  have hσsw : σ * swap x y = swap x y * σ := by
    rw [mul_swap_eq_swap_mul,hsx,hsy,swap_comm]
  have hφy : erase (σ*θ) x y = σ (θ y) := by
    rw [erase_apply _ _ _ hxy.symm,mul_apply,if_neg hqx]
  have hstart : (swap x y * σ) * suppress θ x y = σ * swap y (θ x) * θ * swap y (θ x) := by
    unfold suppress
    rw [mul_assoc (swap x y) σ,← mul_assoc σ,hσsw]
    simp only [← mul_assoc,swap_mul_self,one_mul]
  rw [hstart,erase,hφy,erase,mul_apply]
  have hcomm : swap x (σ (θ x)) * swap y (σ (θ y)) = swap y (σ (θ y)) * swap x (σ (θ x)) := by
    rw [swap_mul_eq_mul_swap]
    simp only [swap_inv,swap_apply_of_ne_of_ne hxy hqx.symm,
      swap_apply_of_ne_of_ne hpy (fun he ↦ hpq (σ.injective he))]
  calc
    σ * swap y (θ x) * θ * swap y (θ x) =
        swap x (σ (θ x)) * ((σ*θ)*swap y (θ x)) := by
      rw [mul_swap_eq_swap_mul σ y (θ x),hsy]
      simp only [mul_assoc]
    _ = swap x (σ (θ x)) * (swap (σ (θ y)) y * (σ*θ)) := by
      rw [mul_swap_eq_swap_mul (σ*θ) y (θ x),mul_apply,mul_apply,hθ,hsx]
    _ = swap y (σ (θ y)) * (swap x (σ (θ x)) * (σ*θ)) := by
      rw [swap_comm (σ (θ y)) y,← mul_assoc,hcomm,mul_assoc]

end
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

lemma components_suppress (σ θ : Equiv.Perm D) {x y : D} (hsx : σ x = y) :
    joinPair (joinPair (components (swap x y * σ) (suppress θ x y)) x (θ x)) y (θ x) =
      components σ θ := by
  let r := components σ θ
  let r' := components (swap x y * σ) (suppress θ x y)
  let R := joinPair (joinPair r' x (θ x)) y (θ x)
  have hrxy : r x y := (le_sup_left : SameCycle.setoid σ ≤ r) (hsx ▸ SameCycle.rfl.apply_right)
  have hrxp : r x (θ x) := (le_sup_right : SameCycle.setoid θ ≤ r) SameCycle.rfl.apply_right
  have ha : SameCycle.setoid (swap x y) ≤ r := cycle_swap_le r x y hrxy
  have hb : SameCycle.setoid (swap y (θ x)) ≤ r := cycle_swap_le r y (θ x) (r.trans' (r.symm' hrxy) hrxp)
  have hr' : r' ≤ r := by
    apply sup_le
    · exact cycles_mul_le _ _ r ha le_sup_left
    · exact cycles_mul_le _ _ r ha (cycles_mul_le _ _ r (cycles_mul_le _ _ r hb le_sup_right) hb)
  have hRr : R ≤ r := sup_le (sup_le hr' (cycle_swap_le r x (θ x) hrxp)) hb
  have hr'R : r' ≤ R := (le_joinPair r' x (θ x)).trans (le_joinPair _ y (θ x))
  have hRyp : R y (θ x) := joinPair_rel _ _ _
  have hRxp : R x (θ x) := le_joinPair _ _ _ (joinPair_rel _ _ _)
  have hRa : SameCycle.setoid (swap x y) ≤ R := cycle_swap_le R x y (R.trans' hRxp (R.symm' hRyp))
  have hRb : SameCycle.setoid (swap y (θ x)) ≤ R := cycle_swap_le R y (θ x) hRyp
  have hs : SameCycle.setoid σ ≤ R := by
    have hh := cycles_mul_le (swap x y) (swap x y * σ) R hRa (le_sup_left.trans hr'R)
    simpa only [← mul_assoc,swap_mul_self,one_mul] using hh
  have ht : SameCycle.setoid θ ≤ R := by
    have hh := cycles_mul_le _ (swap y (θ x)) R
      (cycles_mul_le (swap y (θ x)) _ R hRb
        (cycles_mul_le (swap x y) (suppress θ x y) R hRa (le_sup_right.trans hr'R))) hRb
    simp only [suppress,← mul_assoc,swap_mul_self,one_mul] at hh
    simpa only [mul_assoc,swap_mul_self,mul_one] using hh
  exact le_antisymm hRr (sup_le hs ht)

lemma classes_suppress (σ θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hsx : σ x = y) (hsy : σ y = x)
    (hx : θ x ≠ x) (hxy' : θ x ≠ y) (hy : θ y ≠ y) :
    classes (components (swap x y * σ) (suppress θ x y)) = classes (components σ θ) + 2 := by
  let r := components (swap x y * σ) (suppress θ x y)
  have hsp := suppress_apply θ hθ hxy hx hxy' hy
  have hs'x : (swap x y * σ) x = x := by simp [hsx]
  have hs'y : (swap x y * σ) y = y := by simp [hsy]
  have hnx : ¬ r x (θ x) := fun h ↦ hx (components_eq_of_fixed _ _ hs'x hsp.1 h).symm
  have hyker : r ≤ Setoid.ker (fun d ↦ d = y) := components_fixed_le _ _ hs'y hsp.2.1
  have hker : joinPair r x (θ x) ≤ Setoid.ker (fun d ↦ d = y) := by
    apply sup_le hyker
    apply cycle_swap_le
    change (x = y) = (θ x = y)
    simp only [hxy,hxy']
  have hny : ¬ joinPair r x (θ x) y (θ x) := by
    intro h
    have he := hker h
    change (y = y) = (θ x = y) at he
    exact hxy' (he ▸ rfl)
  have h1 := classes_joinPair r hnx
  have h2 := classes_joinPair (joinPair r x (θ x)) hny
  have he := components_suppress σ θ hsx
  change joinPair (joinPair r x (θ x)) y (θ x) = _ at he
  rw [he] at h2
  change classes r = _
  calc
    classes r = classes (joinPair r x (θ x)) + 1 := h1.symm
    _ = (classes (components σ θ) + 1) + 1 := by rw [h2.symm]
    _ = _ := by omega

lemma planar_suppress (σ θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hsx : σ x = y) (hsy : σ y = x)
    (hx : θ x ≠ x) (hxy' : θ x ≠ y) (hy : θ y ≠ y) (hp : planar σ θ) :
    planar (swap x y * σ) (suppress θ x y) := by
  have hyx : θ y ≠ x := fun he ↦ hxy' (by simpa only [hθ] using (congrArg θ he).symm)
  have hpx : (σ*θ) x ≠ x := fun he ↦ hxy' (σ.injective (he.trans hsy.symm))
  have hqx : (σ*θ) y ≠ x := fun he ↦ hy (σ.injective (he.trans hsy.symm))
  have hqy : (σ*θ) y ≠ y := fun he ↦ hyx (σ.injective (he.trans hsx.symm))
  have hey : erase (σ*θ) x y ≠ y := by rw [erase_apply _ _ _ hxy.symm,if_neg hqx]; exact hqy
  have hv := numCycles_swap_split σ hxy (hsx ▸ SameCycle.rfl.apply_right)
  have ht := numCycles_suppress θ hxy hx
  have hf : numCycles ((swap x y * σ)*suppress θ x y) = numCycles (σ*θ) + 2 := by
    rw [suppress_faces σ θ hθ hxy hsx hsy hx hxy' hy,numCycles_erase _ hey,numCycles_erase _ hpx]
  have hc := classes_suppress σ θ hθ hxy hsx hsy hx hxy' hy
  unfold planar at hp ⊢
  rw [hv,ht,hf,hc]
  omega
end KervaireRibbon

end

end OAI
end

-- OAI.GroupTheory.Kervaire.ComponentFibers
section
namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev Fiber (r : Setoid D) (c : Quotient r) := {d : D // Quotient.mk r d = c}

def fiberPerm (σ : Equiv.Perm D) (r : Setoid D) (h : SameCycle.setoid σ ≤ r) (c : Quotient r) :
    Equiv.Perm (Fiber r c) :=
  σ.subtypePerm (fun d ↦ by
    have he : Quotient.mk r (σ d) = Quotient.mk r d := Quotient.sound (h SameCycle.rfl.apply_left)
    exact he ▸ Iff.rfl)

omit [Fintype D] [DecidableEq D] in
lemma fiberPerm_apply (σ : Equiv.Perm D) (r : Setoid D) (h : SameCycle.setoid σ ≤ r)
    (c : Quotient r) (d : Fiber r c) : (fiberPerm σ r h c d).val = σ d := rfl

omit [DecidableEq D] in
lemma numCycles_fiber_sum (σ : Equiv.Perm D) (r : Setoid D) (h : SameCycle.setoid σ ≤ r) :
    (∑ c : Quotient r, numCycles (fiberPerm σ r h c)) = numCycles σ := by
  have he (c : Quotient r) : SameCycle.setoid (fiberPerm σ r h c) =
      (SameCycle.setoid σ).comap (Subtype.val : Fiber r c → D) := by
    ext x y
    exact sameCycle_subtypePerm
  have hc := Fintype.card_congr (Setoid.sigmaQuotientEquivOfLe h)
  rw [Fintype.card_sigma] at hc
  unfold numCycles
  convert hc using 1
  apply Finset.sum_congr rfl
  intro c _
  exact Fintype.card_congr (Quotient.congrRight (Setoid.ext_iff.mp (he c)))

omit [DecidableEq D] in
lemma card_fiber_sum (r : Setoid D) :
    (∑ c : Quotient r, Fintype.card (Fiber r c)) = Fintype.card D := by
  simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r))

lemma fiberPerm_mul (σ θ : Equiv.Perm D) (r : Setoid D)
    (hs : SameCycle.setoid σ ≤ r) (ht : SameCycle.setoid θ ≤ r) (c : Quotient r) :
    fiberPerm (σ*θ) r (cycles_mul_le σ θ r hs ht) c = fiberPerm σ r hs c * fiberPerm θ r ht c := by
  ext d
  rfl

lemma fiber_connected (σ θ : Equiv.Perm D) (c : Quotient (components σ θ)) :
    components (fiberPerm σ (components σ θ) le_sup_left c)
      (fiberPerm θ (components σ θ) le_sup_right c) = ⊤ := by
  let r := components σ θ
  let σ' := fiberPerm σ r le_sup_left c
  let θ' := fiberPerm θ r le_sup_right c
  let r' := components σ' θ'
  let f : D → Option (Quotient r') := fun d ↦ if h : Quotient.mk r d = c then some (Quotient.mk r' ⟨d,h⟩) else none
  have step (τ : Equiv.Perm D) (ht : SameCycle.setoid τ ≤ r)
      (ht' : SameCycle.setoid (fiberPerm τ r ht c) ≤ r') (d : D) : f (τ d) = f d := by
    have he : Quotient.mk r (τ d) = Quotient.mk r d := Quotient.sound (ht SameCycle.rfl.apply_left)
    by_cases hd : Quotient.mk r d = c
    · have htd : Quotient.mk r (τ d) = c := he.trans hd
      simp only [f,dif_pos htd,dif_pos hd]
      apply congrArg some
      apply Quotient.sound
      exact ht' (SameCycle.rfl.apply_left (x := (⟨d,hd⟩ : Fiber r c)))
    · have htd : Quotient.mk r (τ d) ≠ c := fun h ↦ hd (he.symm.trans h)
      simp only [f,dif_neg htd,dif_neg hd]
  have hrker : r ≤ Setoid.ker f := sup_le
    (cycle_le_of_step σ _ (step σ le_sup_left le_sup_left))
    (cycle_le_of_step θ _ (step θ le_sup_right le_sup_right))
  apply top_unique
  intro d e _
  have hde : r d.val e.val := Quotient.exact (d.property.trans e.property.symm)
  have hh := hrker hde
  have hd : f d.val = some (Quotient.mk r' d) := by
    dsimp [f]
    split
    · rfl
    · exact False.elim (‹¬ _› d.property)
  have he : f e.val = some (Quotient.mk r' e) := by
    dsimp [f]
    split
    · rfl
    · exact False.elim (‹¬ _› e.property)
  change f d.val = f e.val at hh
  rw [hd,he] at hh
  exact Quotient.exact (Option.some.inj hh)

lemma classes_top {B : Type*} [Fintype B] [Nonempty B] : classes (⊤ : Setoid B) = 1 := by
  let _ : Subsingleton (Quotient (⊤ : Setoid B)) := Quotient.subsingleton_iff.mpr rfl
  exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ (Classical.arbitrary B),fun _ ↦ Subsingleton.elim _ _⟩

lemma planar_fiber (σ θ : Equiv.Perm D) (hp : planar σ θ) (c : Quotient (components σ θ)) :
    planar (fiberPerm σ (components σ θ) le_sup_left c)
      (fiberPerm θ (components σ θ) le_sup_right c) := by
  let r := components σ θ
  let σ' := fun c : Quotient r ↦ fiberPerm σ r le_sup_left c
  let θ' := fun c : Quotient r ↦ fiberPerm θ r le_sup_right c
  have hnon (c : Quotient r) : Nonempty (Fiber r c) := ⟨⟨c.out,c.out_eq⟩⟩
  have hcl (c : Quotient r) : classes (components (σ' c) (θ' c)) = 1 := by
    let _ := hnon c
    rw [fiber_connected,classes_top]
  let f : Quotient r → ℕ := fun c ↦ numCycles (σ' c) + numCycles (θ' c) + numCycles ((σ' c)*(θ' c))
  let g : Quotient r → ℕ := fun c ↦ Fintype.card (Fiber r c) + 2
  have hle (c : Quotient r) : f c ≤ g c := by
    have hh := euler_inequality (σ' c) (θ' c)
    change _ ≤ _ + 2*classes (components (σ' c) (θ' c)) at hh
    simpa only [hcl c,mul_one] using hh
  have hsum : ∑ c, f c = ∑ c, g c := by
    simp only [f,g,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_fiber_sum]
    rw [numCycles_fiber_sum σ r le_sup_left,numCycles_fiber_sum θ r le_sup_right]
    have hh := numCycles_fiber_sum (σ*θ) r (cycles_mul_le σ θ r le_sup_left le_sup_right)
    have hh' : (∑ z, numCycles ((σ' z)*(θ' z))) = numCycles (σ*θ) := by
      calc
        _ = ∑ z, numCycles (fiberPerm (σ*θ) r (cycles_mul_le σ θ r le_sup_left le_sup_right) z) := by
          apply Finset.sum_congr rfl
          intro z _
          exact congrArg numCycles (fiberPerm_mul σ θ r le_sup_left le_sup_right z).symm
        _ = _ := hh
    rw [hh']
    change _ = _ + Fintype.card (Quotient r)*2
    rw [Nat.mul_comm]
    exact hp
  have hc := (Finset.sum_eq_sum_iff_of_le (fun z (_ : z ∈ Finset.univ) ↦ hle z)).mp hsum c (Finset.mem_univ c)
  change f c = _ + 2*classes (components (σ' c) (θ' c))
  rw [hcl,mul_one]
  exact hc
end

section
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
lemma sameCycle_involution (θ : Perm D) (hθ : ∀ d, θ (θ d) = d) (x y : D) :
    θ.SameCycle x y ↔ y = x ∨ y = θ x := by
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ',mul_apply]
      rcases ih SameCycle.rfl.pow_right with h | h
      · exact Or.inr (congrArg θ h)
      · exact Or.inl ((congrArg θ h).trans (hθ x))
  · rintro (rfl|rfl)
    · exact SameCycle.rfl
    · exact SameCycle.rfl.apply_right

omit [DecidableEq D] in
lemma card_fiber_involution (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (hne : ∀ d, θ d ≠ d) (c : Cycles θ) : Fintype.card (Fiber (SameCycle.setoid θ) c) = 2 := by
  let d := c.out
  have hd : Quotient.mk (SameCycle.setoid θ) d = c := c.out_eq
  have ht : Quotient.mk (SameCycle.setoid θ) (θ d) = c :=
    (Quotient.sound SameCycle.rfl.apply_left).trans hd
  let f : Bool → Fiber (SameCycle.setoid θ) c := fun b ↦ if b then ⟨θ d,ht⟩ else ⟨d,hd⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have hab' := congrArg Subtype.val hab
      cases a <;> cases b <;> simp only [f,Bool.false_eq_true,ite_false,ite_true] at hab' ⊢
      · exact (hne d hab'.symm).elim
      · exact (hne d hab').elim
    · intro x
      have hx : θ.SameCycle d x.val := Quotient.exact (hd.trans x.property.symm)
      rcases (sameCycle_involution θ hθ _ _).mp hx with he | he
      · exact ⟨false,Subtype.ext he.symm⟩
      · exact ⟨true,Subtype.ext he.symm⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans Fintype.card_bool

omit [DecidableEq D] in
lemma numCycles_involution (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (hne : ∀ d, θ d ≠ d) : 2 * numCycles θ = Fintype.card D := by
  have hh := card_fiber_sum (SameCycle.setoid θ)
  simp only [card_fiber_involution θ hθ hne,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  change 2 * Fintype.card (Cycles θ) = _
  simpa only [Cycles,Nat.mul_comm,Nat.cast_id] using hh

omit [Fintype D] [DecidableEq D] in
lemma numCycles_eq_card_of_projection {V : Type*} [Fintype D] [Fintype V]
    (σ : Perm D) (f : D → V) (hf : Function.Surjective f)
    (hs : ∀ x y, σ.SameCycle x y ↔ f x = f y) : numCycles σ = Fintype.card V := by
  have he : SameCycle.setoid σ = Setoid.ker f := Setoid.ext hs
  unfold numCycles Cycles
  exact (Fintype.card_congr (Quotient.congrRight (Setoid.ext_iff.mp he))).trans
    (Fintype.card_congr (Setoid.quotientKerEquivOfSurjective f hf))

omit [DecidableEq D] in
lemma numCycles_equiv {B : Type*} [Fintype B] (e : D ≃ B) (σ : Perm D) :
    numCycles (e.symm.trans (σ.trans e)) = numCycles σ := by
  symm
  apply Fintype.card_congr
  exact Quotient.congr e (fun x y ↦ by
    change (∃ n : ℤ, (σ^n) x = y) ↔ ∃ n : ℤ, ((e.permCongrHom σ)^n) (e x) = e y
    apply exists_congr
    intro n
    rw [← map_zpow]
    change (σ^n) x = y ↔ e ((σ^n) (e.symm (e x))) = e y
    rw [e.symm_apply_apply,e.injective.eq_iff])
end

open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
lemma reachable_of_cycle {r : D → D → Prop} (σ : Perm D)
    (hs : ∀ d, r d (σ d)) {x y : D} (hxy : σ.SameCycle x y) : Relation.ReflTransGen r x y := by
  obtain ⟨n,rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [pow_succ',mul_apply]
    exact ih.tail (hs _)

omit [DecidableEq D] in
lemma reachable_of_component (σ θ : Perm D) {x y : D} (h : components σ θ x y) :
    Relation.ReflTransGen (fun d f ↦ f = σ d ∨ f = θ d) x y := by
  change (SameCycle.setoid σ ⊔ SameCycle.setoid θ) x y at h
  rw [Setoid.sup_eq_eqvGen] at h
  have hh : Relation.ReflTransGen (fun d f ↦ f = σ d ∨ f = θ d) x y ∧
      Relation.ReflTransGen (fun d f ↦ f = σ d ∨ f = θ d) y x := by
    induction h with
    | rel x y h =>
      rcases h with h | h
      · exact ⟨reachable_of_cycle σ (fun _ ↦ Or.inl rfl) h,
          reachable_of_cycle σ (fun _ ↦ Or.inl rfl) h.symm⟩
      · exact ⟨reachable_of_cycle θ (fun _ ↦ Or.inr rfl) h,
          reachable_of_cycle θ (fun _ ↦ Or.inr rfl) h.symm⟩
    | refl x => exact ⟨.refl,.refl⟩
    | symm x y h ih => exact ih.symm
    | trans x y z h₁ h₂ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1,ih₂.2.trans ih₁.2⟩
  exact hh.1
end KervaireRibbon

end

end OAI
end

-- OAI.GroupTheory.Kervaire.RelatorRigidity
section
-- Local excerpt: only the geometry independent of the relator is used.


namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D A : Type*} [Fintype D] [DecidableEq D] [Group A]

/-- The coefficient on the corner immediately following a dart. -/
def corner (σ θ : Perm D) (u : D → A) (d : D) : A := u (θ d) * (u (σ d))⁻¹

omit [Fintype D] [DecidableEq D] in
lemma corner_gauge (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u c : D → A) (hc : ∀ d, c ((σ*θ) d) = c d) :
    corner σ θ (fun d ↦ u d*c d) = corner σ θ u := by
  funext d
  have h := hc (θ d)
  simp only [mul_apply,hθ] at h
  simp only [corner,h,mul_inv_rev]
  group

/-- Independent face gauges can align two vertices precisely when the two
 relevant faces are distinct. -/
lemma align_distinct_faces (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → A) {p q : D} (hpq : ¬ (σ*θ).SameCycle p q) :
    ∃ v : D → A, corner σ θ v = corner σ θ u ∧ v q = v p := by
  let φ := σ*θ
  let c : D → A := fun d ↦ if φ.SameCycle d q then (u q)⁻¹*u p else 1
  have hc (d : D) : c (φ d) = c d := by simp only [c,sameCycle_apply_left]
  refine ⟨fun d ↦ u d*c d,corner_gauge σ θ hθ u c hc,?_⟩
  simp only [c,φ,SameCycle.rfl,ite_true,if_neg hpq,mul_one]
  group

omit [DecidableEq D] in
lemma planar_symm (σ θ : Perm D) : planar σ θ ↔ planar θ σ := by
  have hn : numCycles (σ*θ) = numCycles (θ*σ) := by
    have hh := numCycles_conj (σ*θ) σ⁻¹
    simpa only [inv_inv,mul_assoc,inv_mul_cancel_left] using hh.symm
  have hc : components σ θ = components θ σ := sup_comm _ _
  unfold planar
  rw [hn,hc]
  omega

omit [Fintype D] in
lemma cap_vertex (σ : Perm D) {x y : D} (hxy : x ≠ y) (hs : σ x = y) (hz : σ y ≠ x) :
    erase (erase σ x) y = swap x y * (swap x (σ y) * σ) := by
  have hzy : σ y ≠ y := fun h ↦ hxy (σ.injective (hs.trans h.symm))
  unfold erase
  rw [hs]
  change swap y (swap x y (σ y)) * (swap x y * σ) = _
  rw [swap_apply_of_ne_of_ne hz hzy]
  have hg : swap y (σ y) * swap x y = swap x y * swap x (σ y) := by
    ext d
    by_cases hd : d = x
    · subst d
      simp only [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hz hzy]
    by_cases hd' : d = y
    · subst d
      simp only [mul_apply,swap_apply_right,swap_apply_of_ne_of_ne hxy hz.symm,
        swap_apply_of_ne_of_ne hxy.symm hzy.symm]
    by_cases hd'' : d = σ y
    · subst d
      simp only [mul_apply,swap_apply_of_ne_of_ne hz hzy,swap_apply_right,swap_apply_left]
    · simp only [mul_apply,swap_apply_of_ne_of_ne hd hd',swap_apply_of_ne_of_ne hd' hd'',
        swap_apply_of_ne_of_ne hd hd'']
  rw [← mul_assoc,hg,mul_assoc]

omit [Fintype D] in
lemma cap_vertex_other (σ : Perm D) {x y d : D} (hxy : x ≠ y) (hs : σ x = y)
    (hdx : d ≠ x) (hdy : d ≠ y) :
    erase (erase σ x) y d = if σ d = x then σ y else σ d := by
  have hsy : σ d ≠ y := fun h ↦ hdx (σ.injective (h.trans hs.symm))
  rw [erase_apply _ _ _ hdy,erase_apply _ _ _ hdx]
  by_cases hdx' : σ d = x
  · rw [if_pos hdx',hs,if_pos rfl,erase_apply _ _ _ hxy.symm]
    by_cases hyx : σ y = x
    · rw [if_pos hyx,hs,hyx]
      exact (hdy (σ.injective (hdx'.trans hyx.symm))).elim
    · rw [if_neg hyx,if_pos hdx']
  · rw [if_neg hdx',if_neg hsy,if_neg hdx']

lemma planar_cap (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hs : σ x = y) (hz : σ y ≠ x)
    (hx : θ x ≠ x) (hy : θ y ≠ y) (hp : planar σ θ) :
    planar (erase (erase σ x) y) (suppress θ x y) := by
  let τ := swap x (σ y) * σ
  have hzy : σ y ≠ y := fun h ↦ hxy (σ.injective (hs.trans h.symm))
  have hτx : τ x = y := by simp only [τ,mul_apply,hs,swap_apply_of_ne_of_ne hxy.symm hzy.symm]
  have hτy : τ y = x := by simp [τ]
  have hcy : σ.SameCycle x (σ y) := (hs ▸ SameCycle.rfl.apply_right).apply_right
  have hτp := planar_vertex_split σ θ hz.symm hcy hp
  rw [cap_vertex σ hxy hs hz]
  by_cases ht : θ x = y
  · have ht' : suppress θ x y = swap x y * θ := by
      simp only [suppress,ht,swap_self]
      change swap x y * (1 * θ * 1) = _
      simp only [one_mul,mul_one]
    rw [ht']
    have htp := planar_vertex_split θ τ hxy (ht ▸ SameCycle.rfl.apply_right)
      ((planar_symm _ _).mp hτp)
    exact planar_vertex_split τ (swap x y*θ) hxy (hτx ▸ SameCycle.rfl.apply_right)
      ((planar_symm _ _).mp htp)
  · exact planar_suppress τ θ hθ hxy hτx hτy hx ht hy hτp

omit [Fintype D] [Group A] in
lemma suppress_u (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → A) {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y)
    (hup : u (θ x) = u y) (huq : u (θ y) = u x) {d : D} (hdx : d ≠ x) (hdy : d ≠ y) :
    u (suppress θ x y d) = u (θ d) := by
  by_cases ht : θ x = y
  · have hyx : θ y = x := by simpa only [hθ] using congrArg θ ht |>.symm
    have he : suppress θ x y = swap x y * θ := by
      simp only [suppress,ht,swap_self]
      change swap x y * (1 * θ * 1) = _
      simp only [one_mul,mul_one]
    rw [he,mul_apply,swap_apply_of_ne_of_ne]
    · exact fun h ↦ hdy (by simpa only [hθ,ht] using congrArg θ h)
    · exact fun h ↦ hdx (by simpa only [hθ,hyx] using congrArg θ h)
  · have hh := suppress_apply θ hθ hxy hx ht hy
    by_cases hd : d = θ x
    · subst d; rw [hh.2.2.1,hθ,huq]
    by_cases hd' : d = θ y
    · subst d; rw [hh.2.2.2,hθ,hup]
    rw [suppress_other θ hθ hdx hdy hd hd']

omit [Fintype D] in
lemma corner_cap (σ θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → A) {x y : D} (hxy : x ≠ y) (hs : σ x = y)
    (hx : θ x ≠ x) (hy : θ y ≠ y) (hc : corner σ θ u x = 1) (huq : u (θ y) = u x)
    {d : D} (hdx : d ≠ x) (hdy : d ≠ y) :
    corner (erase (erase σ x) y) (suppress θ x y) u d =
      if σ d = x then corner σ θ u d * corner σ θ u y else corner σ θ u d := by
  have hup : u (θ x) = u y := by
    have hh : u (θ x) * (u y)⁻¹ = 1 := by simpa only [corner,hs] using hc
    exact mul_inv_eq_one.mp hh
  unfold corner
  rw [suppress_u θ hθ u hxy hx hy hup huq hdx hdy,cap_vertex_other σ hxy hs hdx hdy]
  split_ifs with hd
  · rw [hd,huq]
    group
  · rfl
end

section
open Equiv Equiv.Perm
open scoped Classical
variable {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
lemma components_map (e : D → B) (σ θ : Perm D) (σ' θ' : Perm B)
    (hs : ∀ d, e (σ d) = σ' (e d)) (ht : ∀ d, e (θ d) = θ' (e d))
    {x y : D} (h : components σ θ x y) : components σ' θ' (e x) (e y) := by
  have hl : components σ θ ≤ (components σ' θ').comap e := by
    apply sup_le
    · apply cycle_le_of_step
      intro d
      change components σ' θ' (e (σ d)) (e d)
      rw [hs]
      exact (le_sup_left : SameCycle.setoid σ' ≤ components σ' θ') SameCycle.rfl.apply_left
    · apply cycle_le_of_step
      intro d
      change components σ' θ' (e (θ d)) (e d)
      rw [ht]
      exact (le_sup_right : SameCycle.setoid θ' ≤ components σ' θ') SameCycle.rfl.apply_left
  exact hl h

lemma components_equiv (e : D ≃ B) (σ θ : Perm D) (x y : D) :
    components (e.permCongrHom σ) (e.permCongrHom θ) (e x) (e y) ↔ components σ θ x y := by
  constructor
  · intro h
    have hh := components_map e.symm _ _ σ θ (by intro d; simp [Equiv.permCongrHom])
      (by intro d; simp [Equiv.permCongrHom]) h
    simpa only [e.symm_apply_apply] using hh
  · exact components_map e σ θ _ _ (fun d ↦ by simp [Equiv.permCongrHom])
      (fun d ↦ by simp [Equiv.permCongrHom])

lemma classes_components_equiv (e : D ≃ B) (σ θ : Perm D) :
    classes (components (e.permCongrHom σ) (e.permCongrHom θ)) = classes (components σ θ) := by
  symm
  exact Fintype.card_congr (Quotient.congr e (fun x y ↦ (components_equiv e σ θ x y).symm))

lemma planar_equiv (e : D ≃ B) (σ θ : Perm D) :
    planar (e.permCongrHom σ) (e.permCongrHom θ) ↔ planar σ θ := by
  unfold planar
  rw [← map_mul]
  have hnum (τ : Perm D) : numCycles (e.permCongrHom τ) = numCycles τ := numCycles_equiv e τ
  rw [hnum σ,hnum θ,hnum (σ*θ),classes_components_equiv]
  rw [Fintype.card_congr e]

lemma connected_equiv (e : D ≃ B) (σ θ : Perm D) (hc : components σ θ = ⊤) :
    components (e.permCongrHom σ) (e.permCongrHom θ) = ⊤ := by
  apply top_unique
  intro x y _
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  apply (components_equiv e σ θ x y).mpr
  rw [hc]
  trivial
end

end KervaireRibbon
end
end OAI
end

-- OAI.GroupTheory.Kervaire.VertexJoin
section
namespace OAI

section
noncomputable section

namespace KervaireRibbon
open Equiv Equiv.Perm
open scoped Classical
variable {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
lemma planar_vertex_join (σ θ : Perm D) {x y : D} (hxy : ¬ components σ θ x y)
    (hp : planar σ θ) : planar (swap x y * σ) θ := by
  have hσ : ¬ σ.SameCycle x y := fun h ↦ hxy ((le_sup_left : SameCycle.setoid σ ≤ components σ θ) h)
  have hφ : ¬ (σ*θ).SameCycle x y := fun h ↦ hxy (cycles_mul_le σ θ (components σ θ) le_sup_left le_sup_right h)
  have hv := numCycles_swap_merge σ hσ
  have hf := numCycles_swap_merge (σ*θ) hφ
  have hc : components (swap x y*σ) θ x y :=
    (le_sup_left : SameCycle.setoid (swap x y*σ) ≤ components (swap x y*σ) θ) (sameCycle_swap_merges σ hσ)
  have hr := components_swap_sup σ θ x y
  rw [joinPair_eq _ hc] at hr
  have hcr := classes_joinPair (components σ θ) hxy
  unfold planar at hp ⊢
  rw [hr,mul_assoc]
  omega

omit [DecidableEq D] [DecidableEq E] in
lemma card_quotient_ker {B : Type*} [Fintype B] (f : D → B) (hf : Function.Surjective f) :
    classes (Setoid.ker f) = Fintype.card B := by
  let e : Quotient (Setoid.ker f) ≃ B := Equiv.ofBijective
    (Quotient.lift f (fun _ _ h ↦ h)) (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with | h x =>
          induction y using Quotient.inductionOn with | h y =>
            exact fun h ↦ Quotient.sound h
      · intro b; obtain ⟨d,rfl⟩ := hf b; exact ⟨Quotient.mk _ d,rfl⟩)
  exact Fintype.card_congr e

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
lemma sumPerm_zpow (σ : Perm D) (τ : Perm E) (n : ℤ) :
    (σ.sumCongr τ)^n = (σ^n).sumCongr (τ^n) := by
  exact (map_zpow (sumCongrHom D E) (σ,τ) n).symm

omit [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] in
lemma sameCycle_sumPerm (σ : Perm D) (τ : Perm E) (x y : D ⊕ E) :
    (σ.sumCongr τ).SameCycle x y ↔
      Sum.map (Quotient.mk (SameCycle.setoid σ)) (Quotient.mk (SameCycle.setoid τ)) x =
      Sum.map (Quotient.mk (SameCycle.setoid σ)) (Quotient.mk (SameCycle.setoid τ)) y := by
  cases x <;> cases y <;>
    simp only [SameCycle,sumPerm_zpow,Equiv.Perm.sumCongr_apply,Sum.map_inl,Sum.map_inr,
      Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,exists_const]
  · exact ⟨fun h ↦ Quotient.sound (s := SameCycle.setoid σ) h,fun h ↦ Quotient.exact h⟩
  · exact ⟨fun h ↦ Quotient.sound (s := SameCycle.setoid τ) h,fun h ↦ Quotient.exact h⟩

omit [DecidableEq D] [DecidableEq E] in
lemma numCycles_sumPerm (σ : Perm D) (τ : Perm E) :
    numCycles (σ.sumCongr τ) = numCycles σ + numCycles τ := by
  let f : D ⊕ E → Cycles σ ⊕ Cycles τ := Sum.map (Quotient.mk _) (Quotient.mk _)
  have hf : Function.Surjective f := by
    rintro (x|y)
    · exact ⟨Sum.inl x.out,congrArg Sum.inl x.out_eq⟩
    · exact ⟨Sum.inr y.out,congrArg Sum.inr y.out_eq⟩
  rw [numCycles_eq_card (σ.sumCongr τ) f hf (sameCycle_sumPerm σ τ),Fintype.card_sum]
  rfl

lemma components_sumPerm (σ θ : Perm D) (τ η : Perm E) :
    components (σ.sumCongr τ) (θ.sumCongr η) =
      Setoid.ker (Sum.map (Quotient.mk (components σ θ)) (Quotient.mk (components τ η))) := by
  let f := Sum.map (Quotient.mk (components σ θ)) (Quotient.mk (components τ η))
  apply le_antisymm
  · apply sup_le
    · apply cycle_le_of_step
      intro d
      cases d with
      | inl d => exact congrArg Sum.inl (Quotient.sound ((le_sup_left : SameCycle.setoid σ ≤ components σ θ) SameCycle.rfl.apply_left))
      | inr d => exact congrArg Sum.inr (Quotient.sound ((le_sup_left : SameCycle.setoid τ ≤ components τ η) SameCycle.rfl.apply_left))
    · apply cycle_le_of_step
      intro d
      cases d with
      | inl d => exact congrArg Sum.inl (Quotient.sound ((le_sup_right : SameCycle.setoid θ ≤ components σ θ) SameCycle.rfl.apply_left))
      | inr d => exact congrArg Sum.inr (Quotient.sound ((le_sup_right : SameCycle.setoid η ≤ components τ η) SameCycle.rfl.apply_left))
  · intro x y h
    change f x = f y at h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact components_map Sum.inl σ θ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (Quotient.exact (Sum.inl.inj h))
      | inr y => simp only [f,Sum.map_inl,Sum.map_inr,Sum.inl_ne_inr] at h
    | inr x =>
      cases y with
      | inl y => simp only [f,Sum.map_inl,Sum.map_inr,Sum.inr_ne_inl] at h
      | inr y =>
        exact components_map Sum.inr τ η _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (Quotient.exact (Sum.inr.inj h))

lemma planar_sumPerm (σ θ : Perm D) (τ η : Perm E) (h₁ : planar σ θ) (h₂ : planar τ η) :
    planar (σ.sumCongr τ) (θ.sumCongr η) := by
  have hf : Function.Surjective (Sum.map (Quotient.mk (components σ θ)) (Quotient.mk (components τ η))) := by
    rintro (x|y)
    · exact ⟨Sum.inl x.out,congrArg Sum.inl x.out_eq⟩
    · exact ⟨Sum.inr y.out,congrArg Sum.inr y.out_eq⟩
  unfold planar at h₁ h₂ ⊢
  rw [components_sumPerm,card_quotient_ker _ hf,Fintype.card_sum]
  have he : (σ.sumCongr τ)*(θ.sumCongr η) = (σ*θ).sumCongr (τ*η) := by
    exact (map_mul (sumCongrHom D E) (σ,τ) (θ,η)).symm
  rw [he,numCycles_sumPerm,numCycles_sumPerm,numCycles_sumPerm,Fintype.card_sum]
  change _ = _ + 2*(classes (components σ θ)+classes (components τ η))
  omega

omit [Fintype E] [DecidableEq E] [DecidableEq D] in
lemma planar_one_right (σ : Perm D) : planar σ 1 := by
  have ho : SameCycle.setoid (1 : Perm D) = ⊥ := by ext x y; exact sameCycle_one
  unfold planar components
  rw [ho,sup_bot_eq,mul_one,numCycles_one]
  change numCycles σ + Fintype.card D + numCycles σ = Fintype.card D + 2*numCycles σ
  omega
end KervaireRibbon

end
end

end OAI
end

-- OAI.GroupTheory.Kervaire.Circles
section
namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [DecidableEq D] [Finite D]

def Circle (σ : Perm D) (o : D) (l : List D) : Prop :=
  (o :: (l ++ [o])).IsChain (fun x y ↦ σ x = y)

omit [Finite D] [DecidableEq D] in
lemma chain_mem_next (σ : Perm D) (o x : D) (l : List D)
    (hc : (x :: (l ++ [o])).IsChain (fun x y ↦ σ x = y)) {d : D} (hd : d ∈ x::l) :
    σ d ∈ l ++ [o] := by
  induction l generalizing x with
  | nil =>
    have hd' : d = x := by simpa using hd
    have hh : σ x = o := by simpa using hc
    simp [hd',hh]
  | cons y l ih =>
    have hh := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [hh.1,List.cons_append,List.mem_cons,true_or]
    · exact List.mem_cons_of_mem _ (ih y hh.2 hd)

omit [DecidableEq D] in
lemma circle_cycles (σ : Perm D) (o : D) (l : List D) (hc : Circle σ o l) (d : D) :
    σ.SameCycle o d ↔ d ∈ o::l := by
  have hm : ∀ d ∈ o::l, σ d ∈ o::l := by
    intro d hd
    have hh := chain_mem_next σ o o l hc hd
    simpa [or_comm] using hh
  constructor
  · intro hd
    obtain ⟨n,hn⟩ := hd.exists_nat_pow_eq
    have hi : ∀ n : ℕ, (σ^n) o ∈ o::l := by
      intro n; induction n with
      | zero => exact List.mem_cons_self
      | succ n ih => rw [pow_succ',mul_apply]; exact hm _ ih
    exact hn ▸ hi n
  · intro hd
    let : Trans σ.SameCycle σ.SameCycle σ.SameCycle := ⟨fun h₁ h₂ ↦ h₁.trans h₂⟩
    have hcc : (o :: (l++[o])).IsChain σ.SameCycle :=
      List.IsChain.imp (R := fun x y ↦ σ x = y) (fun x y h ↦ h ▸ SameCycle.rfl.apply_right) hc
    rcases List.mem_cons.mp hd with rfl | hd
    · exact SameCycle.rfl
    · exact hcc.rel_cons (List.mem_append.mpr (Or.inl hd))

omit [DecidableEq D] in
lemma circle_mem_apply (σ : Perm D) (o : D) (l : List D) (hc : Circle σ o l) {d : D}
    (hd : d ∈ o::l) : σ d ∈ o::l :=
  (circle_cycles σ o l hc _).mp (((circle_cycles σ o l hc _).mpr hd).apply_right)

omit [DecidableEq D] in
lemma sameCycle_two (σ : Perm D) {x y z : D} (hx : σ x = y) (hy : σ y = x)
    (hz : σ.SameCycle x z) : z = x ∨ z = y := by
  obtain ⟨n,hn⟩ := hz.exists_nat_pow_eq
  have hi : ∀ n : ℕ, (σ^n) x = x ∨ (σ^n) x = y := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih => rw [pow_succ',mul_apply]; rcases ih with h | h <;> simp only [h,hx,hy,true_or,or_true]
  simpa only [hn] using hi n

omit [Finite D] in
lemma chain_cap (σ : Perm D) (pre post : List D) {d x y : D}
    (hc : (pre ++ d::x::y::post).IsChain (fun x y ↦ σ x = y))
    (hxy : x ≠ y) (hno : ∀ z ∈ pre ++ d::post, z ≠ x ∧ z ≠ y) :
    (pre ++ d::post).IsChain (fun a b ↦ erase (erase σ x) y a = b) := by
  obtain ⟨hpre,hd,hxy',hpost⟩ := by
    simpa only [List.isChain_append_cons_cons,List.isChain_cons_cons] using hc
  apply List.isChain_split.mpr
  constructor
  · apply hpre.imp_of_mem_imp
    intro a b ha hb hab
    have hma : a ∈ pre ++ d::post := by
      simpa only [List.mem_append,List.mem_singleton,List.mem_cons] using
        (List.mem_append.mp ha).imp_right (fun h ↦ Or.inl (List.mem_singleton.mp h))
    have hmb : b ∈ pre ++ d::post := by
      simpa only [List.mem_append,List.mem_singleton,List.mem_cons] using
        (List.mem_append.mp hb).imp_right (fun h ↦ Or.inl (List.mem_singleton.mp h))
    rw [cap_vertex_other σ hxy hxy' (hno a hma).1 (hno a hma).2,hab,if_neg (hno b hmb).1]
  · cases post with
    | nil => exact List.IsChain.singleton _
    | cons z post =>
      obtain ⟨hyz,htail⟩ := List.isChain_cons_cons.mp hpost
      apply List.isChain_cons_cons.mpr
      constructor
      · rw [cap_vertex_other σ hxy hxy' (hno d (by simp)).1 (hno d (by simp)).2,hd,if_pos rfl,hyz]
      · apply htail.imp_of_mem_imp
        intro a b ha hb hab
        have hma : a ∈ pre ++ d::z::post := by simp only [List.mem_append,List.mem_cons]; exact Or.inr (Or.inr (List.mem_cons.mp ha))
        have hmb : b ∈ pre ++ d::z::post := by simp only [List.mem_append,List.mem_cons]; exact Or.inr (Or.inr (List.mem_cons.mp hb))
        rw [cap_vertex_other σ hxy hxy' (hno a hma).1 (hno a hma).2,hab,if_neg (hno b hmb).1]
end

-- The single-variable word reduction is omitted from this excerpt.
end KervaireRibbon
end
end OAI
end

-- OAI.GroupTheory.Kervaire.Splicing
section
namespace OAI

section
noncomputable section

namespace KervaireRibbon
open Equiv Equiv.Perm
open scoped Classical
variable {D E B : Type*} [DecidableEq D] [DecidableEq E]

def splice (σ : Perm D) (τ : Perm E) (o : D) (p : E) : Perm (D ⊕ E) :=
  erase (swap (Sum.inl o) (Sum.inr p) * (σ.sumCongr τ)) (Sum.inr p)

lemma splice_inl (σ : Perm D) (τ : Perm E) (o : D) (p : E) (d : D) :
    splice σ τ o p (Sum.inl d) =
      if σ d = o then (if τ p = p then Sum.inl o else Sum.inr (τ p)) else Sum.inl (σ d) := by
  rw [splice,erase_apply _ _ _ (by simp)]
  simp only [mul_apply,Equiv.Perm.sumCongr_apply,Sum.map_inl,Sum.map_inr]
  by_cases hd : σ d = o
  · rw [hd,swap_apply_left,if_pos rfl,if_pos rfl]
    by_cases hp : τ p = p
    · rw [hp,swap_apply_right,if_pos rfl]
    · rw [swap_apply_of_ne_of_ne (by simp) (by simpa using hp),if_neg hp]
  · rw [swap_apply_of_ne_of_ne (by simpa using hd) (by simp),if_neg (by simp),if_neg hd]

lemma splice_inr (σ : Perm D) (τ : Perm E) (o : D) (p d : E) (hd : d ≠ p) :
    splice σ τ o p (Sum.inr d) = if τ d = p then Sum.inl o else Sum.inr (τ d) := by
  rw [splice,erase_apply _ _ _ (by simpa using hd)]
  simp only [mul_apply,Equiv.Perm.sumCongr_apply,Sum.map_inr]
  by_cases hp : τ d = p
  · rw [hp,swap_apply_right,if_neg (by simp),if_pos rfl]
  · rw [swap_apply_of_ne_of_ne (by simp) (by simpa using hp),if_neg (by simpa using hp),if_neg hp]

lemma splice_marker (σ : Perm D) (τ : Perm E) (o : D) (p : E) :
    splice σ τ o p (Sum.inr p) = Sum.inr p := erase_fixed _ _

omit [DecidableEq E] in
lemma chain_redirect (σ : Perm D) (F : B → B) (f : D → B) (o : D) (q : B)
    (x : D) (l : List D) (hc : (x::(l++[o])).IsChain (fun a b ↦ σ a = b))
    (hno : o ∉ l) (hf : ∀ d ∈ x::l, F (f d) = if σ d = o then q else f (σ d)) :
    (f x :: (l.map f ++ [q])).IsChain (fun a b ↦ F a = b) := by
  induction l generalizing x with
  | nil =>
    have hh : σ x = o := by simpa using hc
    simp only [List.map_nil,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true,
      hf x (by simp),hh,ite_true]
  | cons d l ih =>
    obtain ⟨hxd,ht⟩ := List.isChain_cons_cons.mp hc
    have hd : d ≠ o := fun h ↦ hno (by simp [h])
    apply List.isChain_cons_cons.mpr
    constructor
    · rw [hf x (by simp),hxd,if_neg hd]
    · exact ih d ht (fun h ↦ hno (by simp [h])) (fun z hz ↦ hf z (by simp only [List.mem_cons] at hz ⊢; tauto))

lemma circle_splice [Finite D] [Finite E] (σ : Perm D) (τ : Perm E) (o : D) (p : E)
    (l : List D) (m : List E) (hc : Circle σ o l) (hd : Circle τ p m)
    (hno : o ∉ l) (hnp : p ∉ m) :
    Circle (splice σ τ o p) (Sum.inl o) (l.map Sum.inl ++ m.map Sum.inr) := by
  have hl := chain_redirect σ (splice σ τ o p) Sum.inl o
    (if τ p = p then Sum.inl o else Sum.inr (τ p)) o l hc hno
    (fun d _ ↦ splice_inl σ τ o p d)
  cases m with
  | nil =>
    have hp : τ p = p := by simpa only [Circle,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true] using hd
    simpa only [Circle,List.map_nil,List.append_nil,hp,ite_true] using hl
  | cons d m =>
    have hpd : τ p = d := (List.isChain_cons_cons.mp hd).1
    have hdm := (List.isChain_cons_cons.mp hd).2
    have hdp : d ≠ p := fun h ↦ hnp (by simp [h])
    have hl' : (Sum.inl o :: (l.map Sum.inl ++ [Sum.inr d])).IsChain (fun a b ↦ splice σ τ o p a = b) := by
      simpa only [hpd,if_neg hdp] using hl
    have hm := chain_redirect τ (splice σ τ o p) Sum.inr p (Sum.inl o) d m hdm
      (fun h ↦ hnp (by simp [h])) (fun z hz ↦ splice_inr σ τ o p z (fun h ↦ hnp (h ▸ hz)))
    change (Sum.inl o :: ((l.map Sum.inl ++ Sum.inr d :: m.map Sum.inr) ++ [Sum.inl o])).IsChain _
    have hx : ((Sum.inl o :: l.map Sum.inl) ++ Sum.inr d :: (m.map Sum.inr ++ [Sum.inl o])).IsChain
        (fun a b ↦ splice σ τ o p a = b) :=
      List.isChain_split.mpr ⟨by simpa only [List.cons_append] using hl',hm⟩
    simpa only [List.cons_append,List.append_assoc] using hx

lemma planar_splice [Fintype D] [Fintype E] (σ θ : Perm D) (τ η : Perm E)
    (o : D) (p : E) (h₁ : planar σ θ) (h₂ : planar τ η) :
    planar (splice σ τ o p) (θ.sumCongr η) := by
  have hc : ¬ components (σ.sumCongr τ) (θ.sumCongr η) (Sum.inl o) (Sum.inr p) := by
    rw [components_sumPerm]
    change ¬ Sum.inl (Quotient.mk (components σ θ) o) = Sum.inr (Quotient.mk (components τ η) p)
    simp
  have hp := planar_vertex_join (σ.sumCongr τ) (θ.sumCongr η) hc (planar_sumPerm σ θ τ η h₁ h₂)
  let μ := swap (Sum.inl o) (Sum.inr p) * (σ.sumCongr τ)
  by_cases he : μ (Sum.inr p) = Sum.inr p
  · have hh : erase μ (Sum.inr p) = μ := by ext d; simp [erase,he]
    change planar (erase μ (Sum.inr p)) _
    rw [hh]
    exact hp
  · exact planar_vertex_split μ (θ.sumCongr η) (Ne.symm he) SameCycle.rfl.apply_right hp
end KervaireRibbon

end
end

section
namespace KervaireRibbon
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type*} [Fintype D] [DecidableEq D]

lemma planar_vertex_join_face (σ θ : Perm D) {x y : D}
    (hv : ¬ σ.SameCycle x y) (hf : (σ*θ).SameCycle x y) (hp : planar σ θ) :
    planar (swap x y*σ) θ := by
  have hne : x ≠ y := fun h ↦ hv (h ▸ SameCycle.rfl)
  have hn := numCycles_swap_merge σ hv
  have hm := numCycles_swap_split (σ*θ) hne hf
  have hc : components (swap x y*σ) θ x y :=
    (le_sup_left : SameCycle.setoid (swap x y*σ) ≤ components (swap x y*σ) θ) (sameCycle_swap_merges σ hv)
  have hd : components σ θ x y := cycles_mul_le σ θ _ le_sup_left le_sup_right hf
  have hr := components_swap_sup σ θ x y
  rw [joinPair_eq _ hc,joinPair_eq _ hd] at hr
  unfold planar at hp ⊢
  rw [hr,mul_assoc]
  omega

omit [DecidableEq D] in
lemma planar_one_left (θ : Perm D) : planar 1 θ := by
  have h := planar_one_right θ
  unfold planar components at h ⊢
  simpa only [one_mul,mul_one,sup_comm,Nat.add_comm (numCycles (1:Perm D))] using h

def whisker (σ : Perm D) (o : D) : Perm (D ⊕ Bool) :=
  swap (Sum.inl o) (Sum.inr true) *
    (swap (Sum.inl (σ o)) (Sum.inr false) * (σ.sumCongr 1))

omit [Fintype D] in
lemma whisker_o (σ : Perm D) (o : D) : whisker σ o (Sum.inl o) = Sum.inr false := by
  simp [whisker,swap_apply_def]
omit [Fintype D] in
lemma whisker_y (σ : Perm D) (o : D) : whisker σ o (Sum.inr true) = Sum.inl o := by
  simp [whisker,swap_apply_def]
omit [Fintype D] in
lemma whisker_x (σ : Perm D) (o : D) : whisker σ o (Sum.inr false) =
    if σ o = o then Sum.inr true else Sum.inl (σ o) := by
  simp only [whisker,mul_apply,Equiv.Perm.sumCongr_apply,Sum.map_inr,one_apply,swap_apply_right]
  by_cases he : σ o = o
  · simp only [he,ite_true,swap_apply_left]
  · rw [swap_apply_of_ne_of_ne (by simpa using he) (by simp),if_neg he]
omit [Fintype D] in
lemma whisker_inl (σ : Perm D) (o d : D) (hd : d ≠ o) : whisker σ o (Sum.inl d) =
    if σ d = o then Sum.inr true else Sum.inl (σ d) := by
  simp only [whisker,mul_apply,Equiv.Perm.sumCongr_apply,Sum.map_inl]
  rw [swap_apply_of_ne_of_ne (fun h ↦ hd (σ.injective (Sum.inl.inj h))) (by simp)]
  by_cases he : σ d = o
  · simp only [he,ite_true,swap_apply_left]
  · rw [swap_apply_of_ne_of_ne (by simpa using he) (by simp),if_neg he]

lemma planar_whisker (σ θ : Perm D) (o : D) (ho : θ o = o) (hp : planar σ θ) :
    planar (whisker σ o) (θ.sumCongr (swap false true)) := by
  let τ := σ.sumCongr (1 : Perm Bool)
  let η := θ.sumCongr (swap false true)
  let α := swap (Sum.inl (σ o)) (Sum.inr false) * τ
  have hc : ¬ components τ η (Sum.inl (σ o)) (Sum.inr false) := by
    rw [components_sumPerm]
    change ¬ Sum.inl _ = Sum.inr _
    simp
  have hα := planar_vertex_join τ η hc (planar_sumPerm σ θ 1 (swap false true) hp (planar_one_left _))
  have hy : α (Sum.inr true) = Sum.inr true := by simp [α,τ,swap_apply_def]
  have hv : ¬ α.SameCycle (Sum.inl o) (Sum.inr true) := fun h ↦ Sum.inl_ne_inr (h.eq_of_right hy)
  have hf : (α*η).SameCycle (Sum.inl o) (Sum.inr true) := by
    have he : ((α*η)^2) (Sum.inl o) = Sum.inr true := by
      simp [pow_two,α,τ,η,ho,swap_apply_def]
    exact ⟨(2:ℤ),by simpa only [zpow_ofNat] using he⟩
  exact planar_vertex_join_face α η hv hf hα

omit [Fintype D] in
lemma circle_whisker (σ : Perm D) (o : D) (l : List D) (hc : Circle σ o l) (hn : o ∉ l) :
    Circle (whisker σ o) (Sum.inl o) (Sum.inr false :: l.map Sum.inl ++ [Sum.inr true]) := by
  cases l with
  | nil =>
    have he : σ o = o := by simpa only [Circle,List.nil_append,List.isChain_cons_cons,List.isChain_singleton,and_true] using hc
    simp only [Circle,List.map_nil,List.cons_append,List.nil_append,List.isChain_cons_cons,
      List.isChain_singleton,and_true,whisker_o,whisker_x,he,ite_true,whisker_y]
  | cons d l =>
    have hod : σ o = d := (List.isChain_cons_cons.mp hc).1
    have hdl := (List.isChain_cons_cons.mp hc).2
    have hdo : d ≠ o := fun he ↦ hn (by simp [he])
    have hh := chain_redirect σ (whisker σ o) Sum.inl o (Sum.inr true) d l hdl
      (fun h ↦ hn (by simp [h])) (fun z hz ↦ whisker_inl σ o z (fun he ↦ hn (he ▸ hz)))
    change (Sum.inl o :: Sum.inr false :: ((Sum.inl d :: l.map Sum.inl) ++ [Sum.inr true] ++ [Sum.inl o])).IsChain _
    apply List.isChain_cons_cons.mpr
    refine ⟨whisker_o _ _,?_⟩
    apply List.isChain_cons_cons.mpr
    refine ⟨?_,?_⟩
    · rw [whisker_x,hod,if_neg hdo]
    · have hb : (Sum.inr true :: [Sum.inl o]).IsChain (fun x y ↦ whisker σ o x = y) := by
        simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true] using whisker_y σ o
      have hg : ((Sum.inl d :: l.map Sum.inl) ++ Sum.inr true :: [Sum.inl o]).IsChain
          (fun x y ↦ whisker σ o x = y) :=
        List.isChain_split.mpr ⟨by simpa only [List.cons_append] using hh,hb⟩
      simpa only [List.append_eq,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using hg

end KervaireRibbon

end

end OAI
end

-- IdentitySystem.Planar
section
/-! Relate the elementary orbit definition to the permutation API used for surgery. -/

namespace IdentitySystem.Diagrams
open Equiv Equiv.Perm OAI.KervaireRibbon

variable {D : Type}

/-- The equivalence relation generated by successor steps is SameCycle. -/
theorem orbit_eq [Fintype D] (σ : Perm D) :
    orbit σ = SameCycle.setoid σ := by
  classical
  apply le_antisymm
  · intro x y h
    change Relation.EqvGen (fun d e => σ d = e) x y at h
    induction h with
    | rel a b hab =>
      subst b
      exact SameCycle.rfl.apply_right
    | refl _ => exact SameCycle.rfl
    | symm _ _ _ ih => exact (SameCycle.setoid σ).symm ih
    | trans _ _ _ _ _ ih jk => exact (SameCycle.setoid σ).trans' ih jk
  · apply cycle_le_of_step
    intro d
    exact (orbit σ).symm (Relation.EqvGen.rel _ _ rfl)

theorem planarPair_iff (σ θ : Perm D) [Fintype D] [DecidableEq D] :
    (Nat.card (Quotient (orbit σ)) + Nat.card (Quotient (orbit θ)) +
      Nat.card (Quotient (orbit (σ*θ))) =
      Nat.card D + 2 * Nat.card (Quotient (orbit σ ⊔ orbit θ))) ↔ planar σ θ := by
  classical
  have h (s : Setoid D) : classes s = Nat.card (Quotient s) := by
    unfold classes
    exact Nat.card_eq_fintype_card.symm
  simp only [orbit_eq, planar, h, numCycles, Cycles, components, ← Nat.card_eq_fintype_card]

theorem Ribbon.planar_iff {G : Type*} [Group G] {m : ℕ} (r : Ribbon G m D)
    [Fintype D] [DecidableEq D] :
    r.Planar ↔ planar r.σ r.θ :=
  planarPair_iff r.σ r.θ

theorem Ribbon.connected_iff [Fintype D] {G : Type*} [Group G] {m : ℕ} (r : Ribbon G m D) :
    r.Connected ↔ OAI.KervaireRibbon.components r.σ r.θ = ⊤ := by
  simp only [Ribbon.Connected, Ribbon.components, orbit_eq, OAI.KervaireRibbon.components]

end IdentitySystem.Diagrams
end

-- IdentitySystem.SplicePlanar
section
/-! Discharge the uncolored hypotheses of the marked-diagram product. -/

namespace IdentitySystem.Diagrams
open OAI.KervaireRibbon

variable {G : Type*} [Group G] {m : ℕ} {D E V W : Type} {rows : Fin m → Row G m}

theorem MarkedDiagram.spliceData_nonempty [Fintype D] [Fintype E]
    (M : MarkedDiagram rows D V) (N : MarkedDiagram rows E W) :
    Nonempty (M.SpliceData N) := by
  classical
  refine ⟨{
    σ := OAI.KervaireRibbon.splice M.ribbon.σ N.ribbon.σ M.marker N.marker
    left := ?_
    right := ?_
    deleted := splice_marker _ _ _ _
    circle := circle_splice M.ribbon.σ N.ribbon.σ M.marker N.marker M.outer N.outer
      M.circle N.circle (List.nodup_cons.mp M.nodup).1 (List.nodup_cons.mp N.nodup).1
    planar := ?_ }⟩
  · intro d hd
    rw [splice_inl, if_neg hd]
  · intro d hd hn
    rw [splice_inr _ _ _ _ d hd, if_neg hn]
  · apply (Ribbon.planar_iff _).mpr
    exact planar_splice M.ribbon.σ M.ribbon.θ N.ribbon.σ N.ribbon.θ M.marker N.marker
      (M.ribbon.planar_iff.mp M.planar) (N.ribbon.planar_iff.mp N.planar)

theorem Realized.mul {x y : Word G m} (hx : Realized rows x) (hy : Realized rows y) :
    Realized rows (x * y) := by
  refine Realized.mul_of_splice ?_ hx hy
  intro D E V W _ _ M N
  exact M.spliceData_nonempty N

end IdentitySystem.Diagrams
end

-- IdentitySystem.Whisker
section
/-! Conjugating a realized word by one signed variable. The only input
from permutation topology is the Euler equality for the new band. -/

noncomputable section
namespace IdentitySystem.Diagrams
open Monoid Equiv

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

section
variable [DecidableEq D]

/-- Insert `false` after the marker and `true` just before it. This is the
permutation in OpenAI's Kervaire/Splicing.lean, specialized to our notation. -/
def addEnds (σ : Perm D) (o : D) : Perm (D ⊕ Bool) :=
  swap (Sum.inl o) (Sum.inr true) *
    (swap (Sum.inl (σ o)) (Sum.inr false) * σ.sumCongr 1)

theorem addEnds_old (σ : Perm D) (o d : D) (hd : d ≠ o) :
    addEnds σ o (Sum.inl d) = if σ d = o then Sum.inr true else Sum.inl (σ d) := by
  have h : σ d ≠ σ o := fun e => hd (σ.injective e)
  simp [addEnds, swap_apply_def, h]

private theorem chain_ends (σ : Perm D) (o a : D) (l : List D)
    (ha : a ≠ o) (hn : o ∉ l) (hc : (a :: (l ++ [o])).IsChain (fun d e => σ d = e)) :
    (Sum.inl a :: (l.map Sum.inl ++ [Sum.inr true, Sum.inl o])).IsChain
      (fun d e => addEnds σ o d = e) := by
  induction l generalizing a with
  | nil =>
    have h : σ a = o := by simpa using hc
    have ht : addEnds σ o (Sum.inr true) = Sum.inl o := by simp [addEnds, swap_apply_def]
    simp [addEnds_old σ o a ha, h, ht]
  | cons d l ih =>
    obtain ⟨had, ht⟩ := List.isChain_cons_cons.mp hc
    have hd : d ≠ o := fun e => hn (by simp [e])
    refine List.isChain_cons_cons.mpr ⟨?_, ih d hd (fun h => hn (by simp [h])) ht⟩
    simp [addEnds_old σ o a ha, had, hd]

def MarkedDiagram.extendedList (M : MarkedDiagram rows D V) : List (D ⊕ Bool) :=
  Sum.inr false :: (M.outer.map Sum.inl ++ [Sum.inr true])

theorem MarkedDiagram.extendedCircle (M : MarkedDiagram rows D V) :
    (Sum.inl M.marker :: (M.extendedList ++ [Sum.inl M.marker])).IsChain
      (fun d e => addEnds M.ribbon.σ M.marker d = e) := by
  have hn := (List.nodup_cons.mp M.nodup).1
  have h := M.circle
  unfold extendedList
  cases he : M.outer with
  | nil =>
    have hσ : M.ribbon.σ M.marker = M.marker := by simpa [he] using h
    simp [addEnds, swap_apply_def, hσ]
  | cons d l =>
    rw [he] at h hn
    obtain ⟨hd, ht⟩ := List.isChain_cons_cons.mp h
    have hne : d ≠ M.marker := fun e => hn (by simp [e])
    have hc := chain_ends M.ribbon.σ M.marker d l hne (fun he' => hn (by simp [he'])) ht
    apply List.isChain_cons_cons.mpr
    refine ⟨by simp [addEnds, swap_apply_def], ?_⟩
    apply List.isChain_cons_cons.mpr
    refine ⟨by simp [addEnds, swap_apply_def, hd, hne], ?_⟩
    simpa using hc

def MarkedDiagram.extendedPotential (M : MarkedDiagram rows D V) : (D ⊕ Bool) → G :=
  Sum.elim M.potential (fun _ => M.potential M.marker)

def MarkedDiagram.whiskerRibbon (M : MarkedDiagram rows D V) (j : Fin m) (n : ℤ) :
    Ribbon G m (D ⊕ Bool) where
  σ := addEnds M.ribbon.σ M.marker
  θ := M.ribbon.θ.sumCongr (swap false true)
  color := Sum.elim M.ribbon.color (fun _ => j)
  sign := Sum.elim M.ribbon.sign (fun b => if b then -n else n)
  coeff := fun d => M.extendedPotential (M.ribbon.θ.sumCongr (swap false true) d) *
    (M.extendedPotential (addEnds M.ribbon.σ M.marker d))⁻¹
  involutive := by
    rintro (d | d)
    · exact congrArg Sum.inl (M.ribbon.involutive d)
    · simp
  sameColor := by
    rintro (d | d)
    · exact M.ribbon.sameColor d
    · rfl
  opposite := by
    rintro (d | d)
    · exact M.ribbon.opposite d
    · cases d <;> simp

def MarkedDiagram.whisker (M : MarkedDiagram rows D V) (j : Fin m) (n : ℤ)
    (hn : n = 1 ∨ n = -1) (hp : (M.whiskerRibbon j n).Planar) :
    MarkedDiagram rows (D ⊕ Bool) V := by
  let r := M.whiskerRibbon j n
  have hd (p) : M.atlas.disk p ≠ M.marker :=
    fun e => M.disjoint p (List.mem_cons.mpr (Or.inl e))
  have step (v) (i) : r.σ (Sum.inl (M.atlas.disk ⟨v,i⟩)) =
      Sum.inl (M.ribbon.σ (M.atlas.disk ⟨v,i⟩)) := by
    have hs : M.ribbon.σ (M.atlas.disk ⟨v,i⟩) ≠ M.marker := by
      rw [M.atlas.next]
      exact hd _
    exact (addEnds_old _ _ _ (hd _)).trans (if_neg hs)
  let A : DiskAtlas rows V r :=
    { row := M.atlas.row
      orient := M.atlas.orient
      polarity := M.atlas.polarity
      disk := M.atlas.disk.trans ⟨Sum.inl, Sum.inl_injective⟩
      next := fun v i => (step v i).trans (congrArg Sum.inl (M.atlas.next v i))
      color := M.atlas.color
      sign := M.atlas.sign
      corner := by
        intro v i
        rw [← M.atlas.corner, M.corners]
        change M.extendedPotential (Sum.inl _) *
          (M.extendedPotential (r.σ (Sum.inl (M.atlas.disk ⟨v,i⟩))))⁻¹ = _
        rw [step]
        rfl }
  refine { ribbon := r, atlas := A, marker := Sum.inl M.marker, outer := M.extendedList
           fixed := congrArg Sum.inl M.fixed, nodup := ?_, circle := M.extendedCircle
           unit := ?_, disjoint := ?_, cover := ?_, planar := hp
           potential := M.extendedPotential, corners := fun _ => rfl }
  · have hl : (M.outer.map (Sum.inl : D → D ⊕ Bool) ++ [Sum.inr true]).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨M.nodup.of_cons.map Sum.inl_injective, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp ha
      exact fun he => Sum.inl_ne_inr (he.trans (List.mem_singleton.mp hb))
    have ho := (List.nodup_cons.mp M.nodup).1
    exact List.nodup_cons.mpr ⟨by simp [extendedList, List.mem_map, ho],
      List.nodup_cons.mpr ⟨by simp [List.mem_map], hl⟩⟩
  · intro d h
    simp only [extendedList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · exact hn
    · obtain ⟨d, hd', rfl⟩ := List.mem_map.mp h
      exact M.unit d hd'
    · change -n = 1 ∨ -n = -1
      omega
  · intro p h
    change (Sum.inl (M.atlas.disk p) : D ⊕ Bool) ∈ Sum.inl M.marker :: M.extendedList at h
    exact M.disjoint p (by simpa [extendedList, List.mem_map] using h)
  · rintro (d | d)
    · obtain ⟨p, he⟩ | he | ⟨hs, ht⟩ := M.cover d
      · exact Or.inl ⟨p, congrArg Sum.inl he⟩
      · exact Or.inr (Or.inl (by simpa [extendedList, List.mem_map] using he))
      · by_cases he : d = M.marker
        · exact Or.inr (Or.inl (by simp [he]))
        · refine Or.inr (Or.inr ⟨?_, congrArg Sum.inl ht⟩)
          change addEnds M.ribbon.σ M.marker (Sum.inl d) = Sum.inl d
          rw [addEnds_old _ _ _ he, hs, if_neg he]
    · cases d <;> exact Or.inr (Or.inl (by simp [extendedList]))

theorem MarkedDiagram.value_whisker (M : MarkedDiagram rows D V) (j : Fin m) (n : ℤ)
    (hn : n = 1 ∨ n = -1) (hp : (M.whiskerRibbon j n).Planar) :
    (M.whisker j n hn hp).value = (Coprod.inr (FreeGroup.of j) : Word G m) ^ n *
      M.value * ((Coprod.inr (FreeGroup.of j) : Word G m) ^ n)⁻¹ := by
  rw [value_transport, value_transport]
  change Coprod.inl (M.potential M.marker) *
    (M.whiskerRibbon j n).transport M.extendedPotential M.extendedList *
    (Coprod.inl (M.potential M.marker))⁻¹ = _
  simp only [Ribbon.transport, extendedList, List.map_cons, List.map_append,
    List.map_map, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil,
    whiskerRibbon, extendedPotential, Perm.sumCongr_apply, Sum.map_inr,
    swap_apply_left, swap_apply_right, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true,
    zpow_neg, mul_one, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
  rfl

end

/-- The planarity input is independent of every letter and coefficient. -/
def WhiskerRule (rows : Fin m → Row G m) : Prop :=
  ∀ (D V : Type) [Fintype D] [Fintype V] [DecidableEq D]
    (M : MarkedDiagram rows D V) (j : Fin m) (n : ℤ), (M.whiskerRibbon j n).Planar

theorem Realized.conjLetter {x : Word G m} (h : Realized rows x) (plan : WhiskerRule rows)
    (j : Fin m) (n : ℤ) (hn : n = 1 ∨ n = -1) :
    Realized rows ((Coprod.inr (FreeGroup.of j) : Word G m) ^ n * x *
      ((Coprod.inr (FreeGroup.of j) : Word G m) ^ n)⁻¹) := by
  classical
  obtain ⟨D, V, fD, fV, M, _, rfl⟩ := h
  have hp := plan D V M j n
  exact ⟨D ⊕ Bool, V, inferInstance, fV, M.whisker j n hn hp, List.cons_ne_nil _ _,
    M.value_whisker j n hn hp⟩

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.WhiskerPlanar
section
/-! The Euler equality for a new outside band and the two signed realizations. -/

namespace IdentitySystem.Diagrams
open Monoid
variable {G : Type*} [Group G] {m : ℕ} {rows : Fin m → Row G m}

theorem whiskerRule (rows : Fin m → Row G m) : WhiskerRule rows := by
  intro D V _ _ _ M j n
  apply ((M.whiskerRibbon j n).planar_iff).mpr
  exact OAI.KervaireRibbon.planar_whisker _ _ _ M.fixed (M.ribbon.planar_iff.mp M.planar)

theorem Realized.conjGenerator {x : Word G m} (h : Realized rows x) (j : Fin m) :
    Realized rows (Coprod.inr (FreeGroup.of j) * x * (Coprod.inr (FreeGroup.of j))⁻¹) := by
  simpa only [zpow_one] using h.conjLetter (whiskerRule rows) j 1 (Or.inl rfl)

theorem Realized.conjInverse {x : Word G m} (h : Realized rows x) (j : Fin m) :
    Realized rows ((Coprod.inr (FreeGroup.of j))⁻¹ * x * Coprod.inr (FreeGroup.of j)) := by
  simpa only [zpow_neg, zpow_one, inv_inv] using
    h.conjLetter (whiskerRule rows) j (-1) (Or.inr rfl)

end IdentitySystem.Diagrams
end

-- IdentitySystem.ComponentRigidity
section
/-! Extract a closed diagram from any component covered by row disks.
All indices retain their original row-dependent lengths. -/

noncomputable section
namespace IdentitySystem.Diagrams

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  {r : Ribbon G m D}

/-- Every invariant predicate on darts is constant along each row disk. -/
theorem DiskAtlas.invariant (A : DiskAtlas rows V r) (P : D → Prop)
    (hs : ∀ d, P (r.σ d) ↔ P d) (v : V) (i : (rows (A.row v)).Pos) :
    P (A.disk ⟨v,i⟩) ↔ P (A.disk ⟨v,0⟩) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih =>
    refine Iff.trans ?_ ih
    by_cases h : A.orient v = 1
    · have hstep := hs (A.disk ⟨v,k.castSucc⟩)
      rw [A.next, if_pos h] at hstep
      simpa only [Row.next, Fin.lastCases_castSucc] using hstep
    · have hstep := hs (A.disk ⟨v,k.succ⟩)
      rw [A.next, if_neg h] at hstep
      simpa only [Row.prev, Fin.cases_succ] using hstep.symm

def Ribbon.restrict (r : Ribbon G m D) (P : D → Prop)
    (hs : ∀ d, P (r.σ d) ↔ P d) (ht : ∀ d, P (r.θ d) ↔ P d) :
    Ribbon G m (Subtype P) where
  σ := r.σ.subtypePerm hs
  θ := r.θ.subtypePerm ht
  color d := r.color d.val
  sign d := r.sign d.val
  coeff d := r.coeff d.val
  involutive d := Subtype.ext (r.involutive d.val)
  sameColor d := r.sameColor d.val
  opposite d := r.opposite d.val

/-- Restriction to a union of whole vertices preserves the literal atlas.
The first position is the membership test for the vertex subtype. -/
theorem DiskAtlas.restrictRigidity [Fintype V] (A : DiskAtlas rows V r)
    (h : OneCorner rows) (P : D → Prop) [Fintype (Subtype P)]
    (hs : ∀ d, P (r.σ d) ↔ P d) (ht : ∀ d, P (r.θ d) ↔ P d)
    (hc : (r.restrict P hs ht).Connected) (hp : (r.restrict P hs ht).Planar)
    (u : D → G) (p : D) (hm : P p)
    (hcover : ∀ d, P d → ∃ z, A.disk z = d)
    (hu : ∀ d, P d → d ≠ p → r.coeff d = u (r.θ d) * (u (r.σ d))⁻¹) :
    r.coeff p = u (r.θ p) * (u (r.σ p))⁻¹ := by
  classical
  let W := {v : V // P (A.disk ⟨v,0⟩)}
  let f : (Σ v : W, (rows (A.row v.val)).Pos) → Subtype P := fun z =>
    ⟨A.disk ⟨z.1.val,z.2⟩, (A.invariant P hs _ _).mpr z.1.property⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨v,hv⟩,i⟩ ⟨⟨w,hw⟩,j⟩ he
    have heq : (⟨v,i⟩ : Σ v : V, (rows (A.row v)).Pos) = ⟨w,j⟩ :=
      A.disk.injective (congrArg Subtype.val he)
    cases heq
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨d,hd⟩
    obtain ⟨⟨v,i⟩, hi⟩ := hcover d hd
    have hv := (A.invariant P hs v i).mp (hi.symm ▸ hd)
    exact ⟨⟨⟨v,hv⟩,i⟩, Subtype.ext hi⟩
  let A' : DiskAtlas rows W (r.restrict P hs ht) :=
    { row := fun v => A.row v.val
      orient := fun v => A.orient v.val
      polarity := fun v => A.polarity v.val
      disk := ⟨f, hinj⟩
      next := fun v i => Subtype.ext (A.next v.val i)
      color := fun v i => A.color v.val i
      sign := fun v i => A.sign v.val i
      corner := fun v i => A.corner v.val i }
  let C : ClosedDiagram rows (Subtype P) W := ⟨r.restrict P hs ht, A', hsurj⟩
  exact h _ _ C hc hp (fun d => u d.val) ⟨p,hm⟩
    (fun d hd => hu d.val d.property (fun e => hd (Subtype.ext e)))

open Equiv.Perm OAI.KervaireRibbon

/-- Restrict to the orbit of the potentially defective corner. The two
fiber lemmas supply transitivity and Euler equality on the restriction. -/
theorem DiskAtlas.componentRigidity [Fintype D] [Fintype V] [DecidableEq D]
    (A : DiskAtlas rows V r) (h : OneCorner rows) (hp : r.Planar)
    (u : D → G) (p : D)
    (hcover : ∀ d, components r.σ r.θ p d → ∃ z, A.disk z = d)
    (hu : ∀ d, components r.σ r.θ p d → d ≠ p →
      r.coeff d = u (r.θ d) * (u (r.σ d))⁻¹) :
    r.coeff p = u (r.θ p) * (u (r.σ p))⁻¹ := by
  classical
  let S := components r.σ r.θ
  let c : Quotient S := Quotient.mk S p
  let P (d : D) := Quotient.mk S d = c
  have hs (d : D) : P (r.σ d) ↔ P d := by
    have he : Quotient.mk S (r.σ d) = Quotient.mk S d :=
      Quotient.sound ((le_sup_left : SameCycle.setoid r.σ ≤ S) SameCycle.rfl.apply_left)
    unfold P
    rw [he]
  have ht (d : D) : P (r.θ d) ↔ P d := by
    have he : Quotient.mk S (r.θ d) = Quotient.mk S d :=
      Quotient.sound ((le_sup_right : SameCycle.setoid r.θ ≤ S) SameCycle.rfl.apply_left)
    unfold P
    rw [he]
  have hmem {d : D} (hd : P d) : S p d := S.symm' (Quotient.exact hd)
  refine A.restrictRigidity h P hs ht ?_ ?_ u p rfl
    (fun d hd => hcover d (hmem hd)) (fun d hd => hu d (hmem hd))
  · exact (r.restrict P hs ht).connected_iff.mpr (fiber_connected r.σ r.θ c)
  · exact (r.restrict P hs ht).planar_iff.mpr
      (planar_fiber r.σ r.θ (r.planar_iff.mp hp) c)

end IdentitySystem.Diagrams
end
end

-- OAI.GroupTheory.Kervaire.Capping
section
namespace OAI

noncomputable section

namespace KervaireRibbon

section
open Equiv Equiv.Perm
open scoped Classical
variable {D A : Type*} [Fintype D] [DecidableEq D] [Group A]

omit [Fintype D] in
lemma suppress_paired (θ : Perm D) {x y : D} (ht : θ x = y) :
    suppress θ x y = swap x y * θ := by
  simp only [suppress,ht,swap_self]
  change swap x y * (1 * θ * 1) = _
  simp only [one_mul,mul_one]

omit [Fintype D] in
lemma suppress_involutive_all (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y) :
    ∀ d, suppress θ x y (suppress θ x y d) = d := by
  by_cases ht : θ x = y
  · rw [suppress_paired θ ht]
    have hty : θ y = x := by simpa only [hθ] using (congrArg θ ht).symm
    intro d
    by_cases hd : d = x
    · subst d; simp only [mul_apply,ht,swap_apply_right]
    by_cases hd' : d = y
    · subst d; simp only [mul_apply,hty,swap_apply_left]
    have hdx : θ d ≠ x := fun h ↦ hd' (by simpa only [hθ,ht] using congrArg θ h)
    have hdy : θ d ≠ y := fun h ↦ hd (by simpa only [hθ,hty] using congrArg θ h)
    simp only [mul_apply,swap_apply_of_ne_of_ne hdx hdy,hθ,swap_apply_of_ne_of_ne hd hd']
  · exact suppress_involutive θ hθ hxy hx ht hy

omit [Fintype D] in
lemma suppress_fixed_all (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y) :
    suppress θ x y x = x ∧ suppress θ x y y = y := by
  by_cases ht : θ x = y
  · have hyx : θ y = x := by simpa only [hθ] using (congrArg θ ht).symm
    rw [suppress_paired θ ht]
    simp only [mul_apply,ht,hyx,swap_apply_left,swap_apply_right,and_self]
  · exact ⟨(suppress_apply θ hθ hxy hx ht hy).1,(suppress_apply θ hθ hxy hx ht hy).2.1⟩

def capSign (t : D → ℤ) (x y : D) (d : D) : ℤ := if d = x ∨ d = y then 0 else t d

omit [Fintype D] in
lemma capSign_other (t : D → ℤ) {x y d : D} (hdx : d ≠ x) (hdy : d ≠ y) :
    capSign t x y d = t d := if_neg (not_or_intro hdx hdy)

omit [Fintype D] in
lemma suppress_sign (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (t : D → ℤ) (ht : ∀ d, t (θ d) = -t d)
    {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y) (hpair : t y = -t x) :
    ∀ d, capSign t x y (suppress θ x y d) = - capSign t x y d := by
  have hf := suppress_fixed_all θ hθ hxy hx hy
  intro d
  by_cases hdx : d = x
  · subst d; rw [hf.1]; simp [capSign]
  by_cases hdy : d = y
  · subst d; rw [hf.2]; simp [capSign]
  have htx : suppress θ x y d ≠ x := fun h ↦ hdx ((suppress θ x y).injective (h.trans hf.1.symm))
  have hty : suppress θ x y d ≠ y := fun h ↦ hdy ((suppress θ x y).injective (h.trans hf.2.symm))
  rw [capSign_other t htx hty,capSign_other t hdx hdy]
  by_cases htp : θ x = y
  · have hyt : θ y = x := by simpa only [hθ] using (congrArg θ htp).symm
    rw [suppress_paired θ htp,mul_apply,swap_apply_of_ne_of_ne]
    · exact ht d
    · exact fun h ↦ hdy (by simpa only [hθ,htp] using congrArg θ h)
    · exact fun h ↦ hdx (by simpa only [hθ,hyt] using congrArg θ h)
  · have hs := suppress_apply θ hθ hxy hx htp hy
    by_cases hdp : d = θ x
    · subst d; rw [hs.2.2.1,ht,ht,hpair]
    by_cases hdq : d = θ y
    · subst d; rw [hs.2.2.2,ht,ht,hpair]; omega
    rw [suppress_other θ hθ hdx hdy hdp hdq,ht]

omit [Fintype D] [Group A] in
lemma suppress_u_except (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → A) {x y : D} (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y)
    (hup : u (θ x) = u y) {d : D} (hdx : d ≠ x) (hdy : d ≠ y) (hdp : d ≠ θ x) :
    u (suppress θ x y d) = u (θ d) := by
  by_cases ht : θ x = y
  · have hyt : θ y = x := by simpa only [hθ] using (congrArg θ ht).symm
    rw [suppress_paired θ ht,mul_apply,swap_apply_of_ne_of_ne]
    · exact fun h ↦ hdy (by simpa only [hθ,ht] using congrArg θ h)
    · exact fun h ↦ hdx (by simpa only [hθ,hyt] using congrArg θ h)
  · by_cases hdq : d = θ y
    · subst d; rw [(suppress_apply θ hθ hxy hx ht hy).2.2.2,hθ,hup]
    · rw [suppress_other θ hθ hdx hdy hdp hdq]
end

-- Local excerpt. The colored alignment argument is in IdentitySystem.Alignment.
end KervaireRibbon

end

end OAI
end

-- IdentitySystem.Alignment
section
/-!
Colored cap alignment. Adapted from OAI.KervaireRibbon.cap_alignment
(OpenAI, Apache 2.0). The disk type and its row now depend on the vertex.
The new pairing must also preserve the generator label.
-/

noncomputable section
namespace IdentitySystem.Diagrams
open Equiv Equiv.Perm OAI.KervaireRibbon
variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

/-- Reconnecting the two free ends preserves the color. -/
theorem suppress_color {D : Type} [DecidableEq D] (θ : Perm D) (hθ : ∀ d, θ (θ d) = d)
    (c : D → Fin m) (ht : ∀ d, c (θ d) = c d) {x y : D}
    (hxy : x ≠ y) (hx : θ x ≠ x) (hy : θ y ≠ y) (hc : c x = c y) :
    ∀ d, c (suppress θ x y d) = c d := by
  intro d
  have hf := suppress_fixed_all θ hθ hxy hx hy
  by_cases hdx : d = x
  · rw [hdx,hf.1]
  by_cases hdy : d = y
  · rw [hdy,hf.2]
  by_cases hdp : d = θ x
  · subst d
    rw [(suppress_apply θ hθ hxy hx hdy hy).2.2.1,ht,ht,hc]
  exact (suppress_u_except θ hθ c hxy hx hy ((ht x).trans hc) hdx hdy hdp).trans (ht d)

/-- Align the potentials before erasing two consecutive opposite letters.
Only the component cut off from the marker needs the one-corner theorem. -/
theorem MarkedDiagram.capAlignment [Fintype D] [Fintype V] [DecidableEq D]
    (M : MarkedDiagram rows D V) (h : OneCorner rows) {x y : D}
    (hxy : x ≠ y) (hsx : M.ribbon.σ x = y) (hsy : M.ribbon.σ y ≠ x)
    (hx : M.ribbon.θ x ≠ x) (hy : M.ribbon.θ y ≠ y)
    (hc : M.ribbon.color x = M.ribbon.color y) (hpair : M.ribbon.sign y = -M.ribbon.sign x)
    (hcx : M.ribbon.coeff x = 1)
    (hdisj : ∀ a, ¬ M.ribbon.σ.SameCycle (M.atlas.disk a) x)
    (hcover : ∀ d ∈ M.marker :: M.outer, M.ribbon.σ.SameCycle d x) :
    ∃ v : D → G, (∀ d, M.ribbon.coeff d = corner M.ribbon.σ M.ribbon.θ v d) ∧
      v (M.ribbon.θ y) = v x := by
  let σ := M.ribbon.σ
  let θ := M.ribbon.θ
  let t := M.ribbon.sign
  let u := M.potential
  have hθ : ∀ d, θ (θ d) = d := M.ribbon.involutive
  have hp := M.ribbon.planar_iff.mp M.planar
  change σ x = y at hsx
  change σ y ≠ x at hsy
  change θ x ≠ x at hx
  change θ y ≠ y at hy
  by_cases hface : (σ*θ).SameCycle x (θ y)
  swap
  · obtain ⟨v,hv,he⟩ := align_distinct_faces σ θ hθ u hface
    exact ⟨v,fun d => (M.corners d).trans (congrFun hv d).symm,he⟩
  by_cases hpaired : θ x = y
  · have hyx : θ y = x := by simpa only [hθ] using (congrArg θ hpaired).symm
    exact ⟨u,M.corners,congrArg u hyx⟩
  have hyx : θ y ≠ x := fun h ↦ hpaired (by simpa only [hθ] using (congrArg θ h).symm)
  have hzy : σ y ≠ y := fun h ↦ hxy (σ.injective (hsx.trans h.symm))
  let τ := swap x (σ y)*σ
  let σ' := erase (erase σ x) y
  let θ' := suppress θ x y
  let t' := capSign t x y
  have hcy : σ.SameCycle x (σ y) := (hsx ▸ SameCycle.rfl.apply_right).apply_right
  have hφ : (σ*θ).SameCycle x (σ y) := by simpa only [mul_apply,hθ] using hface.apply_right
  have hsep : ¬ components τ θ x (σ y) := planar_vertex_split_separates σ θ hsy.symm hcy hφ hp
  have hτx : τ x = y := by simp only [τ,mul_apply,hsx,swap_apply_of_ne_of_ne hxy.symm hzy.symm]
  have hrle : components σ' θ' ≤ components τ θ := by
    have hh := components_suppress τ θ hτx
    rw [← cap_vertex σ hxy hsx hsy] at hh
    exact ((le_joinPair _ _ _).trans (le_joinPair _ _ _)).trans_eq hh
  have hfix := suppress_apply θ hθ hxy hx hpaired hy
  have hs'x : σ' x = x := by
    dsimp only [σ']; rw [erase_apply _ _ _ hxy,erase_fixed,if_neg hxy]
  have hs'y : σ' y = y := erase_fixed _ _
  have houtside (d : D) (hd : σ.SameCycle d x) (hdx : d ≠ x) (hdy : d ≠ y) :
      σ'.SameCycle d (σ y) := by
    apply (sameCycle_erase (erase σ x) (x := y) (d := d) (e := σ y) (by
      rw [erase_apply _ _ _ hxy.symm,if_neg hsy]; exact hzy) hdy hzy).mpr
    apply (sameCycle_erase σ (x := x) (d := d) (e := σ y) (by rw [hsx]; exact hxy.symm) hdx hsy).mpr
    exact hd.trans hcy
  have hcovered : ∀ d, components σ' θ' (θ x) d → ∃ vi, M.atlas.disk vi = d := by
    intro d hd
    rcases M.cover d with h | h | h
    · exact h
    · have hdx : d ≠ x := fun he ↦ hx (components_eq_of_fixed σ' θ' hs'x hfix.1 ((components σ' θ').symm' (he ▸ hd))).symm
      have hdy : d ≠ y := fun he ↦ hpaired (components_eq_of_fixed σ' θ' hs'y hfix.2.1 ((components σ' θ').symm' (he ▸ hd))).symm
      apply False.elim
      apply hsep
      exact (components τ θ).trans' ((le_sup_right : SameCycle.setoid θ ≤ components τ θ) SameCycle.rfl.apply_right)
        (hrle ((components σ' θ').trans' hd ((le_sup_left : SameCycle.setoid σ' ≤ components σ' θ') (houtside d (hcover d h) hdx hdy))))
    · change σ d = d ∧ θ d = d at h
      have hdx : d ≠ x := fun he ↦ hx (he ▸ h.2)
      have hdy : d ≠ y := fun he ↦ hy (he ▸ h.2)
      have hdp : d ≠ θ x := fun he ↦ hx (by simpa only [he,hθ] using h.2.symm)
      have hdq : d ≠ θ y := fun he ↦ hy (by simpa only [he,hθ] using h.2.symm)
      have hs'd : σ' d = d := by dsimp only [σ']; rw [cap_vertex_other σ hxy hsx hdx hdy,h.1,if_neg hdx]
      have ht'd : θ' d = d := by dsimp only [θ']; rw [suppress_other θ hθ hdx hdy hdp hdq,h.2]
      exact False.elim (hdp (components_eq_of_fixed σ' θ' hs'd ht'd ((components σ' θ').symm' hd)))
  have disk_ne (a : Σ v, (rows (M.atlas.row v)).Pos) :
      M.atlas.disk a ≠ x ∧ M.atlas.disk a ≠ y := by
    constructor
    · exact fun he => hdisj a (he ▸ SameCycle.rfl)
    · intro he
      apply hdisj a
      change σ.SameCycle _ _
      rw [he,← hsx]
      exact SameCycle.rfl.apply_left
  have disk_next (v : V) (i : (rows (M.atlas.row v)).Pos) :
      σ' (M.atlas.disk ⟨v,i⟩) = σ (M.atlas.disk ⟨v,i⟩) := by
    dsimp only [σ']
    rw [cap_vertex_other σ hxy hsx (disk_ne _).1 (disk_ne _).2,if_neg]
    unfold σ
    rw [M.atlas.next]
    exact (disk_ne _).1
  let r : Ribbon G m D := {
    M.ribbon with
    σ := σ'
    θ := θ'
    sign := t'
    involutive := suppress_involutive θ hθ hxy hx hpaired hy
    sameColor := suppress_color θ hθ _ M.ribbon.sameColor hxy hx hy hc
    opposite := suppress_sign θ hθ t M.ribbon.opposite hxy hx hy hpair }
  let A : DiskAtlas rows V r := {
    row := M.atlas.row
    orient := M.atlas.orient
    polarity := M.atlas.polarity
    disk := M.atlas.disk
    next := fun v i => (disk_next v i).trans (M.atlas.next v i)
    color := M.atlas.color
    sign := fun v i => (capSign_other t (disk_ne _).1 (disk_ne _).2).trans (M.atlas.sign v i)
    corner := M.atlas.corner }
  have hup : u (θ x) = u y := by
    apply mul_inv_eq_one.mp
    have hh : u (θ x) * (u (σ x))⁻¹ = 1 := (M.corners x).symm.trans hcx
    rwa [hsx] at hh
  have hh := A.componentRigidity h
    (r.planar_iff.mpr (planar_cap σ θ hθ hxy hsx hsy hx hy hp)) u (θ x) hcovered (by
      intro d hd hne
      obtain ⟨⟨v,i⟩,rfl⟩ := hcovered d hd
      change M.ribbon.coeff _ = u (θ' _) * (u (σ' _))⁻¹
      rw [disk_next,suppress_u_except θ hθ u hxy hx hy hup (disk_ne _).1 (disk_ne _).2 hne]
      exact M.corners _)
  obtain ⟨⟨v,i⟩,hvi⟩ := hcovered (θ x) ((components σ' θ').refl _)
  have heq := (M.corners (θ x)).symm.trans hh
  change u (θ (θ x)) * (u (σ (θ x)))⁻¹ = u (θ' (θ x)) * (u (σ' (θ x)))⁻¹ at heq
  have hsp : σ' (θ x) = σ (θ x) := by simpa only [hvi] using disk_next v i
  rw [hsp,hθ,hfix.2.2.1] at heq
  exact ⟨u,M.corners,(mul_right_cancel heq).symm⟩

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.Cap
section
/-!
# Capping two opposite occurrences of one generator

Adapted from the uncolored surgery in OAI.KervaireRibbon.OuterRibbon.cap,
nodup_remove_pair and circle_cap (OpenAI, Apache 2.0). Both deleted darts
become isolated. All disks keep their row, orientation and parametrization.
-/


noncomputable section
namespace IdentitySystem.Diagrams
open Equiv Equiv.Perm OAI.KervaireRibbon

variable {G : Type*} [Group G] {m : ℕ} {D : Type} {rows : Fin m → Row G m}

private lemma remove_pair (pre post : List D) (x y : D) (hn : (pre++x::y::post).Nodup) :
    x ≠ y ∧ (pre++post).Nodup ∧ ∀ z ∈ pre++post, z ≠ x ∧ z ≠ y := by
  obtain ⟨hp,hq,hdis⟩ := List.nodup_append.mp hn
  obtain ⟨hx,hy,hpost⟩ := by simpa only [List.nodup_cons] using hq
  have hxy : x ≠ y := fun h => hx (by simp [h])
  refine ⟨hxy,List.nodup_append.mpr ⟨hp,hpost,fun a ha b hb => hdis a ha b (by simp [hb])⟩,?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hh | hh
  · exact ⟨hdis z hh x (by simp),hdis z hh y (by simp)⟩
  · exact ⟨fun h => hx (by simp [← h,hh]),fun h => hy (h ▸ hh)⟩

private lemma cap_circle [DecidableEq D] (σ : Perm D) (o : D) (pre post : List D) (x y : D)
    (hc : Circle σ o (pre++x::y::post)) (hxy : x ≠ y)
    (hno : ∀ z ∈ o::(pre++post), z ≠ x ∧ z ≠ y) :
    Circle (erase (erase σ x) y) o (pre++post) := by
  let L := o::pre
  have hne : L ≠ [] := List.cons_ne_nil _ _
  let d := L.getLast hne
  let pr := L.dropLast
  have he : pr++[d] = o::pre := List.dropLast_concat_getLast hne
  have hcat (q : List D) : pr++d::q = o::(pre++q) := by
    calc
      _ = (pr++[d])++q := by simp only [List.append_assoc,List.cons_append,List.nil_append]
      _ = _ := by rw [he]; rfl
  have hchain : (pr++d::x::y::(post++[o])).IsChain (fun a b => σ a = b) := by
    change (o::((pre++x::y::post)++[o])).IsChain _ at hc
    simpa only [hcat,List.append_assoc,List.cons_append,List.nil_append] using hc
  have hh := chain_cap σ pr (post++[o]) hchain hxy (by
    intro z hz
    apply hno z
    have hh : z ∈ (pr++[d])++post++[o] := by simpa using hz
    rw [he] at hh
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hh ⊢
    tauto)
  change (o::((pre++post)++[o])).IsChain _
  simpa only [hcat,List.append_assoc,List.cons_append,List.nil_append] using hh

/-- The only global input to a cap is rigidity of a closed component. -/
theorem capGeometry (h : OneCorner rows) : CapGeometry rows := by
  intro D V _ _ _ M pre post x y hl hsx hc hcx hpair
  have hn := M.nodup
  have hcircle := M.circle
  rw [hl] at hn hcircle
  obtain ⟨hxy,hn',hno⟩ := remove_pair (M.marker::pre) post x y (by simpa using hn)
  change ∀ z ∈ M.marker::(pre++post), z ≠ x ∧ z ≠ y at hno
  have ho := hno M.marker (by simp)
  have xmem : x ∈ M.outer := by simp [hl]
  have ymem : y ∈ M.outer := by simp [hl]
  have cycle := circle_cycles M.ribbon.σ M.marker M.outer M.circle
  have hox := (cycle x).mpr (List.mem_cons_of_mem _ xmem)
  have hsy : M.ribbon.σ y ≠ x := by
    intro hh
    exact (sameCycle_two M.ribbon.σ hsx hh hox.symm).elim ho.1 ho.2
  have hnonfixed (d : D) (hd : d ∈ M.outer) : M.ribbon.θ d ≠ d := by
    intro hh
    have ht := M.ribbon.opposite d
    rw [hh] at ht
    rcases M.unit d hd with h | h <;> omega
  have hx := hnonfixed x xmem
  have hy := hnonfixed y ymem
  have hdisj (a) : ¬ M.ribbon.σ.SameCycle (M.atlas.disk a) x := by
    intro hh
    exact M.disjoint a ((cycle _).mp (hox.trans hh.symm))
  obtain ⟨v,hv,hvxy⟩ := M.capAlignment h hxy hsx hsy hx hy hc hpair hcx hdisj
    (fun d hd => ((cycle d).mpr hd).symm.trans hox)
  let σ' := erase (erase M.ribbon.σ x) y
  let θ' := suppress M.ribbon.θ x y
  let t' := capSign M.ribbon.sign x y
  let r : Ribbon G m D := {
    σ := σ', θ := θ', color := M.ribbon.color, sign := t', coeff := corner σ' θ' v
    involutive := suppress_involutive_all M.ribbon.θ M.ribbon.involutive hxy hx hy
    sameColor := suppress_color M.ribbon.θ M.ribbon.involutive M.ribbon.color
      M.ribbon.sameColor hxy hx hy hc
    opposite := suppress_sign M.ribbon.θ M.ribbon.involutive M.ribbon.sign
      M.ribbon.opposite hxy hx hy hpair }
  have hcv : corner M.ribbon.σ M.ribbon.θ v x = 1 := (hv x).symm.trans hcx
  have hcorner (d : D) (hdx : d ≠ x) (hdy : d ≠ y) :
      r.coeff d = if M.ribbon.σ d = x then M.ribbon.coeff d * M.ribbon.coeff y
        else M.ribbon.coeff d := by
    simp only [hv]
    exact corner_cap M.ribbon.σ M.ribbon.θ M.ribbon.involutive v hxy hsx hx hy hcv hvxy hdx hdy
  have hne (a) : M.atlas.disk a ≠ x ∧ M.atlas.disk a ≠ y :=
    ⟨fun he => M.disjoint a (by rw [he]; simp [xmem]),
     fun he => M.disjoint a (by rw [he]; simp [ymem])⟩
  have hnex (a) : M.ribbon.σ (M.atlas.disk a) ≠ x := by
    intro he
    apply hdisj a
    rw [← he]
    exact SameCycle.rfl.apply_right
  have hnext (a) : r.σ (M.atlas.disk a) = M.ribbon.σ (M.atlas.disk a) :=
    (cap_vertex_other M.ribbon.σ hxy hsx (hne a).1 (hne a).2).trans (if_neg (hnex a))
  let b : DiskAtlas rows V r := {
    row := M.atlas.row, orient := M.atlas.orient, polarity := M.atlas.polarity
    disk := M.atlas.disk
    next := fun w i => (hnext ⟨w,i⟩).trans (M.atlas.next w i)
    color := M.atlas.color
    sign := fun w i => (capSign_other M.ribbon.sign (hne ⟨w,i⟩).1 (hne ⟨w,i⟩).2).trans
      (M.atlas.sign w i)
    corner := by
      intro w i
      rw [hcorner _ (hne _).1 (hne _).2, if_neg (hnex _)]
      exact M.atlas.corner w i }
  have hfix := suppress_fixed_all M.ribbon.θ M.ribbon.involutive hxy hx hy
  have hσx : σ' x = x := by
    dsimp only [σ']
    rw [erase_apply _ _ _ hxy,erase_fixed,if_neg hxy]
  have hσy : σ' y = y := erase_fixed _ _
  have unchanged (d : D) (hdx : d ≠ x) (hdy : d ≠ y) (hf : M.ribbon.θ d = d) : θ' d = d := by
    have hne' (z : D) (hz : d ≠ z) : d ≠ M.ribbon.θ z := by
      intro he
      have hh := congrArg M.ribbon.θ he
      rw [hf,M.ribbon.involutive] at hh
      exact hz hh
    exact (suppress_other M.ribbon.θ M.ribbon.involutive hdx hdy
      (hne' x hdx) (hne' y hdy)).trans hf
  let N : MarkedDiagram rows D V := {
    ribbon := r, atlas := b, marker := M.marker, outer := pre++post
    fixed := unchanged M.marker ho.1 ho.2 M.fixed
    nodup := hn'
    circle := cap_circle M.ribbon.σ M.marker pre post x y hcircle hxy hno
    unit := by
      intro d hd
      have hnd := hno d (List.mem_cons_of_mem _ hd)
      change capSign M.ribbon.sign x y d = 1 ∨ capSign M.ribbon.sign x y d = -1
      rw [capSign_other M.ribbon.sign hnd.1 hnd.2]
      exact M.unit d (by rcases List.mem_append.mp hd with h | h <;> simp [hl,h])
    disjoint := by
      intro a ha
      change M.atlas.disk a ∈ M.marker::(pre++post) at ha
      apply M.disjoint a
      rw [hl]
      rcases List.mem_cons.mp ha with ha | ha
      · exact List.mem_cons.mpr (Or.inl ha)
      · rcases List.mem_append.mp ha with ha | ha <;> simp [ha]
    cover := by
      intro d
      by_cases hdx : d = x
      · subst d; exact Or.inr (Or.inr ⟨hσx,hfix.1⟩)
      by_cases hdy : d = y
      · subst d; exact Or.inr (Or.inr ⟨hσy,hfix.2⟩)
      rcases M.cover d with hh | hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl (by
          simpa only [hl,List.mem_cons,List.mem_append,hdx,hdy,false_or] using hh))
      · refine Or.inr (Or.inr ⟨?_,unchanged d hdx hdy hh.2⟩)
        change σ' d = d
        dsimp only [σ']
        rw [cap_vertex_other M.ribbon.σ hxy hsx hdx hdy,hh.1,if_neg hdx]
    planar := r.planar_iff.mpr (planar_cap M.ribbon.σ M.ribbon.θ M.ribbon.involutive
      hxy hsx hsy hx hy (M.ribbon.planar_iff.mp M.planar))
    potential := v
    corners := fun _ => rfl }
  exact ⟨N,rfl,rfl,rfl,fun z hz =>
    capSign_other M.ribbon.sign (hno z hz).1 (hno z hz).2,
    fun z hz => hcorner z (hno z hz).1 (hno z hz).2⟩

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.Assembly
section
/-! Reduction from arbitrary words to the closed-diagram boundary statement. -/

namespace IdentitySystem
open Diagrams

variable {G : Type*} [Group G] {m : ℕ}

/-- The six realization operations require no exponent or boundary assumption. -/
theorem Diagrams.constructions (rows : Fin m → Row G m) : Constructions rows :=
  RemainingConstructions.complete {
    pos := Realized.row_pos rows
    neg := Realized.row_neg rows
    mul := Realized.mul
    conjGenerator := fun j _ h => h.conjGenerator j
    conjInverse := fun j _ h => h.conjInverse j }

/-- All geometry, cancellation and normalization are discharged here.
The only remaining input is the closed-diagram theorem for identity rows. -/
theorem target_of_closed_boundary
    (boundary : ∀ rows : Fin m → Row G m,
      (∀ i j, exponent (rows i).word j = if i = j then 1 else 0) → Boundary rows)
    (w : Fin m → Word G m) : target w := by
  apply target_of_rows _ w
  intro rows
  exact target_of_boundary rows (constructions rows)
    (fun h => (capGeometry h).cap) (boundary rows)

end IdentitySystem
end

-- OAI.GroupTheory.Kervaire.BoundaryFlow
section
-- Only the flow lemmas are used in the multi-row proof.



namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Matrix

namespace KervaireFlow

section
open scoped Classical
variable {D Z : Type*} [Fintype D] [Fintype Z]

def antisymmetric (θ : Equiv.Perm D) : Submodule ℝ (D → ℝ) where
  carrier := {γ | ∀ d, γ (θ d) = -γ d}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy d
    change x (θ d) + y (θ d) = -(x d + y d)
    rw [hx d, hy d, neg_add]
  smul_mem' := by
    intro r x hx d
    change r • x (θ d) = -(r • x d)
    rw [hx d, smul_neg]

/-- Literal sum of corner phases on each boundary circle. -/
def divergence (b : D → Z) : (D → ℝ) →ₗ[ℝ] (Z → ℝ) where
  toFun γ z := ∑ d, if b d = z then γ d else 0
  map_add' γ δ := by
    ext z
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  map_smul' r γ := by
    ext z
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp

omit [Fintype Z] in
lemma divergence_single (b : D → Z) (d : D) (c : ℝ) :
    divergence b (Pi.single d c) = Pi.single (b d) c := by
  ext z
  simp only [divergence, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single d]
  · simp [Pi.single_apply, eq_comm]
  · intro e _ he
    simp [he]
  · simp

/-- Supported on the two ends of one band, including the harmless loop case. -/
def edgeFlow (θ : Equiv.Perm D) (d : D) : D → ℝ :=
  Pi.single d 1 - Pi.single (θ d) 1

omit [Fintype D] in
lemma edgeFlow_mem (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d) (d : D) :
    edgeFlow θ d ∈ antisymmetric θ := by
  intro e
  change (Pi.single d 1 : D → ℝ) (θ e) - (Pi.single (θ d) 1 : D → ℝ) (θ e) =
    -((Pi.single d 1 : D → ℝ) e - (Pi.single (θ d) 1 : D → ℝ) e)
  have he : θ e = d ↔ e = θ d := by
    constructor
    · intro h
      simpa only [hθ] using congrArg θ h
    · intro h
      rw [h,hθ]
  simp only [Pi.single_apply, he, Equiv.apply_eq_iff_eq, eq_comm]
  ring

omit [Fintype Z] in
lemma divergence_edgeFlow (b : D → Z) (θ : Equiv.Perm D) (d : D) :
    divergence b (edgeFlow θ d) = Pi.single (b d) 1 - Pi.single (b (θ d)) 1 := by
  rw [edgeFlow, map_sub, divergence_single, divergence_single]

/-- Adjacency in the graph dual to the band sides, with orientations retained. -/
def Adj (b : D → Z) (θ : Equiv.Perm D) (x y : Z) : Prop :=
  ∃ d, b d = x ∧ b (θ d) = y

omit [Fintype Z] in
lemma difference_mem_range (b : D → Z) (θ : Equiv.Perm D)
    (hθ : ∀ d, θ (θ d) = d) {x y : Z}
    (hxy : Relation.ReflTransGen (Adj b θ) x y) :
    Pi.single x 1 - Pi.single y 1 ∈
      LinearMap.range ((divergence b).comp (antisymmetric θ).subtype) := by
  induction hxy with
  | refl => simp
  | @tail y z hxy hyz ih =>
    obtain ⟨d,rfl,rfl⟩ := hyz
    have hd : Pi.single (b d) 1 - Pi.single (b (θ d)) 1 ∈
        LinearMap.range ((divergence b).comp (antisymmetric θ).subtype) := by
      refine ⟨⟨edgeFlow θ d, edgeFlow_mem θ hθ d⟩, ?_⟩
      exact divergence_edgeFlow b θ d
    convert (LinearMap.range ((divergence b).comp (antisymmetric θ).subtype)).add_mem ih hd using 1
    ext z
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

/-- Any total-zero boundary phases are
realized by antisymmetric phases on the paired slots of a connected diagram. -/
theorem exists_flow (b : D → Z) (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    (hconn : ∀ x y, Relation.ReflTransGen (Adj b θ) x y)
    (root : Z) (η : Z → ℝ) (hη : ∑ z, η z = 0) :
    ∃ γ : D → ℝ, (∀ d, γ (θ d) = -γ d) ∧
      ∀ z, (∑ d, if b d = z then γ d else 0) = η z := by
  let R := LinearMap.range ((divergence b).comp (antisymmetric θ).subtype)
  have he : η = ∑ z, η z • (Pi.single z 1 - Pi.single root 1) := by
    ext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hη, zero_mul, sub_zero]
    simp [Pi.single_apply]
  have hm : η ∈ R := by
    rw [he]
    apply Submodule.sum_mem
    intro z _
    exact R.smul_mem _ (difference_mem_range b θ hθ (hconn z root))
  obtain ⟨γ,hγ⟩ := hm
  refine ⟨γ,γ.property,?_⟩
  intro z
  exact congrFun hγ z
end

variable {D Z : Type*}
/-- Changing the disk successor to the boundary successor does not change
connectivity of the dual graph. -/
lemma dual_connected (b : D → Z) (hb : Function.Surjective b)
    (σ θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    (hcycle : ∀ d, b (σ (θ d)) = b d)
    (hconn : ∀ d e, Relation.ReflTransGen (fun d e => e = σ d ∨ e = θ d) d e) :
    ∀ x y, Relation.ReflTransGen (Adj b θ) x y := by
  intro x y
  obtain ⟨d,rfl⟩ := hb x
  obtain ⟨e,rfl⟩ := hb y
  have hnext : ∀ a, b (σ a) = b (θ a) := by
    intro a
    simpa only [hθ] using hcycle (θ a)
  induction hconn d e with
  | refl => exact .refl
  | @tail a c h ha ih =>
    apply Relation.ReflTransGen.tail ih
    rcases ha with rfl | rfl
    · exact ⟨a,rfl,(hnext a).symm⟩
    · exact ⟨a,rfl,rfl⟩
end KervaireFlow

end

end OAI
end

-- IdentitySystem.FaceFlow
section
/-! Face weights are measured in turns, as in `scalarRotation`. -/

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open OAI.KervaireFlow
open scoped Classical

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V)

abbrev Faces := Quotient (orbit C.ribbon.face)

abbrev faceOf (d : D) : C.Faces := Quotient.mk _ d

theorem faceOf_step (d : D) : C.faceOf (C.ribbon.σ (C.ribbon.θ d)) = C.faceOf d :=
  (Quotient.sound (s := orbit C.ribbon.face) (Relation.EqvGen.rel d _ rfl)).symm

variable [Fintype D]

/-- The quotient by the face permutation is connected by dual band steps. -/
theorem dualConnected (hc : C.ribbon.Connected) :
    ∀ x y, Relation.ReflTransGen (Adj C.faceOf C.ribbon.θ) x y := by
  apply dual_connected C.faceOf (fun z => ⟨z.out, z.out_eq⟩)
    C.ribbon.σ C.ribbon.θ C.ribbon.involutive C.faceOf_step
  intro d e
  apply OAI.KervaireRibbon.reachable_of_component
  rw [C.ribbon.connected_iff.mp hc]
  trivial

/-- Any zero-sum prescription is obtained from opposite weights on each band. -/
theorem exists_faceFlow (hc : C.ribbon.Connected) (root : C.Faces)
    (η : C.Faces → ℝ) (hη : ∑ z, η z = 0) :
    ∃ γ : D → ℝ, (∀ d, γ (C.ribbon.θ d) = -γ d) ∧
      ∀ z, (∑ d, if C.faceOf d = z then γ d else 0) = η z := by
  obtain ⟨γ,hγ,hd⟩ :=
    exists_flow C.faceOf C.ribbon.θ C.ribbon.involutive (C.dualConnected hc) root η hη
  refine ⟨γ,hγ,fun z => ?_⟩
  rw [← hd z]
  apply Finset.sum_congr rfl
  intro d _
  by_cases he : C.faceOf d = z <;> simp [he]

/-- The distinguished face receives the opposite of the total assigned to
the other faces. This includes the case of just one face. -/
def faceTurns (root : C.Faces) (ε : ℝ) (z : C.Faces) : ℝ :=
  (if z = root then (Fintype.card C.Faces : ℝ) * ε else 0) - ε

theorem faceTurns_root (root : C.Faces) (ε : ℝ) :
    C.faceTurns root ε root = ((Fintype.card C.Faces : ℝ) - 1) * ε := by
  simp [faceTurns, sub_mul]

theorem faceTurns_other (root : C.Faces) (ε : ℝ) {z : C.Faces} (hz : z ≠ root) :
    C.faceTurns root ε z = -ε := by
  simp [faceTurns, hz]

theorem sum_faceTurns (root : C.Faces) (ε : ℝ) :
    ∑ z, C.faceTurns root ε z = 0 := by
  simp [faceTurns, Finset.sum_sub_distrib]

theorem exists_boundaryFlow (hc : C.ribbon.Connected) (root : C.Faces) (ε : ℝ) :
    ∃ γ : D → ℝ, (∀ d, γ (C.ribbon.θ d) = -γ d) ∧
      ∀ z, (∑ d, if C.faceOf d = z then γ d else 0) = C.faceTurns root ε z :=
  C.exists_faceFlow hc root _ (C.sum_faceTurns root ε)

end IdentitySystem.Diagrams.ClosedDiagram
end
end

-- IdentitySystem.CycleWord
section
/-!
# One word per face

A face has no preferred start. We take its quotient representative, go once
around the face, and invert the resulting product. Changing the start
conjugates the product, so its triviality is independent of this choice.
-/


noncomputable section
namespace IdentitySystem.Diagrams
open scoped Classical
variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

private theorem iff_of_orbit (σ : Equiv.Perm D) (P : D → Prop)
    (step : ∀ a, P a ↔ P (σ a)) {d e : D} (h : orbit σ d e) : P d ↔ P e := by
  change Relation.EqvGen (fun a b => σ a = b) d e at h
  induction h with
  | rel a b h => subst b; exact step a
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

namespace Ribbon

variable (r : Ribbon G m D)

/-- Concatenate two directed walks, starting the second at the terminal dart. -/
theorem walk_add (d : D) (n k : ℕ) :
    r.walk d (n+k) = r.walk d n * r.walk ((r.face ^ n) d) k := by
  induction n generalizing d with
  | zero => simp [walk]
  | succ n ih =>
    rw [Nat.succ_add,walk,ih,walk,pow_succ,Equiv.Perm.mul_apply,mul_assoc]

/-- Operator composition appends each new inverse label on the left. -/
theorem walk_inv_succ (d : D) (n : ℕ) :
    (r.walk d (n+1))⁻¹ = (r.coeff (r.θ ((r.face ^ n) d)))⁻¹ * (r.walk d n)⁻¹ := by
  rw [r.walk_add d n 1, mul_inv_rev]
  simp only [walk,mul_one]

/-- Rotate the basepoint of a closed walk by one step. -/
theorem walk_rotate (d : D) (n : ℕ) (hn : (r.face ^ n) d = d) :
    r.walk d n * r.coeff (r.θ d) = r.coeff (r.θ d) * r.walk (r.face d) n := by
  have he := r.walk_add d n 1
  simp only [hn,walk,mul_one] at he
  exact he.symm

theorem trivialAt_step (d : D) : r.TrivialAt d ↔ r.TrivialAt (r.face d) := by
  have closed (n : ℕ) : (r.face ^ n) (r.face d) = r.face d ↔ (r.face ^ n) d = d := by
    have e : (r.face ^ n) (r.face d) = r.face ((r.face ^ n) d) := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
    rw [e,r.face.injective.eq_iff]
  constructor
  · intro h n hn
    have hd := (closed n).mp hn
    apply mul_left_cancel (a := r.coeff (r.θ d))
    rw [← r.walk_rotate d n hd,h n hd,one_mul,mul_one]
  · intro h n hn
    apply mul_right_cancel (b := r.coeff (r.θ d))
    rw [r.walk_rotate d n hn,h n ((closed n).mpr hn),mul_one,one_mul]

theorem trivialAt_orbit {d e : D} (h : orbit r.face d e) :
    r.TrivialAt d ↔ r.TrivialAt e :=
  iff_of_orbit _ _ r.trivialAt_step h

omit [Group G] in
/-- Two occurrences of the same dart give a return at the difference of indices. -/
theorem face_pow_sub (d : D) {i j : ℕ} (hij : i ≤ j)
    (he : (r.face ^ i) d = (r.face ^ j) d) : (r.face ^ (j-i)) d = d := by
  apply (r.face ^ i).injective
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]
  exact he.symm

omit [Group G] in
theorem exists_face_return [Finite D] (d : D) :
    ∃ n : ℕ, 0 < n ∧ (r.face ^ n) d = d := by
  let f : ℕ → D := fun n => (r.face ^ n) d
  have hf : ¬ Function.Injective f := fun h => Infinite.not_finite (Finite.of_injective f h)
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hf
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_,Nat.sub_pos_of_lt h,r.face_pow_sub d h.le he⟩
  · exact ⟨_,Nat.sub_pos_of_lt h,r.face_pow_sub d h.le he.symm⟩

end Ribbon

namespace ClosedDiagram
variable (C : ClosedDiagram rows D V) [Fintype D]

/-- Least positive return time at the chosen representative. -/
def faceLength (z : C.Faces) : ℕ := Nat.find (C.ribbon.exists_face_return z.out)

theorem faceLength_pos (z : C.Faces) : 0 < C.faceLength z :=
  (Nat.find_spec (C.ribbon.exists_face_return z.out)).1

theorem faceLength_return (z : C.Faces) :
    (C.ribbon.face ^ C.faceLength z) z.out = z.out :=
  (Nat.find_spec (C.ribbon.exists_face_return z.out)).2

theorem faceLength_min (z : C.Faces) {n : ℕ} (hn : 0 < n)
    (h : (C.ribbon.face ^ n) z.out = z.out) : C.faceLength z ≤ n :=
  Nat.find_min' (C.ribbon.exists_face_return z.out) ⟨hn,h⟩

/-- The order of multiplication for the phase formula is inverse to the walk. -/
def faceWord (z : C.Faces) : G := (C.ribbon.walk z.out (C.faceLength z))⁻¹

theorem faceWord_eq_one_iff_out (z : C.Faces) :
    C.faceWord z = 1 ↔ C.ribbon.TrivialAt z.out := by
  rw [faceWord,inv_eq_one]
  refine ⟨?_,fun h => h _ (C.faceLength_return z)⟩
  intro h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hz : n = 0
    · simp [hz,Ribbon.walk]
    have hle := C.faceLength_min z (Nat.pos_of_ne_zero hz) hn
    have hlt : n - C.faceLength z < n := Nat.sub_lt (Nat.pos_of_ne_zero hz) (C.faceLength_pos z)
    have hret := C.ribbon.face_pow_sub z.out hle ((C.faceLength_return z).trans hn.symm)
    have ht := C.ribbon.walk_add z.out (C.faceLength z) (n-C.faceLength z)
    rw [Nat.add_sub_of_le hle,C.faceLength_return z,h,ih _ hlt hret,one_mul] at ht
    exact ht

theorem faceWord_eq_one_iff (d : D) :
    C.faceWord (C.faceOf d) = 1 ↔ C.ribbon.TrivialAt d :=
  (C.faceWord_eq_one_iff_out _).trans
    (C.ribbon.trivialAt_orbit (Quotient.exact (C.faceOf d).out_eq))

omit [Fintype D] in
/-- Each dart in one turn lies on the given face. -/
theorem faceOf_pow (z : C.Faces) (i : ℕ) :
    C.faceOf ((C.ribbon.face ^ i) z.out) = z := by
  induction i with
  | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using z.out_eq
  | succ i ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact (C.faceOf_step _).trans ih

/-- No dart occurs twice before the first return. -/
theorem face_pow_injective (z : C.Faces) {i j : ℕ}
    (hi : i < C.faceLength z) (hj : j < C.faceLength z)
    (he : (C.ribbon.face ^ i) z.out = (C.ribbon.face ^ j) z.out) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := C.faceLength_min z (Nat.sub_pos_of_lt h) (C.ribbon.face_pow_sub z.out h.le he)
    omega
  · exact h
  · have := C.faceLength_min z (Nat.sub_pos_of_lt h) (C.ribbon.face_pow_sub z.out h.le he.symm)
    omega

/-- Traversing one complete cycle covers the entire face fiber. -/
theorem exists_face_pow (z : C.Faces) {d : D} (hd : C.faceOf d = z) :
    ∃ i < C.faceLength z, (C.ribbon.face ^ i) z.out = d := by
  let P (e : D) : Prop := ∃ i < C.faceLength z, (C.ribbon.face ^ i) z.out = e
  have hp := C.faceLength_pos z
  have step (e : D) : P e ↔ P (C.ribbon.face e) := by
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i+1 = C.faceLength z
      · refine ⟨0,hp,?_⟩
        rw [← Equiv.Perm.mul_apply,← pow_succ',h,C.faceLength_return z]
        rfl
      · exact ⟨i+1,by omega,by rw [pow_succ',Equiv.Perm.mul_apply]⟩
    · rintro ⟨i,hi,he⟩
      cases i with
      | zero =>
        refine ⟨C.faceLength z - 1,by omega,C.ribbon.face.injective ?_⟩
        rw [← Equiv.Perm.mul_apply,← pow_succ',Nat.sub_add_cancel hp,C.faceLength_return z]
        exact he
      | succ i =>
        rw [pow_succ',Equiv.Perm.mul_apply] at he
        exact ⟨i,by omega,C.ribbon.face.injective he⟩
  have h : orbit C.ribbon.face z.out d := Quotient.exact (z.out_eq.trans hd.symm)
  exact (iff_of_orbit _ P step h).mp ⟨0,hp,rfl⟩

/-- Thus the phase prescription on the quotient equals the sum along a walk. -/
theorem sum_face_cycle {A : Type*} [AddCommMonoid A] (z : C.Faces) (γ : D → A) :
    (∑ i ∈ Finset.range (C.faceLength z), γ ((C.ribbon.face ^ i) z.out)) =
      ∑ d, if C.faceOf d = z then γ d else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => (C.ribbon.face ^ i) z.out) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.faceOf_pow z i⟩
  · intro i hi j hj he
    exact C.face_pow_injective z (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) he
  · intro d hd
    obtain ⟨i,hi,he⟩ := C.exists_face_pow z (Finset.mem_filter.mp hd).2
    exact ⟨i,Finset.mem_range.mpr hi,he⟩

/-- Use lengths of the form n+1 to match the cyclic shift phase theorem. -/
def facePred (z : C.Faces) : ℕ := C.faceLength z - 1

theorem facePred_succ (z : C.Faces) : C.facePred z + 1 = C.faceLength z :=
  Nat.sub_add_cancel (C.faceLength_pos z)

/-- Coordinates start at the representative used to define the word. -/
def faceEquiv : (Σ z, Fin (C.facePred z + 1)) ≃ D :=
  Equiv.ofBijective (fun p => (C.ribbon.face ^ p.2.val) p.1.out) (by
    constructor
    · rintro ⟨z,i⟩ ⟨w,j⟩ he
      change (C.ribbon.face ^ i.val) z.out = (C.ribbon.face ^ j.val) w.out at he
      have hw : z = w :=
        (C.faceOf_pow z i.val).symm.trans ((congrArg C.faceOf he).trans (C.faceOf_pow w j.val))
      subst w
      have hij : i = j := Fin.ext (C.face_pow_injective z
        (by simpa only [C.facePred_succ] using i.isLt)
        (by simpa only [C.facePred_succ] using j.isLt) he)
      subst j
      rfl
    · intro d
      obtain ⟨i,hi,he⟩ := C.exists_face_pow (C.faceOf d) rfl
      exact ⟨⟨C.faceOf d,⟨i,by rw [C.facePred_succ]; exact hi⟩⟩,he⟩)

theorem faceEquiv_zero (z : C.Faces) : C.faceEquiv ⟨z,0⟩ = z.out := rfl

theorem faceEquiv_symm_fst (d : D) : (C.faceEquiv.symm d).1 = C.faceOf d := by
  obtain ⟨⟨z,i⟩,rfl⟩ := C.faceEquiv.surjective d
  rw [C.faceEquiv.symm_apply_apply]
  exact (C.faceOf_pow z i.val).symm

theorem faceEquiv_step (z : C.Faces) (i : Fin (C.facePred z + 1)) :
    C.ribbon.face (C.faceEquiv ⟨z,i⟩) = C.faceEquiv ⟨z,i+1⟩ := by
  change C.ribbon.face ((C.ribbon.face ^ i.val) z.out) =
    (C.ribbon.face ^ (i+1).val) z.out
  rw [← Equiv.Perm.mul_apply,← pow_succ']
  have hi : i.val < C.faceLength z := by simpa only [C.facePred_succ] using i.isLt
  have he : (i+1).val = (i.val+1) % C.faceLength z := by
    rw [Fin.val_add,Fin.val_one',← C.facePred_succ z,Nat.add_mod_mod]
  rw [he]
  by_cases h : i.val+1 = C.faceLength z
  · rw [h,Nat.mod_self,C.faceLength_return z]; rfl
  · rw [Nat.mod_eq_of_lt (by omega : i.val+1 < C.faceLength z)]

end ClosedDiagram
end IdentitySystem.Diagrams
end
end

-- IdentitySystem.FacePhase
section
/-! The scalar end of the phase proof. Only the phase of a single group
element needs a continuity hypothesis. -/

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open Filter Set
open scoped Classical Topology

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V) [Fintype D]

/-- Every ordinary face contributes `1 - ε`. The remaining phase is
bounded by the positive turn of the root, which tends to zero from the
right (or is identically zero for a diagram with a single face). -/
theorem trivial_of_phase_bound (root : C.Faces) (c : C.Faces → G)
    (hc : ∀ z, z ≠ root → c z = 1) (p : ℝ → G → ℝ)
    (hlim : ∀ g, Tendsto (fun t => p t g) (𝓝[≥] 0) (𝓝 (p 0 g)))
    (hpos : ∀ g, 0 ≤ p 0 g) (hfaith : ∀ g, p 0 g = 0 → g = 1)
    (hone : ∀ ε : ℝ, 0 < ε → ε < 1 → p (-ε) 1 = 1 - ε)
    (hb : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (∑ z, p (C.faceTurns root ε z) (c z)) ≤ (Fintype.card C.Faces : ℝ) - 1) :
    c root = 1 := by
  let k := (Fintype.card C.Faces : ℝ) - 1
  have hk : 0 ≤ k := by
    let : Nonempty C.Faces := ⟨root⟩
    exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := C.Faces))
  have ht : Tendsto (fun ε => k * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul k
  have ht' : Tendsto (fun ε => k * ε) (𝓝[>] (0 : ℝ)) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_nonneg hk (le_of_lt hε)
  refine hfaith _ (le_antisymm
    (le_of_tendsto_of_tendsto ((hlim _).comp ht') ht ?_) (hpos _))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with ε hε
  change p (k * ε) (c root) ≤ k * ε
  have h := hb ε hε.1 hε.2
  have he (z : C.Faces) : p (C.faceTurns root ε z) (c z) =
      (1 - ε) + if z = root then p (k * ε) (c root) - (1 - ε) else 0 := by
    by_cases hz : z = root
    · subst z
      simp [faceTurns_root, k]
    · simp [C.faceTurns_other root ε hz, hc z hz, hone ε hε.1 hε.2, hz]
  rw [Finset.sum_congr rfl (fun z _ => he z)] at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  dsimp only [k] at h ⊢
  linarith

end IdentitySystem.Diagrams.ClosedDiagram
end
end

-- IdentitySystem.BoundaryCount
section
/-! The numerical part of the boundary argument, including variables whose
own row has no disks. All counts use natural numbers without subtraction. -/

noncomputable section
namespace IdentitySystem.Diagrams

/-- Combine the cycle formula with the two upper bounds for the factors.
Here d counts darts, q counts faces, and f is the fixed-space dimension. -/
theorem phase_sum_le {d q f : ℕ} {s : ℝ} (h : d + 4 ≤ 2 * f + 2 * q)
    (hu : ((d : ℝ) - q) / 2 + s ≤ (d : ℝ) / 4 + ((d : ℝ) - f) / 2) :
    s ≤ (q : ℝ) - 1 := by
  have hr : (d : ℝ) + 4 ≤ 2 * f + 2 * q := by exact_mod_cast h
  linarith

namespace ClosedDiagram
variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V) [Fintype V]

/-- The index of a copy is shared by the two orientations of a row. -/
abbrev Copies (i : Fin m) := Fin (diskCount C.atlas.row C.atlas.orient i 1)

/-- Incidence constraints are needed only on the active rows. -/
abbrev Active := {i : Fin m // 0 < diskCount C.atlas.row C.atlas.orient i 1}

theorem nonempty_copies (i : C.Active) : Nonempty (C.Copies i) :=
  Fin.pos_iff_nonempty.mp i.property

theorem active_sum :
    ∑ i : C.Active, Fintype.card (C.Copies i) =
      ∑ i, diskCount C.atlas.row C.atlas.orient i 1 := by
  let k := fun i => diskCount C.atlas.row C.atlas.orient i 1
  have hs := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < k i) k
  have hz : (∑ i : {j // ¬0 < k j}, k i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_not_pos i.property
  rw [hz, add_zero] at hs
  simpa only [Copies, Fintype.card_fin] using hs

variable [Fintype D] [Nonempty D]

/-- Exact threshold for the fixed-space dimension supplied by doubling. -/
theorem boundary_count (hc : C.ribbon.Connected) (hp : C.ribbon.Planar)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
    {f : ℕ} (hf : 2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) ≤ f) :
    Fintype.card D + 4 ≤ 2 * f + 2 * Nat.card (Quotient (orbit C.ribbon.face)) := by
  have he := C.euler_balance hc hp hw
  have hd := C.band_count
  rw [Nat.card_eq_fintype_card (α := D)] at hd
  omega

/-- The conclusion still uses all darts, including those whose variable
does not index an active row. -/
theorem boundary_count_active (hc : C.ribbon.Connected) (hp : C.ribbon.Planar)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
    {f : ℕ} (hf : 2 * (∑ i : C.Active, Fintype.card (C.Copies i)) ≤ f) :
    Fintype.card D + 4 ≤ 2 * f + 2 * Nat.card (Quotient (orbit C.ribbon.face)) := by
  rw [C.active_sum] at hf
  exact C.boundary_count hc hp hw hf

end ClosedDiagram
end IdentitySystem.Diagrams
end
end

-- OAI.GroupTheory.Kervaire.StrongLimits
section
namespace OAI

noncomputable section

open Filter
open scoped Topology

namespace KervaireStrong
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {ι : Type*} {l : Filter ι}
abbrev Operator (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

def StrongTendsto (T : ι → Operator H) (l : Filter ι) (S : Operator H) : Prop :=
  ∀ ξ, Tendsto (fun i => T i ξ) l (𝓝 (S ξ))

/-- Joint continuity of evaluation for strong convergence on an operator-norm
bounded family. -/
theorem StrongTendsto.apply_variable {T : ι → Operator H} {S : Operator H}
    (h : StrongTendsto T l S) {C : ℝ} (_hC : 0 ≤ C) (hb : ∀ i, ‖T i‖ ≤ C)
    {x : ι → H} {ξ : H} (hx : Tendsto x l (𝓝 ξ)) :
    Tendsto (fun i => T i (x i)) l (𝓝 (S ξ)) := by
  have hzero : Tendsto (fun i => T i (x i - ξ)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun i => (T i).le_of_opNorm_le (hb i) _)
    have hx' : Tendsto (fun i => ‖x i - ξ‖) l (𝓝 0) := by
      simpa using (hx.sub (tendsto_const_nhds (x := ξ))).norm
    simpa using hx'.const_mul C
  have hs := hzero.add (h ξ)
  simpa only [map_sub, sub_add_cancel, zero_add] using hs

theorem StrongTendsto.mul {T T' : ι → Operator H} {S S' : Operator H}
    (h : StrongTendsto T l S) (h' : StrongTendsto T' l S')
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖T i‖ ≤ C) :
    StrongTendsto (fun i => T i * T' i) l (S * S') := by
  intro ξ
  exact h.apply_variable hC hb (h' ξ)

theorem StrongTendsto.pow {T : ι → Operator H} {S : Operator H}
    (h : StrongTendsto T l S) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖T i‖ ≤ C)
    (n : ℕ) : StrongTendsto (fun i => T i ^ n) l (S ^ n) := by
  induction n with
  | zero => intro ξ; simp only [pow_zero]; exact tendsto_const_nhds
  | succ n ih => simpa only [pow_succ'] using h.mul ih hC hb

/-- Exponentiation is strongly continuous on uniformly bounded families. -/
theorem StrongTendsto.exp [CompleteSpace H] {T : ι → Operator H} {S : Operator H}
    (h : StrongTendsto T l S) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ i, ‖T i‖ ≤ C) :
    StrongTendsto (fun i => NormedSpace.exp (T i)) l (NormedSpace.exp S) := by
  intro ξ
  let a : ℕ → ℝ := fun n => (n.factorial : ℝ)⁻¹
  have hs (R : Operator H) : HasSum (fun n => a n • ((R ^ n) ξ))
      (NormedSpace.exp R ξ) := by
    simpa [a] using
      ((ContinuousLinearMap.apply ℂ H ξ).restrictScalars ℝ).hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R)
  have ht := tendsto_tsum_of_dominated_convergence
    ((NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) C).mul_right ‖ξ‖)
    (fun n => (h.pow hC hb n ξ).const_smul (a n)) ?_
  · simpa only [(hs _).tsum_eq] using ht
  · filter_upwards [] with i n
    calc
      ‖a n • ((T i ^ n) ξ)‖ = ‖a n‖ * ‖(T i ^ n) ξ‖ := norm_smul _ _
      _ ≤ ‖a n‖ * (C ^ n * ‖ξ‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', mul_apply_eq_comp]
          exact ((T i).le_of_opNorm_le (hb i) _).trans
            ((mul_le_mul_of_nonneg_left ih hC).trans_eq (by rw [pow_succ']; ring))
      _ = ‖(n.factorial : ℝ)⁻¹ • C ^ n‖ * ‖ξ‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hC n)]
        exact (mul_assoc _ _ _).symm

/-- A strong limit preserves commutation with any fixed bounded operator. -/
theorem StrongTendsto.commute {T : ι → Operator H} {S R : Operator H} [l.NeBot]
    (h : StrongTendsto T l S) (hc : ∀ i, Commute (T i) R) : Commute S R := by
  apply ContinuousLinearMap.ext
  intro ξ
  exact tendsto_nhds_unique (h (R ξ))
    ((R.continuous.tendsto (S ξ)).comp (h ξ) |>.congr fun i =>
      congrArg (fun L : Operator H => L ξ) (hc i).eq.symm)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
open scoped ComplexOrder

/-- The positive cone is strongly closed, even on an uncountable Hilbert space. -/
theorem StrongTendsto.nonneg {T : ι → Operator K} {S : Operator K} [l.NeBot]
    (h : StrongTendsto T l S) (hp : ∀ i, 0 ≤ T i) : 0 ≤ S := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  apply (ContinuousLinearMap.isPositive_iff_complex S).mpr
  intro ξ
  have ht := Filter.Tendsto.inner (𝕜 := ℂ) (h ξ) (tendsto_const_nhds (x := ξ))
  have hi (i) := Complex.nonneg_iff.mp
    (((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hp i)).inner_nonneg_left ξ)
  have hre : 0 ≤ (inner ℂ (S ξ) ξ).re :=
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp ht) (Eventually.of_forall fun i => (hi i).1)
  have him : (inner ℂ (S ξ) ξ).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ht)
      (tendsto_const_nhds.congr fun i => (hi i).2)
  exact ⟨Complex.ext rfl (by simpa using him.symm), hre⟩

end KervaireStrong

end

end OAI
end

-- OAI.GroupTheory.Kervaire.SpectralMeasures
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology

namespace KervaireSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev Operator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

/-- Embed a real-valued function into complex-valued functions. -/
def complexify {X : Type*} [TopologicalSpace X] (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

@[simp] theorem complexify_apply {X : Type*} [TopologicalSpace X]
    (f : C(X, ℝ)) (x : X) : complexify f x = (f x : ℂ) := rfl

@[simp] theorem complexify_add {X : Type*} [TopologicalSpace X]
    (f g : C(X, ℝ)) : complexify (f + g) = complexify f + complexify g := by ext; simp [complexify]

@[simp] theorem complexify_smul {X : Type*} [TopologicalSpace X]
    (r : ℝ) (f : C(X, ℝ)) : complexify (r • f) = (r : ℂ) • complexify f := by
  ext; simp [complexify]

/-- A vector functional restricted to the continuous calculus of a normal operator. -/
def vectorFunctional (U : Operator H) [hU : IsStarNormal U] (ξ : H) :
    C_c(spectrum ℂ U, ℝ) →ₚ[ℝ] ℝ := .mk₀ {
  toFun f := (inner ℂ ξ (cfcHom hU (complexify f.toContinuousMap) ξ)).re
  map_add' f g := by
    have hfg : (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl
    rw [hfg, complexify_add, map_add]
    simp
  map_smul' r f := by
    have hrf : (r • f).toContinuousMap = r • f.toContinuousMap := rfl
    rw [hrf, complexify_smul, map_smul]
    simp
  } (by
    intro f hf
    have hfc : 0 ≤ complexify f.toContinuousMap := by
      intro x
      exact (Complex.zero_le_real).mpr (hf x)
    have hc : 0 ≤ cfcHom hU (complexify f.toContinuousMap) :=
      (cfcHom_nonneg_iff hU).mpr hfc
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hc).re_inner_nonneg_right ξ)

/-- The finite scalar spectral measure of a vector, on the actual spectrum. -/
def vectorMeasure (U : Operator H) [IsStarNormal U] (ξ : H) : Measure (spectrum ℂ U) :=
  RealRMK.rieszMeasure (vectorFunctional U ξ)

instance vectorMeasure_finite (U : Operator H) [IsStarNormal U] (ξ : H) :
    IsFiniteMeasure (vectorMeasure U ξ) := by
  dsimp [vectorMeasure]
  infer_instance

/-- The defining integration identity for the scalar spectral measure. -/
theorem integral_vectorMeasure (U : Operator H) [hU : IsStarNormal U] (ξ : H)
    (f : C(spectrum ℂ U, ℝ)) :
    ∫ z, f z ∂vectorMeasure U ξ = (inner ℂ ξ (cfcHom hU (complexify f) ξ)).re := by
  let fc : C_c(spectrum ℂ U, ℝ) := ⟨f, HasCompactSupport.of_compactSpace f⟩
  exact RealRMK.integral_rieszMeasure (vectorFunctional U ξ) fc

/-- Squared modulus of a continuous complex function, kept real-valued. -/
def normSqMap {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) : C(X, ℝ) :=
  ⟨fun z => Complex.normSq (f z), Complex.continuous_normSq.comp f.continuous⟩

/-- The scalar measure gives squared norms of arbitrary continuous-calculus vectors. -/
theorem integral_normSqMap (U : Operator H) [hU : IsStarNormal U] (ξ : H)
    (f : C(spectrum ℂ U, ℂ)) :
    ∫ z, normSqMap f z ∂vectorMeasure U ξ = ‖cfcHom hU f ξ‖ ^ 2 := by
  have hf : complexify (normSqMap f) = star f * f := by
    ext z
    exact Complex.normSq_eq_conj_mul_self
  rw [integral_vectorMeasure, hf, map_mul, map_star]
  change (inner ℂ ξ (star (cfcHom hU f) (cfcHom hU f ξ))).re = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

def phase (z : ℂ) : ℝ := Int.fract (z.arg / (2 * Real.pi))

@[simp] theorem phase_one : phase 1 = 0 := by simp [phase]

theorem phase_nonneg (z : ℂ) : 0 ≤ phase z := Int.fract_nonneg _

theorem phase_lt_one (z : ℂ) : phase z < 1 := Int.fract_lt_one _

theorem measurable_phase : Measurable phase :=
  (Complex.measurable_arg.div_const _).fract

/-- On the unit circle only the identity has phase zero. -/
theorem phase_eq_zero_iff {z : ℂ} (hz : z ∈ unitary ℂ) : phase z = 0 ↔ z = 1 := by
  constructor
  · intro hp
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.mp hp
    have harg : z.arg = (n : ℝ) * (2 * Real.pi) := by
      exact (div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hn.symm
    calc
      z = (‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = 1 := by
        rw [CStarRing.norm_of_mem_unitary hz, harg]
        push_cast
        simpa only [mul_assoc, one_mul] using Complex.exp_int_mul_two_pi_mul_I n
  · rintro rfl
    exact phase_one

/-- A bounded measurable phase is integrable for every scalar spectral measure. -/
theorem integrable_phase (U : Operator H) [IsStarNormal U] (ξ : H) :
    Integrable (fun z : spectrum ℂ U => phase z) (vectorMeasure U ξ) := by
  apply Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_phase.comp measurable_subtype_coe).aestronglyMeasurable
  filter_upwards [] with z
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (phase_nonneg _)] using (phase_lt_one z).le

def vectorPhase (U : Operator H) [IsStarNormal U] (ξ : H) : ℝ :=
  ∫ z, phase z ∂vectorMeasure U ξ

theorem vectorPhase_nonneg (U : Operator H) [IsStarNormal U] (ξ : H) :
    0 ≤ vectorPhase U ξ := integral_nonneg fun _ => phase_nonneg _

/-- The continuous squared distance to one on the spectrum. -/
def distanceSq (U : Operator H) : C(spectrum ℂ U, ℝ) :=
  ⟨fun z => Complex.normSq ((z : ℂ) - 1),
    Complex.continuous_normSq.comp (continuous_subtype_val.sub continuous_const)⟩

/-- Its calculus is the positive square of `U - I`. -/
theorem distanceSq_calculus (U : Operator H) [hU : IsStarNormal U] :
    cfcHom hU (complexify (distanceSq U)) = star (U - 1) * (U - 1) := by
  let idMap : C(spectrum ℂ U, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : complexify (distanceSq U) = star (idMap - 1) * (idMap - 1) := by
    ext z
    exact Complex.normSq_eq_conj_mul_self
  rw [hf, map_mul, map_star, map_sub, map_one]
  have hid : cfcHom hU idMap = U := cfcHom_id (R := ℂ) hU
  rw [hid]

/-- The scalar spectral measure recovers the norm of the displacement. -/
theorem integral_distanceSq (U : Operator H) [hU : IsStarNormal U] (ξ : H) :
    ∫ z, distanceSq U z ∂vectorMeasure U ξ = ‖U ξ - ξ‖ ^ 2 := by
  rw [integral_vectorMeasure, distanceSq_calculus]
  change (inner ℂ ξ (star (U - 1) ((U - 1) ξ))).re = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ((U - 1) ξ)

/-- Zero vector phase forces this vector to be fixed. No spectral projection or
Borel operator calculus is assumed in this implication. -/
theorem fixed_of_vectorPhase_eq_zero (U : Operator H) (hU : U ∈ unitary (Operator H))
    (ξ : H) (h : letI := isStarNormal_of_mem_unitary hU; vectorPhase U ξ = 0) :
    U ξ = ξ := by
  let := isStarNormal_of_mem_unitary hU
  have ha : (fun z : spectrum ℂ U => phase z) =ᵐ[vectorMeasure U ξ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => phase_nonneg _) (integrable_phase U ξ)).mp h
  have hz : (fun z => distanceSq U z) =ᵐ[vectorMeasure U ξ] 0 := by
    filter_upwards [ha] with z hz
    have h1 : (z : ℂ) = 1 :=
      (phase_eq_zero_iff (spectrum_subset_unitary_of_mem_unitary hU z.property)).mp hz
    simp [distanceSq, h1]
  have hi : ‖U ξ - ξ‖ ^ 2 = 0 := by
    rw [← integral_distanceSq]
    exact (integral_congr_ae hz).trans (integral_zero _ _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))

/-- Bounded pointwise convergence of continuous spectral functions is strongly
Cauchy. The proof is scalar dominated convergence, applied to squared distances. -/
theorem cauchySeq_calculus (U : Operator H) [hU : IsStarNormal U]
    (f : ℕ → C(spectrum ℂ U, ℂ)) (g : spectrum ℂ U → ℂ)
    (C : ℝ) (_hC : 0 ≤ C) (hb : ∀ n z, ‖f n z‖ ≤ C)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (ξ : H) :
    CauchySeq (fun n => cfcHom hU (f n) ξ) := by
  let F (p : ℕ × ℕ) (z : spectrum ℂ U) : ℝ :=
    Complex.normSq (f p.1 z - f p.2 z)
  have hF : ∀ p, AEStronglyMeasurable (F p) (vectorMeasure U ξ) := by
    intro p
    exact (Complex.continuous_normSq.comp ((f p.1).continuous.sub
      (f p.2).continuous)).aestronglyMeasurable
  have hbound : ∀ p z, ‖F p z‖ ≤ (2 * C) ^ 2 := by
    intro p z
    have hd : ‖f p.1 z - f p.2 z‖ ≤ 2 * C :=
      (norm_sub_le _ _).trans (by linarith [hb p.1 z, hb p.2 z])
    simp only [F, Complex.normSq_eq_norm_sq, Real.norm_eq_abs, abs_pow, abs_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hlim : ∀ z, Tendsto (fun p : ℕ × ℕ => F p z) atTop (𝓝 0) := by
    intro z
    rw [← prod_atTop_atTop_eq]
    simpa [F, Function.comp_def] using Complex.continuous_normSq.continuousAt.tendsto.comp
      (((ht z).comp tendsto_fst).sub ((ht z).comp tendsto_snd))
  have hi : Tendsto (fun p : ℕ × ℕ => ∫ z, F p z ∂vectorMeasure U ξ)
      atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (fun _ => (2 * C) ^ 2) (Eventually.of_forall hF)
      (Eventually.of_forall fun p => Eventually.of_forall (hbound p))
      (integrable_const _) (Eventually.of_forall hlim)
  have heq : ∀ p : ℕ × ℕ, (∫ z, F p z ∂vectorMeasure U ξ) =
      ‖cfcHom hU (f p.1) ξ - cfcHom hU (f p.2) ξ‖ ^ 2 := by
    intro p
    simpa [normSqMap, map_sub, F] using integral_normSqMap U ξ (f p.1 - f p.2)
  simp_rw [heq] at hi
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [Function.comp_def, dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hi

/-- A uniformly bounded convergent continuous approximation defines a bounded
operator, without a separability restriction on the Hilbert space. -/
theorem exists_strongLimit (U : Operator H) [hU : IsStarNormal U]
    (f : ℕ → C(spectrum ℂ U, ℂ)) (g : spectrum ℂ U → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n z, ‖f n z‖ ≤ C)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    ∃ T : Operator H, (∀ ξ, Tendsto (fun n => cfcHom hU (f n) ξ) atTop (𝓝 (T ξ))) ∧
      ‖T‖ ≤ C := by
  have hc := fun ξ => cauchySeq_calculus U f g C hC hb ht ξ
  choose T hT using fun ξ => cauchySeq_tendsto_of_complete (hc ξ)
  have hnorm : ∀ n, ‖cfcHom hU (f n)‖ ≤ C := by
    intro n
    rw [norm_cfcHom U (f n) hU]
    exact ((f n).norm_le hC).mpr (hb n)
  let L : Operator H := ContinuousLinearMap.ofTendstoOfBoundedRange T
    (fun n => cfcHom hU (f n)) (tendsto_pi_nhds.mpr hT)
    (isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨n, rfl⟩; exact hnorm n⟩)
  refine ⟨L, hT, ContinuousLinearMap.opNorm_le_bound L hC fun ξ => ?_⟩
  apply le_of_tendsto (hT ξ).norm
  exact Eventually.of_forall fun n =>
    (cfcHom hU (f n)).le_of_opNorm_le (hnorm n) ξ

theorem phase_exp (x : ℝ) :
    phase (Complex.exp (x * Complex.I)) = Int.fract (x / (2 * Real.pi)) := by
  rw [phase, Complex.arg_exp_mul_I]
  apply Int.fract_eq_fract.mpr
  refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
  rw [← sub_div, toIocMod_sub_self]
  simp only [zsmul_eq_mul, Int.cast_neg]
  field_simp

theorem phase_exp_normalized (x : ℝ) :
    phase (Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)) = Int.fract x := by
  rw [phase_exp]
  congr 1
  field_simp

/-- A continuous triangular cutoff on the chosen angle interval. -/
def phaseTriangle (n : ℕ) (x : ℝ) : ℝ := min x ((n : ℝ) * (1 - x))

theorem continuous_phaseTriangle (n : ℕ) : Continuous (phaseTriangle n) := by
  unfold phaseTriangle
  fun_prop

@[simp] theorem phaseTriangle_zero (n : ℕ) : phaseTriangle n 0 = 0 := by
  simp [phaseTriangle]

@[simp] theorem phaseTriangle_one (n : ℕ) : phaseTriangle n 1 = 0 := by
  simp [phaseTriangle]

/-- Although phase is discontinuous, this clipped phase is continuous on the circle. -/
theorem continuous_clippedPhase (n : ℕ) :
    Continuous (fun z : Circle => phaseTriangle n (phase z)) := by
  apply (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.mpr
  have hc : Continuous (phaseTriangle n ∘ Int.fract) :=
    (continuous_phaseTriangle n).continuousOn.comp_fract'' (by simp)
  simpa only [Function.comp_def, Circle.coe_exp, phase_exp, id_eq] using
    hc.comp (continuous_id.div_const (2 * Real.pi))

theorem phaseTriangle_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ phaseTriangle n x := by
  exact le_min hx (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hx'))

theorem phaseTriangle_le_self (n : ℕ) (x : ℝ) : phaseTriangle n x ≤ x := min_le_left _ _

theorem tendsto_phaseTriangle {x : ℝ} (hx : x < 1) :
    Tendsto (fun n => phaseTriangle n x) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (1 - x)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_pos (by linarith) tendsto_const_nhds
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (eventually_ge_atTop x)] with n hn
  exact (min_eq_left hn).symm

/-- Continuous lower approximations to phase on a unitary spectrum. -/
def phaseApprox (U : Operator H) (hU : U ∈ unitary (Operator H)) (n : ℕ) :
    C(spectrum ℂ U, ℝ) := by
  let j : spectrum ℂ U → Circle := fun z => ⟨z.val, mem_sphere_zero_iff_norm.mpr
    (CStarRing.norm_of_mem_unitary (spectrum_subset_unitary_of_mem_unitary hU z.property))⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  exact ⟨_, (continuous_clippedPhase n).comp hj⟩

theorem phaseApprox_nonneg (U : Operator H) (hU : U ∈ unitary (Operator H))
    (n : ℕ) (z : spectrum ℂ U) : 0 ≤ phaseApprox U hU n z :=
  phaseTriangle_nonneg n (phase_nonneg _) (phase_lt_one _).le

theorem phaseApprox_le_one (U : Operator H) (hU : U ∈ unitary (Operator H))
    (n : ℕ) (z : spectrum ℂ U) : phaseApprox U hU n z ≤ 1 :=
  (phaseTriangle_le_self n _).trans (phase_lt_one _).le

theorem tendsto_phaseApprox (U : Operator H) (hU : U ∈ unitary (Operator H))
    (z : spectrum ℂ U) : Tendsto (fun n => phaseApprox U hU n z) atTop (𝓝 (phase z)) :=
  tendsto_phaseTriangle (phase_lt_one _)

theorem tendsto_integral_phaseApprox (U : Operator H) (hU : U ∈ unitary (Operator H))
    (ξ : H) : letI := isStarNormal_of_mem_unitary hU
    Tendsto (fun n => ∫ z, phaseApprox U hU n z ∂vectorMeasure U ξ)
      atTop (𝓝 (vectorPhase U ξ)) := by
  let := isStarNormal_of_mem_unitary hU
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact (phaseApprox U hU n).continuous.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (phaseApprox_nonneg U hU n z)]
    exact phaseApprox_le_one U hU n z
  · exact Eventually.of_forall (tendsto_phaseApprox U hU)

/-- Exponentiating the chosen phase recovers a point on the unit circle. -/
theorem exp_phase {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((2 * Real.pi * phase z : ℝ) * Complex.I) = z := by
  have ha : 2 * Real.pi * phase z = z.arg - 2 * Real.pi *
      (Int.floor (z.arg / (2 * Real.pi)) : ℝ) := by
    unfold phase Int.fract
    field_simp
  change (Circle.exp (2 * Real.pi * phase z) : ℂ) = z
  rw [ha, Circle.exp_sub, Circle.exp_two_pi_mul_int, div_one]
  simpa only [hz, Complex.ofReal_one, one_mul, Circle.coe_exp] using
    Complex.norm_mul_exp_arg_mul_I z

/-- An already continuous pointwise limit is identified by the scalar measures. -/
theorem tendsto_calculus (U : Operator H) [hU : IsStarNormal U]
    (f : ℕ → C(spectrum ℂ U, ℂ)) (g : C(spectrum ℂ U, ℂ))
    (C : ℝ) (_hC : 0 ≤ C) (hb : ∀ n z, ‖f n z‖ ≤ C)
    (ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (ξ : H) :
    Tendsto (fun n => cfcHom hU (f n) ξ) atTop (𝓝 (cfcHom hU g ξ)) := by
  have hgb : ∀ z, ‖g z‖ ≤ C := fun z =>
    le_of_tendsto (ht z).norm (Eventually.of_forall fun n => hb n z)
  have hbound : ∀ n z, ‖normSqMap (f n - g) z‖ ≤ (2 * C) ^ 2 := by
    intro n z
    have hd : ‖f n z - g z‖ ≤ 2 * C :=
      (norm_sub_le _ _).trans (by linarith [hb n z, hgb z])
    simp only [normSqMap, ContinuousMap.coe_mk, ContinuousMap.sub_apply,
      Complex.normSq_eq_norm_sq, Real.norm_eq_abs, abs_pow, abs_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hlim : ∀ z, Tendsto (fun n => normSqMap (f n - g) z) atTop (𝓝 0) := by
    intro z
    simpa [normSqMap, Function.comp_def] using Complex.continuous_normSq.continuousAt.tendsto.comp
      ((ht z).sub (tendsto_const_nhds (x := g z)))
  have hi : Tendsto (fun n => ∫ z, normSqMap (f n - g) z ∂vectorMeasure U ξ)
      atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      (fun _ => (2 * C) ^ 2)
      (fun n => (normSqMap (f n - g)).continuous.aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (hbound n))
      (Eventually.of_forall hlim)
  simp_rw [integral_normSqMap, map_sub, sub_apply] at hi
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hi

/-- Pointwise exponential of a continuous complex-valued function. -/
def expMap {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) : C(X, ℂ) :=
  ⟨fun z => Complex.exp (f z), Complex.continuous_exp.comp f.continuous⟩

/-- The normed-ring exponential on continuous functions is pointwise. -/
theorem expMap_eq_exp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ℂ)) : expMap f = NormedSpace.exp f := by
  ext z
  symm
  simpa only [ContinuousMap.evalAlgHom_apply, ← Complex.exp_eq_exp_ℂ,
    expMap, ContinuousMap.coe_mk] using
    (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z) (continuous_eval_const z) f)

/-- The continuous functional calculus respects the operator exponential. -/
theorem calculus_expMap (U : Operator H) [hU : IsStarNormal U]
    (f : C(spectrum ℂ U, ℂ)) :
    cfcHom hU (expMap f) = NormedSpace.exp (cfcHom hU f) := by
  let : NormedAlgebra ℚ (Operator H) := NormedAlgebra.restrictScalars ℚ ℂ (Operator H)
  rw [expMap_eq_exp]
  exact NormedSpace.map_exp (cfcHom hU) (cfcHom_continuous hU) f

end KervaireSpectral

end

end OAI
end

-- OAI.GroupTheory.Kervaire.SpectralLogarithm
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology

namespace KervaireSpectral

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open KervaireStrong

theorem exists_phaseOperator (U : Operator H) (hU : U ∈ unitary (Operator H)) :
    letI := isStarNormal_of_mem_unitary hU
    ∃ B : Operator H, 0 ≤ B ∧ B ≤ 1 ∧ ‖B‖ ≤ 1 ∧
      NormedSpace.exp ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) • B) = U ∧
      (∀ ξ, (inner ℂ ξ (B ξ)).re = vectorPhase U ξ) ∧
      ∀ R, Commute U R → Commute (star U) R → Commute B R := by
  let hN := isStarNormal_of_mem_unitary hU
  let := hN
  let f (n : ℕ) : C(spectrum ℂ U, ℂ) := complexify (phaseApprox U hU n)
  have hb : ∀ n z, ‖f n z‖ ≤ 1 := by
    intro n z
    simp only [f, complexify_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (phaseApprox_nonneg U hU n z)]
    exact phaseApprox_le_one U hU n z
  have ht : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (phase z : ℂ)) := by
    intro z
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_phaseApprox U hU z)
  obtain ⟨B, hB, hnormB⟩ := exists_strongLimit U f (fun z => (phase z : ℂ)) 1 zero_le_one hb ht
  have hbs : StrongTendsto (fun n => cfcHom hN (f n)) atTop B := hB
  have hnorm : ∀ n, ‖cfcHom hN (f n)‖ ≤ 1 := by
    intro n
    rw [norm_cfcHom U (f n) hN]
    exact ((f n).norm_le zero_le_one).mpr (hb n)
  have hpos : 0 ≤ B := hbs.nonneg fun n =>
    (cfcHom_nonneg_iff hN).mpr fun z =>
      (Complex.zero_le_real).mpr (phaseApprox_nonneg U hU n z)
  have hle : B ≤ 1 := by
    apply sub_nonneg.mp
    apply KervaireStrong.StrongTendsto.nonneg (T := fun n => 1 - cfcHom hN (f n))
      (l := atTop)
    · intro ξ
      simpa only [sub_apply] using (tendsto_const_nhds (x := (1 : Operator H) ξ)).sub (hB ξ)
    · intro n
      have hn : 0 ≤ cfcHom hN (1 - f n) := by
        apply (cfcHom_nonneg_iff hN).mpr
        intro z
        change 0 ≤ 1 - (phaseApprox U hU n z : ℂ)
        exact sub_nonneg.mpr (by exact_mod_cast phaseApprox_le_one U hU n z)
      simpa only [map_sub, map_one] using hn
  refine ⟨B, hpos, hle, hnormB, ?_, ?_, ?_⟩
  · let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I
    have hcbs : StrongTendsto (fun n => c • cfcHom hN (f n)) atTop (c • B) := by
      intro ξ
      exact (hB ξ).const_smul c
    have hcb : ∀ n, ‖c • cfcHom hN (f n)‖ ≤ ‖c‖ := by
      intro n
      rw [norm_smul]
      simpa using mul_le_mul_of_nonneg_left (hnorm n) (norm_nonneg c)
    have hexp := hcbs.exp (norm_nonneg c) hcb
    have heq (n : ℕ) : NormedSpace.exp (c • cfcHom hN (f n)) =
        cfcHom hN (expMap (c • f n)) := by
      rw [← map_smul]
      exact (calculus_expMap U (c • f n)).symm
    let g : C(spectrum ℂ U, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ U)
    have hgb : ∀ n z, ‖expMap (c • f n) z‖ ≤ 1 := by
      intro n z
      simp [expMap, f, complexify, c, Complex.norm_exp, Complex.mul_re]
    have hgt : ∀ z, Tendsto (fun n => expMap (c • f n) z) atTop (𝓝 (g z)) := by
      intro z
      have hz := Complex.continuous_exp.continuousAt.tendsto.comp ((ht z).const_mul c)
      have he : Complex.exp (c * (phase z : ℂ)) = (z : ℂ) := by
        convert exp_phase (CStarRing.norm_of_mem_unitary
          (spectrum_subset_unitary_of_mem_unitary hU z.property)) using 1
        · congr 1
          simp only [c, Complex.ofReal_mul]
          ring
      simpa only [expMap, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
        smul_eq_mul, Function.comp_def, he, g, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply] using hz
    have hexpU := tendsto_calculus U (fun n => expMap (c • f n)) g 1 zero_le_one hgb hgt
    apply ContinuousLinearMap.ext
    intro ξ
    apply tendsto_nhds_unique (hexp ξ)
    simpa only [heq, g, cfcHom_id] using hexpU ξ
  · intro ξ
    have ht1 := Complex.continuous_re.continuousAt.tendsto.comp
      (Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := ξ)) (hB ξ))
    have ht2 := tendsto_integral_phaseApprox U hU ξ
    simp_rw [integral_vectorMeasure] at ht2
    exact tendsto_nhds_unique ht1 ht2
  · intro R hR hRstar
    exact hbs.commute fun n => hR.cfcHom hN hRstar (f n)

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The continuous vector functional on all bounded operators. -/
def vectorCLM (ξ : H) : Operator H →L[ℂ] ℂ :=
  (innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ H ξ)

omit [CompleteSpace H] in
@[simp] theorem vectorCLM_apply (ξ : H) (T : Operator H) :
    vectorCLM ξ T = inner ℂ ξ (T ξ) := rfl

/-- The vector functional respects the star, without a trace assumption. -/
theorem vectorCLM_star (ξ : H) (T : Operator H) :
    vectorCLM ξ (star T) = star (vectorCLM ξ T) := by
  simp only [vectorCLM_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

/-- Real continuous spectral functions have real vector expectations. -/
theorem vectorCLM_complexify_real (U : Operator H) [hU : IsStarNormal U] (ξ : H)
    (f : C(spectrum ℂ U, ℝ)) :
    (((vectorCLM ξ (cfcHom hU (complexify f))).re : ℝ) : ℂ) =
      vectorCLM ξ (cfcHom hU (complexify f)) := by
  apply Complex.conj_eq_iff_re.mp
  change star (vectorCLM ξ (cfcHom hU (complexify f))) = _
  rw [← vectorCLM_star, ← map_star]
  congr 2
  ext z
  simp [complexify]

/-- Every continuous function on the compact spectral space is integrable. -/
theorem integrable_continuous_map {E : Type*} [NormedAddCommGroup E]
    (U : Operator H) [IsStarNormal U] (ξ : H) (f : C(spectrum ℂ U, E)) :
    Integrable f (vectorMeasure U ξ) := by
  apply Integrable.mono' (integrable_const ‖f‖) f.continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall f.norm_coe_le_norm

/-- The scalar spectral measure integrates complex functions as well as real ones. -/
theorem integral_vectorMeasure_complex (U : Operator H) [hU : IsStarNormal U] (ξ : H)
    (f : C(spectrum ℂ U, ℂ)) :
    ∫ z, f z ∂vectorMeasure U ξ = vectorCLM ξ (cfcHom hU f) := by
  let fr : C(spectrum ℂ U, ℝ) := ⟨fun z => (f z).re, Complex.continuous_re.comp f.continuous⟩
  let fi : C(spectrum ℂ U, ℝ) := ⟨fun z => (f z).im, Complex.continuous_im.comp f.continuous⟩
  have hf : f = complexify fr + Complex.I • complexify fi := by
    ext z
    change f z = ((f z).re : ℂ) + Complex.I * ((f z).im : ℂ)
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (f z)).symm
  have hr := integrable_continuous_map U ξ (complexify fr)
  have hi := integrable_continuous_map U ξ (complexify fi)
  change Integrable (fun z => (fr z : ℂ)) (vectorMeasure U ξ) at hr
  change Integrable (fun z => (fi z : ℂ)) (vectorMeasure U ξ) at hi
  rw [hf, map_add, map_smul, map_add, map_smul]
  change (∫ z, (fr z : ℂ) + Complex.I • (fi z : ℂ) ∂vectorMeasure U ξ) = _
  have hi' : Integrable (fun z => Complex.I • (fi z : ℂ)) (vectorMeasure U ξ) := by
    exact integrable_continuous_map U ξ (Complex.I • complexify fi)
  rw [integral_add hr hi', integral_smul]
  simp only [integral_complex_ofReal, integral_vectorMeasure,
    ← vectorCLM_apply, vectorCLM_complexify_real]

end KervaireSpectral

end

end OAI
end

-- OAI.GroupTheory.Kervaire.ScalarPhase
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology

namespace KervaireScalarPhase

def phase (z : ℂ) : ℝ := Int.fract (z.arg / (2 * Real.pi))

@[simp] theorem phase_one : phase 1 = 0 := by simp [phase]

theorem phase_nonneg (z : ℂ) : 0 ≤ phase z := Int.fract_nonneg _

theorem phase_lt_one (z : ℂ) : phase z < 1 := Int.fract_lt_one _

theorem measurable_phase : Measurable phase :=
  (Complex.measurable_arg.div_const _).fract

theorem phase_exp (x : ℝ) :
    phase (Complex.exp (x * Complex.I)) = Int.fract (x / (2 * Real.pi)) := by
  rw [phase, Complex.arg_exp_mul_I]
  apply Int.fract_eq_fract.mpr
  refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
  rw [← sub_div, toIocMod_sub_self]
  simp only [zsmul_eq_mul, Int.cast_neg]
  field_simp

theorem phase_exp_normalized (x : ℝ) :
    phase (Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)) = Int.fract x := by
  rw [phase_exp]
  congr 1
  field_simp

/-- Tangential approach to the phase cut, from the prescribed side. -/
def cutApproach (ε : ℝ) : ℂ := (1 - ε ^ 2 : ℝ) + ε * Complex.I

theorem norm_cutApproach_lt_one {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ‖cutApproach ε‖ < 1 := by
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 1)).mp
  rw [← Complex.normSq_eq_norm_sq]
  have hsq : ε ^ 2 < 1 := by nlinarith [mul_pos hε (sub_pos.mpr hε')]
  simp only [cutApproach, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add, one_pow]
  nlinarith [mul_pos (sq_pos_of_pos hε) (sub_pos.mpr hsq)]

/-- The polar angle encoded by a doubled exponential. -/
theorem exp_two_arg (x : ℂ) (hx : x ≠ 0) :
    Complex.exp ((2 * x.arg : ℝ) * Complex.I) = x / star x := by
  have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have he : Complex.exp ((x.arg : ℂ) * Complex.I) = x / ‖x‖ := by
    exact (eq_div_iff hn).mpr (by simpa [mul_comm] using Complex.norm_mul_exp_arg_mul_I x)
  rw [show ((2 * x.arg : ℝ) : ℂ) * Complex.I =
    (x.arg : ℂ) * Complex.I + (x.arg : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, he]
  have hsq : (‖x‖ : ℂ) ^ 2 = star x * x := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    exact Complex.normSq_eq_conj_mul_self
  have hstar : star x ≠ 0 := star_ne_zero.mpr hx
  rw [div_mul_div_comm, ← pow_two, ← pow_two, hsq]
  field_simp

/-- Exact scalar phase away from its cut, expressed by the logarithm in the disk. -/
theorem phase_eq_arg_one_sub {z : ℂ} (hz : ‖z‖ = 1) (hz' : z ≠ 1) :
    phase z = 1 / 2 + (1 - z).arg / Real.pi := by
  have hx : 1 - z ≠ 0 := sub_ne_zero.mpr hz'.symm
  have hc : z * star z = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hz] using (Complex.mul_conj z)
  have hre : 0 < (1 - z).re := by
    have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, hz, pow_two] using Complex.normSq_eq_norm_sq z
    have hl : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq hz
    have hne : z.re ≠ 1 := by
      intro h
      have hi : z.im = 0 := by nlinarith [sq_nonneg z.im]
      exact hz' (Complex.ext h hi)
    simpa using sub_pos.mpr (lt_of_le_of_ne hl hne)
  let f : ℝ := 1 / 2 + (1 - z).arg / Real.pi
  have hlow : -(Real.pi / 2) < (1-z).arg :=
    Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)
  have hupp : (1-z).arg < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hf0 : 0 ≤ f := by
    have hh : -(1/2:ℝ) < (1-z).arg / Real.pi :=
      (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
    dsimp [f]
    linarith
  have hf1 : f < 1 := by
    have hh : (1-z).arg / Real.pi < (1/2:ℝ) :=
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
    dsimp [f]
    linarith
  have hq : (1 - z) / star (1 - z) = -z := by
    apply (div_eq_iff (star_ne_zero.mpr hx)).mpr
    simp only [star_sub, star_one]
    linear_combination -hc
  have he : Complex.exp ((2 * Real.pi * f : ℝ) * Complex.I) = z := by
    have ha : ((2 * Real.pi * f : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + ((2 * (1-z).arg : ℝ) : ℂ) * Complex.I := by
      dsimp [f]
      push_cast
      field_simp
    rw [ha, Complex.exp_add, Complex.exp_pi_mul_I, exp_two_arg _ hx, hq]
    ring
  calc
    phase z = phase (Complex.exp ((2 * Real.pi * f : ℝ) * Complex.I)) :=
      congrArg phase he.symm
    _ = Int.fract f := phase_exp_normalized f
    _ = 1 / 2 + (1-z).arg / Real.pi := Int.fract_eq_self.mpr ⟨hf0, hf1⟩

/-- The regularization used in the trace inequality. -/
def smoothPhase (a z : ℂ) : ℝ := 1 / 2 + (1 - a * z).arg / Real.pi

theorem re_one_sub_mul_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    0 < (1 - a * z).re := by
  have h : (a*z).re < 1 := (Complex.re_le_norm _).trans_lt
    ((norm_mul_le a z).trans_lt <| by nlinarith [norm_nonneg a, norm_nonneg z])
  simpa using sub_pos.mpr h

theorem smoothPhase_mem_Icc {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    smoothPhase a z ∈ Set.Icc (0 : ℝ) 1 := by
  have h := Complex.abs_arg_le_pi_div_two_iff.mpr (re_one_sub_mul_pos ha hz).le
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hl' : -(1/2:ℝ) ≤ (1-a*z).arg / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith)
  have hu' : (1-a*z).arg / Real.pi ≤ (1/2:ℝ) :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  dsimp [smoothPhase]
  constructor <;> linarith

theorem re_one_sub_pos {z : ℂ} (hz : ‖z‖ = 1) (hz' : z ≠ 1) :
    0 < (1-z).re := by
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, hz, pow_two] using Complex.normSq_eq_norm_sq z
  have hl : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq hz
  have hne : z.re ≠ 1 := by
    intro h
    have hi : z.im = 0 := by nlinarith [sq_nonneg z.im]
    exact hz' (Complex.ext h hi)
  simpa using sub_pos.mpr (lt_of_le_of_ne hl hne)

/-- The tangential limit agrees with the discontinuous phase, also at one. -/
theorem tendsto_smoothPhase_cut {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun ε : ℝ => smoothPhase (cutApproach ε) z)
      (𝓝[>] 0) (𝓝 (phase z)) := by
  have hc : Continuous cutApproach := by unfold cutApproach; fun_prop
  have hca : Tendsto cutApproach (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [cutApproach] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  by_cases hz' : z = 1
  · subst z
    have ha : Tendsto (fun ε : ℝ => (ε : ℂ) - Complex.I)
        (𝓝[>] 0) (𝓝 (-Complex.I)) := by
      have hcont : Continuous (fun ε : ℝ => (ε : ℂ) - Complex.I) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hs : -Complex.I ∈ Complex.slitPlane := by
      simp [Complex.mem_slitPlane_iff]
    have ht := (Complex.continuousAt_arg hs).tendsto.comp ha
    have he : (fun ε : ℝ => (1 - cutApproach ε).arg) =ᶠ[𝓝[>] 0]
        (fun ε => ((ε : ℂ) - Complex.I).arg) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [show 1 - cutApproach ε = (ε : ℂ) * ((ε : ℂ) - Complex.I) by
        unfold cutApproach; push_cast; ring]
      exact Complex.arg_real_mul _ hε
    have ht' := ht.congr' he.symm
    have heq : (1/2 : ℝ) + (-Complex.I).arg / Real.pi = 0 := by
      rw [Complex.arg_neg_I]
      field_simp
      norm_num
    have htt := (ht'.div_const Real.pi).const_add (1/2 : ℝ)
    rw [heq] at htt
    simpa [smoothPhase] using htt
  · have hs : 1-z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (re_one_sub_pos hz hz'))
    have hm : Tendsto (fun ε : ℝ => cutApproach ε * z) (𝓝[>] 0) (𝓝 z) := by
      simpa using hca.mul_const z
    have ht := (Complex.continuousAt_arg hs).tendsto.comp
      (tendsto_const_nhds.sub hm)
    simpa [smoothPhase, phase_eq_arg_one_sub hz hz'] using
      (ht.div_const Real.pi).const_add (1/2 : ℝ)

/-- The Mercator sum realizes the same real phase regularization. -/
theorem smoothPhase_eq_series {a z : ℂ} (haz : ‖a * z‖ < 1) :
    smoothPhase a z = 1 / 2 -
      (∑' n : ℕ, (a * z) ^ (n+1) / (n+1)).im / Real.pi := by
  rw [(Complex.hasSum_taylorSeries_neg_log' haz).tsum_eq]
  simp [smoothPhase, sub_eq_add_neg, Complex.log_im, neg_div]

/-- A concrete sequence in the open disk approaching the required side of the cut. -/
def cutTime (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem cutTime_pos (n : ℕ) : 0 < cutTime n := by
  unfold cutTime
  positivity

theorem cutTime_lt_one (n : ℕ) : cutTime n < 1 := by
  unfold cutTime
  apply (div_lt_one (by positivity)).mpr
  have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem tendsto_cutTime : Tendsto cutTime atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Filter.Eventually.of_forall cutTime_pos⟩
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 2)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h

theorem norm_cutApproach_cutTime_lt_one (n : ℕ) : ‖cutApproach (cutTime n)‖ < 1 :=
  norm_cutApproach_lt_one (cutTime_pos n) (cutTime_lt_one n)

theorem tendsto_smoothPhase_cutTime {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun n : ℕ => smoothPhase (cutApproach (cutTime n)) z) atTop (𝓝 (phase z)) :=
  (tendsto_smoothPhase_cut hz).comp tendsto_cutTime

end KervaireScalarPhase

end

end OAI
end

-- OAI.GroupTheory.Kervaire.TraceCalculus
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology

namespace KervaireTraceCalculus
open scoped Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedRing E]
  [NormedAlgebra 𝕜 E]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The derivative of a trace of a noncommutative power has its usual scalar form. -/
theorem hasDerivAt_trace_pow (τ : E →L[𝕜] F)
    (hτ : ∀ a b : E, τ (a * b) = τ (b * a))
    {f : 𝕜 → E} {f' : E} {x : 𝕜} (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun y => τ (f y ^ n)) (n • τ (f x ^ (n - 1) * f')) x := by
  have h := τ.hasFDerivAt.comp_hasDerivAt x (hf.fun_pow' n)
  apply h.congr_deriv
  rw [map_sum]
  have hs : ∀ i ∈ Finset.range n,
      τ (f x ^ (n.pred - i) * f' * f x ^ i) = τ (f x ^ (n - 1) * f') := by
    intro i hi
    rw [hτ (_ * _) _, ← mul_assoc, ← pow_add]
    have hi' := Finset.mem_range.mp hi
    have he : i + (n.pred - i) = n - 1 := by
      simp only [Nat.pred_eq_sub_one]
      omega
    rw [he]
  simp only [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range]

section Complex
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- Differentiation along the exponential unitary path, before imposing positivity. -/
theorem hasDerivAt_trace_exp_path_pow (τ : B →L[ℂ] ℂ)
    (hτ : ∀ a b : B, τ (a * b) = τ (b * a)) (U C : B) (z : ℂ) (n : ℕ) :
    HasDerivAt (fun y : ℂ => τ ((U * NormedSpace.exp (y • C)) ^ n))
      ((n : ℂ) * τ ((U * NormedSpace.exp (z • C)) ^ n * C)) z := by
  have hp := (hasDerivAt_exp_smul_const C z).const_mul U
  have h := hasDerivAt_trace_pow τ hτ hp n
  by_cases hn : n = 0
  · subst n
    simpa using h
  · apply h.congr_deriv
    rw [nsmul_eq_mul]
    congr 1
    congr 1
    rw [← mul_assoc U, ← mul_assoc, ← pow_succ]
    congr 2
    omega

end Complex

section PositiveTrace
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
open scoped ComplexOrder

local instance : ContinuousFunctionalCalculus ℝ A IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- Tracial positivity applies to a product of positive elements even when they
 do not commute. -/
theorem trace_mul_nonneg (τ : A →L[ℂ] ℂ)
    (ht : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hp : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    {B D : A} (hB : 0 ≤ B) (hD : 0 ≤ D) : 0 ≤ (τ (D * B)).re := by
  let S := CFC.sqrt B
  let Q := CFC.sqrt D
  have hS : star S = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)).star_eq
  have hQ : star Q = Q := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg D)).star_eq
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB
  have hQQ : Q * Q = D := CFC.sqrt_mul_sqrt_self D hD
  have hh : τ (star (Q * S) * (Q * S)) = τ (D * B) := by
    rw [star_mul, hS, hQ]
    calc
      τ (S * Q * (Q * S)) = τ (S * (Q * Q) * S) := by simp only [mul_assoc]
      _ = τ ((D * S) * S) := by rw [hQQ, mul_assoc, ht S]
      _ = τ (D * B) := by rw [mul_assoc, hSS]
  rw [← hh]
  exact hp (Q * S)

/-- The polynomial phase derivative is bounded using positivity, not commutativity
between the path generator and the functional calculus. -/
theorem trace_mul_le (τ : A →L[ℂ] ℂ)
    (ht : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hp : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    {B C : A} (hB : 0 ≤ B) {r : ℝ} (hC : C ≤ r • (1 : A)) :
    (τ (C * B)).re ≤ r * (τ B).re := by
  have h := trace_mul_nonneg τ ht hp hB (sub_nonneg.mpr hC)
  have hs : τ (r • B) = r • τ B := (τ.restrictScalars ℝ).map_smul r B
  simpa only [sub_mul, smul_mul_assoc, one_mul, map_sub, hs,
    Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] using h

end PositiveTrace
section RealPath
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The same tracial differentiation formula for a real time parameter. -/
theorem hasDerivAt_trace_real_exp_path_pow (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (U C : A) (t : ℝ) (n : ℕ) :
    HasDerivAt (fun y : ℝ => τ ((U * NormedSpace.exp (y • C)) ^ n))
      ((n : ℂ) * τ ((U * NormedSpace.exp (t • C)) ^ n * C)) t := by
  have hp := (hasDerivAt_exp_smul_const C t).const_mul U
  have h := hasDerivAt_trace_pow (τ.restrictScalars ℝ) hτ hp n
  by_cases hn : n = 0
  · subst n
    simpa using h
  · apply h.congr_deriv
    change n • τ ((U * NormedSpace.exp (t • C)) ^ (n - 1) *
      (U * (NormedSpace.exp (t • C) * C))) = _
    rw [nsmul_eq_mul]
    congr 1
    congr 1
    rw [← mul_assoc U, ← mul_assoc, ← pow_succ]
    congr 2
    omega

/-- A regularized logarithm evaluated by a trace. -/
def traceLog (τ : A →L[ℂ] ℂ) (a : ℂ) (U : A) : ℂ :=
  ∑' n : ℕ, (a ^ (n + 1) / (n + 1)) * τ (U ^ (n + 1))

theorem norm_log_coeff_le (a : ℂ) (n : ℕ) :
    ‖a ^ (n + 1) / (n + 1)‖ ≤ ‖a‖ ^ (n + 1) := by
  rw [norm_div, norm_pow]
  have hn : (1 : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
    rw [← Nat.cast_add_one, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos n
  exact (div_le_self (pow_nonneg (norm_nonneg a) _) hn)

omit [CompleteSpace A] in
theorem summable_traceLog [NormOneClass A] (τ : A →L[ℂ] ℂ) {a : ℂ} (ha : ‖a‖ < 1)
    {U : A} (hU : ‖U‖ ≤ 1) :
    Summable (fun n : ℕ => (a ^ (n + 1) / (n + 1)) * τ (U ^ (n + 1))) := by
  apply Summable.of_norm_bounded
    (((summable_geometric_of_norm_lt_one ha).norm.comp_injective
      (fun i j h => Nat.add_right_cancel h)).mul_right ‖τ‖)
  intro n
  simp only [norm_pow]
  rw [norm_mul]
  apply mul_le_mul (norm_log_coeff_le a n) ?_ (norm_nonneg _) (by positivity)
  calc
    ‖τ (U ^ (n + 1))‖ ≤ ‖τ‖ * ‖U ^ (n + 1)‖ := τ.le_opNorm _
    _ ≤ ‖τ‖ * 1 := by
      gcongr
      exact (norm_pow_le _ _).trans (by simpa using pow_le_pow_left₀ (norm_nonneg U) hU (n+1))
    _ = ‖τ‖ := mul_one _

omit [CompleteSpace A] in
theorem norm_trace_pow_mul_le [NormOneClass A] (τ : A →L[ℂ] ℂ)
    {U : A} (hU : ‖U‖ ≤ 1) (C : A) (n : ℕ) :
    ‖τ (U ^ n * C)‖ ≤ ‖τ‖ * ‖C‖ := by
  calc
    ‖τ (U ^ n * C)‖ ≤ ‖τ‖ * ‖U ^ n * C‖ := τ.le_opNorm _
    _ ≤ ‖τ‖ * (‖U ^ n‖ * ‖C‖) := by gcongr; exact norm_mul_le _ _
    _ ≤ ‖τ‖ * (1 * ‖C‖) := by
      gcongr
      exact (norm_pow_le _ _).trans (by simpa using pow_le_pow_left₀ (norm_nonneg U) hU n)
    _ = ‖τ‖ * ‖C‖ := by rw [one_mul]

/-- Uniform geometric bounds justify differentiating the regularized trace.
Only real time is needed, so the unitary path is uniformly bounded. -/
theorem hasDerivAt_traceLog_path [NormOneClass A] (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b : A, τ (a * b) = τ (b * a)) (U C : A)
    (hb : ∀ t : ℝ, ‖U * NormedSpace.exp (t • C)‖ ≤ 1)
    {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) :
    HasDerivAt (fun t : ℝ => traceLog τ a (U * NormedSpace.exp (t • C)))
      (∑' n : ℕ, a ^ (n + 1) * τ ((U * NormedSpace.exp (t • C)) ^ (n + 1) * C)) t := by
  unfold traceLog
  have hs : Summable (fun n : ℕ => ‖a‖ ^ (n+1) * (‖τ‖ * ‖C‖)) :=
    ((summable_geometric_of_lt_one (norm_nonneg a) ha).comp_injective
      (show Function.Injective (fun i : ℕ => i+1) from
        fun i j h => Nat.add_right_cancel h)).mul_right _
  refine hasDerivAt_tsum
    (g := fun (n : ℕ) (x : ℝ) => (a ^ (n+1) / (n+1)) *
      τ ((U * NormedSpace.exp (x • C)) ^ (n+1)))
    (g' := fun (n : ℕ) (x : ℝ) => a ^ (n+1) *
      τ ((U * NormedSpace.exp (x • C)) ^ (n+1) * C))
    (y₀ := (0 : ℝ)) hs ?_ ?_ ?_ t
  · intro n x
    have h := (hasDerivAt_trace_real_exp_path_pow τ hτ U C x (n+1)).const_mul
      (a ^ (n+1) / (n+1))
    apply h.congr_deriv
    rw [Nat.cast_add_one, ← mul_assoc, div_mul_cancel₀]
    exact_mod_cast Nat.succ_ne_zero n
  · intro n x
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_trace_pow_mul_le τ (hb x) C (n+1))
      (pow_nonneg (norm_nonneg a) _)
  · exact summable_traceLog τ ha (hb 0)

end RealPath
section Cayley
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The Hermitian part of the Cayley transform is nonnegative.  This algebraic
Neumann-series argument is valid in every C-star algebra, not just matrices. -/
theorem geometricPart_realpart_nonneg (Z : A) (hZ : ‖Z‖ < 1) :
    0 ≤ 1 + (∑' n : ℕ, Z ^ (n+1)) + star (∑' n : ℕ, Z ^ (n+1)) := by
  let P : A := ∑' n : ℕ, Z ^ n
  have hD : 0 ≤ 1 - star Z * Z := by
    apply sub_nonneg.mpr
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg Z)).mp
    rw [CStarRing.norm_star_mul_self]
    nlinarith [norm_nonneg Z]
  have hZP : Z * P = P - 1 := by
    exact (geom_series_mul_shift Z hZ).trans (geom_series_succ Z hZ)
  have hpos := star_left_conjugate_nonneg hD P
  have he : star P * (1 - star Z * Z) * P = P + star P - 1 := by
    calc
      star P * (1 - star Z * Z) * P = star P * P - star (Z * P) * (Z * P) := by
        rw [star_mul]
        noncomm_ring
      _ = P + star P - 1 := by
        rw [hZP, star_sub, star_one]
        noncomm_ring
  rw [he] at hpos
  rw [geom_series_succ Z hZ, star_sub, star_one]
  convert hpos using 1
  noncomm_ring

/-- The Cayley positivity gives the exact one-sided phase derivative bound. -/
theorem geometricPart_trace_bound (τ : A →L[ℂ] ℂ)
    (ht : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hp : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hs : ∀ X : A, τ (star X) = star (τ X))
    {B : A} (hB : 0 ≤ B) (Z : A) (hZ : ‖Z‖ < 1) :
    -2 * (τ ((∑' n : ℕ, Z ^ (n+1)) * B)).re ≤ (τ B).re := by
  let Q : A := ∑' n : ℕ, Z ^ (n+1)
  have hh := trace_mul_nonneg τ ht hp hB (geometricPart_realpart_nonneg Z hZ)
  have hq : τ (star Q * B) = star (τ (Q * B)) := by
    calc
      τ (star Q * B) = τ (B * star Q) := ht _ _
      _ = τ (star (Q * B)) := by rw [star_mul, hB.star_eq]
      _ = star (τ (Q * B)) := hs _
  change 0 ≤ (τ ((1 + Q + star Q) * B)).re at hh
  simp only [add_mul, one_mul, map_add, hq, Complex.add_re,
    Complex.star_def, Complex.conj_re] at hh
  change -2 * (τ (Q * B)).re ≤ (τ B).re
  linarith

end Cayley
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Nontrivial A]

omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A] in
/-- Summing the derivative of the logarithm produces the Cayley series inside
 the algebra. -/
theorem trace_deriv_series (τ : A →L[ℂ] ℂ) {a : ℂ} {W : A} (C : A)
    (haW : ‖a • W‖ < 1) :
    (∑' n : ℕ, a ^ (n+1) * τ (W ^ (n+1) * C)) =
      τ ((∑' n : ℕ, (a • W) ^ (n+1)) * C) := by
  let Φ : A →L[ℂ] ℂ := τ.comp ((ContinuousLinearMap.mul ℂ A).flip C)
  have hsum : Summable (fun n : ℕ => (a • W) ^ (n+1)) :=
    (summable_geometric_of_norm_lt_one haW).comp_injective
      (fun i j h => Nat.add_right_cancel h)
  have he := Φ.map_tsum hsum
  simpa [Φ, smul_pow, smul_mul_assoc] using he.symm

/-- The derivative generator has the normalization used for fractional phase. -/
def phaseVelocity (B : A) : A := ((2 * Real.pi : ℂ) * Complex.I) • B

omit [Nontrivial A] in
/-- Positive generators give a unitary path at all real times. -/
theorem exp_phaseVelocity_mem_unitary {B : A} (hB : 0 ≤ B) (t : ℝ) :
    NormedSpace.exp (t • phaseVelocity B) ∈ unitary A := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  simp [phaseVelocity, star_smul, hB.star_eq]

/-- A smooth trace approximation to the fractional spectral phase. -/
def smoothTrace (τ : A →L[ℂ] ℂ) (a : ℂ) (U : A) : ℝ :=
  (τ 1).re / 2 - (traceLog τ a U).im / Real.pi

/-- The exact derivative of the regularized phase along a positive path. -/
theorem hasDerivAt_smoothTrace_path (τ : A →L[ℂ] ℂ)
    (ht : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    {U B : A} (hU : U ∈ unitary A) (hB : 0 ≤ B)
    {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) :
    HasDerivAt (fun t : ℝ => smoothTrace τ a
      (U * NormedSpace.exp (t • phaseVelocity B)))
      (-2 * (τ ((∑' n : ℕ, (a • (U * NormedSpace.exp
        (t • phaseVelocity B))) ^ (n+1)) * B)).re) t := by
  have hb : ∀ t : ℝ, ‖U * NormedSpace.exp (t • phaseVelocity B)‖ ≤ 1 := by
    intro t
    exact (CStarRing.norm_of_mem_unitary ((unitary A).mul_mem hU
      (exp_phaseVelocity_mem_unitary hB t))).le
  have hn : ‖a • (U * NormedSpace.exp (t • phaseVelocity B))‖ < 1 := by
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hb t)) ha
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_traceLog_path τ ht U (phaseVelocity B) hb ha t)
  have hd := (h.div_const Real.pi).const_sub ((τ 1).re / 2)
  apply hd.congr_deriv
  rw [trace_deriv_series τ (phaseVelocity B) hn]
  change -((τ ((∑' n : ℕ, (a • (U * NormedSpace.exp
    (t • phaseVelocity B))) ^ (n+1)) * phaseVelocity B)).im / Real.pi) = _
  have hev (T : A) : (τ (T * phaseVelocity B)).im =
      (2 * Real.pi) * (τ (T * B)).re := by
    simp [phaseVelocity, Complex.mul_im]
  rw [hev]
  field_simp

/-- The one-sided derivative estimate for the smooth regularization. -/
theorem deriv_smoothTrace_path_le (τ : A →L[ℂ] ℂ)
    (ht : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hp : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hs : ∀ X : A, τ (star X) = star (τ X))
    {U B : A} (hU : U ∈ unitary A) (hB : 0 ≤ B)
    {a : ℂ} (ha : ‖a‖ < 1) (t : ℝ) :
    deriv (fun t : ℝ => smoothTrace τ a
      (U * NormedSpace.exp (t • phaseVelocity B))) t ≤ (τ B).re := by
  rw [(hasDerivAt_smoothTrace_path τ ht hU hB ha t).deriv]
  apply geometricPart_trace_bound τ ht hp hs hB
  rw [norm_smul, CStarRing.norm_of_mem_unitary ((unitary A).mul_mem hU
    (exp_phaseVelocity_mem_unitary hB t)), mul_one]
  exact ha

/-- Integrating the regularized derivative bound over the unit path. -/
theorem smoothTrace_mul_exp_le (τ : A →L[ℂ] ℂ)
    (ht : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hp : ∀ X : A, 0 ≤ (τ (star X * X)).re)
    (hs : ∀ X : A, τ (star X) = star (τ X))
    {U B : A} (hU : U ∈ unitary A) (hB : 0 ≤ B)
    {a : ℂ} (ha : ‖a‖ < 1) :
    smoothTrace τ a (U * NormedSpace.exp (phaseVelocity B)) ≤
      smoothTrace τ a U + (τ B).re := by
  have hd := fun t => hasDerivAt_smoothTrace_path τ ht hU hB ha t
  have hc : Continuous (fun t : ℝ => smoothTrace τ a
      (U * NormedSpace.exp (t • phaseVelocity B))) :=
    continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hh := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    hc.continuousOn (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t _ => deriv_smoothTrace_path_le τ ht hp hs hU hB ha t)
    0 (by simp) 1 (by simp) (by norm_num)
  simpa only [zero_smul, NormedSpace.exp_zero, mul_one, one_smul, sub_zero,
    sub_le_iff_le_add, add_comm] using hh

end KervaireTraceCalculus

end

end OAI
end

-- OAI.GroupTheory.Kervaire.SpectralApproximation
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology

namespace KervaireSpectral
open KervaireTraceCalculus KervaireScalarPhase
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Mercator logarithm is continuous on the unitary spectrum. -/
def spectralLog (U : Operator H) (hU : U ∈ unitary (Operator H)) (a : ℂ)
    (ha : ‖a‖ < 1) : C(spectrum ℂ U, ℂ) :=
  ⟨fun z => -Complex.log (1 - a * z), by
    apply Continuous.neg
    apply Continuous.clog
    · fun_prop
    · intro z
      apply Complex.mem_slitPlane_iff.mpr
      exact Or.inl (re_one_sub_mul_pos ha
        (CStarRing.norm_of_mem_unitary
          (spectrum_subset_unitary_of_mem_unitary hU z.property)).le)⟩

/-- Uniform absolute convergence of the Mercator expansion in continuous calculus. -/
theorem hasSum_spectralLog (U : Operator H) (hU : U ∈ unitary (Operator H))
    {a : ℂ} (ha : ‖a‖ < 1) :
    HasSum (fun n : ℕ => (a ^ (n+1) / (n+1)) •
      ((ContinuousMap.id ℂ).restrict (spectrum ℂ U)) ^ (n+1)) (spectralLog U hU a ha) := by
  let Z : C(spectrum ℂ U, ℂ) := (ContinuousMap.id ℂ).restrict (spectrum ℂ U)
  have hZ : ‖Z‖ ≤ 1 := by
    apply (Z.norm_le zero_le_one).mpr
    intro z
    exact (CStarRing.norm_of_mem_unitary
      (spectrum_subset_unitary_of_mem_unitary hU z.property)).le
  have hs : Summable (fun n : ℕ => (a ^ (n+1) / (n+1)) • Z ^ (n+1)) := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg a) ha).comp_injective
        (fun i j h => Nat.add_right_cancel h))
    intro n
    rw [norm_smul]
    calc
      ‖a ^ (n+1) / (n+1)‖ * ‖Z ^ (n+1)‖ ≤ ‖a‖ ^ (n+1) * 1 :=
        mul_le_mul (norm_log_coeff_le a n)
          ((norm_pow_le' Z (Nat.succ_pos n)).trans
            (by simpa using pow_le_pow_left₀ (norm_nonneg Z) hZ (n+1)))
          (norm_nonneg _) (by positivity)
      _ = ‖a‖ ^ (n+1) := mul_one _
  have he : (∑' n : ℕ, (a ^ (n+1) / (n+1)) • Z ^ (n+1)) = spectralLog U hU a ha := by
    ext z
    have h := (ContinuousMap.evalCLM ℂ z).map_tsum hs
    rw [ContinuousMap.evalCLM_apply] at h
    rw [h]
    have haz : ‖a * (z : ℂ)‖ < 1 := by
      rw [norm_mul, CStarRing.norm_of_mem_unitary
        (spectrum_subset_unitary_of_mem_unitary hU z.property), mul_one]
      exact ha
    change (∑' n : ℕ, (a ^ (n+1) / (n+1)) * (z : ℂ) ^ (n+1)) =
      -Complex.log (1 - a * z)
    convert (Complex.hasSum_taylorSeries_neg_log' haz).tsum_eq using 1
    apply tsum_congr
    intro n
    rw [mul_pow, div_mul_eq_mul_div]
  exact he ▸ hs.hasSum

/-- Applying any continuous functional to the convergent spectral logarithm
 commutes with its Mercator expansion. -/
theorem traceLog_eq_calculus (U : Operator H) (hU : U ∈ unitary (Operator H))
    (τ : Operator H →L[ℂ] ℂ) {a : ℂ} (ha : ‖a‖ < 1) :
    let hN := isStarNormal_of_mem_unitary hU
    traceLog τ a U = τ (cfcHom hN (spectralLog U hU a ha)) := by
  let hN := isStarNormal_of_mem_unitary hU
  have hc := (hasSum_spectralLog U hU ha).map (cfcHom hN) (cfcHom_continuous hN)
  have ht := hc.map τ τ.continuous
  apply HasSum.tsum_eq
  convert ht using 1
  ext n
  simp [map_smul, map_pow, cfcHom_id]

/-- The regularized scalar phase is continuous on the unitary spectrum. -/
def spectralSmooth (U : Operator H) (hU : U ∈ unitary (Operator H))
    (a : ℂ) (ha : ‖a‖ < 1) : C(spectrum ℂ U, ℝ) :=
  ⟨fun z => smoothPhase a z, by
    have hc : Continuous (fun z : spectrum ℂ U =>
        1 / 2 - (spectralLog U hU a ha z).im / Real.pi) := by
      exact continuous_const.sub
        ((Complex.continuous_im.comp (spectralLog U hU a ha).continuous).div_const _)
    simpa [spectralLog, smoothPhase, Complex.log_im, sub_eq_add_neg, neg_div]
      using hc⟩

@[simp] theorem complexify_one {X : Type*} [TopologicalSpace X] :
    complexify (1 : C(X, ℝ)) = 1 := by ext; simp [complexify]

/-- The mass of a vector spectral measure is its value at the identity. -/
theorem integral_one_vectorMeasure (U : Operator H) [IsStarNormal U] (ξ : H) :
    ∫ _z : spectrum ℂ U, (1 : ℝ) ∂vectorMeasure U ξ = (vectorCLM ξ 1).re := by
  simpa using integral_vectorMeasure U ξ (1 : C(spectrum ℂ U, ℝ))

/-- Continuous-calculus and scalar-measure versions of the regularization agree. -/
theorem smoothTrace_vectorCLM (U : Operator H) (hU : U ∈ unitary (Operator H))
    (ξ : H) {a : ℂ} (ha : ‖a‖ < 1) :
    let _ := isStarNormal_of_mem_unitary hU
    smoothTrace (vectorCLM ξ) a U =
      ∫ z : spectrum ℂ U, smoothPhase a z ∂vectorMeasure U ξ := by
  let hN := isStarNormal_of_mem_unitary hU
  have hi := integrable_continuous_map U ξ (spectralLog U hU a ha)
  have he : (fun z : spectrum ℂ U => smoothPhase a z) =
      (fun z => 1 / 2 - (spectralLog U hU a ha z).im / Real.pi) := by
    funext z
    simp [spectralLog, smoothPhase, Complex.log_im, sub_eq_add_neg, neg_div]
  have him : Integrable (fun z => (spectralLog U hU a ha z).im) (vectorMeasure U ξ) :=
    Complex.imCLM.integrable_comp hi
  have hhalf : (∫ _z : spectrum ℂ U, (1 / 2 : ℝ) ∂vectorMeasure U ξ) =
      (vectorCLM ξ 1).re / 2 := by
    rw [integral_div, integral_one_vectorMeasure]
  change smoothTrace (vectorCLM ξ) a U = _
  rw [he, integral_sub (integrable_const _) (him.div_const _), hhalf, integral_div]
  have himint := Complex.imCLM.integral_comp_comm hi
  change (∫ z, (spectralLog U hU a ha z).im ∂vectorMeasure U ξ) = _ at himint
  rw [himint, integral_vectorMeasure_complex]
  exact congrArg (fun z : ℂ => (vectorCLM ξ 1).re / 2 - z.im / Real.pi)
    (traceLog_eq_calculus U hU (vectorCLM ξ) ha)

/-- Dominated convergence reaches the exact value zero at the phase cut. -/
theorem tendsto_smoothTrace_vectorCLM (U : Operator H) (hU : U ∈ unitary (Operator H))
    (ξ : H) :
    let _ := isStarNormal_of_mem_unitary hU
    Tendsto (fun n => smoothTrace (vectorCLM ξ) (cutApproach (cutTime n)) U)
      atTop (𝓝 (vectorPhase U ξ)) := by
  let hN := isStarNormal_of_mem_unitary hU
  have he (n : ℕ) := smoothTrace_vectorCLM U hU ξ (norm_cutApproach_cutTime_lt_one n)
  simp_rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact (spectralSmooth U hU _ (norm_cutApproach_cutTime_lt_one n)).continuous.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Filter.Eventually.of_forall
    intro z
    have hz := CStarRing.norm_of_mem_unitary
      (spectrum_subset_unitary_of_mem_unitary hU z.property)
    rw [Real.norm_eq_abs, abs_of_nonneg
      ((smoothPhase_mem_Icc (norm_cutApproach_cutTime_lt_one n) hz.le).1)]
    exact (smoothPhase_mem_Icc (norm_cutApproach_cutTime_lt_one n) hz.le).2
  · apply Filter.Eventually.of_forall
    intro z
    exact tendsto_smoothPhase_cutTime (CStarRing.norm_of_mem_unitary
      (spectrum_subset_unitary_of_mem_unitary hU z.property))

end KervaireSpectral

end

end OAI
end

-- OAI.GroupTheory.Kervaire.PhaseSubadditivity
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder

namespace KervaireCentralizer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev Operator := H →L[ℂ] H

/-- The strongly closed algebra in which the phase comparison is performed. -/
def algebra (S : Set (Operator (H := H))) : StarSubalgebra ℂ (Operator (H := H)) :=
  StarSubalgebra.centralizer ℂ S

instance (S : Set (Operator (H := H))) : IsClosed (algebra S : Set (Operator (H := H))) :=
  Set.isClosed_centralizer _

/-- The inclusion is continuous for the inherited operator norm. -/
def inclusion (S : Set (Operator (H := H))) : algebra S →L[ℂ] Operator (H := H) :=
  (algebra S).toSubalgebra.toSubmodule.subtypeL

local instance : ContinuousFunctionalCalculus ℝ (Operator (H := H)) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- The right-translation commutants are closed under continuous square roots. -/
theorem sqrt_mem (S : Set (Operator (H := H))) {X : Operator (H := H)}
    (hX : X ∈ algebra S) : CFC.sqrt X ∈ algebra S := by
  rw [algebra, StarSubalgebra.mem_centralizer_iff] at hX ⊢
  intro R hR
  obtain ⟨h₁, h₂⟩ := hX R hR
  exact ⟨((show Commute X R from h₁.symm).cfcₙ_nnreal NNReal.sqrt).eq.symm,
    ((show Commute X (star R) from h₂.symm).cfcₙ_nnreal NNReal.sqrt).eq.symm⟩

/-- The inherited positive-operator order, not a replacement order. -/
instance orderedRing (S : Set (Operator (H := H))) : StarOrderedRing (algebra S) := by
  apply StarOrderedRing.of_le_iff
  intro X Y
  constructor
  · intro h
    change (X : Operator (H := H)) ≤ (Y : Operator (H := H)) at h
    have hD : 0 ≤ ((Y : Operator (H := H)) - (X : Operator (H := H))) := sub_nonneg.mpr h
    let Q : algebra S := ⟨CFC.sqrt ((Y : Operator (H := H)) - (X : Operator (H := H))),
      sqrt_mem S ((algebra S).sub_mem Y.property X.property)⟩
    refine ⟨Q, ?_⟩
    apply Subtype.ext
    change (Y : Operator (H := H)) = (X : Operator (H := H)) +
      star (CFC.sqrt ((Y : Operator (H := H)) - (X : Operator (H := H)))) * CFC.sqrt ((Y : Operator (H := H)) - (X : Operator (H := H)))
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq,
      CFC.sqrt_mul_sqrt_self _ hD]
    abel
  · rintro ⟨Q, rfl⟩
    change (X : Operator (H := H)) ≤ (X : Operator (H := H)) + star (Q : Operator (H := H)) * (Q : Operator (H := H))
    exact le_add_of_nonneg_right (star_mul_self_nonneg _)

@[simp] theorem inclusion_apply (S : Set (Operator (H := H))) (X : algebra S) :
    inclusion S X = (X : Operator (H := H)) := rfl

/-- Unitarity is unchanged when an operator is viewed in its centralizer. -/
theorem unitary_iff (S : Set (Operator (H := H))) (X : algebra S) :
    X ∈ unitary (algebra S) ↔ (X : Operator (H := H)) ∈ unitary (Operator (H := H)) := by
  simp only [Unitary.mem_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨Subtype.ext h₁, Subtype.ext h₂⟩

end KervaireCentralizer

namespace KervaireSpectral
open KervaireTraceCalculus KervaireScalarPhase
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- The unnormalized finite sum of vector functionals used for matrix traces. -/
def vectorSum (ξ : ι → H) : Operator H →L[ℂ] ℂ := ∑ j, vectorCLM (ξ j)

omit [CompleteSpace H] in
@[simp] theorem vectorSum_apply (ξ : ι → H) (T : Operator H) :
    vectorSum ξ T = ∑ j, vectorCLM (ξ j) T := by simp [vectorSum]

/-- The phase measured by a finite family of vectors. -/
def sumPhase (U : Operator H) [IsStarNormal U] (ξ : ι → H) : ℝ :=
  ∑ j, vectorPhase U (ξ j)

/-- Regularized tracial phases distribute over a finite vector family. -/
theorem smoothTrace_vectorSum (U : Operator H) (hU : U ∈ unitary (Operator H))
    (ξ : ι → H) {a : ℂ} (ha : ‖a‖ < 1) :
    smoothTrace (vectorSum ξ) a U = ∑ j, smoothTrace (vectorCLM (ξ j)) a U := by
  let hN := isStarNormal_of_mem_unitary hU
  simp_rw [smoothTrace, traceLog_eq_calculus U hU _ ha, vectorSum_apply]
  simp only [Complex.re_sum, Complex.im_sum, Finset.sum_div, Finset.sum_sub_distrib]

/-- Bounded convergence for the precise matrix-trace phase. -/
theorem tendsto_smoothTrace_vectorSum (U : Operator H) (hU : U ∈ unitary (Operator H))
    (ξ : ι → H) :
    let _ := isStarNormal_of_mem_unitary hU
    Tendsto (fun n => smoothTrace (vectorSum ξ) (cutApproach (cutTime n)) U)
      atTop (𝓝 (sumPhase U ξ)) := by
  let hN := isStarNormal_of_mem_unitary hU
  simp_rw [smoothTrace_vectorSum U hU ξ (norm_cutApproach_cutTime_lt_one _)]
  exact tendsto_finsetSum _ (fun j _ => tendsto_smoothTrace_vectorCLM U hU (ξ j))

/-- Finite vector functionals are positive on squares. -/
theorem vectorSum_star_mul_nonneg (ξ : ι → H) (T : Operator H) :
    0 ≤ (vectorSum ξ (star T * T)).re := by
  rw [vectorSum_apply, Complex.re_sum]
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ (inner ℂ (ξ j) (star T (T (ξ j)))).re
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change 0 ≤ RCLike.re (inner ℂ (T (ξ j)) (T (ξ j)))
  rw [inner_self_eq_norm_sq]
  positivity

/-- Finite vector functionals respect adjoints. -/
theorem vectorSum_star (ξ : ι → H) (T : Operator H) :
    vectorSum ξ (star T) = star (vectorSum ξ T) := by
  simp only [vectorSum_apply, star_sum]
  exact Finset.sum_congr rfl (fun j _ => vectorCLM_star (ξ j) T)

end KervaireSpectral

namespace KervaireCentralizer
open KervaireTraceCalculus KervaireSpectral KervaireScalarPhase
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- The vector sum restricted to the correct finite-trace algebra. -/
def trace (S : Set (Operator (H := H))) (ξ : ι → H) : algebra S →L[ℂ] ℂ :=
  (vectorSum ξ).comp (inclusion S)

@[simp] theorem trace_apply (S : Set (Operator (H := H))) (ξ : ι → H) (X : algebra S) :
    trace S ξ X = vectorSum ξ (X : Operator (H := H)) := rfl

/-- The logarithm trace commutes with the centralizer inclusion. -/
theorem traceLog_inclusion (S : Set (Operator (H := H))) (ξ : ι → H)
    (a : ℂ) (X : algebra S) :
    traceLog (trace S ξ) a X = traceLog (vectorSum ξ) a (X : Operator (H := H)) := by
  unfold traceLog
  apply tsum_congr
  intro n
  simp

/-- The smooth trace computed internally is the same operator trace. -/
theorem smoothTrace_inclusion (S : Set (Operator (H := H))) (ξ : ι → H)
    (a : ℂ) (X : algebra S) :
    smoothTrace (trace S ξ) a X = smoothTrace (vectorSum ξ) a (X : Operator (H := H)) := by
  simp [smoothTrace, traceLog_inclusion]

/-- The bounded phase logarithm stays in every operator centralizer. -/
theorem exists_phaseOperator_mem (S : Set (Operator (H := H))) (U : algebra S)
    (hU : U ∈ unitary (algebra S)) :
    let _ := isStarNormal_of_mem_unitary ((unitary_iff S U).mp hU)
    ∃ B : algebra S, 0 ≤ B ∧ NormedSpace.exp (phaseVelocity B) = U ∧
      ∀ ξ : H, (vectorCLM ξ (B : Operator (H := H))).re = vectorPhase (U : Operator (H := H)) ξ := by
  have hU' := (unitary_iff S U).mp hU
  obtain ⟨B, hB, _, _, hexp, hvec, hcomm⟩ := exists_phaseOperator (U : Operator (H := H)) hU'
  have hBm : B ∈ algebra S := by
    rw [algebra, StarSubalgebra.mem_centralizer_iff]
    intro R hR
    have hu := (StarSubalgebra.mem_centralizer_iff ℂ).mp U.property R hR
    have hv := (StarSubalgebra.mem_centralizer_iff ℂ).mp (star_mem U.property) R hR
    exact ⟨(hcomm R hu.1.symm hv.1.symm).eq.symm,
      (hcomm (star R) hu.2.symm hv.2.symm).eq.symm⟩
  let Bs : algebra S := ⟨B, hBm⟩
  refine ⟨Bs, hB, ?_, hvec⟩
  apply Subtype.ext
  let : NormedAlgebra ℚ (Operator (H := H)) := NormedAlgebra.restrictScalars ℚ ℂ (Operator (H := H))
  let : NormedAlgebra ℚ (algebra S) := NormedAlgebra.restrictScalars ℚ ℂ (algebra S)
  rw [show ((NormedSpace.exp (phaseVelocity Bs) : algebra S) : Operator (H := H)) =
      NormedSpace.exp (phaseVelocity (Bs : Operator (H := H))) by
    exact NormedSpace.map_exp (algebra S).subtype continuous_subtype_val (phaseVelocity Bs)]
  convert hexp using 1
  simp [phaseVelocity, Bs]

/-- Spectral phase subadditivity in a finite-vector tracial centralizer.
 The trace property will be proved for the arbitrary-group matrix representation. -/
theorem phase_subadditive [Nontrivial H] (S : Set (Operator (H := H))) (ξ : ι → H)
    (ht : ∀ X Y : algebra S, trace S ξ (X * Y) = trace S ξ (Y * X))
    (U V : algebra S) (hU : U ∈ unitary (algebra S)) (hV : V ∈ unitary (algebra S)) :
    let _ := isStarNormal_of_mem_unitary ((unitary_iff S U).mp hU)
    let _ := isStarNormal_of_mem_unitary ((unitary_iff S V).mp hV)
    let _ := isStarNormal_of_mem_unitary ((unitary_iff S (U*V)).mp ((unitary _).mul_mem hU hV))
    sumPhase ((U*V : algebra S) : Operator (H := H)) ξ ≤
      sumPhase (U : Operator (H := H)) ξ + sumPhase (V : Operator (H := H)) ξ := by
  have hU' := (unitary_iff S U).mp hU
  have hV' := (unitary_iff S V).mp hV
  have hUV' := (unitary_iff S (U*V)).mp ((unitary _).mul_mem hU hV)
  let hVN := isStarNormal_of_mem_unitary hV'
  obtain ⟨B,hB,hBV,hvec⟩ := exists_phaseOperator_mem S V hV
  have htrace : (trace S ξ B).re = sumPhase (V : Operator (H := H)) ξ := by
    simp only [trace_apply, vectorSum_apply, Complex.re_sum, hvec, sumPhase]
  have hp (X : algebra S) : 0 ≤ (trace S ξ (star X * X)).re :=
    vectorSum_star_mul_nonneg ξ (X : Operator (H := H))
  have hs (X : algebra S) : trace S ξ (star X) = star (trace S ξ X) :=
    vectorSum_star ξ (X : Operator (H := H))
  have hbound (n : ℕ) := smoothTrace_mul_exp_le (trace S ξ) ht hp hs hU hB
    (norm_cutApproach_cutTime_lt_one n)
  simp only [hBV, htrace, smoothTrace_inclusion] at hbound
  exact le_of_tendsto_of_tendsto
    (tendsto_smoothTrace_vectorSum _ hUV' ξ)
    ((tendsto_smoothTrace_vectorSum _ hU' ξ).add tendsto_const_nhds)
    (Filter.Eventually.of_forall hbound)

end KervaireCentralizer

end

end OAI
end

-- OAI.GroupTheory.Kervaire.Rotations
section
-- Only scalar rotations in turns are needed for finite matrices.



namespace OAI.KervaireSpectral
noncomputable section

def scalarRotation (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

@[simp] theorem scalarRotation_zero : scalarRotation 0 = 1 := by simp [scalarRotation]

@[simp] theorem norm_scalarRotation (x : ℝ) : ‖scalarRotation x‖ = 1 := by
  simp [scalarRotation, Complex.norm_exp]

@[simp] theorem scalarRotation_add (x y : ℝ) :
    scalarRotation (x+y) = scalarRotation x * scalarRotation y := by
  simp only [scalarRotation, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem star_scalarRotation (x : ℝ) : star (scalarRotation x) = scalarRotation (-x) := by
  unfold scalarRotation
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    mul_neg, neg_mul]

theorem scalarRotation_unitary (x : ℝ) : scalarRotation x ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  simp only [star_scalarRotation, ← scalarRotation_add, neg_add_cancel, add_neg_cancel,
    scalarRotation_zero, and_self]

end
end OAI.KervaireSpectral
end

-- OAI.GroupTheory.Kervaire.PhaseNaturality
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder

namespace KervaireSpectral

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The cut-sensitive phase has the expected scalar-measure pullback under
continuous functional calculus. This is proved from triangular approximants. -/
theorem vectorPhase_cfcHom (U : Operator H) [hN : IsStarNormal U]
    (f : C(spectrum ℂ U, ℂ)) (hf : cfcHom hN f ∈ unitary (Operator H)) (ξ : H) :
    let _ := isStarNormal_of_mem_unitary hf
    vectorPhase (cfcHom hN f) ξ = ∫ z, phase (f z) ∂vectorMeasure U ξ := by
  let V := cfcHom hN f
  let _ := isStarNormal_of_mem_unitary hf
  let f' : C(spectrum ℂ U, spectrum ℂ V) :=
    ⟨fun z => ⟨f z, by
      rw [show spectrum ℂ V = Set.range f from cfcHom_map_spectrum hN f]
      exact Set.mem_range_self z⟩,
      continuous_induced_rng.mpr f.continuous⟩
  have he (n : ℕ) :
      (∫ z, phaseApprox V hf n z ∂vectorMeasure V ξ) =
        ∫ z, phaseApprox V hf n (f' z) ∂vectorMeasure U ξ := by
    change _ = ∫ z, ((phaseApprox V hf n).comp f') z ∂vectorMeasure U ξ
    rw [integral_vectorMeasure, integral_vectorMeasure]
    have hh := cfcHom_comp hN f f' (fun _ => rfl) (complexify (phaseApprox V hf n))
    exact congrArg (fun T : Operator H => (inner ℂ ξ (T ξ)).re) hh.symm
  have ht : Tendsto
      (fun n => ∫ z, phaseApprox V hf n (f' z) ∂vectorMeasure U ξ)
      atTop (𝓝 (∫ z, phase (f z) ∂vectorMeasure U ξ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro n
      exact ((phaseApprox V hf n).continuous.comp f'.continuous).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (phaseApprox_nonneg V hf n (f' z))]
      exact phaseApprox_le_one V hf n (f' z)
    · exact Eventually.of_forall fun z => tendsto_phaseApprox V hf (f' z)
  exact tendsto_nhds_unique (tendsto_integral_phaseApprox V hf ξ)
    (by simpa only [he] using ht)

/-- Naturality for taking the inverse of a unitary. -/
theorem vectorPhase_star (U : Operator H) (hU : U ∈ unitary (Operator H)) (ξ : H) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary (Unitary.star_mem hU)
    vectorPhase (star U) ξ = ∫ z, phase (star (z : ℂ)) ∂vectorMeasure U ξ := by
  let hN := isStarNormal_of_mem_unitary hU
  let f : C(spectrum ℂ U, ℂ) := star ((ContinuousMap.id ℂ).restrict (spectrum ℂ U))
  have hf : cfcHom hN f = star U := by
    dsimp [f]
    rw [map_star, cfcHom_id]
  have hu : cfcHom hN f ∈ unitary (Operator H) := hf ▸ Unitary.star_mem hU
  simpa only [hf, f, ContinuousMap.star_apply, ContinuousMap.restrict_apply,
    ContinuousMap.id_apply] using vectorPhase_cfcHom U f hu ξ

/-- Naturality for positive powers, needed for the boundary-cycle calculation. -/
theorem vectorPhase_pow (U : Operator H) (hU : U ∈ unitary (Operator H)) (n : ℕ) (ξ : H) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary (pow_mem hU n)
    vectorPhase (U^n) ξ = ∫ z, phase ((z : ℂ)^n) ∂vectorMeasure U ξ := by
  let hN := isStarNormal_of_mem_unitary hU
  let f : C(spectrum ℂ U, ℂ) := ((ContinuousMap.id ℂ).restrict (spectrum ℂ U))^n
  have hf : cfcHom hN f = U^n := by
    dsimp [f]
    rw [map_pow, cfcHom_id]
  have hu : cfcHom hN f ∈ unitary (Operator H) := hf ▸ pow_mem hU n
  simpa only [hf, f, ContinuousMap.pow_apply, ContinuousMap.restrict_apply,
    ContinuousMap.id_apply] using vectorPhase_cfcHom U f hu ξ

end

-- The scalar rotation lemmas have been moved to Rotations.lean.

theorem phase_rotation {z : ℂ} (hz : ‖z‖ = 1) (x : ℝ) :
    phase (scalarRotation x * z) = Int.fract (x + phase z) := by
  conv_lhs => rw [← exp_phase hz]
  change phase (scalarRotation x * scalarRotation (phase z)) = _
  rw [← scalarRotation_add]
  exact phase_exp_normalized _

theorem phase_star {z : ℂ} (hz : ‖z‖ = 1) : phase (star z) = Int.fract (-phase z) := by
  conv_lhs => rw [← exp_phase hz]
  change phase (star (scalarRotation (phase z))) = _
  rw [star_scalarRotation]
  exact phase_exp_normalized _

theorem phase_add_star_le_one {z : ℂ} (hz : ‖z‖ = 1) :
    phase z + phase (star z) ≤ 1 := by
  rw [phase_star hz]
  simpa only [Int.fract_eq_self.mpr ⟨phase_nonneg z, phase_lt_one z⟩, add_neg_cancel, Int.fract_zero, zero_add] using
    Int.fract_add_fract_le (phase z) (-phase z)

/-- The exact one-sided convergence used at the exceptional boundary circle. -/
theorem tendsto_phase_rotation {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : Tendsto a l (𝓝 0)) (ha0 : ∀ᶠ i in l, 0 ≤ a i)
    {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun i => phase (scalarRotation (a i) * z)) l (𝓝 (phase z)) := by
  have ht : Tendsto (fun i => a i + phase z) l (𝓝 (phase z)) := by
    simpa only [zero_add] using ha.add_const (phase z)
  have he : (fun i => phase (scalarRotation (a i) * z)) =ᶠ[l]
      (fun i => a i + phase z) := by
    filter_upwards [ha0, ht.eventually (gt_mem_nhds (phase_lt_one z))] with i hi hi'
    rw [phase_rotation hz, Int.fract_eq_self.mpr ⟨add_nonneg hi (phase_nonneg z), hi'⟩]
  exact ht.congr' he.symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The scalar-rotation formula for the exact spectral measure. -/
theorem vectorPhase_rotation (U : Operator H) (hU : U ∈ unitary (Operator H))
    (x : ℝ) (ξ : H) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary (Unitary.smul_mem ⟨scalarRotation x,
      scalarRotation_unitary x⟩ hU)
    vectorPhase (scalarRotation x • U) ξ =
      ∫ z, phase (scalarRotation x * (z : ℂ)) ∂vectorMeasure U ξ := by
  let hN := isStarNormal_of_mem_unitary hU
  let f : C(spectrum ℂ U, ℂ) := scalarRotation x •
    (ContinuousMap.id ℂ).restrict (spectrum ℂ U)
  have hf : cfcHom hN f = scalarRotation x • U := by
    dsimp [f]
    rw [map_smul, cfcHom_id]
  have hu : cfcHom hN f ∈ unitary (Operator H) := by
    rw [hf]
    exact Unitary.smul_mem ⟨scalarRotation x, scalarRotation_unitary x⟩ hU
  simpa only [hf, f, ContinuousMap.smul_apply, ContinuousMap.restrict_apply,
    ContinuousMap.id_apply, smul_eq_mul] using vectorPhase_cfcHom U f hu ξ

/-- Bounded convergence at the phase cut from the nonnegative-shift side. -/
theorem tendsto_vectorPhase_rotation (U : Operator H) (hU : U ∈ unitary (Operator H))
    (ξ : H) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha0 : ∀ n, 0 ≤ a n) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := fun n => isStarNormal_of_mem_unitary (Unitary.smul_mem
      ⟨scalarRotation (a n), scalarRotation_unitary (a n)⟩ hU)
    Tendsto (fun n => vectorPhase (scalarRotation (a n) • U) ξ) atTop (𝓝 (vectorPhase U ξ)) := by
  let _ := isStarNormal_of_mem_unitary hU
  simp_rw [vectorPhase_rotation U hU]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact (measurable_phase.comp ((continuous_const.mul continuous_subtype_val).measurable)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (phase_nonneg _)]
    exact (phase_lt_one _).le
  · filter_upwards [] with z
    exact tendsto_phase_rotation ha (Eventually.of_forall ha0)
      (CStarRing.norm_of_mem_unitary (spectrum_subset_unitary_of_mem_unitary hU z.property))

end KervaireSpectral

end

end OAI
end

-- OAI.GroupTheory.Kervaire.PhaseGrids
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder

namespace KervaireSpectral

section

/-- The unnormalized sum of the grid points `j/d`. -/
theorem sum_fin_val_real (d : ℕ) :
    (∑ j : Fin d, (j.val : ℝ)) = (d : ℝ) * ((d : ℝ)-1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- The exact fractional-part grid identity, including values on the cut. -/
theorem sum_fract_grid (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : 0 ≤ x ∧ x < 1) :
    (∑ j : Fin d, Int.fract (x + (j.val : ℝ) / d)) =
      ((d : ℝ)-1)/2 + Int.fract ((d : ℝ)*x) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdx : 0 ≤ (d : ℝ)*x := mul_nonneg hdR.le hx.1
  let q : Fin d := ⟨⌊(d : ℝ)*x⌋₊, by
    apply (Nat.floor_lt hdx).mpr
    nlinarith⟩
  let r : ℝ := Int.fract ((d : ℝ)*x)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hqr : (q.val : ℝ) + r = (d : ℝ)*x := by
    dsimp [q,r]
    rw [natCast_floor_eq_intCast_floor hdx, Int.floor_add_fract]
  have hgrid (j : Fin d) :
      Int.fract (x+(j.val : ℝ)/d) = (r + ((q+j).val : ℝ)) / d := by
    let a : ℕ := (q.val+j.val)/d
    apply Int.fract_eq_iff.mpr
    refine ⟨div_nonneg (add_nonneg hr0 (Nat.cast_nonneg _)) hdR.le, ?_,
      (a : ℤ), ?_⟩
    · apply (div_lt_one hdR).mpr
      have hval : ((q+j).val : ℝ) + 1 ≤ d := by
        exact_mod_cast Nat.succ_le_of_lt (q+j).isLt
      linarith
    · change x + (j.val : ℝ) / d - (r + ((q+j).val : ℝ)) / d = (a : ℝ)
      have hm : (q+j).val + d * a = q.val+j.val :=
        Nat.mod_add_div _ _
      have hmR : ((q+j).val : ℝ) + (d : ℝ)*(a : ℝ) =
          (q.val : ℝ) + j.val := by exact_mod_cast hm
      apply (mul_right_inj' hdR.ne').mp
      field_simp
      nlinarith
  simp_rw [hgrid]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have he : (∑ j : Fin d, ((q+j).val : ℝ)) = ∑ j : Fin d, (j.val : ℝ) :=
    Equiv.sum_comp (Equiv.addLeft q) (fun j : Fin d => (j.val : ℝ))
  rw [he, sum_fin_val_real]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [r]
  field_simp
  ring

@[simp] theorem scalarRotation_nat_mul (x : ℝ) (d : ℕ) :
    scalarRotation ((d : ℝ)*x) = scalarRotation x ^ d := by
  unfold scalarRotation
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_pow {z : ℂ} (hz : ‖z‖ = 1) (d : ℕ) :
    phase (z^d) = Int.fract ((d : ℝ)*phase z) := by
  conv_lhs => rw [← exp_phase hz]
  change phase (scalarRotation (phase z) ^ d) = _
  rw [← scalarRotation_nat_mul]
  exact phase_exp_normalized _

/-- The exact root-of-unity phase identity on the circle. -/
theorem sum_phase_grid {z : ℂ} (hz : ‖z‖ = 1) (d : ℕ) (hd : 0 < d) :
    (∑ j : Fin d, phase (scalarRotation ((j.val : ℝ)/d)*z)) =
      ((d : ℝ)-1)/2 + phase (z^d) := by
  simp_rw [phase_rotation hz, add_comm ((_:ℝ)/d) (phase z)]
  rw [sum_fract_grid d hd (phase z) ⟨phase_nonneg z, phase_lt_one z⟩, phase_pow hz]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Integrate the root-of-unity identity against a scalar spectral measure. -/
theorem sum_vectorPhase_grid (U : Operator H) (hU : U ∈ unitary (Operator H))
    (d : ℕ) (hd : 0 < d) (ξ : H) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary (pow_mem hU d)
    let _ := fun j : Fin d => isStarNormal_of_mem_unitary
      (Unitary.smul_mem ⟨scalarRotation ((j.val : ℝ)/d), scalarRotation_unitary _⟩ hU)
    (∑ j : Fin d, vectorPhase (scalarRotation ((j.val : ℝ)/d) • U) ξ) =
      ((d : ℝ)-1)/2 * ‖ξ‖^2 + vectorPhase (U^d) ξ := by
  let _ := isStarNormal_of_mem_unitary hU
  let _ := isStarNormal_of_mem_unitary (pow_mem hU d)
  change (∑ j : Fin d, vectorPhase (scalarRotation ((j.val : ℝ)/d) • U) ξ) = _
  simp_rw [vectorPhase_rotation U hU]
  have hi (j : Fin d) : Integrable
      (fun z : spectrum ℂ U => phase (scalarRotation ((j.val : ℝ)/d) * z))
      (vectorMeasure U ξ) := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_phase.comp ((continuous_const.mul continuous_subtype_val).measurable)).aestronglyMeasurable
    filter_upwards [] with z
    change |phase _| ≤ 1
    rw [abs_of_nonneg (phase_nonneg _)]
    exact (phase_lt_one _).le
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  have hp : Integrable (fun z : spectrum ℂ U => phase ((z : ℂ)^d)) (vectorMeasure U ξ) := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_phase.comp (continuous_subtype_val.pow d).measurable).aestronglyMeasurable
    filter_upwards [] with z
    change |phase _| ≤ 1
    rw [abs_of_nonneg (phase_nonneg _)]
    exact (phase_lt_one _).le
  have he (z : spectrum ℂ U) := sum_phase_grid (CStarRing.norm_of_mem_unitary
    (spectrum_subset_unitary_of_mem_unitary hU z.property)) d hd
  simp_rw [he]
  rw [integral_add (integrable_const _) hp, vectorPhase_pow U hU]
  congr 1
  have hm : (∫ _z : spectrum ℂ U, (1 : ℝ) ∂vectorMeasure U ξ) = ‖ξ‖^2 := by
    rw [integral_one_vectorMeasure, vectorCLM_apply]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) ξ
  rw [← hm, ← integral_const_mul]
  simp only [mul_one]

end

open KervaireTraceCalculus KervaireScalarPhase
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Positive integral moments, including mass, determine the cut-sensitive phase.
This avoids assuming any Borel functional calculus naturality theorem. -/
theorem sumPhase_eq_of_moments
    (U : Operator H) (V : Operator K)
    (hU : U ∈ unitary (Operator H)) (hV : V ∈ unitary (Operator K))
    (ξ : ι → H) (η : κ → K)
    (hm : ∀ n : ℕ, vectorSum ξ (U ^ n) = vectorSum η (V ^ n)) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary hV
    sumPhase U ξ = sumPhase V η := by
  let _ := isStarNormal_of_mem_unitary hU
  let _ := isStarNormal_of_mem_unitary hV
  have hs (a : ℂ) : smoothTrace (vectorSum ξ) a U = smoothTrace (vectorSum η) a V := by
    have hmass := hm 0
    simp only [pow_zero] at hmass
    unfold smoothTrace traceLog
    rw [hmass]
    simp_rw [hm]
  exact tendsto_nhds_unique (tendsto_smoothTrace_vectorSum U hU ξ)
    (by simpa only [hs] using tendsto_smoothTrace_vectorSum V hV η)

end KervaireSpectral

end

end OAI
end

-- OAI.GroupTheory.Kervaire.RegularOperators
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate

namespace KervaireRegular

variable {α β γ : Type*}

/-- Permuting the coordinates of a square-summable family preserves membership,
without requiring a countable set of coordinates. -/
theorem mem_l2_reindex (e : α ≃ β) (f : ℓ²(α, ℂ)) :
    Memℓp (fun j => f (e.symm j)) 2 := by
  apply memℓp_gen
  exact (e.symm.summable_iff).2 ((lp.memℓp f).summable (by norm_num))

/-- Coordinate permutation before adding the isometric structure. -/
def reindexLinear (e : α ≃ β) : ℓ²(α, ℂ) ≃ₗ[ℂ] ℓ²(β, ℂ) where
  toFun f := ⟨fun j => f (e.symm j), mem_l2_reindex e f⟩
  invFun f := ⟨fun i => f (e i), mem_l2_reindex e.symm f⟩
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  map_add' f g := rfl
  map_smul' c f := rfl

@[simp] theorem reindexLinear_apply (e : α ≃ β) (f : ℓ²(α, ℂ)) (j : β) :
    reindexLinear e f j = f (e.symm j) := rfl

/-- The unitary permutation representation on `ℓ²`, for arbitrary index types. -/
def reindex (e : α ≃ β) : ℓ²(α, ℂ) ≃ₗᵢ[ℂ] ℓ²(β, ℂ) :=
  (reindexLinear e).isometryOfInner (by
    intro f g
    simp only [lp.inner_eq_tsum, reindexLinear_apply]
    exact e.symm.tsum_eq (fun i => inner ℂ (f i) (g i)))

@[simp] theorem reindex_apply (e : α ≃ β) (f : ℓ²(α, ℂ)) (j : β) :
    reindex e f j = f (e.symm j) := rfl

@[simp] theorem reindex_symm (e : α ≃ β) : (reindex e).symm = reindex e.symm := by
  ext f j
  rfl

@[simp] theorem reindex_trans (e : α ≃ β) (d : β ≃ γ) :
    (reindex e).trans (reindex d) = reindex (e.trans d) := by
  ext f j
  rfl

/-- The standard delta vector used for the finite trace. -/
def delta (i : α) : ℓ²(α, ℂ) := by classical exact lp.single 2 i 1

@[simp] theorem reindex_delta (e : α ≃ β) (i : α) :
    reindex e (delta i) = delta (e i) := by
  classical
  ext j
  simp [reindex_apply, delta, Pi.single_apply, Equiv.symm_apply_eq]

@[simp] theorem inner_delta_left (i : α) (f : ℓ²(α, ℂ)) :
    inner ℂ (delta i) f = f i := by
  classical
  simpa [delta] using lp.inner_single_left (𝕜 := ℂ) i (1 : ℂ) f

@[simp] theorem inner_delta_right (i : α) (f : ℓ²(α, ℂ)) :
    inner ℂ f (delta i) = star (f i) := by
  classical
  simpa [delta] using lp.inner_single_right (𝕜 := ℂ) i (1 : ℂ) f

variable {A : Type*} [Group A]

/-- `L(a) δ_x = δ_(ax)` including infinite and uncountable groups. -/
def left (a : A) : ℓ²(A, ℂ) ≃ₗᵢ[ℂ] ℓ²(A, ℂ) := reindex (Equiv.mulLeft a)

def right (a : A) : ℓ²(A, ℂ) ≃ₗᵢ[ℂ] ℓ²(A, ℂ) := reindex (Equiv.mulRight a⁻¹)

@[simp] theorem left_apply (a : A) (f : ℓ²(A, ℂ)) (x : A) :
    left a f x = f (a⁻¹ * x) := rfl

@[simp] theorem right_apply (a : A) (f : ℓ²(A, ℂ)) (x : A) :
    right a f x = f (x * a) := by simp [right]

@[simp] theorem left_delta (a x : A) : left a (delta x) = delta (a * x) :=
  reindex_delta (Equiv.mulLeft a) x

@[simp] theorem right_delta (a x : A) : right a (delta x) = delta (x * a⁻¹) :=
  reindex_delta (Equiv.mulRight a⁻¹) x

@[simp] theorem left_mul (a b : A) (f : ℓ²(A, ℂ)) :
    left (a * b) f = left a (left b f) := by ext x; simp [mul_assoc]

@[simp] theorem right_mul (a b : A) (f : ℓ²(A, ℂ)) :
    right (a * b) f = right a (right b f) := by ext x; simp [mul_assoc]

/-- The commuting left and right regular actions. -/
theorem left_right (a b : A) (f : ℓ²(A, ℂ)) :
    left a (right b f) = right b (left a f) := by ext x; simp [mul_assoc]

abbrev Operator (A : Type*) := ℓ²(A, ℂ) →L[ℂ] ℓ²(A, ℂ)

instance operator_real_smulCommClass : SMulCommClass ℝ (Operator A) (Operator A) :=
  Algebra.to_smulCommClass (R := ℝ) (A := Operator A)

instance operator_real_isScalarTower : IsScalarTower ℝ (Operator A) (Operator A) :=
  IsScalarTower.right (R := ℝ) (A := Operator A)

/-- The commutant of the right regular representation. -/
def InCommutant (T : Operator A) : Prop :=
  ∀ a : A, Commute T (right a : Operator A)

@[simp] theorem right_star (a : A) :
    star (right a : Operator A) = (right a⁻¹ : Operator A) := by
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  ext f x
  simp [right, reindex_symm, reindex_apply]

@[simp] theorem right_one (f : ℓ²(A, ℂ)) : right (1 : A) f = f := by
  ext x
  simp

/-- Translation equivariance determines every matrix coefficient from one column. -/
theorem apply_delta_eq_right {T : Operator A} (hT : InCommutant T) (y : A) :
    T (delta y) = right y⁻¹ (T (delta 1)) := by
  have h := DFunLike.congr_fun (hT y⁻¹).eq (delta 1)
  simpa using h

theorem matrix_coefficient {T : Operator A} (hT : InCommutant T) (x y : A) :
    T (delta y) x = T (delta 1) (x * y⁻¹) := by
  rw [apply_delta_eq_right hT, right_apply]

/-- The (unnormalized for one copy) vector trace. -/
def trace : Operator A →L[ℂ] ℂ :=
  (innerSL ℂ (delta 1)).comp (ContinuousLinearMap.apply ℂ (ℓ²(A, ℂ)) (delta 1))

@[simp] theorem trace_apply (T : Operator A) :
    trace T = inner ℂ (delta 1) (T (delta 1)) := rfl

@[simp] theorem trace_eq_coefficient (T : Operator A) : trace T = T (delta 1) 1 := by
  simp

@[simp] theorem trace_one : trace (1 : Operator A) = 1 := by
  classical
  simp [delta]

/-- The reflected coefficient identity needed to evaluate a product trace. -/
theorem star_coefficient {T : Operator A} (hT : InCommutant T) (x : A) :
    star (star T (delta 1) x) = T (delta 1) x⁻¹ := by
  calc
    star (star T (delta 1) x) = inner ℂ (star T (delta 1)) (delta x) :=
      (inner_delta_right _ _).symm
    _ = inner ℂ (delta 1) (T (delta x)) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = T (delta x) 1 := inner_delta_left _ _
    _ = T (delta 1) x⁻¹ := by simpa using matrix_coefficient hT 1 x

theorem trace_mul_eq_tsum {S T : Operator A} (hS : InCommutant S) :
    trace (S * T) = ∑' x : A, S (delta 1) x⁻¹ * T (delta 1) x := by
  rw [trace_apply]
  change inner ℂ (delta 1) (S (T (delta 1))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  rw [RCLike.inner_apply, ← ContinuousLinearMap.star_eq_adjoint, mul_comm]
  exact congrArg (fun z : ℂ => z * T (delta 1) x) (star_coefficient hS x)

/-- Cyclicity uses a bijection of the entire index set; countability is unnecessary. -/
theorem trace_mul_comm {S T : Operator A} (hS : InCommutant S) (hT : InCommutant T) :
    trace (S * T) = trace (T * S) := by
  rw [trace_mul_eq_tsum hS, trace_mul_eq_tsum hT]
  calc
    (∑' x : A, S (delta 1) x⁻¹ * T (delta 1) x) =
        ∑' x : A, S (delta 1) x * T (delta 1) x⁻¹ := by
      simpa using (Equiv.inv A).tsum_eq
        (fun x : A => S (delta 1) x * T (delta 1) x⁻¹)
    _ = _ := tsum_congr fun _ => mul_comm _ _

/-- The vector at the identity is separating for the right regular commutant. -/
theorem eq_zero_of_delta_one {T : Operator A} (hT : InCommutant T)
    (h : T (delta 1) = 0) : T = 0 := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  intro c
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    zero_apply]
  have hi : T (delta i) = 0 := by
    rw [apply_delta_eq_right hT, h, map_zero]
  have hc : lp.single 2 i c = c • delta i := by
    simp [delta, ← lp.single_smul]
  rw [hc, map_smul, hi, smul_zero]

/-- Faithfulness in positive-square form, the part needed for positive operators. -/
theorem trace_star_mul_self_eq_zero_iff {T : Operator A} (hT : InCommutant T) :
    trace (star T * T) = 0 ↔ T = 0 := by
  constructor
  · intro h
    apply eq_zero_of_delta_one hT
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [trace_apply] at h
    change inner ℂ (delta 1) (star T (T (delta 1))) = 0 at h
    rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h
  · rintro rfl
    simp

local instance : ContinuousFunctionalCalculus ℝ (Operator A) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := Operator A)

/-- The commutant is closed under the nonnegative continuous square root. -/
theorem InCommutant.sqrt {T : Operator A} (hT : InCommutant T) :
    InCommutant (CFC.sqrt T) := by
  intro a
  exact (hT a).cfcₙ_nnreal NNReal.sqrt

/-- Positivity of the vector functional. -/
theorem trace_nonneg {T : Operator A} (hT : 0 ≤ T) : 0 ≤ (trace T).re :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hT).re_inner_nonneg_right _

/-- Faithfulness for every nonnegative operator in the commutant. -/
theorem trace_eq_zero_iff_of_nonneg {T : Operator A} (hT : InCommutant T)
    (hpos : 0 ≤ T) : trace T = 0 ↔ T = 0 := by
  have hs : star (CFC.sqrt T) = CFC.sqrt T :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq
  constructor
  · intro ht
    have hz : trace (star (CFC.sqrt T) * CFC.sqrt T) = 0 := by
      rwa [hs, CFC.sqrt_mul_sqrt_self T hpos]
    have hz' := (trace_star_mul_self_eq_zero_iff hT.sqrt).mp hz
    exact (CFC.sqrt_eq_zero_iff T hpos).mp hz'
  · rintro rfl
    simp

end KervaireRegular

end

end OAI
end

-- OAI.GroupTheory.Kervaire.MatrixTrace
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate

namespace KervaireMatrix

section
open KervaireRegular
variable {D A : Type*} [Group A]
abbrev Space (D A : Type*) := ℓ²(D × A, ℂ)
abbrev Operator (D A : Type*) := Space D A →L[ℂ] Space D A

/-- Diagonal right translations on the finite multiple of the regular Hilbert space. -/
def right (a : A) : Space D A ≃ₗᵢ[ℂ] Space D A :=
  reindex (Equiv.prodCongr (Equiv.refl D) (Equiv.mulRight a⁻¹))

@[simp] theorem right_apply (a : A) (f : Space D A) (j : D) (x : A) :
    right a f (j,x) = f (j,x*a) := by simp [right]

@[simp] theorem right_delta (a x : A) (j : D) :
    right a (delta (j,x)) = delta (j,x*a⁻¹) := by simp [right]

@[simp] theorem right_star (a : A) :
    star (right (D := D) a : Operator D A) = (right (D := D) a⁻¹ : Operator D A) := by
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  ext f ⟨j,x⟩
  simp [right, reindex_symm, reindex_apply]

/-- The finite matrix group von Neumann algebra, before bundling. -/
def InCommutant (T : Operator D A) : Prop := ∀ a : A, Commute T (right (D := D) a : Operator D A)

/-- Matrix equivariance with no countability restriction. -/
theorem matrix_coefficient {T : Operator D A} (hT : InCommutant T)
    (i j : D) (x y : A) : T (delta (j,y)) (i,x) = T (delta (j,1)) (i,x*y⁻¹) := by
  have he : T (delta (j,y)) = right y⁻¹ (T (delta (j,1))) := by
    have h := DFunLike.congr_fun (hT y⁻¹).eq (delta (j,1))
    simpa using h
  rw [he, right_apply]

/-- The reflected matrix coefficient identity for adjoints. -/
theorem star_coefficient {T : Operator D A} (hT : InCommutant T)
    (i j : D) (x : A) :
    star (star T (delta (i,1)) (j,x)) = T (delta (j,1)) (i,x⁻¹) := by
  calc
    star (star T (delta (i,1)) (j,x)) =
        inner ℂ (star T (delta (i,1))) (delta (j,x)) :=
      (inner_delta_right _ _).symm
    _ = inner ℂ (delta (i,1)) (T (delta (j,x))) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = T (delta (j,x)) (i,1) := inner_delta_left _ _
    _ = T (delta (j,1)) (i,x⁻¹) := by simpa using matrix_coefficient hT i j 1 x

variable [Fintype D]

def trace : Operator D A →L[ℂ] ℂ :=
  ∑ i : D, (innerSL ℂ (delta (i,(1 : A)))).comp
    (ContinuousLinearMap.apply ℂ (Space D A) (delta (i,1)))

@[simp] theorem trace_apply (T : Operator D A) :
    trace T = ∑ i : D, inner ℂ (delta (i,1)) (T (delta (i,1))) := by simp [trace]

@[simp] theorem trace_eq_coefficient (T : Operator D A) :
    trace T = ∑ i : D, T (delta (i,1)) (i,1) := by simp

@[simp] theorem trace_one : trace (1 : Operator D A) = Fintype.card D := by
  classical
  simp [delta]

omit [Fintype D] in
/-- All double series below are absolutely summable, even for an uncountable group. -/
theorem summable_product_coefficients {S T : Operator D A} (hS : InCommutant S) (i : D) :
    Summable (fun p : D × A => S (delta (p.1,1)) (i,p.2⁻¹) * T (delta (i,1)) p) := by
  have h := lp.summable_inner (𝕜 := ℂ) (star S (delta (i,1))) (T (delta (i,1)))
  apply h.congr
  rintro ⟨j,x⟩
  rw [RCLike.inner_apply, mul_comm]
  change star (star S (delta (i,1)) (j,x)) * _ = _
  rw [star_coefficient hS]

/-- Trace multiplication expressed by regular matrix coefficients. -/
theorem trace_mul_eq_sum_tsum {S T : Operator D A} (hS : InCommutant S) :
    trace (S*T) = ∑ i : D, ∑ j : D, ∑' x : A,
      S (delta (j,1)) (i,x⁻¹) * T (delta (i,1)) (j,x) := by
  rw [trace_apply]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℂ (delta (i,1)) (S (T (delta (i,1)))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum]
  simp only [← ContinuousLinearMap.star_eq_adjoint]
  have he : (∑' p : D × A, inner ℂ (star S (delta (i,1)) p) (T (delta (i,1)) p)) =
      ∑' p : D × A, S (delta (p.1,1)) (i,p.2⁻¹) * T (delta (i,1)) p := by
    apply tsum_congr
    rintro ⟨j,x⟩
    rw [RCLike.inner_apply, mul_comm]
    change star (star S (delta (i,1)) (j,x)) * _ = _
    rw [star_coefficient hS]
  rw [he, (summable_product_coefficients hS i).tsum_prod, tsum_fintype]

/-- Full cyclicity of the finite matrix regular trace. -/
theorem trace_mul_comm {S T : Operator D A} (hS : InCommutant S) (hT : InCommutant T) :
    trace (S*T) = trace (T*S) := by
  rw [trace_mul_eq_sum_tsum hS, trace_mul_eq_sum_tsum hT, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑' x : A, S (delta (i,1)) (j,x⁻¹) * T (delta (j,1)) (i,x)) =
        ∑' x : A, S (delta (i,1)) (j,x) * T (delta (j,1)) (i,x⁻¹) := by
      simpa using (Equiv.inv A).tsum_eq
        (fun x : A => S (delta (i,1)) (j,x) * T (delta (j,1)) (i,x⁻¹))
    _ = _ := tsum_congr fun _ => mul_comm _ _

end

section
open KervaireRegular
variable {D A : Type*} [Fintype D] [Group A]

omit [Fintype D] in
/-- The complete finite frame is separating for the right regular commutant. -/
theorem eq_zero_of_frame {T : Operator D A} (hT : InCommutant T)
    (h : ∀ i : D, T (delta (i,1)) = 0) : T = 0 := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  rintro ⟨j,x⟩
  apply ContinuousLinearMap.ext
  intro c
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, zero_apply]
  have hi : T (delta (j,x)) = 0 := by
    ext ⟨i,y⟩
    rw [matrix_coefficient hT, h]
    rfl
  have hc : lp.single 2 (j,x) c = c • delta (j,x) := by
    ext p
    simp [delta, Pi.single_apply]
  rw [hc, map_smul, hi, smul_zero]

/-- The real trace of a positive square is the sum of squared column norms. -/
theorem re_trace_star_mul_self (T : Operator D A) :
    (trace (star T*T)).re = ∑ i : D, ‖T (delta (i,1))‖^2 := by
  rw [trace_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (inner ℂ (delta (i,1)) (star T (T (delta (i,1))))).re = _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change RCLike.re (inner ℂ (T (delta (i,1))) (T (delta (i,1)))) = _
  exact inner_self_eq_norm_sq _

/-- Faithfulness of the real matrix trace, in positive-square form. -/
theorem re_trace_star_mul_self_eq_zero_iff {T : Operator D A} (hT : InCommutant T) :
    (trace (star T*T)).re = 0 ↔ T = 0 := by
  rw [re_trace_star_mul_self]
  constructor
  · intro h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖T (delta (i,1))‖)).mp h
    apply eq_zero_of_frame hT
    intro i
    apply norm_eq_zero.mp
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (hi i (Finset.mem_univ i))
  · rintro rfl
    simp

local instance : ContinuousFunctionalCalculus ℝ (Operator D A) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := Operator D A)

omit [Fintype D] in
/-- Square roots preserve the matrix commutant. -/
theorem InCommutant.sqrt {T : Operator D A} (hT : InCommutant T) :
    InCommutant (CFC.sqrt T) := fun a => (hT a).cfcₙ_nnreal NNReal.sqrt

theorem re_trace_eq_zero_iff_of_nonneg {T : Operator D A} (hT : InCommutant T)
    (hpos : 0 ≤ T) : (trace T).re = 0 ↔ T = 0 := by
  have hs : star (CFC.sqrt T) = CFC.sqrt T :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq
  constructor
  · intro ht
    have hz : (trace (star (CFC.sqrt T)*CFC.sqrt T)).re = 0 := by
      rwa [hs, CFC.sqrt_mul_sqrt_self T hpos]
    have hz' := (re_trace_star_mul_self_eq_zero_iff hT.sqrt).mp hz
    exact (CFC.sqrt_eq_zero_iff T hpos).mp hz'
  · rintro rfl
    simp

end

section
open KervaireRegular KervaireSpectral
variable {D A : Type*} [Group A]

/-- The closed algebra `M_D(M_A)` represented on the arbitrary-group Hilbert space. -/
def algebra : StarSubalgebra ℂ (Operator D A) :=
  KervaireCentralizer.algebra (Set.range (fun a : A => (right (D := D) a : Operator D A)))

theorem mem_algebra (T : Operator D A) : T ∈ algebra ↔ InCommutant T := by
  rw [algebra, KervaireCentralizer.algebra, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h a
    exact ((h (right (D := D) a) ⟨a,rfl⟩).1).symm
  · intro h R hR
    obtain ⟨a,rfl⟩ := hR
    rw [right_star]
    exact ⟨(h a).symm, (h a⁻¹).symm⟩

variable [Fintype D]

/-- The vector family agrees exactly with the unnormalized matrix trace. -/
theorem trace_eq_vectorSum : (trace : Operator D A →L[ℂ] ℂ) =
    vectorSum (fun i : D => (delta (i,(1 : A)))) := rfl

/-- The regular Hilbert space is nonzero whenever the finite index set is inhabited. -/
instance [Nonempty D] : Nontrivial (Space D A) := by
  classical
  let i : D := Classical.choice inferInstance
  refine ⟨⟨delta (i,(1 : A)), 0, ?_⟩⟩
  intro h
  have hh := congrArg (fun f : Space D A => f (i,1)) h
  simp [delta] at hh

def phase (U : Operator D A) [IsStarNormal U] : ℝ :=
  sumPhase U (fun i : D => delta (i,(1 : A)))

/-- Subadditivity for the full arbitrary-group matrix algebra, with no approximation hypothesis. -/
theorem phase_mul_le [Nonempty D] (U V : algebra (D := D) (A := A))
    (hU : U ∈ unitary (algebra (D := D) (A := A)))
    (hV : V ∈ unitary (algebra (D := D) (A := A))) :
    let _ := isStarNormal_of_mem_unitary ((KervaireCentralizer.unitary_iff _ U).mp hU)
    let _ := isStarNormal_of_mem_unitary ((KervaireCentralizer.unitary_iff _ V).mp hV)
    let _ := isStarNormal_of_mem_unitary ((KervaireCentralizer.unitary_iff _ (U*V)).mp
      ((unitary _).mul_mem hU hV))
    phase ((U*V : algebra (D := D) (A := A)) : Operator D A) ≤
      phase (U : Operator D A) + phase (V : Operator D A) := by
  apply KervaireCentralizer.phase_subadditive _ _ _ U V hU hV
  intro X Y
  change vectorSum _ ((X : Operator D A)*(Y : Operator D A)) =
    vectorSum _ ((Y : Operator D A)*(X : Operator D A))
  rw [← trace_eq_vectorSum]
  exact trace_mul_comm ((mem_algebra _).mp X.property) ((mem_algebra _).mp Y.property)

/-- Phase is nonnegative. -/
theorem phase_nonneg (U : Operator D A) (hU : U ∈ unitary (Operator D A)) :
    let _ := isStarNormal_of_mem_unitary hU
    0 ≤ phase U := by
  let _ := isStarNormal_of_mem_unitary hU
  obtain ⟨B,hB,_,_,_,hvec,_⟩ := exists_phaseOperator U hU
  apply Finset.sum_nonneg
  intro i _
  rw [← hvec]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hB).re_inner_nonneg_right _

/-- The scalar identity has zero phase, including the precise cut convention. -/
theorem phase_one [Nonempty D] : phase (1 : Operator D A) = 0 := by
  unfold phase sumPhase vectorPhase
  apply Finset.sum_eq_zero
  intro i _
  have hf : (fun z : spectrum ℂ (1 : Operator D A) => KervaireSpectral.phase z) = 0 := by
    funext z
    have hz : (z : ℂ) = 1 := by simpa using z.property
    simp [hz]
  simp [hf]

/-- Vanishing of the phase detects the identity in the faithful regular algebra. -/
theorem phase_eq_zero_iff [Nonempty D] (U : algebra (D := D) (A := A))
    (hU : U ∈ unitary (algebra (D := D) (A := A))) :
    let _ := isStarNormal_of_mem_unitary ((KervaireCentralizer.unitary_iff _ U).mp hU)
    phase (U : Operator D A) = 0 ↔ U = 1 := by
  have hU' := (KervaireCentralizer.unitary_iff _ U).mp hU
  let _ := isStarNormal_of_mem_unitary hU'
  obtain ⟨B,hB,hBU,hvec⟩ := KervaireCentralizer.exists_phaseOperator_mem _ U hU
  have he : (trace (B : Operator D A)).re = phase (U : Operator D A) := by
    rw [trace_eq_vectorSum, vectorSum_apply, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => hvec (delta (i,1)))
  constructor
  · intro h
    have hz : (B : Operator D A) = 0 :=
      (re_trace_eq_zero_iff_of_nonneg ((mem_algebra _).mp B.property) hB).mp (he.trans h)
    have hz' : B = 0 := Subtype.ext hz
    rw [hz'] at hBU
    apply Subtype.ext
    have hh := congrArg Subtype.val hBU
    simpa [KervaireTraceCalculus.phaseVelocity] using hh.symm
  · rintro rfl
    exact phase_one

end

open KervaireRegular KervaireSpectral
variable {D A : Type*} [Fintype D] [Group A]

omit [Fintype D] in
theorem InCommutant.mul {S T : Operator D A} (hS : InCommutant S) (hT : InCommutant T) :
    InCommutant (S*T) := fun a => (hS a).mul_left (hT a)

omit [Fintype D] in
theorem InCommutant.pow {S : Operator D A} (hS : InCommutant S) (n : ℕ) :
    InCommutant (S^n) := fun a => (hS a).pow_left n

omit [Fintype D] in
theorem InCommutant.star {S : Operator D A} (hS : InCommutant S) :
    InCommutant (star S) :=
  (mem_algebra _).mp (star_mem ((mem_algebra S).mpr hS))

omit [Fintype D] [Group A] in
/-- Telescope powers without a finite-dimensional restriction on the Hilbert space. -/
theorem conjugate_pow (U Q : Operator D A) (hQ : Q ∈ unitary (Operator D A)) (n : ℕ) :
    (Q*U*star Q)^n = Q*U^n*star Q := by
  induction n with
  | zero => simpa using (Unitary.mem_iff.mp hQ).2.symm
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc (Q * U^n * star Q) * (Q * U * star Q) =
        Q * U^n * (star Q * Q) * U * star Q := by noncomm_ring
         _ = Q * (U^n * U) * star Q := by rw [(Unitary.mem_iff.mp hQ).1]; noncomm_ring

/-- Conjugation invariance of the exact phase in the arbitrary-group regular algebra. -/
theorem phase_conjugate (U Q : Operator D A)
    (hU : U ∈ unitary (Operator D A)) (hQ : Q ∈ unitary (Operator D A))
    (hUc : InCommutant U) (hQc : InCommutant Q) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary (mul_mem (mul_mem hQ hU) (Unitary.star_mem hQ))
    KervaireMatrix.phase (Q*U*star Q) = KervaireMatrix.phase U := by
  apply sumPhase_eq_of_moments _ _
    (mul_mem (mul_mem hQ hU) (Unitary.star_mem hQ)) hU
    (fun i : D => delta (i,(1 : A))) (fun i : D => delta (i,(1 : A)))
  intro n
  rw [← trace_eq_vectorSum, conjugate_pow U Q hQ n,
    trace_mul_comm (hQc.mul (hUc.pow n)) hQc.star, ← mul_assoc,
    (Unitary.mem_iff.mp hQ).1, one_mul]

/-- Matrix trace of the root-grid phase identity, retaining the unnormalized dimension. -/
theorem phase_grid (U : Operator D A) (hU : U ∈ unitary (Operator D A))
    (d : ℕ) (hd : 0 < d) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary (pow_mem hU d)
    let _ := fun j : Fin d => isStarNormal_of_mem_unitary
      (Unitary.smul_mem ⟨scalarRotation ((j.val : ℝ)/d), scalarRotation_unitary _⟩ hU)
    (∑ j : Fin d, KervaireMatrix.phase (scalarRotation ((j.val : ℝ)/d) • U)) =
      (Fintype.card D : ℝ) * ((d : ℝ)-1)/2 + KervaireMatrix.phase (U^d) := by
  let _ := isStarNormal_of_mem_unitary hU
  let _ := isStarNormal_of_mem_unitary (pow_mem hU d)
  change (∑ j : Fin d, ∑ i : D,
    vectorPhase (scalarRotation ((j.val : ℝ)/d) • U) (delta (i,(1 : A)))) = _
  rw [Finset.sum_comm]
  simp_rw [sum_vectorPhase_grid U hU d hd]
  rw [Finset.sum_add_distrib]
  congr 1
  have hn (i : D) : ‖delta (i,(1 : A))‖ = 1 := by
    simp [delta, lp.norm_single]
  simp_rw [hn]
  simp
  ring

end KervaireMatrix

end

end OAI
end

-- OAI.GroupTheory.Kervaire.MatrixShifts
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate

namespace KervaireMatrix

section
open KervaireRegular
open scoped Classical
variable {D A : Type*}

/-- Projection to a scalar coordinate, on the actual product-index regular Hilbert space. -/
def coordinateProjection (i : D) : Operator D A := by
  classical
  let L : Space D A →ₗ[ℂ] Space D A := {
    toFun := fun f => ⟨fun p => if p.1 = i then f p else 0,
      (lp.memℓp f).mono' (by intro p; split_ifs <;> simp)⟩
    map_add' := by
      intro f g
      ext p
      change (if p.1 = i then f p + g p else 0) =
        (if p.1 = i then f p else 0) + (if p.1 = i then g p else 0)
      split_ifs <;> simp
    map_smul' := by intro c f; ext p; by_cases h : p.1 = i <;> simp [h] }
  exact L.mkContinuous 1 (fun f => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (fun p => by
      change ‖ite (p.1 = i) (f p) 0‖ ≤ _
      split_ifs <;> simp))

@[simp] theorem coordinateProjection_apply (i d : D) (f : Space D A) (a : A) :
    coordinateProjection i f (d,a) = if d = i then f (d,a) else 0 := by
  classical
  rfl

/-- The scalar matrix unit, continuously acting on all (possibly uncountable) group coordinates. -/
def matrixUnit (i j : D) : Operator D A := by
  classical
  exact (coordinateProjection i).comp
    (reindex (Equiv.prodCongr (Equiv.swap i j) (Equiv.refl A))).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem matrixUnit_apply (i j d : D) (f : Space D A) (a : A) :
    matrixUnit i j f (d,a) = if d = i then f (j,a) else 0 := by
  classical
  simp only [matrixUnit, ContinuousLinearMap.comp_apply, coordinateProjection_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    reindex_apply, Equiv.prodCongr_symm, Equiv.symm_swap, Equiv.refl_symm,
    Equiv.prodCongr_apply]
  split_ifs with h
  · subst d; simp
  · rfl

/-- Equality of operators on the standard orthonormal basis. -/
theorem ext_delta {T U : Operator D A}
    (h : ∀ p : D × A, T (delta p) = U (delta p)) : T = U := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ENNReal) ≠ ⊤)
  intro p
  apply ContinuousLinearMap.ext
  intro c
  have hc : lp.single (E := fun _ : D × A => ℂ) 2 p c = c • delta p := by
    ext q
    simp [delta, Pi.single_apply]
  change T (lp.single 2 p c) = U (lp.single 2 p c)
  rw [hc, map_smul, map_smul, h]

/-- Matrix coefficients suffice to establish an adjoint identity. -/
theorem star_eq_of_coefficients {T U : Operator D A}
    (h : ∀ p q : D × A, star (T (delta p) q) = U (delta q) p) : star T = U := by
  apply ext_delta
  intro q
  ext p
  calc
    (star T) (delta q) p = inner ℂ (delta p) ((star T) (delta q)) :=
      (inner_delta_left _ _).symm
    _ = inner ℂ (T (delta p)) (delta q) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = star (T (delta p) q) := inner_delta_right _ _
    _ = U (delta q) p := h p q

@[simp] theorem matrixUnit_star (i j : D) : star (matrixUnit (A := A) i j) = matrixUnit j i := by
  classical
  apply star_eq_of_coefficients
  rintro ⟨d,a⟩ ⟨e,b⟩
  simp only [matrixUnit_apply]
  by_cases he : e = i <;> by_cases hd : d = j
  · subst e; subst d
    simp [delta, Pi.single_apply, eq_comm]
  · simp [he,hd,delta,Prod.mk.injEq,Ne.symm hd]
  · simp [he,hd,delta,Prod.mk.injEq,Ne.symm he]
  · simp [he,hd]

variable [Fintype D]

/-- Scalar matrices embedded without any finite/countable assumption on the group. -/
def scalarTensor (M : Matrix D D ℂ) : Operator D A :=
  ∑ i, ∑ j, M i j • matrixUnit i j

@[simp] theorem scalarTensor_apply (M : Matrix D D ℂ) (f : Space D A) (d : D) (a : A) :
    scalarTensor M f (d,a) = ∑ j, M d j * f (j,a) := by
  classical
  change (∑ i, ∑ j, M i j • matrixUnit (A := A) i j) f (d,a) = _
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp [Finset.sum_ite_irrel]

@[simp] theorem scalarTensor_one : scalarTensor (1 : Matrix D D ℂ) = (1 : Operator D A) := by
  classical
  ext f ⟨d,a⟩
  simp [Matrix.one_apply]

@[simp] theorem scalarTensor_mul (M N : Matrix D D ℂ) :
    scalarTensor (A := A) (M*N) = scalarTensor M * scalarTensor N := by
  ext f ⟨d,a⟩
  simp only [scalarTensor_apply, mul_apply_eq_comp, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

@[simp] theorem scalarTensor_star (M : Matrix D D ℂ) :
    star (scalarTensor (A := A) M) = scalarTensor (star M) := by
  classical
  apply star_eq_of_coefficients
  rintro ⟨sourceIndex,sourceElement⟩ ⟨targetIndex,targetElement⟩
  by_cases heq : sourceElement = targetElement
  · subst targetElement
    simp [delta, Pi.single_apply, Prod.mk.injEq]
  · simp [delta, Prod.mk.injEq, heq, Ne.symm heq]

variable [Group A]

/-- Scalar matrices lie in exactly the commutant required by the phase theorem. -/
theorem scalarTensor_mem_commutant (M : Matrix D D ℂ) :
    InCommutant (scalarTensor (A := A) M) := by
  intro a
  change scalarTensor M * (right (D := D) a).toContinuousLinearEquiv.toContinuousLinearMap = _
  ext f ⟨d,x⟩
  simp [mul_apply_eq_comp]

/-- The scalar trace on tensoring with the regular identity is unnormalized matrix trace. -/
@[simp] theorem trace_scalarTensor (M : Matrix D D ℂ) :
    trace (scalarTensor (A := A) M) = Matrix.trace M := by
  classical
  simp only [trace_apply, inner_delta_left, scalarTensor_apply, Matrix.trace]
  simp [delta, Pi.single_apply, Prod.mk.injEq]

omit [Group A] in
/-- Unitary scalar matrices remain unitary in the full regular operator algebra. -/
theorem scalarTensor_mem_unitary {M : Matrix D D ℂ} (hM : M ∈ Matrix.unitaryGroup D ℂ) :
    scalarTensor (A := A) M ∈ unitary (Operator D A) := by
  rw [Unitary.mem_iff] at hM ⊢
  constructor
  · rw [scalarTensor_star, ← scalarTensor_mul, hM.1, scalarTensor_one]
  · rw [scalarTensor_star, ← scalarTensor_mul, hM.2, scalarTensor_one]

end

open KervaireRegular
open scoped Classical
variable {D A : Type*} [Group A]

/-- The coordinate permutation underlying a group-labelled shift.  Labels act
on the left so that the operator commutes with every right translation. -/
def labelledPermutation (σ : Equiv.Perm D) (a : D → A) : Equiv.Perm (D × A) where
  toFun p := (σ p.1, a p.1 * p.2)
  invFun p := (σ.symm p.1, (a (σ.symm p.1))⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- A corner-labelled permutation on the actual arbitrary-group Hilbert space. -/
def labelledShift (σ : Equiv.Perm D) (a : D → A) : Operator D A :=
  (reindex (labelledPermutation σ a)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem labelledShift_apply (σ : Equiv.Perm D) (a : D → A)
    (f : Space D A) (d : D) (x : A) :
    labelledShift σ a f (d,x) = f (σ.symm d, (a (σ.symm d))⁻¹ * x) := rfl

@[simp] theorem labelledShift_delta (σ : Equiv.Perm D) (a : D → A) (d : D) (x : A) :
    labelledShift σ a (delta (d,x)) = delta (σ d,a d*x) :=
  reindex_delta _ _

/-- This representation is unitary without dimensional or cardinality assumptions. -/
theorem labelledShift_unitary (σ : Equiv.Perm D) (a : D → A) :
    labelledShift σ a ∈ unitary (Operator D A) := by
  rw [Unitary.mem_iff]
  have hs : star (labelledShift σ a) =
      (reindex (labelledPermutation σ a)).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    exact LinearIsometryEquiv.adjoint_eq_symm _
  rw [hs]
  constructor <;> ext f p <;> simp [labelledShift, mul_apply_eq_comp]

/-- The commutant contains every group-labelled shift. -/
theorem labelledShift_mem_commutant (σ : Equiv.Perm D) (a : D → A) :
    InCommutant (labelledShift σ a) := by
  intro x
  change labelledShift σ a * (right (D := D) x : Operator D A) = _
  ext f ⟨d,y⟩
  simp [mul_apply_eq_comp, mul_assoc]

@[simp] theorem labelledShift_one :
    labelledShift (Equiv.refl D) (fun _ => (1 : A)) = 1 := by
  ext f ⟨d,x⟩
  simp

theorem labelledShift_mul (σ τ : Equiv.Perm D) (a b : D → A) :
    labelledShift σ a * labelledShift τ b =
      labelledShift (σ*τ) (fun d => a (τ d)*b d) := by
  apply ext_delta
  rintro ⟨d,x⟩
  simp [mul_apply_eq_comp, mul_assoc]

variable [Fintype D]

/-- A scalar diagonal on the finite coordinate set. -/
def scalarDiagonal (u : D → ℂ) : Operator D A :=
  scalarTensor (Matrix.diagonal u)

omit [Group A] in
@[simp] theorem scalarDiagonal_apply (u : D → ℂ) (f : Space D A) (d : D) (x : A) :
    scalarDiagonal u f (d,x) = u d * f (d,x) := by
  classical
  simp [scalarDiagonal, Matrix.diagonal]

omit [Group A] in
@[simp] theorem scalarDiagonal_delta (u : D → ℂ) (d : D) (x : A) :
    scalarDiagonal u (delta (d,x)) = u d • delta (d,x) := by
  classical
  ext ⟨e,y⟩
  by_cases h : (e,y) = (d,x)
  · cases h
    simp [delta]
  · simp [delta, Ne.symm h]

omit [Group A] in
@[simp] theorem scalarDiagonal_one : scalarDiagonal (A := A) (fun _ : D => 1) = 1 := by
  ext f ⟨d,x⟩
  simp

omit [Group A] in
@[simp] theorem scalarDiagonal_mul (u v : D → ℂ) :
    scalarDiagonal (A := A) u * scalarDiagonal v = scalarDiagonal (u*v) := by
  ext f ⟨d,x⟩
  simp [mul_apply_eq_comp, mul_assoc]

omit [Group A] in
@[simp] theorem scalarDiagonal_star (u : D → ℂ) :
    star (scalarDiagonal (A := A) u) = scalarDiagonal (star u) := by
  dsimp [scalarDiagonal]
  rw [scalarTensor_star]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [Matrix.star_apply, Matrix.diagonal, h, Ne.symm h]

omit [Group A] in
theorem scalarDiagonal_unitary (u : D → ℂ) (hu : ∀ d, u d ∈ unitary ℂ) :
    scalarDiagonal (A := A) u ∈ unitary (Operator D A) := by
  rw [Unitary.mem_iff, scalarDiagonal_star, scalarDiagonal_mul, scalarDiagonal_mul]
  have h1 : star u * u = 1 := funext fun d => (Unitary.mem_iff.mp (hu d)).1
  have h2 : u * star u = 1 := funext fun d => (Unitary.mem_iff.mp (hu d)).2
  rw [h1,h2]
  exact ⟨scalarDiagonal_one,scalarDiagonal_one⟩

/-- This includes both shifts: `S` has coefficient labels,
while `Theta` has only scalar phase labels. -/
def weightedShift (σ : Equiv.Perm D) (u : D → ℂ) (a : D → A) : Operator D A :=
  labelledShift σ a * scalarDiagonal u

@[simp] theorem weightedShift_apply (σ : Equiv.Perm D) (u : D → ℂ) (a : D → A)
    (f : Space D A) (d : D) (x : A) :
    weightedShift σ u a f (d,x) =
      u (σ.symm d) * f (σ.symm d, (a (σ.symm d))⁻¹*x) := by
  simp [weightedShift, mul_apply_eq_comp]

@[simp] theorem weightedShift_delta (σ : Equiv.Perm D) (u : D → ℂ) (a : D → A)
    (d : D) (x : A) :
    weightedShift σ u a (delta (d,x)) = u d • delta (σ d,a d*x) := by
  simp [weightedShift,mul_apply_eq_comp]

theorem weightedShift_unitary (σ : Equiv.Perm D) (u : D → ℂ) (a : D → A)
    (hu : ∀ d, u d ∈ unitary ℂ) : weightedShift σ u a ∈ unitary (Operator D A) :=
  mul_mem (labelledShift_unitary σ a) (scalarDiagonal_unitary u hu)

theorem weightedShift_mem_commutant (σ : Equiv.Perm D) (u : D → ℂ) (a : D → A) :
    InCommutant (weightedShift σ u a) := by
  intro x
  exact (labelledShift_mem_commutant σ a x).mul_left
    (scalarTensor_mem_commutant (Matrix.diagonal u) x)

/-- Multiplication proves the exact order of coefficient inverses on every boundary step. -/
theorem weightedShift_mul (σ τ : Equiv.Perm D) (u v : D → ℂ) (a b : D → A) :
    weightedShift σ u a * weightedShift τ v b =
      weightedShift (σ*τ) (fun d => u (τ d)*v d) (fun d => a (τ d)*b d) := by
  apply ext_delta
  rintro ⟨d,x⟩
  simp [mul_apply_eq_comp, smul_smul, mul_assoc, mul_comm (v d)]

end KervaireMatrix
namespace KervaireSpectral
@[simp] theorem scalarRotation_nat (j : ℕ) : scalarRotation j = 1 := by
  unfold scalarRotation
  rw [show ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I =
    (j : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I j

theorem scalarRotation_grid_pow (j d : ℕ) (hd : 0 < d) :
    scalarRotation ((j : ℝ)/d)^d = 1 := by
  rw [← scalarRotation_nat_mul]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_div_cancel₀ _ hd', scalarRotation_nat]
end KervaireSpectral

end

end OAI
end

-- OAI.GroupTheory.Kervaire.WeightedCycles
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate

namespace KervaireMatrix
open KervaireRegular KervaireSpectral
variable {A : Type*} [Group A]

/-- The finite clock advances by a root of unity, including at the cut. -/
theorem clock_rotate {n : ℕ} (z : ℂ) (hz : z^(n+1) = 1) (i : Fin (n+1)) :
    z^((finRotate (n+1) i).val) = z * z^i.val := by
  by_cases hi : i = Fin.last n
  · subst i
    simp only [finRotate_last, Fin.val_zero, pow_zero, Fin.val_last]
    rw [← pow_succ']
    exact hz.symm
  · rw [coe_finRotate_of_ne_last hi, pow_succ']

/-- Rephasing a labelled weighted cycle implements scalar rotation exactly. -/
theorem clock_weightedShift (n : ℕ) (z : ℂ) (hz : z^(n+1) = 1)
    (u : Fin (n+1) → ℂ) (a : Fin (n+1) → A) :
    scalarDiagonal (A := A) (fun i : Fin (n+1) => z^i.val) *
        weightedShift (finRotate (n+1)) u a =
      z • (weightedShift (finRotate (n+1)) u a *
        scalarDiagonal (fun i : Fin (n+1) => z^i.val)) := by
  apply ext_delta
  rintro ⟨i,x⟩
  simp only [mul_apply_eq_comp, weightedShift_delta, map_smul,
    scalarDiagonal_delta, smul_apply, smul_smul]
  rw [clock_rotate z hz i]
  congr 1
  ring

/-- Spectral phase of a finite weighted cycle is invariant under every clock rotation. -/
theorem phase_weightedShift_root (n : ℕ) (z : ℂ) (hz : z^(n+1) = 1)
    (hzu : z ∈ unitary ℂ) (u : Fin (n+1) → ℂ) (a : Fin (n+1) → A)
    (hu : ∀ i, u i ∈ unitary ℂ) :
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (finRotate (n+1)) u a hu)
    let _ := isStarNormal_of_mem_unitary
      (Unitary.smul_mem ⟨z,hzu⟩ (weightedShift_unitary (finRotate (n+1)) u a hu))
    KervaireMatrix.phase (z • weightedShift (finRotate (n+1)) u a) =
      KervaireMatrix.phase (weightedShift (finRotate (n+1)) u a) := by
  classical
  let : DecidableEq (Fin (n+1)) := Classical.decEq _
  let T := weightedShift (finRotate (n+1)) u a
  let Q := scalarDiagonal (A := A) (fun i : Fin (n+1) => z^i.val)
  have hT : T ∈ unitary (Operator (Fin (n+1)) A) := weightedShift_unitary (finRotate (n+1)) u a hu
  have hQ : Q ∈ unitary (Operator (Fin (n+1)) A) :=
    scalarDiagonal_unitary _ (fun i => pow_mem hzu i.val)
  have hc : Q*T*star Q = z • T := by
    rw [show Q*T = z • (T*Q) from clock_weightedShift n z hz u a,
      smul_mul_assoc, mul_assoc, (Unitary.mem_iff.mp hQ).2, mul_one]
  let _ := isStarNormal_of_mem_unitary hT
  let _ := isStarNormal_of_mem_unitary (Unitary.smul_mem ⟨z,hzu⟩ hT)
  simpa only [hc] using phase_conjugate T Q hT hQ
    (weightedShift_mem_commutant _ u a)
    (by simpa only [Q, scalarDiagonal] using
      scalarTensor_mem_commutant (A := A) (Matrix.diagonal (fun i : Fin (n+1) => z^i.val)))

/-- The exact first half of the boundary-cycle phase computation. -/
theorem phase_weightedShift_grid (n : ℕ) (u : Fin (n+1) → ℂ)
    (a : Fin (n+1) → A) (hu : ∀ i, u i ∈ unitary ℂ) :
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (finRotate (n+1)) u a hu)
    let _ := isStarNormal_of_mem_unitary (pow_mem (weightedShift_unitary (finRotate (n+1)) u a hu) (n+1))
    (n+1 : ℝ) * KervaireMatrix.phase (weightedShift (finRotate (n+1)) u a) =
      (n+1 : ℝ) * (n : ℝ)/2 +
        KervaireMatrix.phase ((weightedShift (finRotate (n+1)) u a)^(n+1)) := by
  let T := weightedShift (finRotate (n+1)) u a
  have hT := weightedShift_unitary (finRotate (n+1)) u a hu
  let _ := isStarNormal_of_mem_unitary hT
  let _ := isStarNormal_of_mem_unitary (pow_mem hT (n+1))
  have h := phase_grid T hT (n+1) (Nat.succ_pos n)
  have he (j : Fin (n+1)) :
      KervaireMatrix.phase (scalarRotation ((j.val : ℝ)/↑(n+1 : ℕ)) • T) =
        KervaireMatrix.phase T :=
    phase_weightedShift_root n _ (scalarRotation_grid_pow j.val (n+1) (Nat.succ_pos n))
      (scalarRotation_unitary _) u a hu
  simp_rw [he] at h
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h

end KervaireMatrix
namespace KervaireSpectral
open KervaireTraceCalculus
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem vectorPhase_eq_of_moments (U : Operator H) (V : Operator K)
    (hU : U ∈ unitary (Operator H)) (hV : V ∈ unitary (Operator K))
    (ξ : H) (η : K)
    (hm : ∀ n : ℕ, inner ℂ ξ ((U^n) ξ) = inner ℂ η ((V^n) η)) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary hV
    vectorPhase U ξ = vectorPhase V η := by
  simpa only [sumPhase, vectorSum_apply, Fintype.sum_unique] using
    sumPhase_eq_of_moments U V hU hV (fun _ : Unit => ξ) (fun _ : Unit => η)
      (fun n => by simpa only [vectorSum_apply, Fintype.sum_unique, vectorCLM_apply] using hm n)
end KervaireSpectral

namespace KervaireRegular
open KervaireSpectral
open scoped Classical
variable {A : Type*} [Group A]

def leftOperator (a : A) : Operator A := (left a).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem leftOperator_delta (a x : A) :
    leftOperator a (delta x) = delta (a*x) := left_delta a x

@[simp] theorem leftOperator_one : leftOperator (1 : A) = 1 := by
  ext f x
  simp [leftOperator]

theorem leftOperator_mul (a b : A) : leftOperator (a*b) = leftOperator a * leftOperator b := by
  ext f x
  simp [leftOperator, mul_apply_eq_comp]

@[simp] theorem leftOperator_pow (a : A) (n : ℕ) : leftOperator (a^n) = leftOperator a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, leftOperator_mul, ih, pow_succ]

theorem leftOperator_unitary (a : A) : leftOperator a ∈ unitary (Operator A) := by
  rw [Unitary.mem_iff]
  have hs : star (leftOperator a) = leftOperator a⁻¹ := by
    change ContinuousLinearMap.adjoint (left a).toContinuousLinearEquiv.toContinuousLinearMap = _
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    ext f x
    simp [leftOperator, left, reindex_symm, reindex_apply]
  rw [hs, ← leftOperator_mul, ← leftOperator_mul]
  simp

/-- Exact scalar-rotated fractional phase of a group element. -/
def groupPhase (z : ℂ) (hz : z ∈ unitary ℂ) (a : A) : ℝ :=
  let _ := isStarNormal_of_mem_unitary (Unitary.smul_mem ⟨z,hz⟩ (leftOperator_unitary a))
  vectorPhase (z • leftOperator a) (delta 1)

/-- Scalar moments really are the coefficients of the left-regular circuit word. -/
theorem moment_group_weight (z : ℂ) (a : A) (n : ℕ) :
    inner ℂ (delta (1 : A)) (((z • leftOperator a)^n) (delta 1)) =
      if a^n = 1 then z^n else 0 := by
  classical
  rw [smul_pow, ← leftOperator_pow]
  simp only [smul_apply, leftOperator_delta, mul_one, inner_smul_right, inner_delta_left]
  simp [delta, Pi.single_apply, eq_comm]

/-- Changing the starting point of a labelled circuit preserves its exact phase. -/
theorem groupPhase_conjugate (z : ℂ) (hz : z ∈ unitary ℂ) (a b : A) :
    groupPhase z hz (b*a*b⁻¹) = groupPhase z hz a := by
  apply vectorPhase_eq_of_moments _ _
    (Unitary.smul_mem ⟨z,hz⟩ (leftOperator_unitary _))
    (Unitary.smul_mem ⟨z,hz⟩ (leftOperator_unitary _)) (delta 1) (delta 1)
  intro n
  change inner ℂ (delta 1) (((z • leftOperator (b*a*b⁻¹))^n) (delta 1)) =
    inner ℂ (delta 1) (((z • leftOperator a)^n) (delta 1))
  rw [moment_group_weight, moment_group_weight, conj_pow]
  congr 1
  apply propext
  constructor
  · intro h
    have hh := congrArg (fun x => b⁻¹*x*b) h
    simpa [mul_assoc] using hh
  · intro h
    simp [h]
end KervaireRegular

namespace KervaireMatrix
open KervaireRegular KervaireSpectral
variable {D A : Type*} [Fintype D] [Group A]

theorem weightedDiagonal_pow_delta (u : D → ℂ) (a : D → A)
    (n : ℕ) (i : D) (x : A) :
    (weightedShift (Equiv.refl D) u a ^ n) (delta (i,x)) =
      u i ^ n • delta (i,a i ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, weightedShift_delta]
    simp only [Equiv.refl_apply, smul_smul, pow_succ', mul_assoc]
    congr 1
    ring

/-- The phase of the diagonal circuit power is the sum of the literal regular phases. -/
theorem phase_weightedDiagonal (u : D → ℂ) (a : D → A)
    (hu : ∀ i, u i ∈ unitary ℂ) :
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (Equiv.refl D) u a hu)
    phase (weightedShift (Equiv.refl D) u a) = ∑ i, groupPhase (u i) (hu i) (a i) := by
  let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (Equiv.refl D) u a hu)
  apply Finset.sum_congr rfl
  intro i _
  apply vectorPhase_eq_of_moments _ _
    (weightedShift_unitary (Equiv.refl D) u a hu)
    (Unitary.smul_mem ⟨u i,hu i⟩ (leftOperator_unitary (a i)))
    (delta (i,(1 : A))) (delta 1)
  intro n
  classical
  change inner ℂ (delta (i,1)) ((weightedShift (Equiv.refl D) u a ^ n) (delta (i,1))) =
    inner ℂ (delta 1) (((u i • leftOperator (a i)) ^ n) (delta 1))
  rw [weightedDiagonal_pow_delta, moment_group_weight]
  simp only [mul_one, inner_smul_right, inner_delta_left]
  simp [delta, Pi.single_apply, eq_comm]

end KervaireMatrix
namespace KervaireCycle
open Fin.NatCast
variable {D B : Type*} [Monoid B]

/-- Circuit weights in their actual operator multiplication order. -/
def orbitWeight (σ : Equiv.Perm D) (b : D → B) : ℕ → D → B
  | 0, _ => 1
  | n+1, i => b ((σ^n) i) * orbitWeight σ b n i

@[simp] theorem orbitWeight_zero (σ : Equiv.Perm D) (b : D → B) (i : D) :
    orbitWeight σ b 0 i = 1 := rfl
@[simp] theorem orbitWeight_succ (σ : Equiv.Perm D) (b : D → B) (n : ℕ) (i : D) :
    orbitWeight σ b (n+1) i = b ((σ^n) i) * orbitWeight σ b n i := rfl

/-- Cutting an oriented circuit respects the noncommutative order of labels. -/
theorem orbitWeight_add (σ : Equiv.Perm D) (b : D → B) (n m : ℕ) (i : D) :
    orbitWeight σ b (n+m) i =
      orbitWeight σ b n ((σ^m) i) * orbitWeight σ b m i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, orbitWeight_succ, ih, orbitWeight_succ, pow_add]
    simp only [Equiv.Perm.mul_apply, mul_assoc]

/-- A circuit with trivial permutation has conjugate weights at successive points. -/
theorem orbitWeight_cycle (σ : Equiv.Perm D) (b : D → B) (n : ℕ)
    (hn : σ^n = 1) (i : D) :
    orbitWeight σ b n (σ i) * b i = b i * orbitWeight σ b n i := by
  have h := orbitWeight_add σ b n 1 i
  simpa [orbitWeight_succ, hn] using h.symm

/-- The rotate permutation is addition modulo its size. -/
theorem rotate_pow_apply (d : ℕ) [NeZero d] (n : ℕ) (i : Fin d) :
    ((finRotate d)^n) i = i + (↑n : Fin d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, ih]
    simp [Nat.cast_add, add_assoc]

@[simp] theorem rotate_pow_self (d : ℕ) [NeZero d] : (finRotate d)^d = 1 := by
  ext i
  rw [rotate_pow_apply]
  simp

end KervaireCycle

namespace KervaireMatrix
open KervaireRegular KervaireCycle
variable {D A : Type*} [Fintype D] [Group A]

/-- Exact powers of the scalar/group-labelled shift. -/
theorem weightedShift_pow (σ : Equiv.Perm D) (u : D → ℂ) (a : D → A) (n : ℕ) :
    weightedShift σ u a ^ n = weightedShift (σ^n)
      (orbitWeight σ u n) (orbitWeight σ a n) := by
  induction n with
  | zero =>
    change 1 = labelledShift (Equiv.refl D) (fun _ => 1) * scalarDiagonal (fun _ => 1)
    rw [labelledShift_one, scalarDiagonal_one, mul_one]
  | succ n ih => rw [pow_succ', ih, weightedShift_mul, pow_succ']; rfl

/-- After one complete circuit the operator is diagonal, with the original circuit weights. -/
theorem weightedShift_cycle_pow (d : ℕ) [NeZero d] (u : Fin d → ℂ) (a : Fin d → A) :
    weightedShift (finRotate d) u a ^ d = weightedShift (Equiv.refl (Fin d))
      (orbitWeight (finRotate d) u d) (orbitWeight (finRotate d) a d) := by
  rw [weightedShift_pow, rotate_pow_self]
  rfl

end KervaireMatrix
namespace KervaireCycle
variable {D B : Type*} [Monoid B]

/-- All full and partial circuit products remain in any submonoid containing the labels. -/
theorem orbitWeight_mem (H : Submonoid B) (σ : Equiv.Perm D) (b : D → B)
    (hb : ∀ i, b i ∈ H) (n : ℕ) (i : D) : orbitWeight σ b n i ∈ H := by
  induction n with
  | zero => exact H.one_mem
  | succ n ih => exact H.mul_mem (hb _) ih

/-- Starting a full circuit after a partial traversal conjugates its weight. -/
theorem orbitWeight_start (σ : Equiv.Perm D) (b : D → B) (d j : ℕ)
    (hd : σ^d = 1) (i : D) :
    orbitWeight σ b d ((σ^j) i) * orbitWeight σ b j i =
      orbitWeight σ b j i * orbitWeight σ b d i := by
  rw [← orbitWeight_add, Nat.add_comm d j, orbitWeight_add, hd]
  rfl

end KervaireCycle

namespace KervaireMatrix
open KervaireRegular KervaireSpectral KervaireCycle
open Fin.NatCast
variable {A : Type*} [Group A]

/-- The scalar circuit weight is independent of its starting point, literally. -/
theorem scalar_orbitWeight_constant (d : ℕ) [NeZero d] (u : Fin d → ℂ)
    (hu : ∀ i, u i ∈ unitary ℂ) (i : Fin d) :
    orbitWeight (finRotate d) u d i = orbitWeight (finRotate d) u d 0 := by
  have h := orbitWeight_start (finRotate d) u d i.val (rotate_pow_self d) 0
  rw [rotate_pow_apply] at h
  simp only [zero_add, Fin.cast_val_eq_self] at h
  have hne : orbitWeight (finRotate d) u i.val 0 ≠ 0 :=
    (Unitary.isUnit_coe (U := ⟨_, orbitWeight_mem (unitary ℂ) _ u hu _ _⟩)).ne_zero
  apply mul_right_cancel₀ hne
  simpa only [mul_comm (orbitWeight (finRotate d) u i.val 0)] using h

/-- The group circuit weight is conjugated in the exact operator order. -/
theorem group_orbitWeight_conjugate (d : ℕ) [NeZero d] (a : Fin d → A) (i : Fin d) :
    orbitWeight (finRotate d) a d i =
      orbitWeight (finRotate d) a i.val 0 * orbitWeight (finRotate d) a d 0 *
        (orbitWeight (finRotate d) a i.val 0)⁻¹ := by
  have h := orbitWeight_start (finRotate d) a d i.val (rotate_pow_self d) 0
  rw [rotate_pow_apply] at h
  simp only [zero_add, Fin.cast_val_eq_self] at h
  exact (eq_mul_inv_iff_mul_eq).mpr h

/-- The diagonal full-circuit power has identical scalar regular phases on every slot. -/
theorem groupPhase_orbitWeight_constant (d : ℕ) [NeZero d] (u : Fin d → ℂ)
    (a : Fin d → A) (hu : ∀ i, u i ∈ unitary ℂ) (i : Fin d) :
    groupPhase (orbitWeight (finRotate d) u d i)
        (orbitWeight_mem (unitary ℂ) _ u hu _ _) (orbitWeight (finRotate d) a d i) =
      groupPhase (orbitWeight (finRotate d) u d 0)
        (orbitWeight_mem (unitary ℂ) _ u hu _ _) (orbitWeight (finRotate d) a d 0) := by
  simp only [scalar_orbitWeight_constant d u hu i, group_orbitWeight_conjugate d a i]
  exact groupPhase_conjugate _ _ _ _

/-- The literal weighted boundary-cycle formula, including the phase cut at 1.
No cyclic-word hypothesis, approximation, or finite-group restriction is used. -/
theorem phase_weightedCycle (n : ℕ) (u : Fin (n+1) → ℂ)
    (a : Fin (n+1) → A) (hu : ∀ i, u i ∈ unitary ℂ) :
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (finRotate (n+1)) u a hu)
    phase (weightedShift (finRotate (n+1)) u a) = (n : ℝ)/2 +
      groupPhase (orbitWeight (finRotate (n+1)) u (n+1) 0)
        (orbitWeight_mem (unitary ℂ) _ u hu _ _) (orbitWeight (finRotate (n+1)) a (n+1) 0) := by
  let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (finRotate (n+1)) u a hu)
  let _ := isStarNormal_of_mem_unitary (pow_mem (weightedShift_unitary (finRotate (n+1)) u a hu) (n+1))
  have h := phase_weightedShift_grid n u a hu
  have hp := phase_weightedDiagonal (orbitWeight (finRotate (n+1)) u (n+1))
    (orbitWeight (finRotate (n+1)) a (n+1))
    (orbitWeight_mem (unitary ℂ) _ u hu (n+1))
  simp_rw [groupPhase_orbitWeight_constant (n+1) u a hu] at hp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hp
  have hpow : phase (weightedShift (finRotate (n+1)) u a ^ (n+1)) =
      (n+1 : ℝ) * groupPhase (orbitWeight (finRotate (n+1)) u (n+1) 0)
        (orbitWeight_mem (unitary ℂ) _ u hu _ _) (orbitWeight (finRotate (n+1)) a (n+1) 0) := by
    simpa only [weightedShift_cycle_pow] using hp
  dsimp only at h ⊢
  rw [hpow] at h
  have hn : (0 : ℝ) < n+1 := by positivity
  nlinarith
end KervaireMatrix

end

end OAI
end

-- OAI.GroupTheory.Kervaire.PhaseFaithfulness
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate

namespace KervaireRegular
open KervaireSpectral
open scoped ComplexOrder
variable {A : Type*} [Group A]

@[simp] theorem star_leftOperator (a : A) : star (leftOperator a) = leftOperator a⁻¹ := by
  change ContinuousLinearMap.adjoint (left a).toContinuousLinearEquiv.toContinuousLinearMap = _
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  ext f x
  simp [leftOperator, left, reindex_symm, reindex_apply]

theorem leftOperator_mem (a : A) : InCommutant (leftOperator a) := by
  intro b
  apply ContinuousLinearMap.ext
  intro f
  exact left_right a b f

/-- The endpoint `τ(phase(L(a)))=0 → a=1`, on the full arbitrary group.
The positive trace faithfulness is proved above, not assumed. -/
theorem groupPhase_eq_zero_iff (a : A) : groupPhase 1 (one_mem _) a = 0 ↔ a = 1 := by
  let _ : Nontrivial ℓ²(A, ℂ) := by
    classical
    refine ⟨⟨delta (1 : A), 0, ?_⟩⟩
    intro h
    have hh := congrArg (fun f : ℓ²(A, ℂ) => f 1) h
    simp [delta] at hh
  let _ := isStarNormal_of_mem_unitary (leftOperator_unitary a)
  have hp : groupPhase 1 (one_mem _) a = vectorPhase (leftOperator a) (delta 1) := by
    simp only [groupPhase, one_smul]
  obtain ⟨B,hB,_,_,hexp,hvec,hcomm⟩ := exists_phaseOperator (leftOperator a) (leftOperator_unitary a)
  have hBm : InCommutant B := by
    intro b
    apply hcomm _ (leftOperator_mem a b)
    rw [star_leftOperator]
    exact leftOperator_mem a⁻¹ b
  constructor
  · intro hz
    have hre : (trace B).re = 0 := by rw [trace_apply, hvec, ← hp, hz]
    have him : (trace B).im = 0 := by
      exact (Complex.nonneg_iff.mp (((ContinuousLinearMap.nonneg_iff_isPositive _).mp hB).inner_nonneg_right _)).2.symm
    have hzB : B = 0 := (trace_eq_zero_iff_of_nonneg hBm hB).mp (Complex.ext hre him)
    rw [hzB, smul_zero, NormedSpace.exp_zero] at hexp
    have he : delta (1 : A) = delta a := by
      simpa only [one_apply_eq_self, leftOperator_delta, mul_one] using
        congrArg (fun T : Operator A => T (delta 1)) hexp
    have hv := congrArg (fun f : ℓ²(A, ℂ) => f a) he
    classical
    by_contra ha
    simp [delta, ha] at hv
  · intro ha
    subst a
    simp only [groupPhase, vectorPhase]
    apply MeasureTheory.integral_eq_zero_of_ae
    filter_upwards [] with z
    have hspec : (z : ℂ) ∈ spectrum ℂ (1 : Operator A) := by
      simpa only [one_smul, leftOperator_one] using z.property
    have hz : (z : ℂ) = 1 := by
      simpa only [spectrum.one_eq, Set.mem_singleton_iff] using hspec
    simp [hz]

/-- The nonnegative cut convention gives precisely the right-hand continuity
used at the distinguished boundary. -/
theorem tendsto_groupPhase_rotation (a : A) {x : ℕ → ℝ}
    (hx : Filter.Tendsto x Filter.atTop (nhds 0)) (hx0 : ∀ n, 0 ≤ x n) :
    Filter.Tendsto (fun n => groupPhase (scalarRotation (x n)) (scalarRotation_unitary _) a)
      Filter.atTop (nhds (groupPhase 1 (one_mem _) a)) := by
  simpa only [groupPhase, one_smul] using
    tendsto_vectorPhase_rotation (leftOperator a) (leftOperator_unitary a) (delta 1) hx hx0
end KervaireRegular

namespace KervaireSpectral
open KervaireTraceCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Fixed vectors carry zero phase, including the atom at the phase cut. -/
theorem vectorPhase_eq_zero_of_fixed (U : Operator H) (hU : U ∈ unitary (Operator H))
    (ξ : H) (hξ : U ξ = ξ) :
    let _ := isStarNormal_of_mem_unitary hU
    vectorPhase U ξ = 0 := by
  let _ := isStarNormal_of_mem_unitary hU
  have hh : ∫ z, distanceSq U z ∂vectorMeasure U ξ = 0 := by
    simp [integral_distanceSq, hξ]
  have hi : Integrable (distanceSq U) (vectorMeasure U ξ) :=
    (distanceSq U).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : (fun z => distanceSq U z) =ᵐ[vectorMeasure U ξ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => Complex.normSq_nonneg _) hi).mp hh
  have hp : (fun z : spectrum ℂ U => phase z) =ᵐ[vectorMeasure U ξ] 0 := by
    filter_upwards [hd] with z hz
    have hz' : (z : ℂ) = 1 := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz)
    simp [hz']
  exact (integral_congr_ae hp).trans (integral_zero _ _)

/-- An inverse pair contributes at most one unit of phase per unit vector. -/
theorem vectorPhase_add_star_le (U : Operator H) (hU : U ∈ unitary (Operator H)) (ξ : H) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary (Unitary.star_mem hU)
    vectorPhase U ξ + vectorPhase (star U) ξ ≤ ‖ξ‖^2 := by
  let _ := isStarNormal_of_mem_unitary hU
  let _ := isStarNormal_of_mem_unitary (Unitary.star_mem hU)
  have hi : Integrable (fun z : spectrum ℂ U => phase (star (z : ℂ))) (vectorMeasure U ξ) := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_phase.comp (continuous_subtype_val.star.measurable)).aestronglyMeasurable
    filter_upwards [] with z
    change |phase (star (z : ℂ))| ≤ 1
    rw [abs_of_nonneg (phase_nonneg _)]
    exact (phase_lt_one _).le
  change vectorPhase U ξ + vectorPhase (star U) ξ ≤ ‖ξ‖^2
  rw [vectorPhase_star U hU, vectorPhase, ← integral_add (integrable_phase U ξ) hi]
  calc
    (∫ z, (phase (z : ℂ) + phase (star (z : ℂ))) ∂vectorMeasure U ξ) ≤ ∫ _z, (1 : ℝ) ∂vectorMeasure U ξ := by
      apply integral_mono ((integrable_phase U ξ).add hi) (integrable_const _)
      intro z
      exact phase_add_star_le_one (CStarRing.norm_of_mem_unitary
        (spectrum_subset_unitary_of_mem_unitary hU z.property))
    _ = ‖ξ‖^2 := by
      rw [integral_one_vectorMeasure, vectorCLM_apply]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) ξ

end KervaireSpectral

end

end OAI
end

-- OAI.GroupTheory.Kervaire.PhaseDimension
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder

namespace KervaireSpectral

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- A basis adapted to a subspace and its orthogonal complement. -/
def orthogonalPairBasis (E : Submodule ℂ H) :
    Module.Basis (Fin (Module.finrank ℂ E) ⊕ Fin (Module.finrank ℂ Eᗮ)) ℂ H :=
  ((stdOrthonormalBasis ℂ E).toBasis.prod (stdOrthonormalBasis ℂ Eᗮ).toBasis).map
    (E.prodEquivOfIsCompl Eᗮ E.isCompl_orthogonal)

@[simp] theorem orthogonalPairBasis_inl (E : Submodule ℂ H) (i : Fin (Module.finrank ℂ E)) :
    orthogonalPairBasis E (.inl i) = (stdOrthonormalBasis ℂ E i : H) := by
  simp [orthogonalPairBasis, Module.Basis.map_apply, Module.Basis.prod_apply,
    Submodule.coe_prodEquivOfIsCompl']

@[simp] theorem orthogonalPairBasis_inr (E : Submodule ℂ H) (i : Fin (Module.finrank ℂ Eᗮ)) :
    orthogonalPairBasis E (.inr i) = (stdOrthonormalBasis ℂ Eᗮ i : H) := by
  simp [orthogonalPairBasis, Module.Basis.map_apply, Module.Basis.prod_apply,
    Submodule.coe_prodEquivOfIsCompl']

theorem orthogonalPairBasis_orthonormal (E : Submodule ℂ H) :
    Orthonormal ℂ (orthogonalPairBasis E) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa only [orthogonalPairBasis_inl, Submodule.coe_inner,
      Sum.inl.injEq] using (orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ E).orthonormal) i j
  · simp only [orthogonalPairBasis_inl, orthogonalPairBasis_inr, reduceCtorEq, ↓reduceIte]
    exact (stdOrthonormalBasis ℂ Eᗮ j).property _ (stdOrthonormalBasis ℂ E i).property
  · simp only [orthogonalPairBasis_inl, orthogonalPairBasis_inr, reduceCtorEq, ↓reduceIte]
    exact inner_eq_zero_symm.mp
      ((stdOrthonormalBasis ℂ Eᗮ i).property _ (stdOrthonormalBasis ℂ E j).property)
  · simpa only [orthogonalPairBasis_inr, Submodule.coe_inner,
      Sum.inr.injEq] using (orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ Eᗮ).orthonormal) i j

/-- The normalized basis is orthonormal. -/
def orthogonalPairONB (E : Submodule ℂ H) :
    OrthonormalBasis (Fin (Module.finrank ℂ E) ⊕ Fin (Module.finrank ℂ Eᗮ)) ℂ H :=
  (orthogonalPairBasis E).toOrthonormalBasis (orthogonalPairBasis_orthonormal E)

@[simp] theorem orthogonalPairONB_inl (E : Submodule ℂ H) (i : Fin (Module.finrank ℂ E)) :
    orthogonalPairONB E (.inl i) = (stdOrthonormalBasis ℂ E i : H) := by
  simp [orthogonalPairONB, Module.Basis.coe_toOrthonormalBasis]

@[simp] theorem orthogonalPairONB_inr (E : Submodule ℂ H) (i : Fin (Module.finrank ℂ Eᗮ)) :
    orthogonalPairONB E (.inr i) = (stdOrthonormalBasis ℂ Eᗮ i : H) := by
  simp [orthogonalPairONB, Module.Basis.coe_toOrthonormalBasis]

end

section
open KervaireTraceCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [FiniteDimensional ℂ H] in
/-- The sum of vector functionals over an ONB is precisely algebraic trace. -/
theorem vectorSum_onb (b : OrthonormalBasis ι ℂ H) (T : Operator H) :
    vectorSum b T = LinearMap.trace ℂ H T.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ b, vectorSum_apply]
  rfl

/-- The spectral phase of a finite-dimensional unitary does not depend on ONB. -/
theorem sumPhase_onb_eq (U : Operator H) (hU : U ∈ unitary (Operator H))
    (b : OrthonormalBasis ι ℂ H) (c : OrthonormalBasis κ ℂ H) :
    let _ := isStarNormal_of_mem_unitary hU
    sumPhase U b = sumPhase U c := by
  apply sumPhase_eq_of_moments U U hU hU b c
  intro n
  rw [vectorSum_onb, vectorSum_onb]

/-- A unitary and its adjoint fix exactly the same vectors. -/
theorem star_fixed_of_fixed (U : Operator H) (hU : U ∈ unitary (Operator H))
    (v : H) (hv : U v = v) : star U v = v := by
  calc star U v = star U (U v) := by rw [hv]
       _ = (star U * U) v := rfl
       _ = v := by rw [(Unitary.mem_iff.mp hU).1]; rfl

/-- Inverse-pair phases are bounded by codimension of any common fixed space. -/
theorem sumPhase_add_star_le_codim (U : Operator H) (hU : U ∈ unitary (Operator H))
    (b : OrthonormalBasis ι ℂ H) (E : Submodule ℂ H)
    (hE : ∀ v : E, U (v : H) = (v : H)) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary (Unitary.star_mem hU)
    sumPhase U b + sumPhase (star U) b ≤ (Module.finrank ℂ Eᗮ : ℝ) := by
  let _ := isStarNormal_of_mem_unitary hU
  let _ := isStarNormal_of_mem_unitary (Unitary.star_mem hU)
  change sumPhase U b + sumPhase (star U) b ≤ _
  rw [sumPhase_onb_eq U hU b (orthogonalPairONB E),
    sumPhase_onb_eq (star U) (Unitary.star_mem hU) b (orthogonalPairONB E)]
  unfold sumPhase
  rw [← Finset.sum_add_distrib, Fintype.sum_sum_type]
  have hz (i : Fin (Module.finrank ℂ E)) :
      vectorPhase U (orthogonalPairONB E (Sum.inl i)) +
        vectorPhase (star U) (orthogonalPairONB E (Sum.inl i)) = 0 := by
    rw [orthogonalPairONB_inl,
      vectorPhase_eq_zero_of_fixed U hU _ (hE _),
      vectorPhase_eq_zero_of_fixed (star U) (Unitary.star_mem hU) _
        (star_fixed_of_fixed U hU _ (hE _))]
    exact zero_add 0
  simp only [hz, Finset.sum_const_zero, zero_add]
  calc
    (∑ i : Fin (Module.finrank ℂ Eᗮ),
      (vectorPhase U (orthogonalPairONB E (.inr i)) +
       vectorPhase (star U) (orthogonalPairONB E (.inr i)))) ≤
        ∑ _i : Fin (Module.finrank ℂ Eᗮ), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [orthogonalPairONB_inr, Submodule.norm_coe,
        (stdOrthonormalBasis ℂ Eᗮ).norm_eq_one, one_pow] using
        vectorPhase_add_star_le U hU (orthogonalPairONB E (.inr i))
    _ = (Module.finrank ℂ Eᗮ : ℝ) := by simp

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]
variable {ι : Type*} [Fintype ι]

/-- Powers telescope under a unitary conjugation. -/
theorem unitary_conj_pow (U Q : Operator H) (hQ : Q ∈ unitary (Operator H)) (n : ℕ) :
    (Q * U * star Q)^n = Q * U^n * star Q := by
  induction n with
  | zero => simpa using (Unitary.mem_iff.mp hQ).2.symm
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    have h := (Unitary.mem_iff.mp hQ).1
    calc (Q * U^n * star Q) * (Q * U * star Q) =
        Q * U^n * (star Q * Q) * U * star Q := by noncomm_ring
         _ = Q * (U^n * U) * star Q := by rw [h]; noncomm_ring

omit [FiniteDimensional ℂ H] in
/-- The finite-vector trace of an ONB is cyclic. -/
theorem vectorSum_onb_mul_comm (b : OrthonormalBasis ι ℂ H) (T S : Operator H) :
    vectorSum b (T*S) = vectorSum b (S*T) := by
  rw [vectorSum_onb, vectorSum_onb]
  exact LinearMap.trace_mul_comm ℂ T.toLinearMap S.toLinearMap

/-- Conjugation preserves the exact, possibly discontinuous, spectral phase. -/
theorem sumPhase_unitary_conj (U Q : Operator H)
    (hU : U ∈ unitary (Operator H)) (hQ : Q ∈ unitary (Operator H))
    (b : OrthonormalBasis ι ℂ H) :
    let _ := isStarNormal_of_mem_unitary hU
    let _ := isStarNormal_of_mem_unitary (mul_mem (mul_mem hQ hU) (Unitary.star_mem hQ))
    sumPhase (Q*U*star Q) b = sumPhase U b := by
  apply sumPhase_eq_of_moments _ _
    (mul_mem (mul_mem hQ hU) (Unitary.star_mem hQ)) hU b b
  intro n
  rw [unitary_conj_pow U Q hQ n,
    vectorSum_onb_mul_comm b (Q * U^n) (star Q), ← mul_assoc,
    (Unitary.mem_iff.mp hQ).1, one_mul]

/-- Inverse-symmetric spectrum divides the codimension bound by two. -/
theorem sumPhase_le_half_codim (U Q : Operator H)
    (hU : U ∈ unitary (Operator H)) (hQ : Q ∈ unitary (Operator H))
    (hconj : Q*U*star Q = star U)
    (b : OrthonormalBasis ι ℂ H) (E : Submodule ℂ H)
    (hE : ∀ v : E, U (v : H) = (v : H)) :
    let _ := isStarNormal_of_mem_unitary hU
    sumPhase U b ≤ ((Module.finrank ℂ H : ℝ) - Module.finrank ℂ E) / 2 := by
  let _ := isStarNormal_of_mem_unitary hU
  let _ := isStarNormal_of_mem_unitary (Unitary.star_mem hU)
  change sumPhase U b ≤ _
  have heq : sumPhase (star U) b = sumPhase U b := by
    simpa only [hconj] using sumPhase_unitary_conj U Q hU hQ b
  have hb := sumPhase_add_star_le_codim U hU b E hE
  change sumPhase U b + sumPhase (star U) b ≤ (Module.finrank ℂ Eᗮ : ℝ) at hb
  rw [heq] at hb
  have hd : (Module.finrank ℂ E : ℝ) + Module.finrank ℂ Eᗮ = Module.finrank ℂ H := by
    exact_mod_cast E.finrank_add_finrank_orthogonal
  linarith

end KervaireSpectral

namespace KervaireMatrix
open KervaireRegular KervaireSpectral KervaireTraceCalculus
open scoped Classical
variable {D A : Type*} [Fintype D] [Group A]

omit [Group A] in
@[simp] theorem scalarTensor_pow (M : Matrix D D ℂ) (n : ℕ) :
    scalarTensor (A := A) (M^n) = scalarTensor M ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, scalarTensor_mul, ih, pow_succ]

omit [Group A] in
/-- The ordinary finite-dimensional operator trace has the matrix entries used
by the amplification trace; no normalization is introduced here. -/
theorem vectorSum_toEuclideanCLM (M : Matrix D D ℂ) :
    vectorSum (EuclideanSpace.basisFun D ℂ) ((Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)) M) = Matrix.trace M := by
  classical
  rw [vectorSum_onb]
  change LinearMap.trace ℂ (EuclideanSpace ℂ D) (Matrix.toEuclideanLin M) = _
  rw [LinearMap.trace_eq_matrix_trace _ (EuclideanSpace.basisFun D ℂ).toBasis]
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- The cut-sensitive phase of a scalar amplification is the ordinary
finite-dimensional phase, proved through every nonnegative power moment. -/
theorem phase_scalarTensor (M : Matrix D D ℂ) (hM : M ∈ Matrix.unitaryGroup D ℂ) :
    let _ := isStarNormal_of_mem_unitary (scalarTensor_mem_unitary (A := A) hM)
    let _ := isStarNormal_of_mem_unitary (Unitary.map_mem (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)) hM)
    KervaireMatrix.phase (scalarTensor (A := A) M) =
      sumPhase ((Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)) M) (EuclideanSpace.basisFun D ℂ) := by
  classical
  apply sumPhase_eq_of_moments _ _ (scalarTensor_mem_unitary (A := A) hM)
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)) hM)
    (fun i : D => delta (i,(1 : A))) (EuclideanSpace.basisFun D ℂ)
  intro n
  rw [← trace_eq_vectorSum, ← scalarTensor_pow, trace_scalarTensor,
    ← map_pow, vectorSum_toEuclideanCLM]

end KervaireMatrix

namespace KervaireSpectral
open KervaireTraceCalculus KervaireScalarPhase
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]

/-- A scalar point of the spectrum of an involution is exactly a sign. -/
theorem spectrum_involution {U : Operator H} (hU : U ^ 2 = 1) (z : spectrum ℂ U) :
    (z : ℂ) = 1 ∨ (z : ℂ) = -1 := by
  have hz : (z : ℂ)^2 ∈ spectrum ℂ (U^2) := by
    rw [spectrum.map_pow]
    exact ⟨z,z.property,rfl⟩
  rw [hU] at hz
  exact sq_eq_one_iff.mp (by simpa using hz)

/-- Spectral phase on a self-adjoint unitary is one half of its negative projection. -/
theorem vectorPhase_involution (U : Operator H) (hU : U ∈ unitary (Operator H))
    (hUU : U ^ 2 = 1) (ξ : H) :
    let _ := isStarNormal_of_mem_unitary hU
    vectorPhase U ξ = ((vectorCLM ξ 1).re - (vectorCLM ξ U).re) / 4 := by
  let hN := isStarNormal_of_mem_unitary hU
  let f : C(spectrum ℂ U, ℝ) :=
    ⟨fun z => (1 - (z : ℂ).re) / 4,
      (continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).div_const _⟩
  have he : (fun z : spectrum ℂ U => phase z) = f := by
    funext z
    rcases spectrum_involution hUU z with hz | hz
    · simp [f, phase, hz]
    · simp only [f, ContinuousMap.coe_mk, hz, phase, Complex.arg_neg_one]
      rw [show Real.pi / (2 * Real.pi) = (1/2 : ℝ) by field_simp]
      norm_num [Int.fract_eq_self.mpr (by norm_num : (0:ℝ) ≤ 1/2 ∧ (1/2:ℝ) < 1)]
  have hf : complexify f = (1 / 4 : ℂ) •
      (1 - (ContinuousMap.id ℂ).restrict (spectrum ℂ U)) := by
    ext z
    rcases spectrum_involution hUU z with hz | hz <;>
      simp [complexify, f, hz]; norm_num
  change (∫ z, phase z ∂vectorMeasure U ξ) = _
  rw [he, integral_vectorMeasure, hf, map_smul, map_sub, map_one, cfcHom_id]
  simp [Complex.sub_re, Complex.mul_re]
  ring

/-- The unnormalized matrix version used for the involution SJ. -/
theorem sumPhase_involution {ι : Type*} [Fintype ι]
    (U : Operator H) (hU : U ∈ unitary (Operator H)) (hUU : U ^ 2 = 1) (ξ : ι → H) :
    let _ := isStarNormal_of_mem_unitary hU
    sumPhase U ξ = ((vectorSum ξ 1).re - (vectorSum ξ U).re) / 4 := by
  let _ := isStarNormal_of_mem_unitary hU
  unfold sumPhase
  simp only [vectorPhase_involution U hU hUU, vectorSum_apply, Complex.re_sum,
    ]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]

end KervaireSpectral

end

end OAI
end

-- OAI.GroupTheory.Kervaire.MixingOperators
section
namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder

namespace KervaireMixing

section
open Matrix KervaireMatrix KervaireRegular
open scoped Classical
variable {I K A : Type*} [Fintype I] [Fintype K] [Group A]

/-- A slot is a disk number, a disk kind, and a position in the cyclic word. -/
abbrev Slot (I K : Type*) := (K ⊕ K) × I

/-- The opposite cyclic orders on positive and negative word disks. -/
def successor (ρ : Equiv.Perm I) : Equiv.Perm (Slot I K) where
  toFun p := match p with
    | (Sum.inl k, i) => (Sum.inl k, ρ i)
    | (Sum.inr k, i) => (Sum.inr k, ρ.symm i)
  invFun p := match p with
    | (Sum.inl k, i) => (Sum.inl k, ρ.symm i)
    | (Sum.inr k, i) => (Sum.inr k, ρ i)
  left_inv p := by rcases p with ⟨k|k,i⟩ <;> simp
  right_inv p := by rcases p with ⟨k|k,i⟩ <;> simp

/-- Coefficient inverses for the signed incidence operator. -/
def labels (ρ : Equiv.Perm I) (a : I → A) : Slot I K → A
  | (Sum.inl _, i) => (a i)⁻¹
  | (Sum.inr _, i) => a (ρ.symm i)

/-- The scalar mixing involution; no group coefficients occur in it. -/
def mixingMatrix (X : Matrix K K ℂ) : Matrix (Slot I K) (Slot I K) ℂ :=
  blockDiagonal fun _ : I => fromBlocks 0 Xᴴ X 0

omit [Fintype I] [Fintype K] in
@[simp] theorem mixingMatrix_star (X : Matrix K K ℂ) :
    star (mixingMatrix (I := I) X) = mixingMatrix X := by
  ext ⟨k,i⟩ ⟨l,j⟩
  rcases k with k | k <;> rcases l with l | l <;>
    by_cases h : i = j <;> simp [mixingMatrix, Matrix.star_apply, blockDiagonal_apply, fromBlocks, eq_comm, h]

@[simp] theorem mixingMatrix_sq (X : Matrix.unitaryGroup K ℂ) :
    mixingMatrix (I := I) (X : Matrix K K ℂ) * mixingMatrix (X : Matrix K K ℂ) = 1 := by
  simp only [mixingMatrix, ← blockDiagonal_mul, fromBlocks_multiply,
    zero_mul, mul_zero, add_zero, zero_add]
  rw [show (X : Matrix K K ℂ)ᴴ * (X : Matrix K K ℂ) = 1 from X.2.1,
    show (X : Matrix K K ℂ) * (X : Matrix K K ℂ)ᴴ = 1 from X.2.2]
  convert (blockDiagonal_one (m := K ⊕ K) (o := I) (α := ℂ)) using 1
  ext ⟨p,i⟩ ⟨q,j⟩
  simp [blockDiagonal_apply, fromBlocks_one, Matrix.one_apply]

theorem mixingMatrix_unitary (X : Matrix.unitaryGroup K ℂ) :
    mixingMatrix (I := I) (X : Matrix K K ℂ) ∈ Matrix.unitaryGroup (Slot I K) ℂ := by
  rw [Unitary.mem_iff, mixingMatrix_star, mixingMatrix_sq]
  exact ⟨rfl,rfl⟩

/-- The coefficient shift S and scalar mixer J in the actual regular Hilbert space. -/
def S (ρ : Equiv.Perm I) (a : I → A) : Operator (Slot I K) A :=
  labelledShift (successor ρ) (labels ρ a)
def J (X : Matrix K K ℂ) : Operator (Slot I K) A := scalarTensor (mixingMatrix X)

omit [Fintype I] [Fintype K] in
theorem S_unitary (ρ : Equiv.Perm I) (a : I → A) :
    S (K := K) ρ a ∈ unitary (Operator (Slot I K) A) := labelledShift_unitary _ _
omit [Group A] in
theorem J_sq (X : Matrix.unitaryGroup K ℂ) :
    J (I := I) (A := A) (X : Matrix K K ℂ) * J (X : Matrix K K ℂ) = 1 := by
  rw [J, ← scalarTensor_mul, mixingMatrix_sq]
  ext f ⟨d,a⟩
  simp [Matrix.one_apply]

omit [Group A] in
theorem J_star (X : Matrix K K ℂ) :
    star (J (I := I) (A := A) X) = J X := by
  rw [J, scalarTensor_star, mixingMatrix_star]

omit [Group A] in
theorem J_unitary (X : Matrix.unitaryGroup K ℂ) :
    J (I := I) (A := A) (X : Matrix K K ℂ) ∈ unitary (Operator (Slot I K) A) := by
  rw [Unitary.mem_iff, J_star, J_sq]
  exact ⟨rfl,rfl⟩

omit [Fintype I] [Fintype K] in
theorem S_commutant (ρ : Equiv.Perm I) (a : I → A) : InCommutant (S (K := K) ρ a) :=
  labelledShift_mem_commutant _ _
theorem J_commutant (X : Matrix K K ℂ) : InCommutant (J (I := I) (A := A) X) :=
  scalarTensor_mem_commutant _

omit [Group A] in
@[simp] theorem scalarTensor_delta (M : Matrix (Slot I K) (Slot I K) ℂ)
    (p q : Slot I K) (x y : A) :
    scalarTensor M (delta (p,x)) (q,y) = if x = y then M q p else 0 := by
  simp [scalarTensor_apply, delta, Pi.single_apply, Prod.mk.injEq, ite_and,
    mul_ite, eq_comm]

/-- The mixed shift exchanges disk kinds, so its unnormalized trace is zero. -/
theorem trace_SJ (ρ : Equiv.Perm I) (a : I → A) (X : Matrix K K ℂ) :
    KervaireMatrix.trace (S ρ a * J (I := I) X) = 0 := by
  rw [KervaireMatrix.trace_apply]
  simp only [inner_delta_left]
  apply Finset.sum_eq_zero
  rintro ⟨k|k,i⟩ _ <;>
    simp only [S, J, mul_apply_eq_comp, labelledShift_apply, scalarTensor_delta]
    <;> simp [successor, mixingMatrix, blockDiagonal_apply, fromBlocks]

/-- The exact corner reversal makes SJ self-adjoint for every mixer X. -/
theorem star_SJ (ρ : Equiv.Perm I) (a : I → A) (X : Matrix K K ℂ) :
    star (S ρ a * J (I := I) X) = S ρ a * J (I := I) X := by
  apply star_eq_of_coefficients
  rintro ⟨⟨k|k,i⟩,x⟩ ⟨⟨l|l,j⟩,y⟩ <;>
    simp only [S, J, mul_apply_eq_comp, labelledShift_apply, scalarTensor_delta]
    <;> simp [labels, successor, mixingMatrix, blockDiagonal_apply, fromBlocks]
  · by_cases h : ρ j = i
    · subst i
      simp only [Equiv.symm_apply_apply, ↓reduceIte, eq_inv_mul_iff_mul_eq]
      split_ifs <;> simp_all
    · have h' : ρ.symm i ≠ j := by intro hh; apply h; rw [← hh, ρ.apply_symm_apply]
      simp [h,h']
  · by_cases h : ρ i = j
    · subst j
      simp only [Equiv.symm_apply_apply, ↓reduceIte, eq_inv_mul_iff_mul_eq]
      split_ifs <;> simp_all
    · have h' : ρ.symm j ≠ i := by intro hh; apply h; rw [← hh, ρ.apply_symm_apply]
      simp [h,h']

end
open Matrix KervaireMatrix KervaireRegular KervaireSpectral
open scoped Classical
variable {I K A : Type*} [Fintype I] [Fintype K] [Group A]

/-- The exact phase identity at arbitrary group coefficients. -/
theorem phase_SJ [Nonempty I] [Nonempty K]
    (ρ : Equiv.Perm I) (a : I → A) (X : Matrix.unitaryGroup K ℂ) :
    let _ := isStarNormal_of_mem_unitary
      ((unitary _).mul_mem (S_unitary (K := K) ρ a) (J_unitary (I := I) X))
    KervaireMatrix.phase (S ρ a * J (I := I) (X : Matrix K K ℂ)) =
      (Fintype.card I : ℝ) * Fintype.card K / 2 := by
  have hU := (unitary _).mul_mem (S_unitary (K := K) ρ a) (J_unitary (I := I) X)
  let _ := isStarNormal_of_mem_unitary hU
  have hsq : (S ρ a * J (I := I) (X : Matrix K K ℂ)) ^ 2 = 1 := by
    simpa only [pow_two, star_SJ] using hU.1
  rw [KervaireMatrix.phase, sumPhase_involution _ hU hsq,
    ← trace_eq_vectorSum, KervaireMatrix.trace_one, trace_SJ]
  simp only [Complex.zero_re, sub_zero,
    Slot, Fintype.card_prod, Fintype.card_sum, Nat.cast_mul, Nat.cast_add]
  simp only [Complex.mul_re, Complex.add_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero]
  ring

end KervaireMixing
namespace KervaireCycle
variable {D E B : Type*} [Monoid B]
lemma perm_pow_embedding (σ : Equiv.Perm D) (τ : Equiv.Perm E) (e : E → D)
    (he : ∀ i, σ (e i) = e (τ i)) (n : ℕ) (i : E) :
    (σ^n) (e i) = e ((τ^n) i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ',Equiv.Perm.mul_apply,ih,he]
lemma orbitWeight_embedding (σ : Equiv.Perm D) (τ : Equiv.Perm E) (e : E → D)
    (he : ∀ i, σ (e i) = e (τ i)) (b : D → B) (n : ℕ) (i : E) :
    orbitWeight σ b n (e i) = orbitWeight τ (b ∘ e) n i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbitWeight_succ,orbitWeight_succ,perm_pow_embedding σ τ e he,ih]; rfl
end KervaireCycle
namespace KervaireMatrix
open KervaireRegular KervaireSpectral KervaireTraceCalculus KervaireCycle
open scoped Classical
variable {D E A : Type*} [Fintype D] [Fintype E] [Group A]
omit [Fintype E] in
lemma weightedShift_moment (σ : Equiv.Perm D) (u : D → ℂ) (a : D → A) (n : ℕ) (i : D) :
    inner ℂ (delta (i,(1 : A))) ((weightedShift σ u a ^ n) (delta (i,1))) =
      if (σ^n) i = i ∧ orbitWeight σ a n i = 1 then orbitWeight σ u n i else 0 := by
  rw [weightedShift_pow,weightedShift_delta,inner_smul_right,inner_delta_left]
  simp [delta,Pi.single_apply,Prod.mk.injEq,eq_comm]

lemma vectorPhase_cycle_embedding (σ : Equiv.Perm D) (τ : Equiv.Perm E)
    (e : E ↪ D) (he : ∀ i, σ (e i) = e (τ i))
    (u : D → ℂ) (a : D → A) (hu : ∀ i, u i ∈ unitary ℂ) (i : E) :
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary σ u a hu)
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary τ (u ∘ e) (a ∘ e) (fun j ↦ hu (e j)))
    vectorPhase (weightedShift σ u a) (delta (e i,(1 : A))) =
      vectorPhase (weightedShift τ (u ∘ e) (a ∘ e)) (delta (i,(1 : A))) := by
  apply vectorPhase_eq_of_moments _ _ (weightedShift_unitary σ u a hu)
    (weightedShift_unitary τ (u ∘ e) (a ∘ e) (fun j ↦ hu (e j))) _ _
  intro n
  rw [weightedShift_moment,weightedShift_moment,perm_pow_embedding σ τ e he,
    orbitWeight_embedding σ τ e he,orbitWeight_embedding σ τ e he]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- Exact cyclewise decomposition of boundary phase; all circuit words are in A. -/
lemma phase_cycles {Z : Type*} [Fintype Z] (n : Z → ℕ)
    (e : (Σ z, Fin (n z+1)) ≃ D) (σ : Equiv.Perm D)
    (he : ∀ z i, σ (e ⟨z,i⟩) = e ⟨z,finRotate (n z+1) i⟩)
    (u : D → ℂ) (a : D → A) (hu : ∀ i, u i ∈ unitary ℂ) :
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary σ u a hu)
    KervaireMatrix.phase (weightedShift σ u a) =
      ∑ z, ((n z : ℝ)/2 + groupPhase
        (orbitWeight (finRotate (n z+1)) (fun i ↦ u (e ⟨z,i⟩)) (n z+1) 0)
        (orbitWeight_mem (unitary ℂ) _ _ (fun i ↦ hu (e ⟨z,i⟩)) _ _)
        (orbitWeight (finRotate (n z+1)) (fun i ↦ a (e ⟨z,i⟩)) (n z+1) 0)) := by
  let _ := isStarNormal_of_mem_unitary (weightedShift_unitary σ u a hu)
  change (∑ i : D, vectorPhase (weightedShift σ u a) (delta (i,(1 : A)))) = _
  rw [← e.sum_comp,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  let ez : Fin (n z+1) ↪ D := ⟨fun i ↦ e ⟨z,i⟩, fun i j h ↦ by
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2⟩
  have hz (i : Fin (n z+1)) := vectorPhase_cycle_embedding σ (finRotate (n z+1)) ez
    (he z) u a hu i
  let _ := isStarNormal_of_mem_unitary
    (weightedShift_unitary (finRotate (n z+1)) (u ∘ ez) (a ∘ ez) (fun i ↦ hu (ez i)))
  trans KervaireMatrix.phase (weightedShift (finRotate (n z+1)) (u ∘ ez) (a ∘ ez))
  · apply Finset.sum_congr rfl
    intro i _
    exact hz i
  · exact phase_weightedCycle (n z) (u ∘ ez) (a ∘ ez) (fun i ↦ hu (ez i))
end KervaireMatrix

namespace KervaireRegular
open KervaireSpectral KervaireTraceCalculus MeasureTheory
variable {A : Type*} [Group A]

lemma groupPhase_one (z : ℂ) (hz : z ∈ unitary ℂ) :
    groupPhase z hz (1 : A) = KervaireSpectral.phase z := by
  let _ : Nontrivial ℓ²(A, ℂ) := by
    classical
    refine ⟨⟨delta (1 : A), 0, ?_⟩⟩
    intro h
    have hh := congrArg (fun f : ℓ²(A, ℂ) => f 1) h
    simp [delta] at hh
  let _ := isStarNormal_of_mem_unitary (Unitary.smul_mem ⟨z,hz⟩ (leftOperator_unitary (1 : A)))
  change (∫ q : spectrum ℂ (z • leftOperator (1 : A)), KervaireSpectral.phase q
    ∂vectorMeasure (z • leftOperator (1 : A)) (delta 1)) = _
  have he (q : spectrum ℂ (z • leftOperator (1 : A))) : (q : ℂ) = z := by
    have hq : (q : ℂ) ∈ spectrum ℂ (algebraMap ℂ (Operator A) z) := by
      simpa only [Algebra.algebraMap_eq_smul_one,leftOperator_one] using q.property
    simpa only [spectrum.scalar_eq,Set.mem_singleton_iff] using hq
  trans ∫ _q : spectrum ℂ (z • leftOperator (1 : A)),
    KervaireSpectral.phase z * 1 ∂vectorMeasure (z • leftOperator (1 : A)) (delta 1)
  · apply integral_congr_ae
    filter_upwards [] with q
    simp [he q]
  · rw [integral_const_mul,integral_one_vectorMeasure]
    simp [vectorCLM_apply,delta]

lemma groupPhase_rotation_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    groupPhase (scalarRotation (-ε)) (scalarRotation_unitary _) (1 : A) = 1-ε := by
  rw [groupPhase_one]
  rw [show KervaireSpectral.phase (scalarRotation (-ε)) = Int.fract (-ε) from phase_exp_normalized _]
  rw [Int.fract_eq_iff]
  refine ⟨by linarith,by linarith, -1,?_⟩
  norm_num
  ring

/-- The final right-cut limiting argument in the planar component theorem. -/
lemma trivial_of_boundary_inequalities {Z : Type*} [Fintype Z] [Nonempty Z]
    (z₀ : Z) (c : Z → A)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 →
      groupPhase (scalarRotation (((Fintype.card Z : ℝ)-1)*ε)) (scalarRotation_unitary _) (c z₀)
        + ((Fintype.card Z : ℝ)-1)*(1-ε) ≤ (Fintype.card Z : ℝ)-1) :
    c z₀ = 1 := by
  let x : ℕ → ℝ := fun n ↦ 1 / (n+2)
  have hx : Filter.Tendsto x Filter.atTop (nhds 0) := by
    simpa only [x,Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ)
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hx0 (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have hx1 (n : ℕ) : x n < 1 := by dsimp [x]; rw [div_lt_one (by positivity)]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hcard : (0 : ℝ) ≤ (Fintype.card Z : ℝ)-1 := by
    have hc := Fintype.card_pos (α := Z)
    have : (1 : ℝ) ≤ Fintype.card Z := by exact_mod_cast hc
    linarith
  have ht := tendsto_groupPhase_rotation (c z₀)
    (by simpa using hx.const_mul ((Fintype.card Z : ℝ)-1))
    (fun n ↦ mul_nonneg hcard (hx0 n).le)
  have hl : groupPhase 1 (one_mem _) (c z₀) ≤ 0 := by
    apply le_of_tendsto_of_tendsto' ht
      (show Filter.Tendsto (fun n ↦ ((Fintype.card Z : ℝ)-1)*x n) Filter.atTop (nhds 0) by
        simpa using hx.const_mul ((Fintype.card Z : ℝ)-1))
    intro n
    have hn := h (x n) (hx0 n) (hx1 n)
    linarith
  apply (groupPhase_eq_zero_iff _).mp
  exact le_antisymm hl (by
    let _ := isStarNormal_of_mem_unitary
      (Unitary.smul_mem ⟨(1 : ℂ),one_mem _⟩ (leftOperator_unitary (c z₀)))
    unfold groupPhase
    exact vectorPhase_nonneg _ _)
end KervaireRegular

namespace KervaireCycle
open KervaireSpectral
variable {D B : Type*} [CommMonoid B]
lemma orbitWeight_eq_prod (σ : Equiv.Perm D) (b : D → B) (n : ℕ) (i : D) :
    orbitWeight σ b n i = ∏ j ∈ Finset.range n, b ((σ^j) i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [orbitWeight_succ,ih,Finset.prod_range_succ,mul_comm]

lemma orbitWeight_rotate_prod (d : ℕ) [NeZero d] (b : Fin d → B) :
    orbitWeight (finRotate d) b d 0 = ∏ i, b i := by
  rw [orbitWeight_eq_prod,← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  rw [rotate_pow_apply]
  simp

lemma orbitWeight_scalarRotation (d : ℕ) [NeZero d] (γ : Fin d → ℝ) :
    orbitWeight (finRotate d) (fun i ↦ scalarRotation (γ i)) d 0 = scalarRotation (∑ i, γ i) := by
  rw [orbitWeight_rotate_prod]
  exact (map_sum (show ℝ →+ Additive ℂ from
    { toFun := fun x ↦ Additive.ofMul (scalarRotation x)
      map_zero' := scalarRotation_zero
      map_add' := scalarRotation_add }) _ _).symm
end KervaireCycle

namespace KervaireBoundary
open KervaireCycle KervaireSpectral KervaireMatrix KervaireRegular
open scoped Classical
variable {D Z A : Type*} [Fintype D] [Fintype Z] [Group A]

/-- Summation over the fibers of the explicit boundary-cycle decomposition. -/
lemma divergence_cycle (n : Z → ℕ) (e : (Σ z, Fin (n z+1)) ≃ D) (γ : D → ℝ) (z : Z) :
    (∑ d, if (e.symm d).1 = z then γ d else 0) = ∑ i, γ (e ⟨z,i⟩) := by
  rw [← e.sum_comp,Fintype.sum_sigma]
  simp

lemma total_cycle_length (n : Z → ℕ) (e : (Σ z, Fin (n z+1)) ≃ D) :
    (∑ z, (n z : ℝ)) = Fintype.card D - Fintype.card Z := by
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one] at hc
  have hr : (∑ z, (n z : ℝ)) + Fintype.card Z = Fintype.card D := by exact_mod_cast hc
  linarith

/-- Cycle phase specializes to prescribed real boundary fluxes. -/
lemma phase_boundary_cycles (n : Z → ℕ) (e : (Σ z, Fin (n z+1)) ≃ D)
    (σ : Equiv.Perm D) (he : ∀ z i, σ (e ⟨z,i⟩) = e ⟨z,finRotate (n z+1) i⟩)
    (γ : D → ℝ) (a : D → A) (η : Z → ℝ)
    (hη : ∀ z, (∑ d, if (e.symm d).1 = z then γ d else 0) = η z) :
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary σ (fun d ↦ scalarRotation (γ d)) a
      (fun d ↦ scalarRotation_unitary (γ d)))
    KervaireMatrix.phase (weightedShift σ (fun d ↦ scalarRotation (γ d)) a) =
      ((Fintype.card D : ℝ) - Fintype.card Z) / 2 +
        ∑ z, groupPhase (scalarRotation (η z)) (scalarRotation_unitary _)
          (orbitWeight (finRotate (n z+1)) (fun i ↦ a (e ⟨z,i⟩)) (n z+1) 0) := by
  let _ := isStarNormal_of_mem_unitary (weightedShift_unitary σ (fun d ↦ scalarRotation (γ d)) a
    (fun d ↦ scalarRotation_unitary (γ d)))
  change KervaireMatrix.phase (weightedShift σ (fun d ↦ scalarRotation (γ d)) a) = _
  rw [phase_cycles n e σ he _ _ (fun d ↦ scalarRotation_unitary (γ d)),Finset.sum_add_distrib,← Finset.sum_div,total_cycle_length n e]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  have hrot : orbitWeight (finRotate (n z+1))
      (fun i ↦ scalarRotation (γ (e ⟨z,i⟩))) (n z+1) 0 = scalarRotation (η z) := by
    rw [orbitWeight_scalarRotation,← divergence_cycle n e γ z,hη z]
  simp only [hrot]
end KervaireBoundary

end

end OAI
end

-- IdentitySystem.CyclePhase
section
/-!
# Phase of the weighted face permutation

The scalar hypotheses in the boundary argument come from the regular
representation. The coordinates of a face start at the same dart as its
word. In the operator product the last inverse label acts on the left.
-/


noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open Filter OAI OAI.KervaireSpectral OAI.KervaireMatrix OAI.KervaireRegular
open OAI.KervaireCycle OAI.KervaireBoundary
open scoped Classical Topology

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

def turnPhase (t : ℝ) (g : G) : ℝ :=
  groupPhase (scalarRotation t) (scalarRotation_unitary _) g

theorem turnPhase_zero (g : G) : turnPhase 0 g = groupPhase 1 (one_mem _) g := by
  have h (z : ℂ) (he : z = 1) (hz : z ∈ unitary ℂ) :
      groupPhase z hz g = groupPhase 1 (one_mem _) g := by
    subst z
    rfl
  exact h _ scalarRotation_zero (scalarRotation_unitary _)

theorem turnPhase_limit (g : G) :
    Tendsto (fun t => turnPhase t g) (𝓝[≥] 0) (𝓝 (turnPhase 0 g)) := by
  rw [turnPhase_zero]
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro x hx
  obtain ⟨hl, hm⟩ := tendsto_nhdsWithin_iff.mp hx
  have hx' : Tendsto (fun n => max (x n) 0) atTop (𝓝 (0 : ℝ)) := by
    simpa using hl.max (tendsto_const_nhds (x := (0 : ℝ)))
  refine (tendsto_groupPhase_rotation g hx' (fun n => le_max_right _ _)).congr' ?_
  filter_upwards [hm] with n hn
  exact congrArg (fun t => turnPhase t g) (max_eq_left hn)

theorem turnPhase_nonneg (g : G) : 0 ≤ turnPhase 0 g := by
  rw [turnPhase_zero]
  let _ := isStarNormal_of_mem_unitary
    (Unitary.smul_mem ⟨(1 : ℂ),one_mem _⟩ (leftOperator_unitary g))
  unfold groupPhase
  exact vectorPhase_nonneg _ _

theorem turnPhase_faithful (g : G) : turnPhase 0 g = 0 → g = 1 := by
  rw [turnPhase_zero]
  exact (groupPhase_eq_zero_iff g).mp

theorem turnPhase_one (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    turnPhase (-ε) (1 : G) = 1 - ε :=
  groupPhase_rotation_one hε hε'

variable (C : ClosedDiagram rows D V) [Fintype D]

theorem faceEquiv_rotate (z : C.Faces) (i : Fin (C.facePred z + 1)) :
    C.ribbon.face (C.faceEquiv ⟨z,i⟩) =
      C.faceEquiv ⟨z,finRotate (C.facePred z + 1) i⟩ := by
  simpa only [finRotate_apply] using C.faceEquiv_step z i

omit [Fintype D] in
theorem orbitWeight_walk (n : ℕ) (d : D) :
    orbitWeight C.ribbon.face (fun e => (C.ribbon.coeff (C.ribbon.θ e))⁻¹) n d =
      (C.ribbon.walk d n)⁻¹ := by
  induction n with
  | zero => simp [Ribbon.walk]
  | succ n ih => rw [orbitWeight_succ, ih, C.ribbon.walk_inv_succ]

theorem orbitWeight_faceWord (z : C.Faces) :
    orbitWeight (finRotate (C.facePred z + 1))
      (fun i => (C.ribbon.coeff (C.ribbon.θ (C.faceEquiv ⟨z,i⟩)))⁻¹)
      (C.facePred z + 1) 0 = C.faceWord z := by
  have h := orbitWeight_embedding C.ribbon.face (finRotate (C.facePred z + 1))
    (fun i => C.faceEquiv ⟨z,i⟩) (C.faceEquiv_rotate z)
    (fun d => (C.ribbon.coeff (C.ribbon.θ d))⁻¹) (C.facePred z + 1) 0
  refine h.symm.trans ?_
  rw [C.faceEquiv_zero, C.facePred_succ, C.orbitWeight_walk]
  rfl

/-- The trace of the phase of a shift with one inverse label per dart. -/
def cyclePhase (γ : D → ℝ) : ℝ :=
  let _ := isStarNormal_of_mem_unitary (weightedShift_unitary C.ribbon.face
    (fun d => scalarRotation (γ d)) (fun d => (C.ribbon.coeff (C.ribbon.θ d))⁻¹)
    (fun _ => scalarRotation_unitary _))
  KervaireMatrix.phase (weightedShift C.ribbon.face
    (fun d => scalarRotation (γ d)) (fun d => (C.ribbon.coeff (C.ribbon.θ d))⁻¹))

theorem cyclePhase_eq (γ : D → ℝ) (η : C.Faces → ℝ)
    (hη : ∀ z, (∑ d, if C.faceOf d = z then γ d else 0) = η z) :
    C.cyclePhase γ = ((Fintype.card D : ℝ) - Fintype.card C.Faces) / 2 +
      ∑ z, turnPhase (η z) (C.faceWord z) := by
  have h := phase_boundary_cycles C.facePred C.faceEquiv C.ribbon.face
    C.faceEquiv_rotate γ (fun d => (C.ribbon.coeff (C.ribbon.θ d))⁻¹) η (by
      intro z
      rw [← hη z]
      apply Finset.sum_congr rfl
      intro d _
      by_cases he : C.faceOf d = z <;> simp [C.faceEquiv_symm_fst, he])
  refine h.trans (congrArg (fun t => ((Fintype.card D : ℝ) - Fintype.card C.Faces) / 2 + t) ?_)
  exact Finset.sum_congr rfl fun z _ =>
    congrArg (turnPhase (η z)) (C.orbitWeight_faceWord z)

/-- The only remaining input is the upper bound for the product of the
two unitary factors, for arbitrary opposite rotations of the bands. -/
theorem trivialAt_of_cyclePhase_bound [Fintype V]
    (hc : C.ribbon.Connected) (hp : C.ribbon.Planar)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
    (p : D) (ht : ∀ d, ¬ orbit C.ribbon.face p d → C.ribbon.TrivialAt d)
    (hu : ∀ γ : D → ℝ, (∀ d, γ (C.ribbon.θ d) = -γ d) →
      ∃ f : ℕ, 2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) ≤ f ∧
        C.cyclePhase γ ≤ (Fintype.card D : ℝ) / 4 + ((Fintype.card D : ℝ) - f) / 2) :
    C.ribbon.TrivialAt p := by
  let : Nonempty D := ⟨p⟩
  apply (C.faceWord_eq_one_iff p).mp
  refine C.trivial_of_phase_bound (C.faceOf p) C.faceWord ?_ turnPhase
    turnPhase_limit turnPhase_nonneg turnPhase_faithful turnPhase_one ?_
  · intro z hz
    apply (C.faceWord_eq_one_iff_out z).mpr
    apply ht
    intro he
    have h : C.faceOf p = C.faceOf z.out := Quotient.sound he
    exact hz (h.trans z.out_eq).symm
  · intro ε _ _
    obtain ⟨γ,hγ,hη⟩ := C.exists_boundaryFlow hc (C.faceOf p) ε
    obtain ⟨f,hf,hphase⟩ := hu γ hγ
    rw [C.cyclePhase_eq γ _ hη] at hphase
    have hcount := C.boundary_count hc hp hw hf
    rw [Nat.card_eq_fintype_card (α := C.Faces)] at hcount
    exact phase_sum_le hcount hphase

end IdentitySystem.Diagrams.ClosedDiagram
end
end
noncomputable section
namespace OAI.KervaireIncidenceCurrent
open Matrix
abbrev Mat (I : Type*) := Matrix I I ℂ
variable {K R : Type*} [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R]
def diag (A : Mat K) (B : Mat R) : Mat (K ⊕ R) := fromBlocks A 0 0 B
omit [Fintype K] [Fintype R] [DecidableEq K] [DecidableEq R] in
lemma diag_star (A : Mat K) (B : Mat R) : star (diag A B) = diag (star A) (star B) := by
  ext i j
  cases i <;> cases j <;> simp [diag, Matrix.star_apply]

omit [DecidableEq K] [DecidableEq R] in
lemma diag_mul (A C : Mat K) (B D : Mat R) : diag A B * diag C D = diag (A*C) (B*D) := by
  simp [diag, fromBlocks_multiply]

omit [Fintype K] [Fintype R] in
lemma diag_one : diag (1 : Mat K) (1 : Mat R) = 1 :=
  Matrix.fromBlocks_one

lemma diag_unitary {A : Mat K} {B : Mat R} (hA : A ∈ unitary (Mat K))
    (hB : B ∈ unitary (Mat R)) : diag A B ∈ unitary (Mat (K ⊕ R)) := by
  rw [Unitary.mem_iff] at hA hB ⊢
  simp only [diag_star, diag_mul, hA.1, hA.2, hB.1, hB.2, diag_one, and_self]

end OAI.KervaireIncidenceCurrent
namespace OAI.KervaireUnitaryHomotopy
open scoped ContDiff
variable (B C : Type*) [CStarAlgebra B] [CStarAlgebra C]

/-- A smooth ambient representative of a smooth unitary-valued map. -/
structure UMap where
  toFun : B → C
  smooth : ContDiff ℝ ∞ toFun
  unitary : ∀ x : unitary B, toFun (x : B) ∈ unitary C

instance : CoeFun (UMap B C) (fun _ ↦ B → C) := ⟨UMap.toFun⟩

end OAI.KervaireUnitaryHomotopy
namespace IdentitySystem.Fixed
open OAI.KervaireIncidenceCurrent
variable {ι : Type} [Fintype ι] {K : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
abbrev Inputs (K : ι → Type) := ∀ i, Mat (K i)
abbrev PairSize (L : ι → Type) (i : ι) := L i ⊕ L i
omit [Fintype ι] in
lemma eval_unitary (X : unitary (Inputs K)) (i : ι) : X.val i ∈ unitary (Mat (K i)) :=
  ⟨congrFun X.property.1 i, congrFun X.property.2 i⟩

end IdentitySystem.Fixed
end

-- IdentitySystem.Blocks
section
/-! Block sums with repetitions and empty index types, allowing genuine coupling. -/

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]


open Matrix

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Every occurrence selects a row, with multiplicity allowed. -/
def blocksLinear (K : ι → Type) (row : A → ι) :
    Inputs K →ₗ[ℝ] Mat (Σ a, K (row a)) where
  toFun X := blockDiagonal' (fun a => X (row a))
  map_add' X Z := blockDiagonal'_add (fun a => X (row a)) (fun a => Z (row a))
  map_smul' c X := blockDiagonal'_smul c (fun a => X (row a))

def repeatBlocks (K : ι → Type) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (row : A → ι) : UMap (Inputs K) (Mat (Σ a, K (row a))) where
  toFun := blocksLinear K row
  smooth := (blocksLinear K row).toContinuousLinearMap.contDiff
  unitary X := by
    have h₁ : (fun a => star (X.val (row a)) * X.val (row a)) =
        (1 : ∀ a, Mat (K (row a))) := funext (fun a => (eval_unitary X (row a)).1)
    have h₂ : (fun a => X.val (row a) * star (X.val (row a))) =
        (1 : ∀ a, Mat (K (row a))) := funext (fun a => (eval_unitary X (row a)).2)
    change blockDiagonal' (fun a => X.val (row a)) ∈ unitary _
    constructor
    · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
      exact (congrArg blockDiagonal' h₁).trans blockDiagonal'_one
    · rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
      exact (congrArg blockDiagonal' h₂).trans blockDiagonal'_one

end IdentitySystem.Fixed
end
end

-- OAI.GroupTheory.Kervaire.FixedSpaces
section
-- This local excerpt ends after the fixed-space results. The subsequent
-- spectral phase lemma depends on a separate operator library.


namespace OAI

noncomputable section

open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set Filter
open scoped Topology ContDiff
open Matrix

namespace KervaireFixed

section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def fixedDim (M : Matrix I I ℂ) := Module.finrank ℂ (LinearMap.ker (M.mulVecLin - LinearMap.id))
lemma mulVecLin_sub_one (M : Matrix I I ℂ) :
    (M-1).mulVecLin = M.mulVecLin - LinearMap.id := by
  ext v i
  simp

lemma fixedDim_reindex (e : I ≃ J) (M : Matrix I I ℂ) :
    fixedDim (Matrix.reindex e e M) = fixedDim M := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (M - 1).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker ((Matrix.reindex e e M) - 1).mulVecLin
  have hm : (Matrix.reindex e e M) - 1 = Matrix.reindex e e (M - 1) := by
    change (Matrix.reindexAlgEquiv ℂ ℂ e) M - 1 = (Matrix.reindexAlgEquiv ℂ ℂ e) (M-1)
    rw [map_sub,map_one]
  have hr := Matrix.rank_reindex e e (M-1)
  change Module.finrank ℂ (LinearMap.range ((Matrix.reindex e e (M-1)).mulVecLin)) =
    Module.finrank ℂ (LinearMap.range (M-1).mulVecLin) at hr
  rw [← hm] at hr
  rw [mulVecLin_sub_one] at h1 h2 hr
  rw [mulVecLin_sub_one] at hr
  rw [hr] at h2
  have hc := Fintype.card_congr e
  simp only [Module.finrank_fintype_fun_eq_card] at h1 h2
  unfold fixedDim
  omega
end

open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev fixedSpace (M : Matrix I I ℂ) := LinearMap.ker (M.mulVecLin - LinearMap.id)
omit [DecidableEq I] in
@[simp] lemma mem_fixedSpace (M : Matrix I I ℂ) (v : I → ℂ) :
    v ∈ fixedSpace M ↔ M.mulVec v = v := by
  simp [fixedSpace, LinearMap.mem_ker, sub_eq_zero]

lemma fixed_star {M : Matrix I I ℂ} (hM : M ∈ unitary (Matrix I I ℂ))
    {v : I → ℂ} (hv : M.mulVec v = v) : (star M).mulVec v = v := by
  calc
    (star M).mulVec v = (star M).mulVec (M.mulVec v) := congrArg _ hv.symm
    _ = v := by rw [mulVec_mulVec, hM.1, one_mulVec]

/-- Both traversal blocks have the same fixed space dimension, without a
spectral-theorem assumption or a nonzero complement assumption. -/
def doubleFixedMap (D P : unitary (Matrix I I ℂ)) :
    (fixedSpace ((D : Matrix I I ℂ) * (P : Matrix I I ℂ)) × fixedSpace ((D : Matrix I I ℂ) * (P : Matrix I I ℂ))) →ₗ[ℂ]
      fixedSpace ((fromBlocks 0 (D : Matrix I I ℂ) (star D : Matrix I I ℂ) 0) *
        (fromBlocks 0 (star P : Matrix I I ℂ) (P : Matrix I I ℂ) 0)) where
  toFun v := ⟨Sum.elim (v.1 : I → ℂ) ((star D : Matrix I I ℂ).mulVec v.2),by
    rw [mem_fixedSpace]
    have h1 := (mem_fixedSpace _ _).mp v.1.property
    have h2 := fixed_star (mul_mem D.property P.property) ((mem_fixedSpace _ _).mp v.2.property)
    simp only [star_mul] at h2
    rw [fromBlocks_multiply]
    simp only [zero_mul,mul_zero,zero_add,add_zero]
    rw [fromBlocks_mulVec]
    simp only [zero_mulVec,add_zero,zero_add]
    funext i
    cases i with
    | inl i => simpa using congrFun h1 i
    | inr i =>
      change ((star D : Matrix I I ℂ) * (star P : Matrix I I ℂ)).mulVec
        ((star D : Matrix I I ℂ).mulVec v.2) i = ((star D : Matrix I I ℂ).mulVec v.2) i
      have hh := congrArg ((star D : Matrix I I ℂ).mulVec) h2
      simpa only [mulVec_mulVec, mul_assoc] using congrFun hh i⟩
  map_add' v w := by
    apply Subtype.ext
    funext i
    cases i <;> simp [mulVec_add]
  map_smul' c v := by
    apply Subtype.ext
    funext i
    cases i <;> simp [mulVec_smul]

lemma doubleFixedMap_injective (D P : unitary (Matrix I I ℂ)) :
    Function.Injective (doubleFixedMap D P) := by
  intro v w h
  have hh := congrArg Subtype.val h
  have h1 : (v.1 : I → ℂ) = w.1 := funext fun i ↦ congrFun hh (Sum.inl i)
  have h2 : (star D : Matrix I I ℂ).mulVec v.2 = (star D : Matrix I I ℂ).mulVec w.2 :=
    funext fun i ↦ congrFun hh (Sum.inr i)
  have hi := congrArg (D : Matrix I I ℂ).mulVec h2
  simp only [mulVec_mulVec] at hi
  exact Prod.ext (Subtype.ext h1) (Subtype.ext (by simpa [D.property.2] using hi))

lemma two_mul_fixedDim_le (D P : unitary (Matrix I I ℂ)) :
    2 * fixedDim ((D : Matrix I I ℂ) * (P : Matrix I I ℂ)) ≤
      fixedDim ((fromBlocks 0 (D : Matrix I I ℂ) (star D : Matrix I I ℂ) 0) *
        (fromBlocks 0 (star P : Matrix I I ℂ) (P : Matrix I I ℂ) 0)) := by
  have h := LinearMap.finrank_le_finrank_of_injective (doubleFixedMap_injective D P)
  simpa only [Module.finrank_prod, ← two_mul, fixedDim, fixedSpace] using h
end KervaireFixed

end

end OAI
end

-- IdentitySystem.Doubling
section
/-!
For the passage back to a diagram, a row acts on the coordinates for both
letter signs. First put the fixed vectors into disjoint coordinate blocks.
Then apply the one-block doubling lemma before summing the dimensions.
-/

noncomputable section

open OAI OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open scoped ContDiff Matrix.Norms.L2Operator

namespace IdentitySystem.Fixed

variable {ι : Type} [Fintype ι] {K R L : ι → Type}
  [∀ i, Fintype (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (R i)] [∀ i, DecidableEq (L i)]


open Matrix OAI.KervaireFixed

section
variable [DecidableEq ι] {D : ι → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

omit [∀ i, DecidableEq (D i)] in
private lemma mulVec_sigma (M : ∀ i, Mat (D i)) (x : ∀ i, D i → ℂ) (i : ι) (d : D i) :
    (blockDiagonal' M).mulVec (fun y => x y.1 y.2) ⟨i,d⟩ = (M i).mulVec (x i) d := by
  simp only [mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    exact Finset.sum_eq_zero fun k _ => by
      rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]

omit [∀ i, DecidableEq (D i)] in
theorem fixedDim_sum_le (M : ∀ i, Mat (D i)) :
    ∑ i, fixedDim (M i) ≤ fixedDim (blockDiagonal' M) := by
  let f : (∀ i, fixedSpace (M i)) →ₗ[ℂ] fixedSpace (blockDiagonal' M) :=
    { toFun := fun x => ⟨fun y => (x y.1).val y.2, by
        rw [mem_fixedSpace]
        funext ⟨i,d⟩
        exact (mulVec_sigma M (fun j => (x j).val) i d).trans
          (congrFun ((mem_fixedSpace _ _).mp (x i).property) d)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y he
    exact funext fun i => Subtype.ext (funext fun d =>
      congrFun (congrArg Subtype.val he) ⟨i,d⟩)
  have he := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi_fintype] at he
  exact he

/-- The factor on both orientations of one variable. -/
def bothSigns {E : Type} [Fintype E] [DecidableEq E] (B Y : unitary (Mat E)) :
    Mat (E ⊕ E) :=
  fromBlocks 0 B.val (star B.val) 0 * fromBlocks 0 (star Y.val) Y.val 0

/-- Reassemble any collection of single-sign fixed-dimension bounds. -/
theorem sum_doubled (B Y : ∀ j, unitary (Mat (D j))) (k : ι → ℕ)
    (h : ∀ j, k j ≤ fixedDim ((B j).val * (Y j).val)) :
    2 * (∑ j, k j) ≤ fixedDim (blockDiagonal' (fun j => bothSigns (B j) (Y j))) := by
  rw [Finset.mul_sum]
  apply le_trans _ (fixedDim_sum_le (fun j => bothSigns (B j) (Y j)))
  exact Finset.sum_le_sum fun j _ =>
    (Nat.mul_le_mul_left 2 (h j)).trans (two_mul_fixedDim_le (B j) (Y j))

end

def mixUnitary (X : unitary (Inputs K)) (U : ∀ i, UMap (Inputs K) (Mat (L i))) (j : ι) :
    unitary (Mat (K j ⊕ PairSize L j)) :=
  ⟨KervaireIncidenceCurrent.diag (X.val j) (KervaireIncidenceCurrent.diag (U j X.val) (star (U j X.val))),
   diag_unitary (eval_unitary X j) (diag_unitary ((U j).unitary X)
     (Unitary.star_mem_iff.mpr ((U j).unitary X)))⟩


theorem fixed_lower_bound_all (hfix : OMA.R_mo_265770_R2.H1) [DecidableEq ι]
    (U : ∀ i, UMap (Inputs K) (Mat (L i))) (Y : ∀ j, unitary (Mat (K j ⊕ PairSize L j))) :
    ∃ X : unitary (Inputs K), 2 * (∑ j, Fintype.card (K j)) ≤
      fixedDim (blockDiagonal' (fun j => bothSigns (mixUnitary X U j) (Y j))) := by
  obtain ⟨X,hX⟩ := hfix ι K L (fun j => (U j).toFun)
    (fun j => (U j).smooth) (fun j => (U j).unitary) Y
  exact ⟨X, sum_doubled (mixUnitary X U) Y (fun j => Fintype.card (K j)) hX⟩
end IdentitySystem.Fixed
end
end

-- IdentitySystem.Mixer
section
/-!
The mixer on dart coordinates. In each summand the two halves correspond
to the exponents +1 and -1, independently of the orientation of the disk.
-/

noncomputable section
namespace IdentitySystem.Fixed
open Matrix OAI.KervaireIncidenceCurrent OAI.KervaireFixed OAI.KervaireUnitaryHomotopy
open scoped Matrix.Norms.L2Operator

variable {ι D : Type} [DecidableEq ι] [Fintype ι] [Fintype D] [DecidableEq D]
  {E K L : ι → Type}
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

def exchange {T : Type} (P : Mat T) : Mat (T ⊕ T) := fromBlocks 0 P (star P) 0

lemma exchange_star {T : Type} (P : Mat T) : star (exchange P) = exchange P := by
  simp [exchange, star_eq_conjTranspose, fromBlocks_conjTranspose]

lemma exchange_sq {T : Type} [Fintype T] [DecidableEq T] (P : unitary (Mat T)) :
    exchange P.val * exchange P.val = 1 := by
  simp only [exchange, fromBlocks_multiply, zero_mul, mul_zero, add_zero, zero_add]
  rw [P.property.2, P.property.1]
  exact fromBlocks_one

abbrev Doubled (E : ι → Type) := Σ i, E i ⊕ E i

def mixer (e : Doubled E ≃ D) (P : ∀ i, unitary (Mat (E i))) : Mat D :=
  Matrix.reindex e e (blockDiagonal' fun i => exchange (P i).val)

omit [Fintype D] [DecidableEq D] [Fintype ι] in
lemma mixer_star (e : Doubled E ≃ D) (P : ∀ i, unitary (Mat (E i))) :
    star (mixer e P) = mixer e P := by
  unfold mixer
  rw [star_eq_conjTranspose, conjTranspose_reindex, blockDiagonal'_conjTranspose]
  exact congrArg (fun M => Matrix.reindex e e (blockDiagonal' M))
    (funext fun i => exchange_star (P i).val)

lemma mixer_sq (e : Doubled E ≃ D) (P : ∀ i, unitary (Mat (E i))) :
    mixer e P * mixer e P = 1 := by
  let f := reindexAlgEquiv ℂ ℂ e
  let B := blockDiagonal' fun i => exchange (P i).val
  change f B * f B = 1
  rw [← map_mul]
  have h : B * B = 1 := by
    unfold B
    rw [← blockDiagonal'_mul]
    exact (congrArg blockDiagonal' (funext fun i => exchange_sq (P i))).trans blockDiagonal'_one
  rw [h, map_one]

lemma mixer_unitary (e : Doubled E ≃ D) (P : ∀ i, unitary (Mat (E i))) :
    mixer e P ∈ unitary (Mat D) := by
  rw [Unitary.mem_iff, mixer_star, mixer_sq]
  exact ⟨rfl,rfl⟩

/-- Reindexing the two factors does not change the dimension of their product's
fixed space. The second factor goes from the positive to the negative half. -/
theorem mixer_fixedDim (e : Doubled E ≃ D) (P Y : ∀ i, unitary (Mat (E i))) :
    fixedDim (mixer e P * Matrix.reindex e e
      (blockDiagonal' (fun i => fromBlocks 0 (star (Y i).val) (Y i).val 0))) =
      fixedDim (blockDiagonal' (fun i => bothSigns (P i) (Y i))) := by
  let f := reindexAlgEquiv ℂ ℂ e
  change fixedDim (f (blockDiagonal' (fun i => exchange (P i).val)) *
    f (blockDiagonal' (fun i => fromBlocks 0 (star (Y i).val) (Y i).val 0))) = _
  rw [← map_mul, ← blockDiagonal'_mul]
  exact fixedDim_reindex e (blockDiagonal' (fun i => bothSigns (P i) (Y i)))

abbrev Half (K L : ι → Type) (i : ι) := K i ⊕ PairSize L i

/-- Apply the simultaneous theorem once and transfer its bound to all darts. -/
theorem fixed_on_darts (hfix : OMA.R_mo_265770_R2.H1) (e : Doubled (Half K L) ≃ D)
    (U : ∀ i, UMap (Inputs K) (Mat (L i)))
    (Y : ∀ i, unitary (Mat (Half K L i))) :
    ∃ X : unitary (Inputs K), 2 * (∑ j, Fintype.card (K j)) ≤
      fixedDim (mixer e (mixUnitary X U) * Matrix.reindex e e
        (blockDiagonal' (fun i => fromBlocks 0 (star (Y i).val) (Y i).val 0))) := by
  obtain ⟨X,hX⟩ := fixed_lower_bound_all hfix U Y
  exact ⟨X, by rw [mixer_fixedDim]; exact hX⟩

end IdentitySystem.Fixed
end
end

-- IdentitySystem.LetterCoordinates
section
/-! Coordinate changes between row copies and variable blocks. Each unsigned
position belongs to one pair of opposite disks. Within one row, a positive
occurrence is paired with each negative occurrence of the same variable,
with a single extra positive occurrence on the diagonal. -/

noncomputable section
namespace IdentitySystem.Diagrams

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

/-- Positions of a given color and sign in a row as originally written. -/
abbrev Row.Occ (r : Row G m) (j : Fin m) (s : ℤ) :=
  {p : r.Pos // r.color p = j ∧ r.sign p = s}

theorem Row.exponent_occ (r : Row G m) (j : Fin m) :
    exponent r.word j =
      (Fintype.card (r.Occ j 1) : ℤ) - Fintype.card (r.Occ j (-1)) := by
  have term (p : r.Pos) : (if r.color p = j then r.sign p else 0) =
      (if r.color p = j ∧ r.sign p = 1 then 1 else 0) -
      (if r.color p = j ∧ r.sign p = -1 then 1 else 0) := by
    rcases r.unit p with hp | hp <;> by_cases he : r.color p = j <;> simp [hp, he]
  rw [r.exponent_word]
  simp only [term, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, Occ, Fintype.card_subtype]

namespace Letters
variable (rows : Fin m → Row G m) (K : Fin m → Type)

/-- Each positive dart is indexed by a row, a copy and a row position.
The same coordinates on the opposite disk give the corresponding negative dart. -/
abbrev Address := Σ i, K i × (rows i).Pos

/-- Positions with the indicated sign before reversing any disks. -/
abbrev Occurrences (j : Fin m) (s : ℤ) := Σ i, (rows i).Occ j s × K i

/-- One block for each negative occurrence in any row. -/
abbrev Aux (j : Fin m) := Σ i, (rows i).Occ j (-1)

abbrev auxRow (j : Fin m) (a : Aux rows j) : Fin m := a.1

abbrev AuxCopies (j : Fin m) := Σ a : Aux rows j, K (auxRow rows j a)

/-- The two equal summands are the paired positive and negative positions. -/
abbrev Half (j : Fin m) :=
  K j ⊕ AuxCopies rows K j ⊕ AuxCopies rows K j

def flatten (j : Fin m) :
    AuxCopies rows K j ≃ Occurrences rows K j (-1) :=
  (Equiv.sigmaAssoc (fun i (_ : (rows i).Occ j (-1)) => K i)).trans
    (Equiv.sigmaCongrRight fun _ => Equiv.sigmaEquivProd _ _)

variable {rows}
  (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
include hw in
theorem count_occ (i j : Fin m) :
    Fintype.card ((rows i).Occ j 1) =
      Fintype.card {_u : Unit // i = j} + Fintype.card ((rows i).Occ j (-1)) := by
  have h := (rows i).exponent_occ j
  rw [hw] at h
  by_cases e : i = j
  · simp [e] at h ⊢
    omega
  · simp [e] at h ⊢
    omega

def matchOcc (i j : Fin m) :
    ({_u : Unit // i = j} ⊕ (rows i).Occ j (-1)) ≃ (rows i).Occ j 1 :=
  Fintype.equivOfCardEq ((Fintype.card_sum).trans (count_occ hw i j).symm)

def diagonal (j : Fin m) :
    K j ≃ (Σ i, {_u : Unit // i = j} × K i) where
  toFun k := ⟨j, ⟨(), rfl⟩, k⟩
  invFun x := x.2.1.property ▸ x.2.2
  left_inv _ := rfl
  right_inv := by rintro ⟨i, ⟨⟨⟩, rfl⟩, k⟩; rfl

/-- The unmatched diagonal positions and all matched positions account
for exactly the positive occurrences. The choices depend only on positions. -/
def positive (j : Fin m) :
    (K j ⊕ Occurrences rows K j (-1)) ≃ Occurrences rows K j 1 :=
  ((diagonal K j).sumCongr (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib _ _).symm.trans
      (Equiv.sigmaCongrRight fun i =>
        (Equiv.sumProdDistrib _ _ _).symm.trans
          ((matchOcc hw i j).prodCongr (Equiv.refl (K i)))))

theorem positive_extra (j : Fin m) (k : K j) :
    positive K hw j (.inl k) =
      ⟨j, matchOcc hw j j (.inl ⟨(),rfl⟩), k⟩ := rfl

theorem positive_pair (j i : Fin m) (p : (rows i).Occ j (-1)) (k : K i) :
    positive K hw j (.inr ⟨i,p,k⟩) =
      ⟨i, matchOcc hw i j (.inr p), k⟩ := rfl

def forget {j : Fin m} {s : ℤ} (x : Occurrences rows K j s) : Address rows K :=
  ⟨x.1, x.2.2, x.2.1.val⟩

def untag (r : Fin m → Row G m) :
    (Σ j, Occurrences r K j 1 ⊕ Occurrences r K j (-1)) ≃ Address r K where
  toFun x := Sum.elim (forget K) (forget K) x.2
  invFun x := ⟨(r x.1).color x.2.2, if h : (r x.1).sign x.2.2 = 1 then
    .inl ⟨x.1, ⟨x.2.2, rfl, h⟩, x.2.1⟩ else
    .inr ⟨x.1, ⟨x.2.2, rfl, ((r x.1).unit _).resolve_left h⟩, x.2.1⟩⟩
  left_inv := by
    rintro ⟨j, ⟨i,⟨p,hc,hs⟩,k⟩ | ⟨i,⟨p,hc,hs⟩,k⟩⟩
    · subst j
      simp [forget, hs]
    · subst j
      simp [forget, hs]
  right_inv := by
    rintro ⟨i,k,p⟩
    dsimp
    split <;> rfl

/-- The first two blocks give positive occurrences. The last gives negative
occurrences, in the same order as their partners in the second block. -/
def byColor : (Σ j, Half rows K j) ≃ Address rows K :=
  (Equiv.sigmaCongrRight fun j =>
    ((Equiv.refl (K j)).sumCongr ((flatten rows K j).sumCongr (flatten rows K j))).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((positive K hw j).sumCongr (Equiv.refl _)))).trans (untag K rows)

theorem byColor_extra (j : Fin m) (k : K j) :
    byColor K hw ⟨j, .inl k⟩ = ⟨j, k, (matchOcc hw j j (.inl ⟨(),rfl⟩)).val⟩ := rfl

theorem byColor_first (j i : Fin m) (p : (rows i).Occ j (-1)) (k : K i) :
    byColor K hw ⟨j, .inr (.inl ⟨⟨i,p⟩,k⟩)⟩ =
      ⟨i, k, (matchOcc hw i j (.inr p)).val⟩ := rfl

theorem byColor_second (j i : Fin m) (p : (rows i).Occ j (-1)) (k : K i) :
    byColor K hw ⟨j, .inr (.inr ⟨⟨i,p⟩,k⟩)⟩ = ⟨i, k, p.val⟩ := rfl

theorem byColor_color (j : Fin m) (x : Half rows K j) :
    let a := byColor K hw ⟨j,x⟩
    (rows a.1).color a.2.2 = j := by
  rcases x with k | ⟨⟨i,p⟩,k⟩ | ⟨⟨i,p⟩,k⟩
  · exact (matchOcc hw j j (.inl ⟨(),rfl⟩)).property.1
  · exact (matchOcc hw i j (.inr p)).property.1
  · exact p.property.1

def forward {K : Fin m → Type} (a : Address rows K) : Prop :=
  (rows a.1).sign a.2.2 = 1

instance {K : Fin m → Type} (a : Address rows K) : Decidable (forward a) :=
  inferInstanceAs (Decidable ((rows a.1).sign a.2.2 = 1))

def chooseDisk (r : Fin m → Row G m) :
    (Address r K ⊕ Address r K) ≃ (Address r K ⊕ Address r K) :=
  let f : (Address r K ⊕ Address r K) → (Address r K ⊕ Address r K) :=
    Sum.elim (fun a => if forward a then .inl a else .inr a)
      (fun a => if forward a then .inr a else .inl a)
  have h : Function.Involutive f := by
    rintro (a|a) <;> by_cases he : forward a <;> simp [f, he]
  ⟨f, f, h, h⟩

/-- Two signs of each variable, ordered by identical copy coordinates.
The output summands are the two disk orientations. -/
def signed : (Σ j, Half rows K j ⊕ Half rows K j) ≃
    (Address rows K ⊕ Address rows K) :=
  (Equiv.sigmaSumDistrib _ _).trans
    (((byColor K hw).sumCongr (byColor K hw)).trans (chooseDisk K rows))

theorem signed_pos (j : Fin m) (x : Half rows K j) :
    let a := byColor K hw ⟨j,x⟩
    signed K hw ⟨j,.inl x⟩ = if forward a then .inl a else .inr a := rfl

theorem signed_neg (j : Fin m) (x : Half rows K j) :
    let a := byColor K hw ⟨j,x⟩
    signed K hw ⟨j,.inr x⟩ = if forward a then .inr a else .inl a := rfl

end Letters

namespace ClosedDiagram
variable (C : ClosedDiagram rows D V) [Fintype D] [Fintype V]
  (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)

abbrev Fiber (i : Fin m) (s : ℤ) :=
  {v : V // C.atlas.row v = i ∧ C.atlas.orient v = s}

def plus (i : Fin m) : C.Copies i ≃ C.Fiber i 1 :=
  (Fintype.equivFinOfCardEq (α := C.Fiber i 1) (n := diskCount C.atlas.row C.atlas.orient i 1)
    (Fintype.card_subtype _)).symm

def minus (i : Fin m) : C.Copies i ≃ C.Fiber i (-1) :=
  (Fintype.equivFinOfCardEq (α := C.Fiber i (-1)) (n := diskCount C.atlas.row C.atlas.orient i 1)
    ((Fintype.card_subtype _).trans (C.balance hw i).symm)).symm

def diskEquiv : (Σ i, C.Copies i ⊕ C.Copies i) ≃ V := by
  let f : (Σ i, C.Copies i ⊕ C.Copies i) → V := fun x =>
    Sum.elim (fun k => (C.plus x.1 k).val) (fun k => (C.minus hw x.1 k).val) x.2
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_surjective_and_card f).mpr
  constructor
  · intro v
    rcases C.atlas.polarity v with hv | hv
    · let u : C.Fiber (C.atlas.row v) 1 := ⟨v,rfl,hv⟩
      exact ⟨⟨_, .inl ((C.plus _).symm u)⟩,
        congrArg Subtype.val ((C.plus _).apply_symm_apply u)⟩
    · let u : C.Fiber (C.atlas.row v) (-1) := ⟨v,rfl,hv⟩
      exact ⟨⟨_, .inr ((C.minus hw _).symm u)⟩,
        congrArg Subtype.val ((C.minus hw _).apply_symm_apply u)⟩
  · have h := C.signed_vertex_count hw
    rw [Nat.card_eq_fintype_card] at h
    simp only [Fintype.card_sigma, Fintype.card_sum, Finset.sum_add_distrib,
      Copies, Fintype.card_fin, h, two_mul]

theorem diskEquiv_row (i : Fin m) (k : C.Copies i ⊕ C.Copies i) :
    C.atlas.row (C.diskEquiv hw ⟨i,k⟩) = i := by
  cases k with
  | inl k => exact (C.plus i k).property.1
  | inr k => exact (C.minus hw i k).property.1

theorem diskEquiv_pos (i : Fin m) (k : C.Copies i) :
    C.atlas.orient (C.diskEquiv hw ⟨i,.inl k⟩) = 1 :=
  (C.plus i k).property.2

theorem diskEquiv_neg (i : Fin m) (k : C.Copies i) :
    C.atlas.orient (C.diskEquiv hw ⟨i,.inr k⟩) = -1 :=
  (C.minus hw i k).property.2

open Letters

def retag {i : Fin m} {v : V} (h : C.atlas.row v = i) :
    (rows i).Pos ≃ (rows (C.atlas.row v)).Pos :=
  finCongr (congrArg (fun j => (rows j).n + 1) h.symm)

/-- Row coordinates give the two oppositely oriented copies of a row in
the same order, so the operator exchanging copies acts position by position. -/
def addressEquiv : (Address rows C.Copies ⊕ Address rows C.Copies) ≃ D :=
  let e : (Address rows C.Copies ⊕ Address rows C.Copies) ≃
      (Σ i, (C.Copies i ⊕ C.Copies i) × (rows i).Pos) :=
    (Equiv.sigmaSumDistrib _ _).symm.trans
      (Equiv.sigmaCongrRight fun _ => (Equiv.sumProdDistrib _ _ _).symm)
  let f : (Σ i, (C.Copies i ⊕ C.Copies i) × (rows i).Pos) ≃
      (Σ x : (Σ i, C.Copies i ⊕ C.Copies i), (rows x.1).Pos) :=
    (Equiv.sigmaCongrRight fun _ => (Equiv.sigmaEquivProd _ _).symm).trans
      (Equiv.sigmaAssoc (fun i (_ : C.Copies i ⊕ C.Copies i) => (rows i).Pos)).symm
  let g : (Σ x : (Σ i, C.Copies i ⊕ C.Copies i), (rows x.1).Pos) ≃
      (Σ v, (rows (C.atlas.row v)).Pos) :=
    Equiv.sigmaCongr (C.diskEquiv hw) (fun x => C.retag (C.diskEquiv_row hw x.1 x.2))
  ((e.trans f).trans g).trans (Equiv.ofBijective C.atlas.disk ⟨C.atlas.disk.injective, C.cover⟩)

omit [Fintype D] [Fintype V] in
private theorem retag_disk {i : Fin m} {v : V} (h : C.atlas.row v = i)
    {s : ℤ} (hs : C.atlas.orient v = s) (p : (rows i).Pos) :
    let d := fun j => C.atlas.disk ⟨v, C.retag h j⟩
    C.ribbon.color (d p) = (rows i).color p ∧
    C.ribbon.sign (d p) = s * (rows i).sign p ∧
    C.ribbon.coeff (d p) = (if s = 1 then (rows i).coeff p else
      ((rows i).coeff ((rows i).prev p))⁻¹) ∧
    C.ribbon.σ (d p) = d (if s = 1 then (rows i).next p else (rows i).prev p) := by
  subst i s
  exact ⟨C.atlas.color v p, C.atlas.sign v p, C.atlas.corner v p, C.atlas.next v p⟩

theorem address_pos (i : Fin m) (k : C.Copies i) (p : (rows i).Pos) :
    let d := fun j => C.addressEquiv hw (.inl ⟨i,k,j⟩)
    C.ribbon.color (d p) = (rows i).color p ∧
    C.ribbon.sign (d p) = (rows i).sign p ∧
    C.ribbon.coeff (d p) = (rows i).coeff p ∧
    C.ribbon.σ (d p) = d ((rows i).next p) := by
  have h := C.retag_disk (C.diskEquiv_row hw i (.inl k)) (C.diskEquiv_pos hw i k) p
  simp only [one_mul, ↓reduceIte] at h
  exact h

theorem address_neg (i : Fin m) (k : C.Copies i) (p : (rows i).Pos) :
    let d := fun j => C.addressEquiv hw (.inr ⟨i,k,j⟩)
    C.ribbon.color (d p) = (rows i).color p ∧
    C.ribbon.sign (d p) = -(rows i).sign p ∧
    C.ribbon.coeff (d p) = ((rows i).coeff ((rows i).prev p))⁻¹ ∧
    C.ribbon.σ (d p) = d ((rows i).prev p) := by
  have h := C.retag_disk (C.diskEquiv_row hw i (.inr k)) (C.diskEquiv_neg hw i k) p
  simp only [neg_one_mul, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] at h
  exact h

/-- Coordinate system for the final block diagonal matrix. Unused rows
contribute no copies, but all variable blocks remain present. -/
def letterEquiv : (Σ j, Half rows C.Copies j ⊕ Half rows C.Copies j) ≃ D :=
  (signed C.Copies hw).trans (C.addressEquiv hw)

theorem letter_pos (j : Fin m) (x : Half rows C.Copies j) :
    let d := C.letterEquiv hw ⟨j,.inl x⟩
    C.ribbon.color d = j ∧ C.ribbon.sign d = 1 := by
  let a := byColor C.Copies hw ⟨j,x⟩
  have h : (rows a.1).color a.2.2 = j := byColor_color C.Copies hw j x
  change C.ribbon.color (C.addressEquiv hw (signed C.Copies hw ⟨j,.inl x⟩)) = j ∧
    C.ribbon.sign (C.addressEquiv hw (signed C.Copies hw ⟨j,.inl x⟩)) = 1
  rw [signed_pos]
  split
  · rename_i ha
    have hp := C.address_pos hw a.1 a.2.1 a.2.2
    exact ⟨hp.1.trans h, hp.2.1.trans ha⟩
  · rename_i ha
    have hn := C.address_neg hw a.1 a.2.1 a.2.2
    exact ⟨hn.1.trans h, hn.2.1.trans (by rw [((rows a.1).unit _).resolve_left ha, neg_neg])⟩

theorem letter_neg (j : Fin m) (x : Half rows C.Copies j) :
    let d := C.letterEquiv hw ⟨j,.inr x⟩
    C.ribbon.color d = j ∧ C.ribbon.sign d = -1 := by
  let a := byColor C.Copies hw ⟨j,x⟩
  have h : (rows a.1).color a.2.2 = j := byColor_color C.Copies hw j x
  change C.ribbon.color (C.addressEquiv hw (signed C.Copies hw ⟨j,.inr x⟩)) = j ∧
    C.ribbon.sign (C.addressEquiv hw (signed C.Copies hw ⟨j,.inr x⟩)) = -1
  rw [signed_neg]
  split
  · rename_i ha
    have hn := C.address_neg hw a.1 a.2.1 a.2.2
    exact ⟨hn.1.trans h, hn.2.1.trans (congrArg Neg.neg ha)⟩
  · rename_i ha
    have hp := C.address_pos hw a.1 a.2.1 a.2.2
    exact ⟨hp.1.trans h, hp.2.1.trans (((rows a.1).unit _).resolve_left ha)⟩

theorem band_partner (j : Fin m) (x : Half rows C.Copies j) :
    ∃ y : Half rows C.Copies j, C.ribbon.θ (C.letterEquiv hw ⟨j,.inl x⟩) =
      C.letterEquiv hw ⟨j,.inr y⟩ := by
  obtain ⟨⟨k,y|y⟩, e⟩ := (C.letterEquiv hw).surjective
    (C.ribbon.θ (C.letterEquiv hw ⟨j,.inl x⟩))
  · have hs := congrArg C.ribbon.sign e
    rw [C.ribbon.opposite, (C.letter_pos hw k y).2, (C.letter_pos hw j x).2] at hs
    omega
  · have hc := congrArg C.ribbon.color e
    rw [C.ribbon.sameColor, (C.letter_neg hw k y).1, (C.letter_pos hw j x).1] at hc
    subst k
    exact ⟨y,e.symm⟩

/-- In the two halves for a variable, the band involution is a permutation
from the positive half to the negative half, followed on return by its inverse. -/
def bands (j : Fin m) : Equiv.Perm (Half rows C.Copies j) := by
  let f := fun x => (C.band_partner hw j x).choose
  apply Equiv.ofBijective f
  refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩
  intro x y he
  have h := (C.band_partner hw j x).choose_spec
  change C.ribbon.θ _ = C.letterEquiv hw ⟨j,.inr (f x)⟩ at h
  rw [he, ← (C.band_partner hw j y).choose_spec] at h
  have hx := (C.letterEquiv hw).injective (C.ribbon.θ.injective h)
  exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj hx).2)

theorem bands_pos (j : Fin m) (x : Half rows C.Copies j) :
    C.ribbon.θ (C.letterEquiv hw ⟨j,.inl x⟩) =
      C.letterEquiv hw ⟨j,.inr (C.bands hw j x)⟩ :=
  (C.band_partner hw j x).choose_spec

theorem bands_neg (j : Fin m) (x : Half rows C.Copies j) :
    C.ribbon.θ (C.letterEquiv hw ⟨j,.inr x⟩) =
      C.letterEquiv hw ⟨j,.inl ((C.bands hw j).symm x)⟩ := by
  have h := C.bands_pos hw j ((C.bands hw j).symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, C.ribbon.involutive]

end ClosedDiagram
end IdentitySystem.Diagrams
end
end

-- OAI.GroupTheory.Kervaire.Traversal
section
-- Excerpt for the weighted band permutation, independent of spectral analysis.



namespace OAI
noncomputable section

namespace KervaireMatrix
open Matrix
open scoped Classical
variable {D : Type*} [Fintype D]

/-- The exact scalar weighted permutation attached to the oriented bands. -/
def monomial (θ : Equiv.Perm D) (u : D → ℂ) : Matrix D D ℂ :=
  fun i j ↦ if i = θ j then u j else 0

@[simp] lemma monomial_mul (θ τ : Equiv.Perm D) (u v : D → ℂ) :
    monomial θ u * monomial τ v = monomial (θ*τ) (fun j ↦ u (τ j)*v j) := by
  ext i j
  simp only [Matrix.mul_apply,monomial]
  rw [Finset.sum_eq_single (τ j)]
  · simp only
    change (if i = θ (τ j) then u (τ j) else 0) * v j =
      if i = θ (τ j) then u (τ j)*v j else 0
    split_ifs <;> simp
  · intro k _ hk
    simp [hk]
  · simp

omit [Fintype D] in
@[simp] lemma monomial_one [DecidableEq D] : monomial (Equiv.refl D) (fun _ ↦ 1) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [monomial,Matrix.one_apply,h]

omit [Fintype D] in
lemma monomial_star (θ : Equiv.Perm D) (u : D → ℂ) :
    star (monomial θ u) = monomial θ⁻¹ (fun j ↦ star (u (θ⁻¹ j))) := by
  ext i j
  simp only [Matrix.star_apply,monomial]
  by_cases h : j = θ i
  · subst j
    simp
  · have h' : i ≠ θ⁻¹ j := by
      intro he
      apply h
      simp [he]
    change i ≠ θ.symm j at h'
    simp [h,h']

lemma monomial_unitary [DecidableEq D] (θ : Equiv.Perm D) (u : D → ℂ)
    (hu : ∀ d, u d ∈ unitary ℂ) : monomial θ u ∈ unitary (Matrix D D ℂ) := by
  rw [Unitary.mem_iff,monomial_star,monomial_mul,monomial_mul]
  constructor
  · simp only [inv_mul_cancel]
    change monomial (Equiv.refl D) (fun j ↦ star (u (θ.symm (θ j))) * u j) = 1
    simpa only [Equiv.symm_apply_apply,funext (fun j ↦ (hu j).1)] using monomial_one (D := D)
  · simp only [mul_inv_cancel]
    change monomial (Equiv.refl D) (fun j ↦ u (θ.symm j) * star (u (θ.symm j))) = 1
    simpa only [funext (fun j ↦ (hu (θ.symm j)).2)] using monomial_one (D := D)

omit [Fintype D] in
lemma monomial_selfadjoint (θ : Equiv.Perm D) (hθ : ∀ d, θ (θ d) = d)
    (u : D → ℂ) (hu : ∀ d, u (θ d) = star (u d)) :
    star (monomial θ u) = monomial θ u := by
  have hi : θ⁻¹ = θ := by ext d; exact (θ.injective (by simp [hθ]))
  rw [monomial_star,hi]
  congr 1
  ext d
  simp [hu]

end KervaireMatrix

end
end OAI
end

-- IdentitySystem.BandMatrix
section
/-! The weighted band matrix in the two letter signs of each variable. -/

noncomputable section
namespace IdentitySystem.Diagrams
open OAI.KervaireMatrix Matrix Letters

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

/-- The positive-to-negative block is the weighted permutation defined by
the bands of this color. Self-adjointness determines the reverse block. -/
theorem ClosedDiagram.band_matrix (C : ClosedDiagram rows D V)
    [Fintype D] [Fintype V] [DecidableEq D]
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
    (u : D → ℂ) (hu : ∀ d, u d ∈ unitary ℂ)
    (hs : ∀ d, u (C.ribbon.θ d) = star (u d)) :
    ∃ Y : ∀ j, unitary (Matrix (Half rows C.Copies j) (Half rows C.Copies j) ℂ),
      monomial C.ribbon.θ u = Matrix.reindex (C.letterEquiv hw) (C.letterEquiv hw)
        (blockDiagonal' (fun j => fromBlocks 0 (star (Y j).val) (Y j).val 0)) := by
  let Y := fun j => (⟨monomial (C.bands hw j) (fun y => u (C.letterEquiv hw ⟨j,.inl y⟩)),
      monomial_unitary _ _ (fun _ => hu _)⟩ :
    unitary (Matrix (Half rows C.Copies j) (Half rows C.Copies j) ℂ))
  have entry (j : Fin m) (x y : Half rows C.Copies j) :
      monomial C.ribbon.θ u (C.letterEquiv hw ⟨j,.inr x⟩) (C.letterEquiv hw ⟨j,.inl y⟩) =
        (Y j).val x y := by
    simp [Y, monomial, C.bands_pos]
  have color (j : Fin m) (x : Half rows C.Copies j ⊕ Half rows C.Copies j) :
      C.ribbon.color (C.letterEquiv hw ⟨j,x⟩) = j := by
    cases x with
    | inl x => exact (C.letter_pos hw j x).1
    | inr x => exact (C.letter_neg hw j x).1
  refine ⟨Y, Matrix.ext fun d e => ?_⟩
  obtain ⟨⟨j,x⟩,rfl⟩ := (C.letterEquiv hw).surjective d
  obtain ⟨⟨k,y⟩,rfl⟩ := (C.letterEquiv hw).surjective e
  simp only [Matrix.reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  by_cases h : j = k
  · subst k
    rw [blockDiagonal'_apply_eq]
    rcases x with x | x <;> rcases y with y | y
    · simp [monomial, C.bands_pos]
    · rw [← monomial_selfadjoint _ C.ribbon.involutive _ hs, Matrix.star_apply, entry]
      rfl
    · exact entry j x y
    · simp [monomial, C.bands_neg]
  · have hn : C.letterEquiv hw ⟨j,x⟩ ≠ C.ribbon.θ (C.letterEquiv hw ⟨k,y⟩) := by
      intro he
      exact h (by simpa only [C.ribbon.sameColor, color] using congrArg C.ribbon.color he)
    rw [blockDiagonal'_apply_ne _ _ _ h]
    simp [monomial, hn]

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.DiagramMixer
section
/-! The fixed-space estimate on the actual darts of a closed diagram. -/

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open OAI.KervaireIncidenceCurrent OAI.KervaireUnitaryHomotopy
open OAI.KervaireMatrix OAI.KervaireFixed OAI.KervaireSpectral
open scoped Matrix.Norms.L2Operator

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V) [Fintype V]

/-- At each negative occurrence in a row take one copy of its unknown. -/
def auxBlocks (j : Fin m) :
    UMap (Fixed.Inputs C.Copies) (Mat (Letters.AuxCopies rows C.Copies j)) :=
  Fixed.repeatBlocks C.Copies (Letters.auxRow rows j)

variable [Fintype D] (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)

def dartMixer (X : unitary (Fixed.Inputs C.Copies)) : Mat D :=
  Fixed.mixer (C.letterEquiv hw) (Fixed.mixUnitary X C.auxBlocks)

def bandOp (γ : D → ℝ) : Mat D :=
  monomial C.ribbon.θ (fun d => scalarRotation (γ d))

def bandProduct (X : unitary (Fixed.Inputs C.Copies)) (γ : D → ℝ) : Mat D :=
  C.dartMixer hw X * C.bandOp γ

theorem dartMixer_star (X : unitary (Fixed.Inputs C.Copies)) :
    star (C.dartMixer hw X) = C.dartMixer hw X :=
  Fixed.mixer_star _ _

omit [Fintype D] [Fintype V] in
theorem bandOp_star (γ : D → ℝ) (hγ : ∀ d, γ (C.ribbon.θ d) = -γ d) :
    star (C.bandOp γ) = C.bandOp γ :=
  monomial_selfadjoint _ C.ribbon.involutive _ (fun d => by rw [hγ, star_scalarRotation])

variable [DecidableEq D]

theorem dartMixer_sq (X : unitary (Fixed.Inputs C.Copies)) :
    C.dartMixer hw X * C.dartMixer hw X = 1 :=
  Fixed.mixer_sq _ _

theorem dartMixer_unitary (X : unitary (Fixed.Inputs C.Copies)) :
    C.dartMixer hw X ∈ unitary (Mat D) :=
  Fixed.mixer_unitary _ _

theorem bandProduct_unitary (X : unitary (Fixed.Inputs C.Copies)) (γ : D → ℝ) :
    C.bandProduct hw X γ ∈ unitary (Mat D) :=
  (unitary _).mul_mem (C.dartMixer_unitary hw X)
    (monomial_unitary _ _ fun d => scalarRotation_unitary (γ d))

/-- The mixer conjugates the product to its adjoint. -/
theorem bandProduct_conj (X : unitary (Fixed.Inputs C.Copies))
    (γ : D → ℝ) (hγ : ∀ d, γ (C.ribbon.θ d) = -γ d) :
    C.dartMixer hw X * C.bandProduct hw X γ * C.dartMixer hw X =
      star (C.bandProduct hw X γ) := by
  unfold bandProduct
  rw [← mul_assoc, C.dartMixer_sq, one_mul, star_mul, C.dartMixer_star, C.bandOp_star γ hγ]

/-- For each choice of phases on the bands there is a *single* mixer on all
row copies giving the required dimension on the actual dart coordinates. -/
theorem fixed_darts (hfix : OMA.R_mo_265770_R2.H1) (γ : D → ℝ) (hγ : ∀ d, γ (C.ribbon.θ d) = -γ d) :
    ∃ X : unitary (Fixed.Inputs C.Copies),
      2 * (∑ i, diskCount C.atlas.row C.atlas.orient i 1) ≤
        fixedDim (C.bandProduct hw X γ) := by
  obtain ⟨Y,hY⟩ := C.band_matrix hw (fun d => scalarRotation (γ d))
    (fun d => scalarRotation_unitary _) (fun d => by rw [hγ, star_scalarRotation])
  obtain ⟨X,hX⟩ := Fixed.fixed_on_darts hfix (K := C.Copies)
    (L := Letters.AuxCopies rows C.Copies) (C.letterEquiv hw) C.auxBlocks Y
  refine ⟨X, ?_⟩
  unfold bandProduct bandOp dartMixer
  rw [hY]
  simp only [Copies, Fintype.card_fin] at hX
  exact hX

end IdentitySystem.Diagrams.ClosedDiagram
end
end

-- IdentitySystem.MixerEntries
section
/-! In row coordinates the scalar mixer acts on the two copies of a
position by X and its adjoint. The order of the blocks in the original
matrix is by variable and letter sign. -/

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
open Matrix OAI.KervaireIncidenceCurrent Letters
open scoped Classical

private structure Slice {A K : Type} (M : Mat A) (p n : K → A) (X : Mat K) : Prop where
  entry : ∀ k l, M (p k) (n l) = X k l
  row : ∀ k y, (∀ l, n l ≠ y) → M (p k) y = 0
  col : ∀ l x, (∀ k, p k ≠ x) → M x (n l) = 0

namespace Slice
variable {A K B : Type} {M : Mat A} {p n : K → A} {X : Mat K}

private theorem full (X : Mat K) : Slice X id id X :=
  ⟨fun _ _ => rfl, fun _ y h => (h y rfl).elim, fun _ x h => (h x rfl).elim⟩

private theorem adj (h : Slice M p n X) : Slice (star M) n p (star X) where
  entry k l := by rw [Matrix.star_apply, h.entry, Matrix.star_apply]
  row k y hy := by rw [Matrix.star_apply, h.col k y hy, star_zero]
  col l x hx := by rw [Matrix.star_apply, h.row l x hx, star_zero]

private theorem upper (h : Slice M p n X) (N : Mat B) :
    Slice (OAI.KervaireIncidenceCurrent.diag M N)
      (fun k => .inl (p k)) (fun k => .inl (n k)) X where
  entry := h.entry
  row := by
    rintro k (y|y) hy
    · exact h.row k y (fun l he => hy l (congrArg Sum.inl he))
    · rfl
  col := by
    rintro l (x|x) hx
    · exact h.col l x (fun k he => hx k (congrArg Sum.inl he))
    · rfl

private theorem lower (h : Slice M p n X) (N : Mat B) :
    Slice (OAI.KervaireIncidenceCurrent.diag N M)
      (fun k => .inr (p k)) (fun k => .inr (n k)) X where
  entry := h.entry
  row := by
    rintro k (y|y) hy
    · rfl
    · exact h.row k y (fun l he => hy l (congrArg Sum.inr he))
  col := by
    rintro l (x|x) hx
    · rfl
    · exact h.col l x (fun k he => hx k (congrArg Sum.inr he))

private theorem exchange (h : Slice M p n X) :
    Slice (Fixed.exchange M) (fun k => .inl (p k)) (fun k => .inr (n k)) X where
  entry := h.entry
  row := by
    rintro k (y|y) hy
    · rfl
    · exact h.row k y (fun l he => hy l (congrArg Sum.inr he))
  col := by
    rintro l (x|x) hx
    · exact h.col l x (fun k he => hx k (congrArg Sum.inl he))
    · rfl

private theorem block {ι : Type} [DecidableEq ι] {E : ι → Type}
    (F : ∀ i, Mat (E i)) (i : ι) {p n : K → E i} (h : Slice (F i) p n X) :
    Slice (blockDiagonal' F) (fun k => ⟨i,p k⟩) (fun k => ⟨i,n k⟩) X where
  entry k l := by rw [blockDiagonal'_apply_eq, h.entry]
  row := by
    rintro k ⟨j,y⟩ hy
    by_cases e : i = j
    · subst j
      rw [blockDiagonal'_apply_eq]
      exact h.row k y (fun l he => hy l (congrArg (Sigma.mk i) he))
    · exact blockDiagonal'_apply_ne _ _ _ e
  col := by
    rintro l ⟨j,x⟩ hx
    by_cases e : j = i
    · subst j
      rw [blockDiagonal'_apply_eq]
      exact h.col l x (fun k he => hx k (congrArg (Sigma.mk i) he))
    · exact blockDiagonal'_apply_ne _ _ _ e

private theorem relabel (h : Slice M p n X) (e : A ≃ B) :
    Slice (Matrix.reindex e e M) (fun k => e (p k)) (fun k => e (n k)) X where
  entry k l := by simp only [Matrix.reindex_apply, submatrix_apply, Equiv.symm_apply_apply, h.entry]
  row k y hy := by
    obtain ⟨y,rfl⟩ := e.surjective y
    simp only [Matrix.reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exact h.row k y (fun l he => hy l (congrArg e he))
  col l x hx := by
    obtain ⟨x,rfl⟩ := e.surjective x
    simp only [Matrix.reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exact h.col l x (fun k he => hx k (congrArg e he))

end Slice

variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}
  (C : ClosedDiagram rows D V) [Fintype V] [Fintype D]
  (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
  (X : unitary (Fixed.Inputs C.Copies))

private def repeated (j : Fin m) : Mat (AuxCopies rows C.Copies j) :=
  blockDiagonal' (fun a : Aux rows j => X.val (auxRow rows j a))

private def returnBlock (j : Fin m) : Mat (Half rows C.Copies j) :=
  OAI.KervaireIncidenceCurrent.diag (X.val j)
    (OAI.KervaireIncidenceCurrent.diag (C.repeated X j) (star (C.repeated X j)))

private theorem lift_slice {K : Type} (j : Fin m) (f : K → Half rows C.Copies j)
    {N : Mat K} (h : Slice (C.returnBlock X j) f f N) :
    Slice (C.dartMixer hw X) (fun k => C.letterEquiv hw ⟨j,.inl (f k)⟩)
      (fun k => C.letterEquiv hw ⟨j,.inr (f k)⟩) N :=
  (Slice.block (fun t => Fixed.exchange (C.returnBlock X t)) j h.exchange).relabel
    (C.letterEquiv hw)

omit [Fintype D] in
private theorem copy_slice (j i : Fin m) (p : (rows i).Occ j (-1)) :
    Slice (C.repeated X j) (fun k => ⟨⟨i,p⟩,k⟩) (fun k => ⟨⟨i,p⟩,k⟩) (X.val i) :=
  Slice.block (fun a : Aux rows j => X.val (auxRow rows j a)) ⟨i,p⟩ (Slice.full _)

private theorem position (j i : Fin m) (p : (rows i).Pos)
    (f : C.Copies i → Half rows C.Copies j)
    (hf : ∀ k, byColor C.Copies hw ⟨j,f k⟩ = ⟨i,k,p⟩)
    (h : Slice (C.returnBlock X j) f f
      (if (rows i).sign p = 1 then X.val i else star (X.val i))) :
    Slice (C.dartMixer hw X) (fun k => C.addressEquiv hw (.inl ⟨i,k,p⟩))
      (fun k => C.addressEquiv hw (.inr ⟨i,k,p⟩)) (X.val i) := by
  have H := C.lift_slice hw X j f h
  have e (z) : C.letterEquiv hw z = C.addressEquiv hw (signed C.Copies hw z) := rfl
  simp only [e, signed_pos, signed_neg, hf] at H
  by_cases hp : (rows i).sign p = 1
  · simp only [forward, hp, ↓reduceIte] at H
    exact H
  · simp only [forward, hp, ↓reduceIte] at H
    have H' := H.adj
    rw [C.dartMixer_star, star_star] at H'
    exact H'

/-- Every row position gives the same block, including positions where
the two disk orientations are interchanged by the letter sign. -/
private theorem row_slice (i : Fin m) (p : (rows i).Pos) :
    Slice (C.dartMixer hw X) (fun k => C.addressEquiv hw (.inl ⟨i,k,p⟩))
      (fun k => C.addressEquiv hw (.inr ⟨i,k,p⟩)) (X.val i) := by
  suffices ∀ a : Address rows (fun _ => Unit),
      Slice (C.dartMixer hw X) (fun k => C.addressEquiv hw (.inl ⟨a.1,k,a.2.2⟩))
        (fun k => C.addressEquiv hw (.inr ⟨a.1,k,a.2.2⟩)) (X.val a.1) from this ⟨i,(),p⟩
  intro a
  obtain ⟨⟨j, _ | ⟨⟨t,q⟩,_⟩ | ⟨⟨t,q⟩,_⟩⟩, rfl⟩ :=
    (byColor (fun _ => Unit) hw).surjective a
  · rw [byColor_extra]
    refine C.position hw X j j _ Sum.inl (fun _ => rfl) ?_
    simp only [show (rows j).sign (matchOcc hw j j (.inl ⟨(),rfl⟩)).val = 1 from
      (matchOcc hw j j (.inl ⟨(),rfl⟩)).property.2, ↓reduceIte]
    exact (Slice.full (X.val j)).upper
      (OAI.KervaireIncidenceCurrent.diag (C.repeated X j) (star (C.repeated X j)))
  · rw [byColor_first]
    refine C.position hw X j t _ (fun k => .inr (.inl ⟨⟨t,q⟩,k⟩)) (fun _ => rfl) ?_
    simp only [(matchOcc hw t j (.inr q)).property.2, ↓reduceIte]
    exact ((C.copy_slice X j t q).upper (star (C.repeated X j))).lower (X.val j)
  · rw [byColor_second]
    refine C.position hw X j t _ (fun k => .inr (.inr ⟨⟨t,q⟩,k⟩)) (fun _ => rfl) ?_
    simp only [q.property.2, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    exact ((C.copy_slice X j t q).adj.lower (C.repeated X j)).lower (X.val j)

theorem mixer_pp (a b : Address rows C.Copies) :
    C.dartMixer hw X (C.addressEquiv hw (.inl a)) (C.addressEquiv hw (.inl b)) = 0 := by
  refine (C.row_slice hw X a.1 a.2.2).row a.2.1 _ (fun _ he => ?_)
  cases (C.addressEquiv hw).injective he

theorem mixer_nn (a b : Address rows C.Copies) :
    C.dartMixer hw X (C.addressEquiv hw (.inr a)) (C.addressEquiv hw (.inr b)) = 0 := by
  refine (C.row_slice hw X b.1 b.2.2).col b.2.1 _ (fun _ he => ?_)
  cases (C.addressEquiv hw).injective he

theorem mixer_pn_ne (a b : Address rows C.Copies) (h : a.1 ≠ b.1) :
    C.dartMixer hw X (C.addressEquiv hw (.inl a)) (C.addressEquiv hw (.inr b)) = 0 := by
  refine (C.row_slice hw X a.1 a.2.2).row a.2.1 _ (fun _ he => h ?_)
  have e := Sum.inr.inj ((C.addressEquiv hw).injective he)
  have hr := congrArg Sigma.fst e
  exact hr

theorem mixer_np_ne (a b : Address rows C.Copies) (h : a.1 ≠ b.1) :
    C.dartMixer hw X (C.addressEquiv hw (.inr a)) (C.addressEquiv hw (.inl b)) = 0 := by
  rw [← C.dartMixer_star hw X, Matrix.star_apply, C.mixer_pn_ne hw X b a (Ne.symm h), star_zero]

theorem mixer_pn (i : Fin m) (k l : C.Copies i) (p q : (rows i).Pos) :
    C.dartMixer hw X (C.addressEquiv hw (.inl ⟨i,k,p⟩)) (C.addressEquiv hw (.inr ⟨i,l,q⟩)) =
      if p = q then X.val i k l else 0 := by
  split
  · subst q
    exact (C.row_slice hw X i p).entry k l
  · rename_i h
    refine (C.row_slice hw X i p).row k _ (fun _ he => h ?_)
    have e := Sum.inr.inj ((C.addressEquiv hw).injective he)
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj e).2)

theorem mixer_np (i : Fin m) (k l : C.Copies i) (p q : (rows i).Pos) :
    C.dartMixer hw X (C.addressEquiv hw (.inr ⟨i,k,p⟩)) (C.addressEquiv hw (.inl ⟨i,l,q⟩)) =
      if p = q then star (X.val i l k) else 0 := by
  rw [← C.dartMixer_star hw X, Matrix.star_apply, C.mixer_pn hw X i l k q p]
  by_cases h : p = q
  · subst q; simp
  · simp [h, Ne.symm h]

end IdentitySystem.Diagrams.ClosedDiagram
end
end

-- IdentitySystem.MixerRelations
section
/-!
# Transporting entries along a row

The two disks for a row run in opposite directions. A positive successor
and a negative predecessor therefore single out the same matrix entry.
The two corners occurring at that entry are mutual inverses.
-/

noncomputable section
namespace IdentitySystem.Diagrams.ClosedDiagram
variable {G : Type*} [Group G] {m : ℕ} {D V : Type} {rows : Fin m → Row G m}

omit [Group G] in
private theorem prev_next (r : Row G m) (p : r.Pos) : r.prev (r.next p) = p := by
  induction p using Fin.lastCases <;> simp [Row.next, Row.prev]

omit [Group G] in
private theorem next_prev (r : Row G m) (p : r.Pos) : r.next (r.prev p) = p := by
  induction p using Fin.cases <;> simp [Row.next, Row.prev]

variable (C : ClosedDiagram rows D V) [Fintype V] [Fintype D]
  (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0)
  (X : unitary (Fixed.Inputs C.Copies))

private theorem mixer_transport (x y : D) :
    C.dartMixer hw X (C.ribbon.σ x) y = C.dartMixer hw X x (C.ribbon.σ y) ∧
    (C.dartMixer hw X (C.ribbon.σ x) y ≠ 0 → C.ribbon.coeff x = (C.ribbon.coeff y)⁻¹) := by
  obtain ⟨a,rfl⟩ := (C.addressEquiv hw).surjective x
  obtain ⟨b,rfl⟩ := (C.addressEquiv hw).surjective y
  rcases a with ⟨i,k,p⟩ | ⟨i,k,p⟩ <;> rcases b with ⟨j,l,q⟩ | ⟨j,l,q⟩
  · rw [(C.address_pos hw i k p).2.2.2, (C.address_pos hw j l q).2.2.2]
    simp [C.mixer_pp]
  · rw [(C.address_pos hw i k p).2.2.2, (C.address_neg hw j l q).2.2.2]
    by_cases h : i = j
    · subst j
      rw [C.mixer_pn, C.mixer_pn, (C.address_pos hw i k p).2.2.1,
        (C.address_neg hw i l q).2.2.1, inv_inv]
      have he : (rows i).next p = q ↔ p = (rows i).prev q := by
        constructor
        · intro e; rw [← e, prev_next]
        · intro e; rw [e, next_prev]
      simp only [he]
      refine ⟨trivial, ?_⟩
      intro hne
      by_cases hp : p = (rows i).prev q
      · rw [hp]
      · exact (hne (if_neg hp)).elim
    · rw [C.mixer_pn_ne hw X _ _ h, C.mixer_pn_ne hw X _ _ h]
      exact ⟨rfl, fun hn => (hn rfl).elim⟩
  · rw [(C.address_neg hw i k p).2.2.2, (C.address_pos hw j l q).2.2.2]
    by_cases h : i = j
    · subst j
      rw [C.mixer_np, C.mixer_np, (C.address_neg hw i k p).2.2.1,
        (C.address_pos hw i l q).2.2.1]
      have he : p = (rows i).next q ↔ (rows i).prev p = q := by
        constructor
        · intro e; rw [e, prev_next]
        · intro e; rw [← e, next_prev]
      simp only [he]
      refine ⟨trivial, ?_⟩
      intro hne
      by_cases hp : (rows i).prev p = q
      · rw [hp]
      · exact (hne (if_neg hp)).elim
    · rw [C.mixer_np_ne hw X _ _ h, C.mixer_np_ne hw X _ _ h]
      exact ⟨rfl, fun hn => (hn rfl).elim⟩
  · rw [(C.address_neg hw i k p).2.2.2, (C.address_neg hw j l q).2.2.2]
    simp [C.mixer_nn]

theorem mixer_shift (x y : D) :
    C.dartMixer hw X (C.ribbon.σ x) y = C.dartMixer hw X x (C.ribbon.σ y) :=
  (C.mixer_transport hw X x y).1

theorem mixer_corner (x y : D) :
    C.dartMixer hw X (C.ribbon.σ x) y ≠ 0 → C.ribbon.coeff x = (C.ribbon.coeff y)⁻¹ :=
  (C.mixer_transport hw X x y).2

theorem mixer_diag (x : D) : C.dartMixer hw X x (C.ribbon.σ x) = 0 := by
  obtain ⟨a,rfl⟩ := (C.addressEquiv hw).surjective x
  rcases a with ⟨i,k,p⟩ | ⟨i,k,p⟩
  · rw [(C.address_pos hw i k p).2.2.2, C.mixer_pp]
  · rw [(C.address_neg hw i k p).2.2.2, C.mixer_nn]

end IdentitySystem.Diagrams.ClosedDiagram
end
end

-- OAI.GroupTheory.Kervaire.ScalarOperators
section
-- The scalar tensor lemmas from FixedSpaces and Traversal are isolated
-- here to keep the finite-dimensional part independent of spectral theory.



namespace OAI
noncomputable section
open Matrix Module MeasureTheory
open scoped Matrix.Norms.L2Operator lp ComplexConjugate
namespace KervaireMatrix
open KervaireFixed KervaireSpectral KervaireRegular
open scoped Classical
variable {D A : Type*} [Fintype D] [Group A]

/-- Scalar phase bound from the literal complex fixed-space dimension. -/
lemma phase_scalar_le_codim (M Q : Matrix D D ℂ)
    (hM : M ∈ unitary (Matrix D D ℂ)) (hQ : Q ∈ unitary (Matrix D D ℂ))
    (hc : Q * M * star Q = star M) :
    let _ := isStarNormal_of_mem_unitary (scalarTensor_mem_unitary (A := A) hM)
    KervaireMatrix.phase (scalarTensor (A := A) M) ≤
      ((Fintype.card D : ℝ) - fixedDim M) / 2 := by
  let L := Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)
  let e := (WithLp.linearEquiv 2 ℂ (D → ℂ)).symm
  let E := (fixedSpace M).map (e : (D → ℂ) →ₗ[ℂ] EuclideanSpace ℂ D)
  have hE (v : E) : L M (v : EuclideanSpace ℂ D) = v := by
    obtain ⟨w,hw,he⟩ := v.property
    rw [← he]
    change WithLp.toLp 2 (M.mulVec w) = WithLp.toLp 2 w
    rw [(mem_fixedSpace M w).mp hw]
  have hML := Unitary.map_mem L hM
  have hQL := Unitary.map_mem L hQ
  have hcL : L Q * L M * star (L Q) = star (L M) := by
    rw [← map_star, ← map_mul, ← map_mul,hc,map_star]
  let _ := isStarNormal_of_mem_unitary hML
  let _ := isStarNormal_of_mem_unitary (scalarTensor_mem_unitary (A := A) hM)
  change KervaireMatrix.phase (scalarTensor (A := A) M) ≤ _
  rw [phase_scalarTensor M hM]
  have h := sumPhase_le_half_codim (L M) (L Q) hML hQL hcL
    (EuclideanSpace.basisFun D ℂ) E hE
  have hd : Module.finrank ℂ E = fixedDim M := e.finrank_map_eq (fixedSpace M)
  rw [hd] at h
  simpa only [finrank_euclideanSpace] using h
end KervaireMatrix

namespace KervaireMatrix
open Matrix KervaireRegular
open scoped Classical
variable {D : Type*} [Fintype D]
variable {A : Type*} [Group A]
lemma scalarTensor_monomial (θ : Equiv.Perm D) (u : D → ℂ) :
    scalarTensor (A := A) (monomial θ u) = weightedShift θ u (fun _ ↦ (1 : A)) := by
  ext f ⟨d,a⟩
  simp only [scalarTensor_apply,monomial]
  rw [Finset.sum_eq_single (θ⁻¹ d)]
  · simp [weightedShift,mul_apply_eq_comp]
  · intro j _ hj
    have h : d ≠ θ j := by intro he; apply hj; simp [he]
    simp [h]
  · simp
end KervaireMatrix

end
end OAI
end

-- IdentitySystem.OperatorShift
section
/-!
The phase bound on an arbitrary finite set of darts. The entry conditions
express the interaction between the disk permutation and the scalar mixer.
Adapted from OpenAI's Kervaire.MixingOperators and Kervaire.Traversal
(Apache 2.0), replacing the single row by the forward entry identities.
-/

noncomputable section
namespace IdentitySystem.Diagrams
open OAI OAI.KervaireRegular OAI.KervaireSpectral OAI.KervaireMatrix OAI.KervaireFixed
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

variable {D G : Type*} [Fintype D] [Group G]

/-- In the sum for the middle matrix, replace the column j by σ y.
The two translations then cancel on the support of the mixer. -/
theorem labelled_mul_mixer_mul_labelled (σ : Equiv.Perm D) (c : D → G) (Q : Matrix D D ℂ)
    (hentry : ∀ x y, Q (σ x) y = Q x (σ y))
    (hcorner : ∀ x y, Q (σ x) y ≠ 0 → c x = (c y)⁻¹) :
    labelledShift σ (fun x => (c x)⁻¹) * scalarTensor Q *
      labelledShift σ (fun x => (c x)⁻¹) = scalarTensor Q := by
  ext f ⟨i,a⟩
  obtain ⟨x, rfl⟩ := σ.surjective i
  simp only [mul_apply_eq_comp, labelledShift_apply, scalarTensor_apply,
    Equiv.symm_apply_apply, inv_inv]
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro y _
  rw [σ.symm_apply_apply, ← hentry]
  by_cases h : Q (σ x) y = 0
  · simp [h]
  · rw [hcorner x y h, mul_inv_cancel_left]

theorem trace_labelled_mixer (σ : Equiv.Perm D) (c : D → G) (Q : Matrix D D ℂ)
    (hdiag : ∀ x, Q x (σ x) = 0) :
    KervaireMatrix.trace (labelledShift σ (fun x => (c x)⁻¹) * scalarTensor Q) = 0 := by
  rw [KervaireMatrix.trace_eq_coefficient]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨x,rfl⟩ := σ.surjective i
  simp only [mul_apply_eq_comp, labelledShift_apply, scalarTensor_apply, Equiv.symm_apply_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j = σ x
  · rw [h, hdiag, zero_mul]
  · simp [delta, Prod.mk.injEq, h]

theorem labelled_mul_monomial (σ θ : Equiv.Perm D) (c : D → G) (u : D → ℂ) :
    labelledShift σ (fun x => (c x)⁻¹) * scalarTensor (monomial θ u) =
      weightedShift (σ * θ) u (fun d => (c (θ d))⁻¹) := by
  rw [scalarTensor_monomial, weightedShift, ← mul_assoc, labelledShift_mul]
  simp only [mul_one, weightedShift]

variable [Nonempty D]

/-- The first factor is a trace-zero involution in the regular representation. -/
theorem phase_labelled_mixer (σ : Equiv.Perm D) (c : D → G) (Q : Matrix D D ℂ)
    (hQ : Q ∈ unitary (Matrix D D ℂ)) (hQs : star Q = Q)
    (hentry : ∀ x y, Q (σ x) y = Q x (σ y))
    (hcorner : ∀ x y, Q (σ x) y ≠ 0 → c x = (c y)⁻¹)
    (hdiag : ∀ x, Q x (σ x) = 0) :
    let _ := isStarNormal_of_mem_unitary
      (mul_mem (labelledShift_unitary σ (fun x => (c x)⁻¹)) (scalarTensor_mem_unitary hQ))
    KervaireMatrix.phase (labelledShift σ (fun x => (c x)⁻¹) * scalarTensor Q) =
      (Fintype.card D : ℝ) / 4 := by
  have hU := mul_mem (labelledShift_unitary σ (fun x => (c x)⁻¹)) (scalarTensor_mem_unitary hQ)
  let _ := isStarNormal_of_mem_unitary hU
  have hsq : Q * Q = 1 := by simpa only [hQs] using hQ.1
  have hu : (labelledShift σ (fun x => (c x)⁻¹) * scalarTensor Q) ^ 2 = 1 := by
    rw [pow_two, ← mul_assoc, labelled_mul_mixer_mul_labelled σ c Q hentry hcorner,
      ← scalarTensor_mul, hsq, scalarTensor_one]
  rw [KervaireMatrix.phase, sumPhase_involution _ hU hu, ← trace_eq_vectorSum,
    KervaireMatrix.trace_one, trace_labelled_mixer σ c Q hdiag]
  simp

/-- Subadditivity on (SQ)(QT), with the fixed-space estimate for QT
left in its exact form. No restriction is placed on the row lengths. -/
theorem phase_weightedShift_le (σ θ : Equiv.Perm D) (γ : D → ℝ) (c : D → G)
    (Q : Matrix D D ℂ) (hθ : ∀ d, θ (θ d) = d) (hγ : ∀ d, γ (θ d) = -γ d)
    (hQ : Q ∈ unitary (Matrix D D ℂ)) (hQs : star Q = Q)
    (hentry : ∀ x y, Q (σ x) y = Q x (σ y))
    (hcorner : ∀ x y, Q (σ x) y ≠ 0 → c x = (c y)⁻¹)
    (hdiag : ∀ x, Q x (σ x) = 0) :
    let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (σ * θ)
      (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹) (fun _ => scalarRotation_unitary _))
    KervaireMatrix.phase (weightedShift (σ * θ)
      (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹)) ≤
      (Fintype.card D : ℝ) / 4 +
        ((Fintype.card D : ℝ) - fixedDim (Q * monomial θ (fun d => scalarRotation (γ d)))) / 2 := by
  let S := labelledShift σ (fun x => (c x)⁻¹)
  let T := monomial θ (fun d => scalarRotation (γ d))
  have hS : S ∈ unitary (KervaireMatrix.Operator D G) := labelledShift_unitary _ _
  have hT : T ∈ unitary (Matrix D D ℂ) :=
    monomial_unitary θ _ (fun d => scalarRotation_unitary _)
  have hTs : star T = T :=
    monomial_selfadjoint θ hθ _ (fun d => by rw [hγ, star_scalarRotation])
  have hsq : Q * Q = 1 := by simpa only [hQs] using hQ.1
  have hconj : Q * (Q * T) * star Q = star (Q * T) := by
    rw [← mul_assoc, hsq, one_mul, star_mul, hTs]
  have hb := phase_scalar_le_codim (A := G) (Q * T) Q (mul_mem hQ hT) hQ hconj
  let U : KervaireMatrix.algebra (D := D) (A := G) :=
    ⟨S * scalarTensor Q, (mem_algebra _).mpr
      ((labelledShift_mem_commutant σ (fun x => (c x)⁻¹)).mul (scalarTensor_mem_commutant _))⟩
  let V : KervaireMatrix.algebra (D := D) (A := G) :=
    ⟨scalarTensor (Q * T), (mem_algebra _).mpr (scalarTensor_mem_commutant _)⟩
  have hU : U ∈ unitary (KervaireMatrix.algebra (D := D) (A := G)) :=
    (KervaireCentralizer.unitary_iff _ U).mpr (mul_mem hS (scalarTensor_mem_unitary hQ))
  have hV : V ∈ unitary (KervaireMatrix.algebra (D := D) (A := G)) :=
    (KervaireCentralizer.unitary_iff _ V).mpr (scalarTensor_mem_unitary (mul_mem hQ hT))
  have hUV : ((U * V : KervaireMatrix.algebra (D := D) (A := G)) :
      KervaireMatrix.Operator D G) = weightedShift (σ * θ)
        (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹) := by
    change (S * scalarTensor Q) * scalarTensor (Q * T) = _
    rw [scalarTensor_mul, ← mul_assoc, mul_assoc S, ← scalarTensor_mul, hsq,
      scalarTensor_one, mul_one]
    exact labelled_mul_monomial σ θ c _
  let _ := isStarNormal_of_mem_unitary (weightedShift_unitary (σ * θ)
    (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹) (fun d => scalarRotation_unitary _))
  let _ := isStarNormal_of_mem_unitary (mul_mem hS (scalarTensor_mem_unitary hQ))
  let _ := isStarNormal_of_mem_unitary (scalarTensor_mem_unitary (A := G) (mul_mem hQ hT))
  have hsub : KervaireMatrix.phase (weightedShift (σ * θ)
      (fun d => scalarRotation (γ d)) (fun d => (c (θ d))⁻¹)) ≤
      KervaireMatrix.phase (S * scalarTensor Q) +
        KervaireMatrix.phase (scalarTensor (A := G) (Q * T)) := by
    simpa only [hUV] using phase_mul_le U V hU hV
  exact hsub.trans (add_le_add (phase_labelled_mixer σ c Q hQ hQs hentry hcorner hdiag).le hb)

end IdentitySystem.Diagrams
end
end

-- IdentitySystem.Main
section
/-!
# Group equations with identity exponent matrix

The analytic estimate uses a common tuple for all rows, chosen after the
boundary rotations. The group-theoretic reduction is independent of that choice.
-/

namespace IdentitySystem
open OAI.KervaireFixed Diagrams

universe u
variable {G : Type u} [Group G] {m : ℕ}

namespace Diagrams

/-- All but one trivial face products force the last one to be trivial. -/
theorem boundary_of_identity (hfix : OMA.R_mo_265770_R2.H1) (rows : Fin m → Row G m)
    (hw : ∀ i j, exponent (rows i).word j = if i = j then 1 else 0) :
    Boundary rows := by
  classical
  intro D V _ _ C hc hp p ht
  let : Nonempty D := ⟨p⟩
  apply C.trivialAt_of_cyclePhase_bound hc hp hw p ht
  intro γ hγ
  obtain ⟨X,hX⟩ := C.fixed_darts hw hfix γ hγ
  refine ⟨fixedDim (C.bandProduct hw X γ), hX, ?_⟩
  exact phase_weightedShift_le C.ribbon.σ C.ribbon.θ γ C.ribbon.coeff (C.dartMixer hw X)
    C.ribbon.involutive hγ (C.dartMixer_unitary hw X) (C.dartMixer_star hw X)
    (C.mixer_shift hw X) (C.mixer_corner hw X) (C.mixer_diag hw X)

end Diagrams

end IdentitySystem
end

open IdentitySystem IdentitySystem.Diagrams
theorem OMA.solution : OMA.R_mo_265770_R2.H2 := by
  intro hfix G _ m w hw
  apply target_of_closed_boundary (boundary_of_identity hfix) w
  intro i j
  let e : FreeGroup (Fin m) →* Multiplicative ℤ :=
    FreeGroup.lift fun k => Multiplicative.ofAdd (if k = j then (1 : ℤ) else 0)
  have he : e.comp (Monoid.Coprod.snd : Word G m →* FreeGroup (Fin m)) =
      Monoid.Coprod.lift (1 : G →* Multiplicative ℤ)
        (FreeGroup.lift fun k => if k = j then Multiplicative.ofAdd (1 : ℤ) else 1) := by
    have hk : (fun k : Fin m => if k = j then Multiplicative.ofAdd (1 : ℤ) else 1) =
        (fun k => Multiplicative.ofAdd (if k = j then (1 : ℤ) else 0)) := by
      funext k
      split <;> rfl
    rw [hk]
    ext x <;> simp [e]
  change ((e.comp Monoid.Coprod.snd) (w i)).toAdd = _
  rw [he, hw]
  split <;> rfl

