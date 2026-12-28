import OMAReductions.R_wp_stable_field_conjecture_R1_H2_R1

-- Credit: @ordinarybob

/-!
# Stability transfers to finite-dimensional field extensions

We prove `OMA.R_wp_stable_field_conjecture_R1_H2_R1.H1`: if `K` is a stable field (every ring
formula over `K` has uniformly bounded order ladders) and `L / K` is a finite-dimensional field
extension, then `L` is also a stable field.

## Proof overview

Choose a `K`-basis `b : Module.Basis (Fin d) K L` with `d = Module.finrank K L > 0`, and let
`e : L ≃ₗ[K] (Fin d → K)` be the coordinate equivalence `b.equivFun`. The ring operations on `L`
become polynomial expressions over `K` in the `d` coordinates, using fixed parameters
`u r = e 1 r` and `c (p, q, r) = e (b p * b q) r`:
- addition and negation act coordinatewise;
- zero is coordinatewise zero, one is given by `u`;
- multiplication is given by `(e (x * y)) r = ∑ p, ∑ q, c (p, q, r) * (e x p * e y q)`.

By structural recursion on terms and bounded formulas in `FirstOrder.Language.ring`, every
bounded formula `φ` over `L` with `l` bound variables translates to a bounded formula
`transFormula d φ` over `K` with `d * l` bound variables and extra parameter free variables
for `(u, c)`, preserving satisfaction under coordinate encoding. Relabeling the free variables
of `transFormula d φ` into `Fin (n * d) ⊕ Fin (m * d + (d + d * (d * d)))` shows that any order
ladder of length `N` for `φ` in `L` induces an order ladder of length `N` in `K`, contradicting
stability of `K`.
-/

namespace OMA.P_wp_stable_field_conjecture_R1_H2_R1_H1

open FirstOrder FirstOrder.Language FirstOrder.Ring
open OMA.S_wp_stable_field_conjecture

/-- Fixed parameter indices for the unit `1` and multiplication table of a `d`-dimensional algebra. -/
private abbrev Param (d : ℕ) : Type :=
  Fin d ⊕ (Fin d × Fin d × Fin d)

/-- Finite sum of `Language.ring` terms indexed by `Fin k`. -/
private def sumFin {β : Type} : ∀ (k : ℕ), (Fin k → Language.ring.Term β) → Language.ring.Term β
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f i.castSucc) + f (Fin.last k)

private lemma realize_sumFin {K : Type} [Field K] [CompatibleRing K] {β : Type}
    (v : β → K) : ∀ (k : ℕ) (f : Fin k → Language.ring.Term β),
      (sumFin k f).realize v = ∑ i : Fin k, (f i).realize v
  | 0, _ => by simp [sumFin]
  | k + 1, f => by
    simp only [sumFin, realize_add, realize_sumFin v k, Fin.sum_univ_castSucc]

/-- Finite conjunction of bounded formulas indexed by `Fin k`. -/
private def bigAnd {β : Type} {l : ℕ} :
    ∀ (k : ℕ), (Fin k → Language.ring.BoundedFormula β l) → Language.ring.BoundedFormula β l
  | 0, _ => ⊤
  | k + 1, f => bigAnd k (fun i => f i.castSucc) ⊓ f (Fin.last k)

private lemma realize_bigAnd {K : Type} [Field K] [CompatibleRing K] {β : Type} {l : ℕ}
    (v : β → K) (xs : Fin l → K) :
    ∀ (k : ℕ) (f : Fin k → Language.ring.BoundedFormula β l),
      (bigAnd k f).Realize v xs ↔ ∀ i : Fin k, (f i).Realize v xs
  | 0, _ => by
    simp only [bigAnd, BoundedFormula.realize_top, true_iff]
    intro i; exact Fin.elim0 i
  | k + 1, f => by
    simp only [bigAnd, BoundedFormula.realize_inf, realize_bigAnd v xs k]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact Fin.lastCases h2 h1 i
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last k)⟩

/-- Prepend `k` universal quantifiers to a bounded formula. -/
private def allN {β : Type} : ∀ (k : ℕ) {l : ℕ},
    Language.ring.BoundedFormula β (l + k) → Language.ring.BoundedFormula β l
  | 0, _, ψ => ψ
  | k + 1, _, ψ => allN k ψ.all

private lemma snoc_append_eq {α : Type} {l k : ℕ}
    (xs : Fin l → α) (w : Fin k → α) (x : α) :
    Fin.snoc (Fin.append xs w) x = Fin.append xs (Fin.snoc w x) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    have h1 : Fin.append xs (Fin.snoc w x) (Fin.natAdd l (Fin.last k)) = x := by
      rw [Fin.append_right, Fin.snoc_last]
    have h2 : Fin.natAdd l (Fin.last k) = Fin.last (l.add k) := Fin.ext (by simp [Nat.add_eq])
    rw [← h2, h1]
  · intro j
    rw [Fin.snoc_castSucc]
    refine Fin.addCases ?_ ?_ j
    · intro a
      have hcast : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := by ext; rfl
      rw [hcast, Fin.append_left, Fin.append_left]
    · intro b
      have hnat : (Fin.natAdd l b).castSucc = Fin.natAdd l b.castSucc := by ext; simp
      rw [hnat, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private lemma realize_allN {K : Type} [Field K] [CompatibleRing K] {β : Type} :
    ∀ (k : ℕ) {l : ℕ} (ψ : Language.ring.BoundedFormula β (l + k))
      (v : β → K) (xs : Fin l → K),
      (allN k ψ).Realize v xs ↔ ∀ w : Fin k → K, ψ.Realize v (Fin.append xs w)
  | 0, _, ψ, v, xs => by
    simp only [allN]
    constructor
    · intro h w
      have heq : Fin.append xs w = xs := by ext i; exact Fin.append_left xs w i
      rwa [heq]
    · intro h
      have heq : Fin.append xs Fin.elim0 = xs := by ext i; exact Fin.append_left xs Fin.elim0 i
      simpa [heq] using h Fin.elim0
  | k + 1, l, ψ, v, xs => by
    simp only [allN, realize_allN k ψ.all v xs, BoundedFormula.realize_all]
    constructor
    · intro h w
      have hw : Fin.snoc (Fin.init w) (w (Fin.last k)) = w := Fin.snoc_init_self w
      have happ := snoc_append_eq xs (Fin.init w) (w (Fin.last k))
      rw [hw] at happ
      rw [← happ]
      exact h (Fin.init w) (w (Fin.last k))
    · intro h w x
      rw [snoc_append_eq]
      exact h (Fin.snoc w x)

/-- Coordinatewise translation of a `Language.ring` term over a `d`-dimensional `K`-algebra. -/
private def transTerm (d : ℕ) {α : Type} {l : ℕ} :
    Language.ring.Term (α ⊕ Fin l) → Fin d →
      Language.ring.Term (((α × Fin d) ⊕ Param d) ⊕ Fin (d * l))
  | .var (Sum.inl a), r => .var (Sum.inl (Sum.inl (a, r)))
  | .var (Sum.inr k), r =>
    .var (Sum.inr ⟨d * k.1 + r.1, by
      calc d * k.1 + r.1 < d * k.1 + d := Nat.add_lt_add_left r.isLt (d * k.1)
        _ = d * (k.1 + 1) := by ring
        _ ≤ d * l := Nat.mul_le_mul_left d k.isLt⟩)
  | .func .zero _, _ => 0
  | .func .one _, r => .var (Sum.inl (Sum.inr (Sum.inl r)))
  | .func .neg ts, r => -(transTerm d (ts 0) r)
  | .func .add ts, r => transTerm d (ts 0) r + transTerm d (ts 1) r
  | .func .mul ts, r =>
    sumFin d fun p => sumFin d fun q =>
      .var (Sum.inl (Sum.inr (Sum.inr (p, q, r)))) *
        (transTerm d (ts 0) p * transTerm d (ts 1) q)

/-- Coordinatewise translation of a `Language.ring` bounded formula. -/
private def transFormula (d : ℕ) {α : Type} :
    ∀ {l : ℕ}, Language.ring.BoundedFormula α l →
      Language.ring.BoundedFormula ((α × Fin d) ⊕ Param d) (d * l)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => bigAnd d fun r => .equal (transTerm d t₁ r) (transTerm d t₂ r)
  | _, .rel R _ => Empty.elim R
  | _, .imp f₁ f₂ => (transFormula d f₁).imp (transFormula d f₂)
  | _, .all f => allN d (transFormula d f)

section Interpret

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [CompatibleRing K] [CompatibleRing L]
  {d : ℕ} (hd : 0 < d) (b : Module.Basis (Fin d) K L)

private noncomputable def encodeParams : Param d → K
  | Sum.inl r => b.equivFun 1 r
  | Sum.inr (p, q, r) => b.equivFun (b p * b q) r

private noncomputable def encodeFree {α : Type} (v : α → L) : ((α × Fin d) ⊕ Param d) → K
  | Sum.inl (a, r) => b.equivFun (v a) r
  | Sum.inr prm => encodeParams b prm

private lemma div_lt_of_lt_mul' {a d l : ℕ} (hd : 0 < d) (h : a < d * l) : a / d < l :=
  (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact h)

private noncomputable def encodeTuple {l : ℕ} (xs : Fin l → L) : Fin (d * l) → K :=
  fun idx =>
    b.equivFun
      (xs ⟨idx.1 / d, div_lt_of_lt_mul' hd idx.isLt⟩)
      ⟨idx.1 % d, Nat.mod_lt idx.1 hd⟩

omit [CompatibleRing K] [CompatibleRing L] in
private lemma basis_mul_coord (x y : L) (r : Fin d) :
    b.equivFun (x * y) r =
      ∑ p : Fin d, ∑ q : Fin d, b.equivFun (b p * b q) r * (b.equivFun x p * b.equivFun y q) := by
  have hx : x = ∑ p : Fin d, b.equivFun x p • b p := (b.sum_equivFun x).symm
  have hy : y = ∑ q : Fin d, b.equivFun y q • b q := (b.sum_equivFun y).symm
  have hxy : x * y = ∑ p : Fin d, ∑ q : Fin d, (b.equivFun x p * b.equivFun y q) • (b p * b q) := by
    conv_lhs => rw [hx, hy]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul_smul_comm]
  rw [hxy, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

omit [CompatibleRing K] [CompatibleRing L] in
private lemma encodeTuple_snoc {l : ℕ} (xs : Fin l → L) (x : L) :
    Fin.append (encodeTuple hd b xs) (b.equivFun x) = encodeTuple hd b (Fin.snoc xs x) := by
  ext idx
  refine Fin.addCases ?_ ?_ idx
  · intro i
    rw [Fin.append_left]
    simp only [encodeTuple, Fin.val_castAdd]
    have hlt : i.1 / d < l := div_lt_of_lt_mul' hd i.isLt
    have hcast : (⟨i.1 / d, Nat.lt_succ_of_lt hlt⟩ : Fin (l + 1)) = (⟨i.1 / d, hlt⟩ : Fin l).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
  · intro r
    rw [Fin.append_right]
    simp only [encodeTuple, Fin.val_natAdd]
    have hdiv : (d * l + r.1) / d = l := by
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (d * l + r.1) % d = r.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hlast : (⟨(d * l + r.1) / d, div_lt_of_lt_mul' hd (Fin.natAdd (d * l) r).isLt⟩ : Fin (l + 1)) =
        Fin.last l := Fin.ext hdiv
    have hr : (⟨(d * l + r.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
    rw [hlast, Fin.snoc_last, hr]

private lemma realize_transTerm {α : Type} {l : ℕ} (v : α → L) (xs : Fin l → L) :
    ∀ (t : Language.ring.Term (α ⊕ Fin l)) (r : Fin d),
      (transTerm d t r).realize (Sum.elim (encodeFree b v) (encodeTuple hd b xs)) =
        b.equivFun (t.realize (Sum.elim v xs)) r
  | .var (Sum.inl a), r => rfl
  | .var (Sum.inr k), r => by
    simp only [transTerm, Term.realize_var, Sum.elim_inr, encodeTuple]
    have hdiv : (d * k.1 + r.1) / d = k.1 := by
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (d * k.1 + r.1) % d = r.1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hlt : d * k.1 + r.1 < d * l := by
      calc d * k.1 + r.1 < d * k.1 + d := Nat.add_lt_add_left r.isLt (d * k.1)
        _ = d * (k.1 + 1) := by ring
        _ ≤ d * l := Nat.mul_le_mul_left d k.isLt
    have hk : (⟨(d * k.1 + r.1) / d, div_lt_of_lt_mul' hd hlt⟩ : Fin l) = k := Fin.ext hdiv
    have hr : (⟨(d * k.1 + r.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = r := Fin.ext hmod
    rw [hk, hr]
  | .func .zero _, r => by
    change (0 : Language.ring.Term _).realize _ = b.equivFun (Structure.funMap zeroFunc _) r
    rw [realize_zero, CompatibleRing.funMap_zero, map_zero]
    rfl
  | .func .one _, r => by
    change encodeParams b (Sum.inl r) = b.equivFun (Structure.funMap oneFunc _) r
    rw [CompatibleRing.funMap_one]
    rfl
  | .func .neg ts, r => by
    have ih := realize_transTerm v xs (ts 0) r
    change (-(transTerm d (ts 0) r)).realize _ = b.equivFun (Structure.funMap negFunc _) r
    rw [realize_neg, CompatibleRing.funMap_neg, map_neg, Pi.neg_apply, ih]
  | .func .add ts, r => by
    have ih0 := realize_transTerm v xs (ts 0) r
    have ih1 := realize_transTerm v xs (ts 1) r
    change (transTerm d (ts 0) r + transTerm d (ts 1) r).realize _ =
      b.equivFun (Structure.funMap addFunc _) r
    rw [realize_add, CompatibleRing.funMap_add, map_add, Pi.add_apply, ih0, ih1]
  | .func .mul ts, r => by
    change (sumFin d fun p => sumFin d fun q =>
      .var (Sum.inl (Sum.inr (Sum.inr (p, q, r)))) *
        (transTerm d (ts 0) p * transTerm d (ts 1) q)).realize _ =
      b.equivFun (Structure.funMap mulFunc _) r
    rw [CompatibleRing.funMap_mul, basis_mul_coord b, realize_sumFin]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [realize_sumFin]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [realize_mul, realize_mul, Term.realize_var,
      realize_transTerm v xs (ts 0) p, realize_transTerm v xs (ts 1) q]
    rfl

private lemma realize_transFormula {α : Type} (v : α → L) :
    ∀ {l : ℕ} (φ : Language.ring.BoundedFormula α l) (xs : Fin l → L),
      (transFormula d φ).Realize (encodeFree b v) (encodeTuple hd b xs) ↔ φ.Realize v xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
    simp only [transFormula, realize_bigAnd, BoundedFormula.Realize, realize_transTerm hd b v xs]
    constructor
    · intro h
      exact b.equivFun.injective (funext h)
    · intro h r
      rw [h]
  | _, .rel R _, _ => Empty.elim R
  | _, .imp f₁ f₂, xs => by
    simp only [transFormula, BoundedFormula.realize_imp,
      realize_transFormula v f₁ xs, realize_transFormula v f₂ xs]
  | _, .all f, xs => by
    simp only [transFormula, realize_allN, BoundedFormula.realize_all]
    constructor
    · intro h x
      rw [← realize_transFormula v f (Fin.snoc xs x), ← encodeTuple_snoc hd b xs x]
      exact h (b.equivFun x)
    · intro h w
      let x : L := b.equivFun.symm w
      have hwx : b.equivFun x = w := b.equivFun.apply_symm_apply w
      rw [← hwx, encodeTuple_snoc hd b xs x, realize_transFormula v f (Fin.snoc xs x)]
      exact h x

end Interpret

/-- Stability transfers along any finite-dimensional field extension `L / K`. -/
private lemma isStableField_of_finiteDimensional (K L : Type) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (hK : IsStableField K) : IsStableField L := by
  let : CompatibleRing K := compatibleRingOfRing K
  let : CompatibleRing L := compatibleRingOfRing L
  let d : ℕ := Module.finrank K L
  have hd : 0 < d := Module.finrank_pos
  let b : Module.Basis (Fin d) K L := Module.finBasis K L
  unfold IsStableField at hK ⊢
  intro n m φ
  let eParam : Param d ≃ Fin (d + d * (d * d)) :=
    (Equiv.sumCongr (Equiv.refl (Fin d))
      ((Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finProdFinEquiv)).trans
      finSumFinEquiv
  let eA : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv
  let eB : (Fin m × Fin d) ⊕ Param d ≃ Fin (m * d + (d + d * (d * d))) :=
    (Equiv.sumCongr finProdFinEquiv eParam).trans finSumFinEquiv
  let eFree : (((Fin n ⊕ Fin m) × Fin d) ⊕ Param d) ≃
      (Fin (n * d) ⊕ Fin (m * d + (d + d * (d * d)))) :=
    ((Equiv.sumCongr (Equiv.sumProdDistrib (Fin n) (Fin m) (Fin d)) (Equiv.refl (Param d))).trans
      (Equiv.sumAssoc (Fin n × Fin d) (Fin m × Fin d) (Param d))).trans
      (Equiv.sumCongr eA eB)
  let φK : Language.ring.Formula (Fin (n * d) ⊕ Fin (m * d + (d + d * (d * d)))) :=
    Formula.relabel eFree (transFormula d φ)
  obtain ⟨N, hN⟩ := hK (n * d) (m * d + (d + d * (d * d))) φK
  refine ⟨N, ?_⟩
  rintro ⟨a, bs, hab⟩
  apply hN
  let aK : Fin N → Fin (n * d) → K := fun i u =>
    b.equivFun (a i (eA.symm u).1) (eA.symm u).2
  let bK : Fin N → Fin (m * d + (d + d * (d * d))) → K := fun j u =>
    match eB.symm u with
    | Sum.inl (k, r) => b.equivFun (bs j k) r
    | Sum.inr prm => encodeParams b prm
  refine ⟨aK, bK, fun i j => ?_⟩
  have hrel : φK.Realize (Sum.elim (aK i) (bK j)) ↔
      Formula.Realize (transFormula d φ) (Sum.elim (aK i) (bK j) ∘ eFree) :=
    Formula.realize_relabel
  have hcomp : (Sum.elim (aK i) (bK j) ∘ eFree) = encodeFree b (Sum.elim (a i) (bs j)) := by
    ext x
    rcases x with ⟨k | k, r⟩ | prm
    · simp [eFree, aK, encodeFree]
    · simp [eFree, bK, encodeFree]
    · simp [eFree, bK, encodeFree]
  rw [hrel, hcomp]
  have htr := realize_transFormula hd b (Sum.elim (a i) (bs j)) φ Fin.elim0
  have h0 : encodeTuple hd b (Fin.elim0 : Fin 0 → L) = Fin.elim0 := funext fun z => Fin.elim0 z
  rw [h0] at htr
  exact htr.trans (hab i j)

end OMA.P_wp_stable_field_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_stable_field_conjecture_R1_H2_R1.H1 := by
  intro _ K _ _ _ _ hK L _ _ _ _
  exact OMA.P_wp_stable_field_conjecture_R1_H2_R1_H1.isStableField_of_finiteDimensional K L hK
