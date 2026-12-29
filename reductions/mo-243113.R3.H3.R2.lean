import OMAReductions.R_mo_243113_R3
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic

-- Credit: @bigdegenenergy

/-!
Sub-reduction mo-243113.R3.H3.R2: Three-step split of regular cuts in complete regular towers

We split `OMA.R_mo_243113_R3.H3` into three decoupled steps:

- `H1` (proved in this run): Every surjective projective system `(S_i, ψ_i)` of complete regular
  local rings has compatible local homomorphisms `c_i : Λ →+* S_i` from a single complete
  discrete valuation ring `Λ` with uniformizer `w ≠ 0`, surjecting onto every residue field
  `S_i / m_i` (covering equal char 0, equal char p, and mixed char uniformly).
- `H2` (strictly easier than `H3`): Given such compatible DVR coefficients `(Λ, w, c)`
  and a stagewise-regular sequence `a : Fin n → projLimRing S ψ`, construct a compatible family
  of exact square presentations `0 → T_j^{r₀} --M_j--> T_j^{r₀} → S_j / J_j → 0` over
  `T_j = MvPowerSeries (Fin (d j)) Λ` with `constantCoeff (M_0.det) ≠ 0`.
- `H3` (proved in this run): Given any such compatible family of square presentations over
  `MvPowerSeries (Fin (d j)) Λ`, UFD factor stabilization of `det M_j`, Konig tower lifting,
  Cramer rule, prime avoidance, and Artinian localization yield finitely many minimal primes
  covering all zero-divisors of `projLimRing A psi` and stagewise persistence of nonzerodivisors.

Why `H2` is strictly easier than `mo-243113.R3.H3`:
1. `H2` already receives the compatible complete DVR coefficient ring `(Λ, w, c)` (no Cohen
   structure theory, Hensel lifting, or p-basis construction).
2. `H2` already assumes `(a_0, ..., a_{n-1})` is a regular sequence in EVERY stage `S_i`
   (no induction on cut length `n`).
3. `H2` requires NO UFD factorization, Konig lifting, Artinian localization, or minimal prime
   construction (all handled by `H3`), and NO closedness of `J` (handled in `R2.main`).
   It only constructs a system of parameters on `S_0 / J_0`, kernel generators of `ψ_i`,
   power series evaluation maps, and a Nakayama-lifted square presentation matrix `M_j`.
-/

namespace OMA.R_mo_243113_R3_H3_R2

open OMA.S_mo_243113 OMA.R_mo_243113_R3 IsLocalRing Ideal

/-- Step 1: Compatible complete DVR coefficient ring surjecting onto all residue fields. -/
def H1 : Prop :=
  ∀ (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    (ψ : ∀ i, S (i + 1) →+* S i), (∀ i, Function.Surjective (ψ i)) →
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsDiscreteValuationRing Λ)
      (_ : IsAdicComplete (maximalIdeal Λ) Λ) (w : Λ) (c : ∀ n, Λ →+* S n),
      maximalIdeal Λ = Ideal.span {w} ∧ w ≠ 0 ∧ (∀ n, (ψ n).comp (c (n + 1)) = c n) ∧
      (∀ n, IsLocalHom (c n)) ∧ ∀ n, ∀ y : S n, ∃ a, y - c n a ∈ maximalIdeal (S n)

/-- Step 2: Compatible square presentations over `MvPowerSeries (Fin (d j)) Λ` for stagewise-regular cuts. -/
def H2 : Prop :=
  ∀ (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    (ψ : ∀ i, S (i + 1) →+* S i), (∀ i, Function.Surjective (ψ i)) →
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
      [IsAdicComplete (maximalIdeal Λ) Λ] (w : Λ) (c : ∀ i, Λ →+* S i),
      maximalIdeal Λ = Ideal.span {w} → w ≠ 0 → (∀ i, (ψ i).comp (c (i + 1)) = c i) →
      (∀ i, IsLocalHom (c i)) → (∀ i, ∀ y : S i, ∃ x, y - c i x ∈ maximalIdeal (S i)) →
    ∀ (n : ℕ) (a : Fin n → projLimRing S ψ),
      (∀ i, RingTheory.Sequence.IsRegular (S i) (List.ofFn fun k => (a k).val i)) →
      let A (j : ℕ) := S j ⧸ Ideal.span (Set.range fun k => (a k).val j)
      ∀ (psi : ∀ j, A (j + 1) →+* A j),
        (∀ j x, psi j (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ψ j x)) →
      ∃ (d : ℕ → ℕ) (hd : ∀ j, d j ≤ d (j + 1))
        (θ : ∀ j, MvPowerSeries (Fin (d j)) Λ →+* A j)
        (r₀ : ℕ) (e : Fin r₀ → projLimRing A psi)
        (M : ∀ j, Matrix (Fin r₀) (Fin r₀) (MvPowerSeries (Fin (d j)) Λ)),
        (∀ j x, psi j (θ (j + 1) x) = θ j (MvPowerSeries.killCompl (Fin.castLEEmb (hd j)) x)) ∧
        (∀ j i k, MvPowerSeries.killCompl (Fin.castLEEmb (hd j)) (M (j + 1) i k) = M j i k) ∧
        (∀ j (y : A j), ∃ v : Fin r₀ → MvPowerSeries (Fin (d j)) Λ,
          ∑ k, θ j (v k) * (e k).val j = y) ∧
        (∀ j (v : Fin r₀ → MvPowerSeries (Fin (d j)) Λ),
          (∑ k, θ j (v k) * (e k).val j = 0) ↔ ∃ u : Fin r₀ → MvPowerSeries (Fin (d j)) Λ,
            (M j).mulVec u = v) ∧
        MvPowerSeries.constantCoeff (M 0).det ≠ 0

/-- Step 3: Minimal primes covering zero-divisors and stagewise nonzerodivisor persistence
from compatible square presentations over `MvPowerSeries (Fin (d j)) Λ`. -/
def H3 : Prop :=
  ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    (d : ℕ → ℕ) (hd : ∀ j, d j ≤ d (j + 1))
    (A : ℕ → Type) [∀ j, CommRing (A j)]
    (psi : ∀ j, A (j + 1) →+* A j)
    (θ : ∀ j, MvPowerSeries (Fin (d j)) Λ →+* A j),
    (∀ j x, psi j (θ (j + 1) x) =
      θ j ((MvPowerSeries.killCompl (R := Λ) (Fin.castLEEmb (hd j))) x)) →
    ∀ (r₀ : ℕ) (e : Fin r₀ → projLimRing A psi)
      (M : ∀ j, Matrix (Fin r₀) (Fin r₀) (MvPowerSeries (Fin (d j)) Λ)),
      (∀ j i k,
        (MvPowerSeries.killCompl (R := Λ) (Fin.castLEEmb (hd j))) (M (j + 1) i k) = M j i k) →
      (∀ j (y : A j), ∃ v : Fin r₀ → MvPowerSeries (Fin (d j)) Λ,
        ∑ k, θ j (v k) * (e k).val j = y) →
      (∀ j (v : Fin r₀ → MvPowerSeries (Fin (d j)) Λ),
        (∑ k, θ j (v k) * (e k).val j = 0) ↔ ∃ u : Fin r₀ → MvPowerSeries (Fin (d j)) Λ,
          (M j).mulVec u = v) →
      MvPowerSeries.constantCoeff (M 0).det ≠ 0 →
      let Ainf := projLimRing A psi
      (∃ U : Finset (Ideal Ainf),
        (∀ P ∈ U, P ∈ (⊥ : Ideal Ainf).minimalPrimes) ∧
        ∀ x y : Ainf, x * y = 0 → y ≠ 0 → ∃ P ∈ U, x ∈ P) ∧
      (∀ x : Ainf, (∀ y : Ainf, x * y = 0 → y = 0) →
        ∃ i₁, ∀ i ≥ i₁, ∀ b : A i, x.val i * b = 0 → b = 0)

namespace Helpers
lemma art {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (n : ℕ) :
    IsArtinianRing (A ⧸ maximalIdeal A ^ (n+1)) := by
  let I := maximalIdeal A ^ (n+1)
  have h : I ≠ ⊤ := (lt_of_le_of_lt (Ideal.pow_le_self (by omega : n+1 ≠ 0))
    (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  apply (isArtinianRing_iff_isNilpotent_maximalIdeal _).mpr
  refine ⟨n+1, ?_⟩
  change maximalIdeal (A ⧸ I) ^ (n+1) = 0
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

lemma lowerMod {S : ℕ → Type} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    {ψ : ∀ i, S (i+1) →+* S i} (hs : ∀ i, Function.Surjective (ψ i))
    (x y : projLimRing S ψ) {i j : ℕ} (hij : i ≤ j) (r : ℕ)
    (h : x.val j - y.val j ∈ maximalIdeal (S j) ^ r) :
    x.val i - y.val i ∈ maximalIdeal (S i) ^ r := by
  induction hij using Nat.decreasingInduction with
  | self => exact h
  | of_succ i _ ih =>
    have t := Ideal.mem_map_of_mem (ψ i) ih
    rwa [map_sub, x.property i, y.property i, Ideal.map_pow,
      map_maximalIdeal_of_surjective _ (hs i)] at t

lemma separated {A : Type} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (x y : A)
    (h : ∀ n : ℕ, x - y ∈ maximalIdeal A ^ n) : x = y := by
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)]
  intro n
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  exact h n

lemma diagonal {S : ℕ → Type} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    {ψ : ∀ i, S (i+1) →+* S i} (hs : ∀ i, Function.Surjective (ψ i))
    (x : ℕ → projLimRing S ψ)
    (step : ∀ i, (x i).val i - (x (i+1)).val i ∈ maximalIdeal (S i) ^ (i+1)) :
    ∃ z : projLimRing S ψ, ∀ j k r : ℕ, j ≤ k → r ≤ k+1 →
      (x k).val j - z.val j ∈ maximalIdeal (S j) ^ r := by
  have chain (j k m r : ℕ) (hj : j ≤ k) (hk : k ≤ m) (hr : r ≤ k+1) :
      (x k).val j - (x m).val j ∈ maximalIdeal (S j) ^ r := by
    induction m, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [← sub_add_sub_cancel _ ((x m).val j)]
      exact add_mem ih (Ideal.pow_le_pow_right (by omega : r ≤ m+1)
        (lowerMod hs _ _ (hj.trans hm) _ (step m)))
  have lim (j : ℕ) : ∃ z : S j, ∀ n : ℕ, (x (j+n)).val j - z ∈ maximalIdeal (S j) ^ n := by
    have c : IsPrecomplete (maximalIdeal (S j)) (S j) := inferInstance
    obtain ⟨v, hv⟩ := c.prec (f := fun n => (x (j+n)).val j) (by
      intro m n h
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
      exact chain j (j+m) (j+n) m (by omega) (by omega) (by omega))
    refine ⟨v, fun n => ?_⟩
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hv n
  choose z hz using lim
  have final (j k r : ℕ) (hj : j ≤ k) (hr : r ≤ k+1) :
      (x k).val j - z j ∈ maximalIdeal (S j) ^ r := by
    rw [← sub_add_sub_cancel _ ((x (j+(k+r))).val j)]
    exact add_mem (chain _ _ _ _ hj (by omega) hr)
      (Ideal.pow_le_pow_right (by omega : r ≤ k+r) (hz j _))
  refine ⟨⟨z, fun i => separated _ _ (fun n => ?_)⟩, final⟩
  let k := i+1+n
  have h := Ideal.mem_map_of_mem (ψ i) (final (i+1) k n (by omega) (by omega))
  rw [map_sub, (x k).property i, Ideal.map_pow, map_maximalIdeal_of_surjective _ (hs i)] at h
  have t := sub_mem (final i k n (by omega) (by omega)) h
  rwa [sub_sub_sub_cancel_left] at t

lemma stable {A B : Type} [CommRing A] [CommRing B] [IsArtinianRing B]
    {k : ℕ} (p : A →+* B) (hp : Function.Surjective p)
    (K : ℕ → Submodule A (Fin k → A)) (h : Antitone K) :
    ∃ i, ∀ j ≥ i, ∀ x ∈ K i, ∃ y ∈ K j, ∀ l, p (x l) = p (y l) := by
  let F (i : ℕ) : Submodule B (Fin k → B) := {
    carrier := {v | ∃ x ∈ K i, ∀ l, v l = p (x l)}
    zero_mem' := ⟨0, (K i).zero_mem, fun _ => (map_zero p).symm⟩
    add_mem' := by
      rintro _ _ ⟨a, ha, e⟩ ⟨b, hb, d⟩
      exact ⟨a+b, (K i).add_mem ha hb, fun l => by simp [e, d]⟩
    smul_mem' := by
      rintro c _ ⟨a, ha, e⟩
      obtain ⟨r, rfl⟩ := hp c
      exact ⟨r • a, (K i).smul_mem r ha, fun l => by simp [e]⟩ }
  have mono : Antitone F := by
    intro i j hij
    rintro x ⟨a, ha, e⟩
    exact ⟨a, h hij ha, e⟩
  obtain ⟨i, hi⟩ := IsArtinian.monotone_stabilizes (R := B) (M := Fin k → B)
    ⟨fun i => OrderDual.toDual (F i), fun _ _ hij => mono hij⟩
  refine ⟨i, fun j hj x hx => ?_⟩
  have e : F i = F j := hi j hj
  have mem : (fun l => p (x l)) ∈ F j := e ▸ (show (fun l => p (x l)) ∈ F i from ⟨x, hx, fun _ => rfl⟩)
  exact mem

lemma mem_span_of_mem_proj {S : ℕ → Type} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsNoetherianRing (S i)] [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    {ψ : ∀ i, S (i+1) →+* S i} (hs : ∀ i, Function.Surjective (ψ i))
    {k : ℕ} (a : Fin k → projLimRing S ψ) (b : projLimRing S ψ)
    (h : ∀ j : ℕ, b.val j ∈ Ideal.span (Set.range fun t => (a t).val j)) :
    b ∈ Ideal.span (Set.range a) := by
  classical
  let A := projLimRing S ψ
  let L : (Fin k → A) →ₗ[A] A := {
    toFun := fun x => ∑ t, x t * a t
    map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro r x; simp [Finset.mul_sum, mul_assoc] }
  have hsol : ∀ j : ℕ, ∃ y : Fin k → A, (L y).val j = b.val j := by
    intro j
    have hj := h j
    rw [Ideal.mem_span_range_iff_exists_fun] at hj
    obtain ⟨c, hc⟩ := hj
    choose y hy using fun t => Relations.onto hs j (c t)
    refine ⟨y, ?_⟩
    change (∑ t, y t * a t).val j = b.val j
    rw [Relations.dot y a j, ← hc]
    exact Finset.sum_congr rfl fun t _ => by rw [show (y t).val j = c t from hy t]
  let K (i : ℕ) : Submodule A (Fin k → A) := {
    carrier := {x | (L x).val i = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change (L (x + y)).val i = 0
      rw [map_add]
      change (L x).val i + (L y).val i = 0
      rw [show (L x).val i = 0 from hx, show (L y).val i = 0 from hy, add_zero]
    smul_mem' := by
      intro r x hx
      change (L (r • x)).val i = 0
      rw [map_smul]
      change r.val i * (L x).val i = 0
      rw [show (L x).val i = 0 from hx, mul_zero] }
  have mono : Antitone K := fun i j hij x hx =>
    Relations.lower (x := L x) (y := 0) hij hx
  let p (i : ℕ) := (Ideal.Quotient.mk (maximalIdeal (S i) ^ (i+1))).comp
    ((Pi.evalRingHom S i).comp (projLimRing S ψ).subtype)
  have hs' (i : ℕ) : Function.Surjective (p i) :=
    Ideal.Quotient.mk_surjective.comp (Relations.onto hs i)
  have art' (i : ℕ) : IsArtinianRing (S i ⧸ maximalIdeal (S i) ^ (i+1)) := art i
  choose c hc using fun i => stable (p i) (hs' i) K mono
  let W (i : ℕ) (x : Fin k → A) := (L x).val (max i (c i)) = b.val (max i (c i))
  have start : ∃ x, W 0 x := hsol _
  have next (i : ℕ) (x : Fin k → A) (hx : W i x) :
      ∃ y, W (i+1) y ∧ ∀ l, p i (x l) = p i (y l) := by
    let r := max (c i) (max (i+1) (c (i+1)))
    obtain ⟨u, hu⟩ := hsol r
    have e : x - u ∈ K (c i) := by
      change (L (x - u)).val (c i) = 0
      rw [map_sub]
      change (L x).val (c i) - (L u).val (c i) = 0
      rw [Relations.lower (x := L x) (y := b) (le_max_right i _) hx,
        Relations.lower (x := L u) (y := b) (le_max_left _ _) hu, sub_self]
    obtain ⟨z, hz, ez⟩ := hc i r (le_max_left _ _) _ e
    refine ⟨z + u, ?_, fun l => ?_⟩
    · apply Relations.lower (x := L (z + u)) (y := b) (le_max_right (c i) _)
      rw [map_add]
      change (L z).val r + (L u).val r = _
      rw [hz, zero_add, hu]
    · simp only [Pi.add_apply, map_add, ← ez, Pi.sub_apply, map_sub, sub_add_cancel]
  let seq : ∀ i, {x // W i x} := Nat.rec ⟨_, start.choose_spec⟩
    (fun i x => ⟨_, (next i x.val x.property).choose_spec.1⟩)
  have agree (l : Fin k) (i : ℕ) :
      ((seq i).val l).val i - ((seq (i+1)).val l).val i ∈ maximalIdeal (S i) ^ (i+1) :=
    Ideal.Quotient.eq.mp ((next i _ (seq i).property).choose_spec.2 l)
  choose y hy using fun l => diagonal hs (fun i => (seq i).val l) (agree l)
  have heq : ∑ t, y t * a t = b := by
    apply Subtype.ext
    funext j
    apply separated
    intro r
    let i := max r j
    have ji : j ≤ i := le_max_right _ _
    have e := Relations.lower (x := L (seq i).val) (y := b)
      (ji.trans (le_max_left _ (c i))) (seq i).property
    change (∑ t, y t * a t).val j - b.val j ∈ _
    rw [← e]
    change (∑ t, y t * a t).val j - (∑ t, (seq i).val t * a t).val j ∈ _
    rw [Relations.dot y a j, Relations.dot (seq i).val a j, ← Finset.sum_sub_distrib]
    apply Ideal.sum_mem
    intro t _
    rw [← sub_mul]
    exact Ideal.mul_mem_right _ _ (by
      rw [← neg_sub]
      exact neg_mem (hy t j i r ji (by dsimp [i]; omega)))
  rw [Ideal.mem_span_range_iff_exists_fun]
  exact ⟨y, heq⟩



private def downHom {S : ℕ → Type} [∀ i, CommRing (S i)]
    (ψ : ∀ i, S (i + 1) →+* S i) (j : ℕ) : ∀ d : ℕ, S (j + d) →+* S j
  | 0 => RingHom.id (S j)
  | d + 1 => (downHom ψ j d).comp (ψ (j + d))

private lemma downHom_step {S : ℕ → Type} [∀ i, CommRing (S i)]
    (ψ : ∀ i, S (i + 1) →+* S i) :
    ∀ (d j : ℕ) (x : S (j + (d + 1))),
      ψ j (downHom ψ (j + 1) d ((by omega : j + (d + 1) = (j + 1) + d) ▸ x)) =
        downHom ψ j (d + 1) x
  | 0, j, x => rfl
  | d + 1, j, x => by
    have h1 := downHom_step ψ d j (ψ (j + (d + 1)) x)
    have hcast : ∀ (a b : ℕ) (hab : a = b) (z : S (a + 1)),
        ψ b ((congrArg (· + 1) hab) ▸ z) = hab ▸ ψ a z := by
      rintro a _ rfl z; rfl
    have heq : j + (d + 1) = (j + 1) + d := by omega
    have h2 : ψ ((j + 1) + d) ((congrArg (· + 1) heq) ▸ x) = heq ▸ ψ (j + (d + 1)) x :=
      hcast (j + (d + 1)) ((j + 1) + d) heq x
    change ψ j (downHom ψ (j + 1) d (ψ ((j + 1) + d) _)) = downHom ψ j (d + 1) (ψ (j + (d + 1)) x)
    rw [← h1]
    congr 2

private lemma downHom_compat {S : ℕ → Type} [∀ i, CommRing (S i)]
    (ψ : ∀ i, S (i + 1) →+* S i) (k : ℕ)
    (y : projLimRing (fun i => S (k + i)) (fun i => ψ (k + i))) :
    ∀ (d m : ℕ),
      downHom ψ (k + m) d ((by omega : k + (m + d) = (k + m) + d) ▸ y.val (m + d)) = y.val m
  | 0, m => rfl
  | d + 1, m => by
    have hcast : ∀ (a b : ℕ) (hab : a = b) (z : S (a + 1)),
        ψ b ((congrArg (· + 1) hab) ▸ z) = hab ▸ ψ a z := by
      rintro a _ rfl z; rfl
    have heq : k + (m + d) = (k + m) + d := by omega
    have h2 := hcast (k + (m + d)) ((k + m) + d) heq (y.val (m + (d + 1)))
    have hp : ψ (k + (m + d)) (y.val (m + (d + 1))) = y.val (m + d) := y.property (m + d)
    change downHom ψ (k + m) d (ψ ((k + m) + d) _) = y.val m
    rw [h2, hp]
    exact downHom_compat ψ k y d m

private noncomputable def tailEquiv {S : ℕ → Type} [∀ i, CommRing (S i)]
    (ψ : ∀ i, S (i + 1) →+* S i) (k : ℕ) :
    projLimRing S ψ ≃+* projLimRing (fun i => S (k + i)) (fun i => ψ (k + i)) := by
  let f : projLimRing S ψ →+* projLimRing (fun i => S (k + i)) (fun i => ψ (k + i)) := {
    toFun := fun x => ⟨fun i => x.val (k + i), fun i => x.property (k + i)⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  refine RingEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have hge : ∀ i, x.val (k + i) = y.val (k + i) := fun i =>
      congrArg (fun z : projLimRing (fun j => S (k + j)) (fun j => ψ (k + j)) => z.val i) hxy
    apply Subtype.ext
    funext j
    by_cases hj : k ≤ j
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj; exact hge i
    · exact Relations.lower (show j ≤ k by omega) (by simpa using hge 0)
  · intro y
    let xfun : ∀ j, S j := fun j =>
      downHom ψ j k ((by omega : k + j = j + k) ▸ y.val j)
    have hx_mem : ∀ j, ψ j (xfun (j + 1)) = xfun j := by
      intro j
      dsimp only [xfun]
      have h1 := downHom_step ψ k j ((by omega : k + (j + 1) = j + (k + 1)) ▸ y.val (j + 1))
      have hcast : ∀ (a b : ℕ) (hab : a = b) (z : S (a + 1)),
          ψ b ((congrArg (· + 1) hab) ▸ z) = hab ▸ ψ a z := by
        rintro a _ rfl z; rfl
      have heq : k + j = j + k := by omega
      have h2 := hcast (k + j) (j + k) heq (y.val (j + 1))
      have hp : ψ (k + j) (y.val (j + 1)) = y.val j := y.property j
      have h3 : downHom ψ j (k + 1) ((by omega : k + (j + 1) = j + (k + 1)) ▸ y.val (j + 1)) =
          downHom ψ j k ((by omega : k + j = j + k) ▸ y.val j) := by
        change downHom ψ j k (ψ (j + k) _) = _
        rw [h2, hp]
      rw [← h3, ← h1]
      have heq_cast : ∀ {a b c : ℕ} (h1 : a = c) (h2 : a = b) (h3 : b = c) (z : S a),
          h1 ▸ z = h3 ▸ (h2 ▸ z) := by
        intro a b c h1 h2 h3 z; subst h2; subst h3; rfl
      exact congrArg (ψ j) (congrArg (downHom ψ (j + 1) k) (heq_cast _ _ _ (y.val (j + 1))))
    refine ⟨⟨xfun, hx_mem⟩, Subtype.ext (funext fun m => ?_)⟩
    change downHom ψ (k + m) k ((by omega : k + (k + m) = (k + m) + k) ▸ y.val (k + m)) = y.val m
    have h1 := downHom_compat ψ k y k m
    have hkm : ∀ (a b : ℕ) (hab : a = b) (h1 : k + a = (k + m) + k) (h2 : k + b = (k + m) + k),
        (h1 ▸ y.val a : S ((k + m) + k)) = h2 ▸ y.val b := by
      rintro a _ rfl h1 h2; rfl
    rw [← h1]
    exact congrArg (downHom ψ (k + m) k) (hkm (k + m) (m + k) (Nat.add_comm k m) _ _)

private lemma tailEquiv_val {S : ℕ → Type} [∀ i, CommRing (S i)]
    (ψ : ∀ i, S (i + 1) →+* S i) (k : ℕ) (x : projLimRing S ψ) (i : ℕ) :
    (tailEquiv ψ k x).val i = x.val (k + i) := rfl
lemma projLimRing_isLocalRing {S : ℕ → Type} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    {ψ : ∀ i, S (i + 1) →+* S i} (hs : ∀ i, Function.Surjective (ψ i)) :
    IsLocalRing (projLimRing S ψ) := by
  have : Nontrivial (projLimRing S ψ) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg (fun x : projLimRing S ψ => x.val 0) h)⟩⟩
  refine IsLocalRing.of_is_unit_or_is_unit_of_add_one ?_
  intro a b hab
  have hab0 : a.val 0 + b.val 0 = 1 := congrArg (fun x : projLimRing S ψ => x.val 0) hab
  have hu : ∀ x : projLimRing S ψ, IsUnit (x.val 0) → IsUnit x := by
    intro x hx0
    have hxi : ∀ i, IsUnit (x.val i) := by
      intro i
      induction i with
      | zero => exact hx0
      | succ i ih =>
        have : IsLocalHom (ψ i) := IsLocalHom.of_surjective _ (hs i)
        exact isUnit_of_map_unit (ψ i) (x.val (i + 1)) (by rwa [x.property i])
    choose u hu using hxi
    have hinv : (fun i => (u i)⁻¹.val) ∈ projLimRing S ψ := by
      intro i
      change ψ i (u (i + 1))⁻¹.val = (u i)⁻¹.val
      apply (u i).isUnit.mul_left_cancel
      rw [Units.mul_inv]
      have h1 : (u i : S i) = ψ i (u (i + 1) : S (i + 1)) := by
        rw [hu i, hu (i + 1), x.property i]
      rw [h1, ← map_mul, Units.mul_inv, map_one]
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (funext fun i => ?_)⟩
    change x.val i * (u i)⁻¹.val = 1
    rw [← hu i, Units.mul_inv]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab0 with ha | hb
  · exact Or.inl (hu a ha)
  · exact Or.inr (hu b hb)

lemma mem_minimalPrimes_comap_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {I : Ideal A} {P : Ideal B}
    (hP : P ∈ (I.map e.toRingHom).minimalPrimes) :
    P.comap e.toRingHom ∈ I.minimalPrimes := by
  have : P.IsPrime := hP.1.1
  refine ⟨⟨Ideal.comap_isPrime e.toRingHom P, ?_⟩, ?_⟩
  · intro x hx
    exact hP.1.2 (Ideal.mem_map_of_mem e.toRingHom hx)
  · intro Q ⟨hQp, hIQ⟩ hQP
    have : Q.IsPrime := hQp
    have hQmap : (Q.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
    have hIle : I.map e.toRingHom ≤ Q.map e.toRingHom := Ideal.map_mono hIQ
    have hQleP : Q.map e.toRingHom ≤ P := by
      rw [Ideal.map_le_iff_le_comap]
      exact hQP
    have hP_le : P ≤ Q.map e.toRingHom := hP.2 ⟨hQmap, hIle⟩ hQleP
    intro x hx
    have hmem : e x ∈ Q.map e.toRingHom := hP_le hx
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hmem
    obtain ⟨y, hy, hye⟩ := hmem
    exact e.injective hye ▸ hy

lemma isRegular_snoc_of_step {R : Type*} [CommRing R] {k : ℕ}
    {a : Fin (k + 1) → R}
    (hprev : RingTheory.Sequence.IsRegular R (List.ofFn fun j : Fin k => a j.castSucc))
    (hstep : ∀ b : R, a (Fin.last k) * b ∈ Ideal.span (Set.range fun j : Fin k => a j.castSucc) →
      b ∈ Ideal.span (Set.range fun j : Fin k => a j.castSucc))
    (hne : Ideal.span (Set.range a) ≠ ⊤) :
    RingTheory.Sequence.IsRegular R (List.ofFn a) := by
  let a' : Fin k → R := fun j => a j.castSucc
  let z : R := a (Fin.last k)
  have hofFn : List.ofFn a = List.ofFn a' ++ [z] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  rw [hofFn]
  have hofList : Ideal.ofList (List.ofFn a') = Ideal.span (Set.range a') := by
    change Ideal.span {r | r ∈ List.ofFn a'} = Ideal.span (Set.range a')
    congr 1; ext r; rw [Set.mem_ofPred_eq, List.mem_ofFn]; exact Set.mem_range.symm
  have hofList_all : Ideal.ofList (List.ofFn a' ++ [z]) = Ideal.span (Set.range a) := by
    rw [← hofFn]
    change Ideal.span {r | r ∈ List.ofFn a} = Ideal.span (Set.range a)
    congr 1; ext r; rw [Set.mem_ofPred_eq, List.mem_ofFn]; exact Set.mem_range.symm
  have hweak : RingTheory.Sequence.IsWeaklyRegular R (List.ofFn a' ++ [z]) := by
    rw [RingTheory.Sequence.isWeaklyRegular_append_iff]
    refine ⟨hprev.1, ?_⟩
    rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    have hsmul : Ideal.ofList (List.ofFn a') • (⊤ : Submodule R R) = Ideal.span (Set.range a') := by
      rw [hofList, Ideal.smul_eq_mul, Ideal.mul_top]
    rw [hsmul]
    intro x y hxy
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : z * (b - c) ∈ Ideal.span (Set.range a') := by
      have h0 : Ideal.Quotient.mk (Ideal.span (Set.range a')) (z * b - z * c) = 0 := by
        rw [map_sub]
        have h1 : z • Ideal.Quotient.mk (Ideal.span (Set.range a')) b =
            Ideal.Quotient.mk (Ideal.span (Set.range a')) (z * b) := by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
        have h2 : z • Ideal.Quotient.mk (Ideal.span (Set.range a')) c =
            Ideal.Quotient.mk (Ideal.span (Set.range a')) (z * c) := by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
        dsimp only at hxy; rw [← h1, ← h2, hxy, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem, ← mul_sub] at h0
      exact h0
    exact Ideal.Quotient.eq.mpr (hstep (b - c) hsub)
  refine ⟨hweak, ?_⟩
  rw [hofList_all, Ideal.smul_eq_mul, Ideal.mul_top]
  exact hne.symm



private noncomputable def quotTrans {S : ℕ → Type} [∀ i, CommRing (S i)]
    (ψ : ∀ i, S (i + 1) →+* S i) {n : ℕ} (a : Fin n → projLimRing S ψ) (j : ℕ) :
    (S (j + 1) ⧸ Ideal.span (Set.range fun k => (a k).val (j + 1))) →+*
      (S j ⧸ Ideal.span (Set.range fun k => (a k).val j)) :=
  Ideal.Quotient.lift (Ideal.span (Set.range fun k => (a k).val (j + 1)))
    ((Ideal.Quotient.mk (Ideal.span (Set.range fun k => (a k).val j))).comp (ψ j)) (by
      intro x hx
      rw [Ideal.mem_span_range_iff_exists_fun] at hx
      obtain ⟨f, rfl⟩ := hx
      rw [RingHom.comp_apply, map_sum]
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.sum_mem _ fun k _ => ?_)
      rw [map_mul, (a k).property j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))

/-- Surjective ring homomorphism from `projLimRing S ψ` to `projLimRing A (quotTrans ψ a)`
whose kernel is `Ideal.span (Set.range a)`. -/
lemma quotProjLim_surj_and_ker {S : ℕ → Type} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsNoetherianRing (S i)] [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    {ψ : ∀ i, S (i + 1) →+* S i} (hs : ∀ i, Function.Surjective (ψ i))
    {n : ℕ} (a : Fin n → projLimRing S ψ) :
    let A (j : ℕ) := S j ⧸ Ideal.span (Set.range fun k => (a k).val j)
    let psi := quotTrans ψ a
    ∃ q : projLimRing S ψ →+* projLimRing A psi,
      (∀ x j, (q x).val j = Ideal.Quotient.mk _ (x.val j)) ∧
      Function.Surjective q ∧
      RingHom.ker q = Ideal.span (Set.range a) := by
  classical
  intro A psi
  let q : projLimRing S ψ →+* projLimRing A psi := {
    toFun := fun x => ⟨fun j => Ideal.Quotient.mk _ (x.val j), fun j => by
      change Ideal.Quotient.mk _ (ψ j (x.val (j + 1))) = Ideal.Quotient.mk _ (x.val j)
      rw [x.property j]⟩
    map_zero' := Subtype.ext (funext fun j => map_zero _)
    map_one' := Subtype.ext (funext fun j => map_one _)
    map_add' := fun x y => Subtype.ext (funext fun j => map_add _ (x.val j) (y.val j))
    map_mul' := fun x y => Subtype.ext (funext fun j => map_mul _ (x.val j) (y.val j)) }
  refine ⟨q, fun _ _ => rfl, ?_, ?_⟩
  · intro y
    have h0 : ∃ x : S 0, Ideal.Quotient.mk _ x = y.val 0 := Ideal.Quotient.mk_surjective _
    have hstep : ∀ j (xj : S j), Ideal.Quotient.mk _ xj = y.val j →
        ∃ xj1 : S (j + 1), Ideal.Quotient.mk _ xj1 = y.val (j + 1) ∧ ψ j xj1 = xj := by
      intro j xj hxj
      obtain ⟨x', hx'⟩ := Ideal.Quotient.mk_surjective (y.val (j + 1))
      have hdiff_mem : ψ j x' - xj ∈ Ideal.span (Set.range fun k => (a k).val j) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
        have h1 : Ideal.Quotient.mk (Ideal.span (Set.range fun k => (a k).val j)) (ψ j x') = y.val j := by
          change psi j (Ideal.Quotient.mk _ x') = y.val j
          rw [hx', y.property j]
        rw [h1, hxj, sub_self]
      rw [Ideal.mem_span_range_iff_exists_fun] at hdiff_mem
      obtain ⟨c, hc⟩ := hdiff_mem
      choose c' hc' using fun k => hs j (c k)
      let u : S (j + 1) := ∑ k : Fin n, c' k * (a k).val (j + 1)
      have hu_mem : u ∈ Ideal.span (Set.range fun k => (a k).val (j + 1)) :=
        Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
      have hu_map : ψ j u = ψ j x' - xj := by
        rw [← hc]
        dsimp only [u]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, hc' k, (a k).property j]
      refine ⟨x' - u, ?_, ?_⟩
      · rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hu_mem, sub_zero, hx']
      · rw [map_sub, hu_map]; ring
    let seq : ∀ j, {x : S j // Ideal.Quotient.mk _ x = y.val j} := fun j =>
      Nat.rec ⟨h0.choose, h0.choose_spec⟩
        (fun m prev => ⟨(hstep m prev.1 prev.2).choose, (hstep m prev.1 prev.2).choose_spec.1⟩) j
    refine ⟨⟨fun j => (seq j).1, fun j => (hstep j (seq j).1 (seq j).2).choose_spec.2⟩, ?_⟩
    exact Subtype.ext (funext fun j => (seq j).2)
  · apply le_antisymm
    · intro x hx
      apply mem_span_of_mem_proj hs a x
      intro j
      have hj : (q x).val j = 0 := congrArg (fun z : projLimRing A psi => z.val j) (RingHom.mem_ker.mp hx)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hj
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      change q (a k) = 0
      apply Subtype.ext
      funext j
      change Ideal.Quotient.mk _ ((a k).val j) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)

lemma stagewise_step (h₂ : H2) (h₃ : H3)
    (S : ℕ → Type) [∀ i, CommRing (S i)] [∀ i, IsRegularLocalRing (S i)]
    [∀ i, IsAdicComplete (maximalIdeal (S i)) (S i)]
    (ψ : ∀ i, S (i + 1) →+* S i) (hs : ∀ i, Function.Surjective (ψ i))
    (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ]
    [IsAdicComplete (maximalIdeal Λ) Λ] (w : Λ) (c : ∀ i, Λ →+* S i)
    (hw : maximalIdeal Λ = Ideal.span {w}) (hw0 : w ≠ 0)
    (hc : ∀ i, (ψ i).comp (c (i + 1)) = c i) (hcl : ∀ i, IsLocalHom (c i))
    (hres : ∀ i, ∀ y : S i, ∃ x, y - c i x ∈ maximalIdeal (S i))
    (n : ℕ) (a : Fin n → projLimRing S ψ)
    (hreg : ∀ i, RingTheory.Sequence.IsRegular (S i) (List.ofFn fun k => (a k).val i)) :
    let J := Ideal.span (Set.range a)
    (∃ U : Finset (Ideal (projLimRing S ψ)),
      (∀ P ∈ U, P ∈ J.minimalPrimes) ∧
      ∀ x y, x * y ∈ J → y ∉ J → ∃ P ∈ U, x ∈ P) ∧
    (∀ x : projLimRing S ψ, (∀ y, x * y ∈ J → y ∈ J) →
      ∃ i₁, ∀ i ≥ i₁, ∀ b : S i,
        x.val i * b ∈ Ideal.span (Set.range fun k => (a k).val i) →
        b ∈ Ideal.span (Set.range fun k => (a k).val i)) := by
  classical
  dsimp only [H2] at h₂
  dsimp only [H3] at h₃
  let A (j : ℕ) := S j ⧸ Ideal.span (Set.range fun k => (a k).val j)
  let psi := quotTrans ψ a
  have hpsi : ∀ j x, psi j (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (ψ j x) :=
    fun _ _ => rfl
  have hpres :
      ∃ (d : ℕ → ℕ) (hd : ∀ j, d j ≤ d (j + 1))
        (θ : ∀ j, MvPowerSeries (Fin (d j)) Λ →+* A j)
        (r₀ : ℕ) (e : Fin r₀ → projLimRing A psi)
        (M : ∀ j, Matrix (Fin r₀) (Fin r₀) (MvPowerSeries (Fin (d j)) Λ)),
        (∀ j x, psi j (θ (j + 1) x) = θ j (MvPowerSeries.killCompl (Fin.castLEEmb (hd j)) x)) ∧
        (∀ j i k, MvPowerSeries.killCompl (Fin.castLEEmb (hd j)) (M (j + 1) i k) = M j i k) ∧
        (∀ j (y : A j), ∃ v : Fin r₀ → MvPowerSeries (Fin (d j)) Λ,
          ∑ k, θ j (v k) * (e k).val j = y) ∧
        (∀ j (v : Fin r₀ → MvPowerSeries (Fin (d j)) Λ),
          (∑ k, θ j (v k) * (e k).val j = 0) ↔ ∃ u : Fin r₀ → MvPowerSeries (Fin (d j)) Λ,
            (M j).mulVec u = v) ∧
        MvPowerSeries.constantCoeff (M 0).det ≠ 0 :=
    h₂ S ψ hs Λ w c hw hw0 hc hcl hres n a hreg psi hpsi
  obtain ⟨d, hd, θ, r₀, e, M, hθ, hM, hsurj, hker, hd0⟩ := hpres
  obtain ⟨⟨UA, hUA_min, hUA_cov⟩, hpers⟩ :=
    h₃ Λ d hd A psi θ hθ r₀ e M hM hsurj hker hd0
  obtain ⟨q, hq_val, hq_surj, hq_ker⟩ := quotProjLim_surj_and_ker hs a
  let J := Ideal.span (Set.range a)
  refine ⟨⟨UA.image (Ideal.comap q), ?_, ?_⟩, ?_⟩
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    have hQmin := hUA_min Q hQ
    have : Q.IsPrime := hQmin.1.1
    refine ⟨⟨Ideal.comap_isPrime q Q, ?_⟩, ?_⟩
    · intro x hx
      have hx0 : q x = 0 := RingHom.mem_ker.mp (hq_ker.symm ▸ hx)
      change q x ∈ Q
      rw [hx0]; exact Q.zero_mem
    · intro P' ⟨hP'prime, hJP'⟩ hP'le
      have : P'.IsPrime := hP'prime
      have hker_le : RingHom.ker q ≤ P' := hq_ker.le.trans hJP'
      have hmap_prime : (P'.map q).IsPrime := Ideal.map_isPrime_of_surjective hq_surj hker_le
      have hmap_le : P'.map q ≤ Q := Ideal.map_le_iff_le_comap.mpr hP'le
      have hQ_le : Q ≤ P'.map q := hQmin.2 ⟨hmap_prime, bot_le⟩ hmap_le
      intro x hx
      have hmem : q x ∈ P'.map q := hQ_le hx
      rw [Ideal.mem_map_iff_of_surjective q hq_surj] at hmem
      obtain ⟨y, hy, hye⟩ := hmem
      have hsub : x - y ∈ P' := hker_le (RingHom.mem_ker.mpr (by rw [map_sub, hye, sub_self]))
      simpa using P'.add_mem hsub hy
  · intro x y hxy hy
    have hxy0 : q x * q y = 0 := by rw [← map_mul]; exact RingHom.mem_ker.mp (hq_ker.symm ▸ hxy)
    have hy0 : q y ≠ 0 := fun h => hy (hq_ker ▸ RingHom.mem_ker.mpr h)
    obtain ⟨Q, hQU, hqx⟩ := hUA_cov (q x) (q y) hxy0 hy0
    exact ⟨Q.comap q, Finset.mem_image.mpr ⟨Q, hQU, rfl⟩, hqx⟩
  · intro x hx
    have hqx_nzd : ∀ y : projLimRing A psi, q x * y = 0 → y = 0 := by
      intro y hy
      obtain ⟨y₀, rfl⟩ := hq_surj y
      rw [← map_mul] at hy
      have hmem : x * y₀ ∈ J := by
        change x * y₀ ∈ Ideal.span (Set.range a)
        rw [← hq_ker]; exact RingHom.mem_ker.mpr hy
      exact RingHom.mem_ker.mp (by rw [hq_ker]; exact hx y₀ hmem)
    obtain ⟨i₁, hi₁⟩ := hpers (q x) hqx_nzd
    refine ⟨i₁, fun i hi b hb => ?_⟩
    have hb0 : (q x).val i * Ideal.Quotient.mk _ b = 0 := by
      rw [hq_val x i, ← map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hi₁ i hi _ hb0)

end Helpers

open Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_243113_R3.H3 := by
  classical
  intro h₁ h₂ h₃ S _ _ _ ψ hs n J hJ0 hJn hsteps
  obtain ⟨Λ, _, _, _, _, w, c, hw, hw0, hc, hcl, hres⟩ := h₁ S ψ hs
  choose aseq haseq_eq haseq_reg using fun (k : Fin n) => hsteps k.1 k.2
  have hJ_span : ∀ k (hk : k ≤ n),
      J k = Ideal.span (Set.range fun j : Fin k => aseq ⟨j.1, by omega⟩) := by
    intro k hk
    induction k with
    | zero => rw [hJ0]; simp [Set.range_eq_empty]
    | succ k ih =>
      rw [haseq_eq ⟨k, hk⟩, ih (by omega)]
      apply le_antisymm
      · refine sup_le (Ideal.span_mono ?_) ?_
        · rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩
        · rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span ⟨Fin.last k, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span ⟨j', rfl⟩)
  have hJ_le_n : ∀ k ≤ n, J k ≤ J n := by
    intro k hk
    rw [hJ_span k hk, hJ_span n le_rfl]
    apply Ideal.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.1, by omega⟩, rfl⟩
  have hproper_proj : ∀ k (hk : k ≤ n) (i : ℕ),
      Ideal.span (Set.range fun j : Fin k => (aseq ⟨j.1, by omega⟩).val i) ≠ ⊤ := by
    intro k hk i htop
    have : IsLocalRing (projLimRing S ψ) := projLimRing_isLocalRing hs
    have hJk_ne : J k ≠ ⊤ := fun h => hJn (top_unique (h ▸ hJ_le_n k hk))
    have hJk_le : J k ≤ maximalIdeal (projLimRing S ψ) := le_maximalIdeal hJk_ne
    have hle_m : Ideal.span (Set.range fun j : Fin k => (aseq ⟨j.1, by omega⟩).val i) ≤
        maximalIdeal (S i) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hmem : aseq ⟨j.1, by omega⟩ ∈ maximalIdeal (projLimRing S ψ) :=
        hJk_le (by rw [hJ_span k hk]; exact Ideal.subset_span ⟨j, rfl⟩)
      change (aseq ⟨j.1, by omega⟩).val i ∈ maximalIdeal (S i)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem ⊢
      intro hu
      apply hmem
      have h0 : IsUnit ((aseq ⟨j.1, by omega⟩).val 0) := by
        have hdown : ∀ m, IsUnit ((aseq ⟨j.1, by omega⟩).val m) →
            IsUnit ((aseq ⟨j.1, by omega⟩).val 0) := by
          intro m hm
          induction m with
          | zero => exact hm
          | succ m ihm =>
            exact ihm ((aseq ⟨j.1, by omega⟩).property m ▸ hm.map (ψ m))
        exact hdown i hu
      have hall : ∀ m, IsUnit ((aseq ⟨j.1, by omega⟩).val m) := by
        intro m
        induction m with
        | zero => exact h0
        | succ m ihm =>
          have : IsLocalHom (ψ m) := IsLocalHom.of_surjective _ (hs m)
          exact isUnit_of_map_unit (ψ m) _ (by rwa [(aseq ⟨j.1, by omega⟩).property m])
      choose u hu' using hall
      have hinv : (fun m => (u m)⁻¹.val) ∈ projLimRing S ψ := by
        intro m
        change ψ m (u (m + 1))⁻¹.val = (u m)⁻¹.val
        apply (u m).isUnit.mul_left_cancel
        rw [Units.mul_inv]
        have h1 : (u m : S m) = ψ m (u (m + 1) : S (m + 1)) := by
          rw [hu' m, hu' (m + 1), (aseq ⟨j.1, by omega⟩).property m]
        rw [h1, ← map_mul, Units.mul_inv, map_one]
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (funext fun m => by
        change (aseq ⟨j.1, by omega⟩).val m * (u m)⁻¹.val = 1
        rw [← hu' m, Units.mul_inv])⟩
    exact (maximalIdeal.isMaximal (S i)).ne_top (top_unique (htop ▸ hle_m))
  have hreg_stage : ∀ k (hk : k ≤ n),
      ∃ ik : ℕ, ∀ i ≥ ik,
        RingTheory.Sequence.IsRegular (S i)
          (List.ofFn fun j : Fin k => (aseq ⟨j.1, by omega⟩).val i) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨0, fun i _ => ?_⟩
      change RingTheory.Sequence.IsRegular (S i) []
      exact RingTheory.Sequence.IsRegular.nil (R := S i) (M := S i)
    | succ k ih =>
      obtain ⟨ik, hik⟩ := ih (by omega)
      let Sk : ℕ → Type := fun i => S (ik + i)
      let ψk : ∀ i, Sk (i + 1) →+* Sk i := fun i => ψ (ik + i)
      have hsk : ∀ i, Function.Surjective (ψk i) := fun i => hs (ik + i)
      let ek : projLimRing S ψ ≃+* projLimRing Sk ψk := tailEquiv ψ ik
      let ck : ∀ i, Λ →+* Sk i := fun i => c (ik + i)
      let ak : Fin k → projLimRing Sk ψk := fun j => ek (aseq ⟨j.1, by omega⟩)
      have hak_reg : ∀ i, RingTheory.Sequence.IsRegular (Sk i)
          (List.ofFn fun j => (ak j).val i) := by
        intro i
        have hval : (fun j : Fin k => (ak j).val i) =
            (fun j : Fin k => (aseq ⟨j.1, by omega⟩).val (ik + i)) := by
          funext j; exact tailEquiv_val ψ ik _ i
        rw [hval]
        exact hik (ik + i) (Nat.le_add_right ik i)
      have hres_k := (stagewise_step h₂ h₃ Sk ψk hsk Λ w ck hw hw0
        (fun i => hc (ik + i)) (fun i => hcl (ik + i)) (fun i => hres (ik + i))
        k ak hak_reg).2
      have hnext_nzd : ∀ y : projLimRing Sk ψk,
          ek (aseq ⟨k, hk⟩) * y ∈ Ideal.span (Set.range ak) → y ∈ Ideal.span (Set.range ak) := by
        intro y hy
        obtain ⟨y₀, rfl⟩ := ek.surjective y
        have hmap_span : Ideal.span (Set.range ak) = (J k).map ek.toRingHom := by
          rw [hJ_span k (by omega), Ideal.map_span]
          congr 1; ext x; simp [ak]
        rw [hmap_span, ← map_mul, Ideal.mem_map_iff_of_surjective ek.toRingHom ek.surjective] at hy
        obtain ⟨z, hz, hze⟩ := hy
        have hmem : aseq ⟨k, hk⟩ * y₀ ∈ J k := ek.injective hze ▸ hz
        rw [hmap_span]
        exact Ideal.mem_map_of_mem ek.toRingHom (haseq_reg ⟨k, hk⟩ y₀ hmem)
      obtain ⟨i₁, hi₁⟩ := hres_k (ek (aseq ⟨k, hk⟩)) hnext_nzd
      refine ⟨ik + i₁, fun i hi => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show ik ≤ i by omega)
      have hd_ge : d ≥ i₁ := by omega
      have hprev_d : RingTheory.Sequence.IsRegular (S (ik + d))
          (List.ofFn fun j : Fin k => (aseq ⟨j.1, by omega⟩).val (ik + d)) := hik (ik + d) (by omega)
      have hstep_d : ∀ b : S (ik + d),
          (aseq ⟨k, hk⟩).val (ik + d) * b ∈ Ideal.span (Set.range fun j : Fin k => (aseq ⟨j.1, by omega⟩).val (ik + d)) →
          b ∈ Ideal.span (Set.range fun j : Fin k => (aseq ⟨j.1, by omega⟩).val (ik + d)) := by
        intro b hb
        have h1 := hi₁ d hd_ge b
        have hval_k : (ek (aseq ⟨k, hk⟩)).val d = (aseq ⟨k, hk⟩).val (ik + d) :=
          tailEquiv_val ψ ik _ d
        have hval_j : (fun j : Fin k => (ak j).val d) =
            (fun j : Fin k => (aseq ⟨j.1, by omega⟩).val (ik + d)) := by
          funext j; exact tailEquiv_val ψ ik _ d
        rw [hval_k, hval_j] at h1
        exact h1 hb
      exact isRegular_snoc_of_step
        (a := fun j : Fin (k + 1) => (aseq ⟨j.1, by omega⟩).val (ik + d))
        hprev_d hstep_d (hproper_proj (k + 1) hk (ik + d))
  obtain ⟨in_, hin⟩ := hreg_stage n le_rfl
  let Sn : ℕ → Type := fun i => S (in_ + i)
  let ψn : ∀ i, Sn (i + 1) →+* Sn i := fun i => ψ (in_ + i)
  have hsn : ∀ i, Function.Surjective (ψn i) := fun i => hs (in_ + i)
  let en : projLimRing S ψ ≃+* projLimRing Sn ψn := tailEquiv ψ in_
  let cn : ∀ i, Λ →+* Sn i := fun i => c (in_ + i)
  let an : Fin n → projLimRing Sn ψn := fun j => en (aseq j)
  have han_reg : ∀ i, RingTheory.Sequence.IsRegular (Sn i) (List.ofFn fun j => (an j).val i) := by
    intro i
    have hval : (fun j : Fin n => (an j).val i) = (fun j : Fin n => (aseq j).val (in_ + i)) := by
      funext j; exact tailEquiv_val ψ in_ _ i
    rw [hval]
    exact hin (in_ + i) (Nat.le_add_right in_ i)
  obtain ⟨U, hU_min, hU_cov⟩ := (stagewise_step h₂ h₃ Sn ψn hsn Λ w cn hw hw0
    (fun i => hc (in_ + i)) (fun i => hcl (in_ + i)) (fun i => hres (in_ + i))
    n an han_reg).1
  have hJn_map : Ideal.span (Set.range an) = (J n).map en.toRingHom := by
    rw [hJ_span n le_rfl, Ideal.map_span]
    congr 1; ext x; simp [an]
  refine ⟨U.image (fun P => P.comap en.toRingHom), ?_, ?_⟩
  · intro Q hQ
    obtain ⟨P, hPU, rfl⟩ := Finset.mem_image.mp hQ
    have hPmin : P ∈ ((J n).map en.toRingHom).minimalPrimes := hJn_map ▸ hU_min P hPU
    exact mem_minimalPrimes_comap_ringEquiv en hPmin
  · intro x y hxy hy
    have hxy' : en x * en y ∈ Ideal.span (Set.range an) := by
      rw [hJn_map, ← map_mul]
      exact Ideal.mem_map_of_mem en.toRingHom hxy
    have hy' : en y ∉ Ideal.span (Set.range an) := by
      rw [hJn_map, Ideal.mem_map_iff_of_surjective en.toRingHom en.surjective]
      rintro ⟨z, hz, hze⟩
      exact hy (en.injective hze ▸ hz)
    obtain ⟨P, hPU, hxP⟩ := hU_cov (en x) (en y) hxy' hy'
    exact ⟨P.comap en.toRingHom, Finset.mem_image.mpr ⟨P, hPU, rfl⟩, hxP⟩

end OMA.R_mo_243113_R3_H3_R2
