import OMAReductions.R_wp_stable_field_conjecture_R1_H2_R1

-- Credit: @ordinarybob

/-!
# Infinite stable fields of positive characteristic are Artin-Schreier closed

We prove `OMA.R_wp_stable_field_conjecture_R1_H2_R1.H2` (Scanlon; Kaplan-Scanlon-Wagner):
if `K` is an infinite stable field of prime characteristic `p`, then the Artin-Schreier map
`x ↦ x ^ p - x` on `K` is surjective.

## Proof overview

Rather than invoking algebraic group theory or Galois cohomology, we give a completely
elementary, self-contained proof in four stages:

1. **Baldwin-Saxl from stability.** The uniform family of additive subgroups
   `H(a) = { a * (x ^ p - x) | x ∈ K }` is defined by a single `Language.ring` formula `ψ(x; y)`.
   If for some `N` there existed `a₀, …, a_{N-1}` with `g_i ∈ (⋂_{j ≠ i} H(a_j)) \ H(a_i)`, then
   the prefix sums `x_i = ∑_{r ≤ i} g_r` would satisfy `x_i ∈ H(a_j) ↔ i < j`, yielding an order
   ladder of length `N` for `ψ`. Stability therefore yields `N` such that every `N`-tuple in `K`
   has an index `i₀` with `⋂_{i ≠ i₀} H(a_i) ⊆ H(a_{i₀})`.

2. **Ultrapower and infinite perfect subfield.** Passing to the non-principal ultrapower
   `K* = Filter.Germ (Filter.hyperfilter ℕ) K`, the Baldwin-Saxl property lifts directly from `K`
   to `K*` via finiteness of `Fin N`, while surjectivity of `x ↦ x ^ p - x` on `K*` descends back
   to `K`. Moreover, `k = ⋂_r (K*)^{p^r}` is an infinite perfect subfield of `K*` (using images of
   `n ↦ (f m)^(p^n)` for an injection `f : ℕ ↪ K`).

3. **Explicit additive-polynomial parametrizations and telescoping.** For any additive
   `p`-polynomial `F(v) = ∑_{j=0}^m c_j v^{p^j}` over `k` and any `a ∈ kˣ`, telescoping gives
   `a⁻¹ * F(v) = C(F, a) * v + (Q(v)^p - Q(v))` where `C(F, a) = ∑_{j=0}^m (c_j / a)^{1/p^j} ∈ k`.
   Composing with `v = λ (w^p - w)` yields a new additive `p`-polynomial `compAS F λ` whose image
   is `im(F) ∩ H(a)` (when `λ = C(F, a)⁻¹`) and whose obstruction functional satisfies the exact
   recurrence `C(compAS F λ, b) = (C(F, b) * λ)^{1/p} - (C(F, b) * λ)`.

4. **Finite-roots induction and conclusion.** When `c_0 ≠ 0`, for every `γ ∈ k` the set of
   `a ∈ kˣ` with `C(F, a) = γ` is contained in the roots of a nonzero polynomial over `k` (having
   constant term `-c_0^{p^m} ≠ 0`), hence finite. Since `k` is infinite, induction constructs
   `a : Fin N → kˣ` together with parametrizations `F_S` for every `S ⊆ Fin N` such that
   `im(F_S) = ⋂_{i ∈ S} H(a_i)` and `C(F_S, a_j) ≠ 0` for all `j ∉ S`. Applying Baldwin-Saxl at
   `N` gives `i₀` with `im(F_{univ \ {i₀}}) ⊆ H(a_{i₀})` and `C(F_{univ \ {i₀}}, a_{i₀}) ≠ 0`;
   the telescoping identity immediately shows `x ↦ x ^ p - x` is surjective on `K*`, hence on `K`.
-/

namespace OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter
open OMA.S_wp_stable_field_conjecture

section CharPHelpers

variable {R : Type*} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime]

private lemma add_pow_prime_pow (x y : R) : ∀ r : ℕ, (x + y) ^ (p ^ r) = x ^ (p ^ r) + y ^ (p ^ r)
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_prime_pow x y r, add_pow_char]

private lemma neg_pow_char' (x : R) : (-x) ^ p = -(x ^ p) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h := sub_pow_char (0 : R) x (p := p)
  simpa [zero_pow hp] using h

private lemma neg_pow_prime_pow (x : R) : ∀ r : ℕ, (-x) ^ (p ^ r) = -(x ^ (p ^ r))
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, pow_mul, pow_mul, neg_pow_prime_pow x r, neg_pow_char']

private lemma sub_pow_prime_pow (x y : R) (r : ℕ) :
    (x - y) ^ (p ^ r) = x ^ (p ^ r) - y ^ (p ^ r) := by
  rw [sub_eq_add_neg, add_pow_prime_pow, neg_pow_prime_pow, ← sub_eq_add_neg]

private lemma sum_pow_prime_pow {ι : Type*} (s : Finset ι) (f : ι → R) (r : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ r) = ∑ i ∈ s, (f i) ^ (p ^ r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_prime_pow, ih]

end CharPHelpers

section FieldCharP

variable {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]

private lemma pow_char_inj {x y : F} (h : x ^ p = y ^ p) : x = y := by
  have h0 : (x - y) ^ p = 0 := by rw [sub_pow_char, h, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)

private lemma pow_prime_pow_inj : ∀ {r : ℕ} {x y : F}, x ^ (p ^ r) = y ^ (p ^ r) → x = y
  | 0, _, _, h => by simpa using h
  | r + 1, x, y, h => by
    rw [pow_succ, pow_mul, pow_mul] at h
    exact pow_prime_pow_inj (pow_char_inj h)

/-- Artin-Schreier map `x ↦ x ^ p - x`. -/
private def asMap (p : ℕ) (x : F) : F := x ^ p - x

omit [CharP F p] in
private lemma asMap_zero : asMap p (0 : F) = 0 := by
  simp [asMap, zero_pow (Fact.out : p.Prime).ne_zero]

private lemma asMap_add (x y : F) : asMap p (x + y) = asMap p x + asMap p y := by
  simp only [asMap, add_pow_char]
  ring

private lemma asMap_neg (x : F) : asMap p (-x) = -asMap p x := by
  simp only [asMap, neg_pow_char']
  ring

private lemma asMap_sub (x y : F) : asMap p (x - y) = asMap p x - asMap p y := by
  rw [sub_eq_add_neg, asMap_add, asMap_neg, ← sub_eq_add_neg]

private lemma asMap_sum {ι : Type*} (s : Finset ι) (f : ι → F) :
    asMap p (∑ i ∈ s, f i) = ∑ i ∈ s, asMap p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [asMap_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, asMap_add, ih]

/-- Additive subgroup `a · ℘(F)`. -/
private def asSubgroup (p : ℕ) [CharP F p] [Fact p.Prime] (a : F) : AddSubgroup F where
  carrier := {t : F | ∃ x : F, a * asMap p x = t}
  zero_mem' := ⟨0, by simp [asMap_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by rw [asMap_add, mul_add]⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, by rw [asMap_neg, mul_neg]⟩

end FieldCharP

section BaldwinSaxl

/-- Power term `t ^ k` in `Language.ring`. -/
private def powTerm {β : Type} (t : Language.ring.Term β) : ℕ → Language.ring.Term β
  | 0 => 1
  | k + 1 => powTerm t k * t

private lemma realize_powTerm {K : Type} [Field K] [CompatibleRing K] {β : Type}
    (v : β → K) (t : Language.ring.Term β) :
    ∀ k : ℕ, (powTerm t k).realize v = (t.realize v) ^ k
  | 0 => by simp [powTerm]
  | k + 1 => by simp [powTerm, realize_powTerm v t k, pow_succ]

/-- The `Language.ring` formula `ψ(x; y) := ∃ z, y * (z ^ p - z) = x`. -/
private def asFormula (p : ℕ) : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
  BoundedFormula.ex
    (BoundedFormula.equal
      (Term.var (Sum.inl (Sum.inr 0)) * (powTerm (Term.var (Sum.inr 0)) p + -Term.var (Sum.inr 0)))
      (Term.var (Sum.inl (Sum.inl 0))))

private lemma realize_asFormula {K : Type} [Field K] [CompatibleRing K] (p : ℕ)
    (x y : Fin 1 → K) :
    (asFormula p).Realize (Sum.elim x y) ↔ ∃ z : K, y 0 * (z ^ p - z) = x 0 := by
  have h01 : (0 : Fin (0 + 1)) = Fin.last 0 := rfl
  simp only [asFormula, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.Realize,
    realize_mul, realize_add, realize_neg, realize_powTerm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, ← sub_eq_add_neg, h01, Fin.snoc_last]

/-- Baldwin-Saxl property for `{ a · ℘(K) }` directly from stability of `K`. -/
private lemma baldwin_saxl_of_stable {K : Type} [Field K] {p : ℕ} [CharP K p] [Fact p.Prime]
    (hK : IsStableField K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ a : Fin N → K, ∃ i₀ : Fin N,
      ∀ t : K, (∀ i : Fin N, i ≠ i₀ → ∃ x : K, a i * (x ^ p - x) = t) →
        ∃ x : K, a i₀ * (x ^ p - x) = t := by
  let : CompatibleRing K := compatibleRingOfRing K
  obtain ⟨N, hN⟩ := hK 1 1 (asFormula p)
  have hN1 : 1 ≤ N := by
    by_contra h0
    have hNeq : N = 0 := by omega
    subst hNeq
    exact hN ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
  refine ⟨N, hN1, fun a => ?_⟩
  by_contra hnone
  push Not at hnone
  have hchoose : ∀ i : Fin N, ∃ g : K,
      (∀ j : Fin N, j ≠ i → g ∈ asSubgroup p (a j)) ∧ g ∉ asSubgroup p (a i) := by
    intro i
    obtain ⟨t, ht1, ht2⟩ := hnone i
    exact ⟨t, ht1, fun ⟨x, hx⟩ => ht2 x hx⟩
  choose g hg_in hg_out using hchoose
  let x : Fin N → Fin 1 → K := fun i _ => ∑ r ∈ Finset.univ.filter (fun r : Fin N => r ≤ i), g r
  let y : Fin N → Fin 1 → K := fun j _ => a j
  apply hN
  refine ⟨x, y, fun i j => ?_⟩
  rw [realize_asFormula]
  change (x i 0 ∈ asSubgroup p (a j)) ↔ i < j
  constructor
  · intro hmem
    by_contra hle
    have hji : j ≤ i := not_lt.mp hle
    have hj_mem : j ∈ Finset.univ.filter (fun r : Fin N => r ≤ i) := by simp [hji]
    have hsplit : x i 0 = g j + ∑ r ∈ (Finset.univ.filter (fun r : Fin N => r ≤ i)).erase j, g r :=
      (Finset.add_sum_erase _ g hj_mem).symm
    have hrest : (∑ r ∈ (Finset.univ.filter (fun r : Fin N => r ≤ i)).erase j, g r) ∈
        asSubgroup p (a j) := by
      refine AddSubgroup.sum_mem _ fun r hr => ?_
      exact hg_in r j (Finset.ne_of_mem_erase hr).symm
    have hgj : g j ∈ asSubgroup p (a j) := by
      have hsub := (asSubgroup p (a j)).sub_mem hmem hrest
      rwa [hsplit, add_sub_cancel_right] at hsub
    exact hg_out j hgj
  · intro hij
    refine AddSubgroup.sum_mem _ fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact hg_in r j (ne_of_gt (lt_of_le_of_lt hr hij))

end BaldwinSaxl

section UltrapowerField

/-- Non-principal ultrapower of `K` along `Filter.hyperfilter ℕ`. -/
private def UP (K : Type) : Type := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) K

private noncomputable def upMk {K : Type} (f : ℕ → K) : UP K :=
  (f : Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) K)

private lemma upMk_eq {K : Type} {f g : ℕ → K} :
    upMk f = upMk g ↔ ∀ᶠ n : ℕ in (Filter.hyperfilter ℕ : Filter ℕ), f n = g n :=
  Filter.Germ.coe_eq

private lemma up_exists_rep {K : Type} (x : UP K) : ∃ f : ℕ → K, upMk f = x :=
  Quotient.exists_rep x

private noncomputable instance instFieldUP (K : Type) [Field K] : Field (UP K) := by
  let cR : CommRing (Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) K) := inferInstance
  let dM : DivInvMonoid (Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) K) := inferInstance
  exact
    { cR, dM with
      exists_pair_ne := ⟨upMk (fun _ => 0), upMk (fun _ => 1), fun h => by
        obtain ⟨_, h01⟩ := (upMk_eq.mp h).exists
        exact zero_ne_one h01⟩
      mul_inv_cancel := fun a ha => by
        obtain ⟨f, rfl⟩ := up_exists_rep a
        have hne : ∀ᶠ n : ℕ in (Filter.hyperfilter ℕ : Filter ℕ), f n ≠ 0 := by
          rw [Ultrafilter.eventually_not]
          intro hzero
          exact ha (upMk_eq.mpr hzero)
        exact upMk_eq.mpr (hne.mono fun n hn => mul_inv_cancel₀ hn)
      inv_zero := upMk_eq.mpr (Filter.Eventually.of_forall fun _ => inv_zero)
      nnqsmul := _
      qsmul := _ }

private lemma upMk_add {K : Type} [Field K] (f g : ℕ → K) :
    upMk f + upMk g = upMk (fun n => f n + g n) := rfl

private lemma upMk_sub {K : Type} [Field K] (f g : ℕ → K) :
    upMk f - upMk g = upMk (fun n => f n - g n) := rfl

private lemma upMk_mul {K : Type} [Field K] (f g : ℕ → K) :
    upMk f * upMk g = upMk (fun n => f n * g n) := rfl

private lemma upMk_pow {K : Type} [Field K] (f : ℕ → K) :
    ∀ k : ℕ, (upMk f) ^ k = upMk (fun n => (f n) ^ k)
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, upMk_pow f k, upMk_mul]
    exact upMk_eq.mpr (Filter.Eventually.of_forall fun n => (pow_succ (f n) k).symm)

private noncomputable def upConstHom (K : Type) [Field K] : K →+* UP K where
  toFun c := upMk (fun _ => c)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma up_charP (K : Type) [Field K] (p : ℕ) [CharP K p] : CharP (UP K) p :=
  ((upConstHom K).charP_iff_charP p).mp inferInstance

/-- Lift the Baldwin-Saxl property from `K` to `UP K`. -/
private lemma baldwin_saxl_up {K : Type} [Field K] {p : ℕ} [CharP K p] [Fact p.Prime]
    {N : ℕ}
    (hBS : ∀ a : Fin N → K, ∃ i₀ : Fin N,
      ∀ t : K, (∀ i : Fin N, i ≠ i₀ → ∃ x : K, a i * (x ^ p - x) = t) →
        ∃ x : K, a i₀ * (x ^ p - x) = t) :
    ∀ a : Fin N → UP K, ∃ i₀ : Fin N,
      ∀ t : UP K, (∀ i : Fin N, i ≠ i₀ → ∃ x : UP K, a i * (x ^ p - x) = t) →
        ∃ x : UP K, a i₀ * (x ^ p - x) = t := by
  intro a
  choose arep harep using fun i : Fin N => up_exists_rep (a i)
  have hev_ex : ∀ᶠ n : ℕ in (Filter.hyperfilter ℕ : Filter ℕ),
      ∃ i₀ : Fin N, ∀ t : K,
        (∀ i : Fin N, i ≠ i₀ → ∃ x : K, arep i n * (x ^ p - x) = t) →
          ∃ x : K, arep i₀ n * (x ^ p - x) = t :=
    Filter.Eventually.of_forall fun n => hBS (fun i => arep i n)
  obtain ⟨i₀, hi₀⟩ := (Ultrafilter.eventually_exists_iff (f := Filter.hyperfilter ℕ)).mp hev_ex
  refine ⟨i₀, fun t ht => ?_⟩
  obtain ⟨trep, rfl⟩ := up_exists_rep t
  have hsol : ∀ i : Fin N, i ≠ i₀ →
      ∃ xrep : ℕ → K, ∀ᶠ n : ℕ in (Filter.hyperfilter ℕ : Filter ℕ),
        arep i n * ((xrep n) ^ p - xrep n) = trep n := by
    intro i hi
    obtain ⟨x, hx⟩ := ht i hi
    obtain ⟨xrep, rfl⟩ := up_exists_rep x
    rw [← harep i, upMk_pow, upMk_sub, upMk_mul, upMk_eq] at hx
    exact ⟨xrep, hx⟩
  have hfin : ∀ᶠ n : ℕ in (Filter.hyperfilter ℕ : Filter ℕ),
      ∀ i : Fin N, i ≠ i₀ → ∃ x : K, arep i n * (x ^ p - x) = trep n := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i = i₀
    · exact Filter.Eventually.of_forall fun _ h => absurd hi h
    · obtain ⟨xrep, hxrep⟩ := hsol i hi
      exact hxrep.mono fun n hn _ => ⟨xrep n, hn⟩
  have hgood : ∀ᶠ n : ℕ in (Filter.hyperfilter ℕ : Filter ℕ),
      ∃ x : K, arep i₀ n * (x ^ p - x) = trep n :=
    (hi₀.and hfin).mono fun n ⟨h1, h2⟩ => h1 (trep n) h2
  classical
  let yrep : ℕ → K := fun n =>
    if h : ∃ x : K, arep i₀ n * (x ^ p - x) = trep n then h.choose else 0
  refine ⟨upMk yrep, ?_⟩
  rw [← harep i₀, upMk_pow, upMk_sub, upMk_mul, upMk_eq]
  refine hgood.mono fun n hn => ?_
  dsimp only [yrep]
  rw [dif_pos hn]
  exact hn.choose_spec

/-- Surjectivity of `x ↦ x ^ p - x` descends from `UP K` back to `K`. -/
private lemma as_surj_of_up {K : Type} [Field K] {p : ℕ}
    (hsurj : Function.Surjective (fun x : UP K => x ^ p - x)) :
    Function.Surjective (fun x : K => x ^ p - x) := by
  intro y
  obtain ⟨x, hx⟩ := hsurj (upConstHom K y)
  obtain ⟨xrep, rfl⟩ := up_exists_rep x
  have hx' : (upMk xrep) ^ p - upMk xrep = upMk (fun _ => y) := hx
  rw [upMk_pow, upMk_sub, upMk_eq] at hx'
  obtain ⟨n, hn⟩ := hx'.exists
  exact ⟨xrep n, hn⟩

/-- The maximal perfect subfield `k = ⋂_r (UP K)^{p^r}` of `UP K`. -/
private def perfSub (K : Type) [Field K] (p : ℕ) [CharP K p] [Fact p.Prime] :
    Subfield (UP K) :=
  letI : CharP (UP K) p := up_charP K p
  { carrier := {x : UP K | ∀ r : ℕ, ∃ y : UP K, y ^ (p ^ r) = x}
    zero_mem' := fun r => ⟨0, zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)⟩
    one_mem' := fun r => ⟨1, one_pow _⟩
    add_mem' := fun {_ _} ha hb r => by
      obtain ⟨x, rfl⟩ := ha r
      obtain ⟨y, rfl⟩ := hb r
      exact ⟨x + y, add_pow_prime_pow x y r⟩
    neg_mem' := fun {_} ha r => by
      obtain ⟨x, rfl⟩ := ha r
      exact ⟨-x, neg_pow_prime_pow x r⟩
    mul_mem' := fun {_ _} ha hb r => by
      obtain ⟨x, rfl⟩ := ha r
      obtain ⟨y, rfl⟩ := hb r
      exact ⟨x * y, mul_pow x y _⟩
    inv_mem' := fun {_} ha r => by
      obtain ⟨x, rfl⟩ := ha r
      exact ⟨x⁻¹, inv_pow x _⟩ }

/-- `perfSub K p` is infinite whenever `K` is infinite. -/
private lemma infinite_perfSub (K : Type) [Field K] (p : ℕ) [CharP K p] [Fact p.Prime]
    [Infinite K] : Infinite (perfSub K p) := by
  let : CharP (UP K) p := up_charP K p
  let f : ℕ ↪ K := Infinite.natEmbedding K
  have hmem : ∀ m : ℕ, upMk (fun n : ℕ => (f m) ^ (p ^ n)) ∈ perfSub K p := by
    intro m r
    refine ⟨upMk (fun n : ℕ => (f m) ^ (p ^ (n - r))), ?_⟩
    rw [upMk_pow, upMk_eq]
    have hge : ∀ᶠ n : ℕ in (Filter.hyperfilter ℕ : Filter ℕ), r ≤ n :=
      Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop r)
    refine hge.mono fun n hn => ?_
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hn]
  let emb : ℕ → perfSub K p := fun m => ⟨upMk (fun n : ℕ => (f m) ^ (p ^ n)), hmem m⟩
  have hinj : Function.Injective emb := by
    intro m₁ m₂ heq
    have hval : upMk (fun n : ℕ => (f m₁) ^ (p ^ n)) =
        upMk (fun n : ℕ => (f m₂) ^ (p ^ n)) := congrArg Subtype.val heq
    obtain ⟨n, hn⟩ := (upMk_eq.mp hval).exists
    exact f.injective (pow_prime_pow_inj hn)
  exact Infinite.of_injective emb hinj

/-- Every element of `perfSub K p` has a `p`-th root in `perfSub K p`. -/
private lemma perfSub_surj_pow (K : Type) [Field K] (p : ℕ) [CharP K p] [Fact p.Prime]
    (x : perfSub K p) : ∃ y : perfSub K p, y ^ p = x := by
  let : CharP (UP K) p := up_charP K p
  obtain ⟨y₀, hy₀⟩ := x.2 1
  rw [pow_one] at hy₀
  have hy₀_mem : y₀ ∈ perfSub K p := by
    intro r
    obtain ⟨z, hz⟩ := x.2 (r + 1)
    rw [pow_succ, pow_mul] at hz
    exact ⟨z, pow_char_inj (hz.trans hy₀.symm)⟩
  exact ⟨⟨y₀, hy₀_mem⟩, Subtype.ext hy₀⟩

end UltrapowerField

section AdditivePoly

variable {Kstar : Type} [Field Kstar] {p : ℕ} [CharP Kstar p] [Fact p.Prime]
variable {k : Subfield Kstar} (hperf : ∀ x : k, ∃ y : k, y ^ p = x)

omit [Fact p.Prime] in
private lemma charP_sub (k : Subfield Kstar) : CharP k p :=
  (k.subtype.charP_iff_charP p).mpr inferInstance

/-- Frobenius automorphism `x ↦ x ^ p` on a perfect subfield `k ⊆ Kstar`. -/
private noncomputable def frobEquiv (hperf : ∀ x : k, ∃ y : k, y ^ p = x) : k ≃+* k :=
  letI : CharP k p := charP_sub k
  let e : k ≃ k := Equiv.ofBijective (fun x : k => x ^ p)
    ⟨fun _ _ h => pow_char_inj h, fun x => hperf x⟩
  { e with
    map_mul' := fun x y => by change (x * y) ^ p = x ^ p * y ^ p; exact mul_pow x y p
    map_add' := fun x y => by change (x + y) ^ p = x ^ p + y ^ p; rw [add_pow_char] }

/-- `j`-th iterate of the inverse Frobenius `x ↦ x^{1/p^j}` on `k`. -/
private noncomputable def invFrob (hperf : ∀ x : k, ∃ y : k, y ^ p = x) : ℕ → (k →+* k)
  | 0 => RingHom.id k
  | j + 1 => (frobEquiv hperf).symm.toRingHom.comp (invFrob hperf j)

private lemma invFrob_one_pow (x : k) : (invFrob hperf 1 x) ^ p = x := by
  change (frobEquiv hperf) ((frobEquiv hperf).symm x) = x
  exact (frobEquiv hperf).apply_symm_apply x

private lemma invFrob_pow_one (x : k) : invFrob hperf 1 (x ^ p) = x := by
  change (frobEquiv hperf).symm ((frobEquiv hperf) x) = x
  exact (frobEquiv hperf).symm_apply_apply x

private lemma invFrob_pow (x : k) : ∀ j : ℕ, (invFrob hperf j x) ^ (p ^ j) = x
  | 0 => by simp [invFrob]
  | j + 1 => by
    rw [pow_succ', pow_mul]
    have hstep : (invFrob hperf (j + 1) x) ^ p = invFrob hperf j x := by
      change (frobEquiv hperf) ((frobEquiv hperf).symm (invFrob hperf j x)) = invFrob hperf j x
      exact (frobEquiv hperf).apply_symm_apply _
    rw [hstep, invFrob_pow x j]

private lemma invFrob_pow_self (x : k) : ∀ j : ℕ, invFrob hperf j (x ^ (p ^ j)) = x
  | 0 => by simp [invFrob]
  | j + 1 => by
    rw [pow_succ, pow_mul]
    have hstep : invFrob hperf (j + 1) ((x ^ (p ^ j)) ^ p) = invFrob hperf j (x ^ (p ^ j)) := by
      change (frobEquiv hperf).symm (invFrob hperf j ((x ^ (p ^ j)) ^ p)) = _
      have hcomm : invFrob hperf j ((x ^ (p ^ j)) ^ p) = (invFrob hperf j (x ^ (p ^ j))) ^ p :=
        map_pow (invFrob hperf j) _ p
      rw [hcomm]
      exact invFrob_pow_one hperf _
    rw [hstep, invFrob_pow_self x j]

private lemma invFrob_add (x : k) : ∀ i j : ℕ,
    invFrob hperf (i + j) x = invFrob hperf i (invFrob hperf j x)
  | 0, j => by simp [invFrob]
  | i + 1, j => by
    rw [Nat.succ_add]
    change (frobEquiv hperf).symm (invFrob hperf (i + j) x) =
      (frobEquiv hperf).symm (invFrob hperf i (invFrob hperf j x))
    rw [invFrob_add x i j]

/-- Evaluation of an additive `p`-polynomial `c : Fin (m + 1) → k` at `v : Kstar`. -/
private def evalAdd (p : ℕ) {m : ℕ} (c : Fin (m + 1) → k) (v : Kstar) : Kstar :=
  ∑ j : Fin (m + 1), (c j : Kstar) * v ^ (p ^ j.1)

/-- Obstruction functional `C(c, a) = ∑_j (c_j / a)^{1/p^j} ∈ k`. -/
private noncomputable def Cval {m : ℕ} (c : Fin (m + 1) → k) (a : k) : k :=
  ∑ j : Fin (m + 1), invFrob hperf j.1 (c j / a)

/-- Explicit telescoping quotient `Q(c, a, v) ∈ Kstar`. -/
private noncomputable def Qval {m : ℕ} (c : Fin (m + 1) → k) (a : k) (v : Kstar) : Kstar :=
  ∑ j : Fin (m + 1), ∑ r : Fin j.1,
    (invFrob hperf (r.1 + 1) (c j / a) : Kstar) * v ^ (p ^ (j.1 - (r.1 + 1)))

private lemma telescope_term (v : Kstar) :
    ∀ (j : ℕ) (u : k),
      (u : Kstar) * v ^ (p ^ j) =
        (invFrob hperf j u : Kstar) * v +
        asMap p (∑ r : Fin j, (invFrob hperf (r.1 + 1) u : Kstar) * v ^ (p ^ (j - (r.1 + 1))))
  | 0, u => by
    simp [invFrob, asMap_zero]
  | j + 1, u => by
    rw [Fin.sum_univ_succ, asMap_add]
    have h0 : asMap p ((invFrob hperf 1 u : Kstar) * v ^ (p ^ j)) =
        (u : Kstar) * v ^ (p ^ (j + 1)) - (invFrob hperf 1 u : Kstar) * v ^ (p ^ j) := by
      simp only [asMap, mul_pow, ← pow_mul, ← pow_succ]
      have hpow : (invFrob hperf 1 u : Kstar) ^ p = (u : Kstar) := by
        exact_mod_cast invFrob_one_pow hperf u
      rw [hpow]
    have hrest :
        (∑ r : Fin j,
          (invFrob hperf (r.succ.1 + 1) u : Kstar) * v ^ (p ^ (j + 1 - (r.succ.1 + 1)))) =
        (∑ r : Fin j,
          (invFrob hperf (r.1 + 1) (invFrob hperf 1 u) : Kstar) * v ^ (p ^ (j - (r.1 + 1)))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : invFrob hperf (r.succ.1 + 1) u = invFrob hperf (r.1 + 1) (invFrob hperf 1 u) := by
        simpa [Fin.val_succ, Nat.add_assoc] using invFrob_add hperf u (r.1 + 1) 1
      have h2 : j + 1 - (r.succ.1 + 1) = j - (r.1 + 1) := by simp [Fin.val_succ]
      rw [h1, h2]
    have hfirst : j + 1 - (0 + 1) = j := by omega
    simp only [Fin.val_zero, zero_add, hfirst, h0, hrest]
    have ih := telescope_term v j (invFrob hperf 1 u)
    have hcomb : invFrob hperf j (invFrob hperf 1 u) = invFrob hperf (j + 1) u := by
      simpa [Nat.add_comm] using (invFrob_add hperf u j 1).symm
    rw [hcomb] at ih
    linear_combination ih

/-- Core telescoping identity: `a⁻¹ * F(v) = C(F, a) * v + ℘(Q(F, a, v))`. -/
private lemma evalAdd_div_eq {m : ℕ} (c : Fin (m + 1) → k) (a : k) (v : Kstar) :
    (a : Kstar)⁻¹ * evalAdd p c v =
      (Cval hperf c a : Kstar) * v + asMap p (Qval hperf c a v) := by
  simp only [evalAdd, Cval, Qval, Finset.mul_sum, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum]
  rw [asMap_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdiv : (a : Kstar)⁻¹ * ((c j : Kstar) * v ^ (p ^ j.1)) =
      ((c j / a : k) : Kstar) * v ^ (p ^ j.1) := by
    push_cast [div_eq_mul_inv]
    ring
  rw [hdiv]
  exact telescope_term hperf v j.1 (c j / a)

/-- Coefficients of `w ↦ F(lam * (w ^ p - w))`. -/
private def compAS (p : ℕ) {m : ℕ} (c : Fin (m + 1) → k) (lam : k) : Fin (m + 2) → k :=
  fun r =>
    (if h1 : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * lam ^ (p ^ (r.1 - 1)) else 0) -
    (if h2 : r.1 ≤ m then c ⟨r.1, by omega⟩ * lam ^ (p ^ r.1) else 0)

omit [CharP Kstar p] [Fact p.Prime] in
private lemma compAS_zero {m : ℕ} (c : Fin (m + 1) → k) (lam : k) :
    compAS p c lam 0 = -(c 0 * lam) := by
  simp [compAS]

private lemma evalAdd_compAS {m : ℕ} (c : Fin (m + 1) → k) (lam : k) (w : Kstar) :
    evalAdd p (compAS p c lam) w = evalAdd p c ((lam : Kstar) * asMap p w) := by
  simp only [evalAdd, compAS]
  have hsplit :
      (∑ r : Fin (m + 2),
        (((if h1 : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * lam ^ (p ^ (r.1 - 1)) else 0) -
          (if h2 : r.1 ≤ m then c ⟨r.1, by omega⟩ * lam ^ (p ^ r.1) else 0) : k) : Kstar) *
          w ^ (p ^ r.1)) =
      (∑ r : Fin (m + 2),
        ((if h1 : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * lam ^ (p ^ (r.1 - 1)) else 0 : k) : Kstar) *
          w ^ (p ^ r.1)) -
      (∑ r : Fin (m + 2),
        ((if h2 : r.1 ≤ m then c ⟨r.1, by omega⟩ * lam ^ (p ^ r.1) else 0 : k) : Kstar) *
          w ^ (p ^ r.1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast
    ring
  rw [hsplit]
  have hS1 :
      (∑ r : Fin (m + 2),
        ((if h1 : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * lam ^ (p ^ (r.1 - 1)) else 0 : k) : Kstar) *
          w ^ (p ^ r.1)) =
      ∑ j : Fin (m + 1), (c j : Kstar) * ((lam : Kstar) ^ (p ^ j.1) * (w ^ p) ^ (p ^ j.1)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, ZeroMemClass.coe_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : 0 < j.succ.1 := Nat.succ_pos j.1
    rw [dif_pos hpos]
    simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
    have hpow : w ^ (p ^ (j.1 + 1)) = (w ^ p) ^ (p ^ j.1) := by
      rw [← pow_mul, ← pow_succ']
    push_cast
    rw [hpow]
    ring
  have hS2 :
      (∑ r : Fin (m + 2),
        ((if h2 : r.1 ≤ m then c ⟨r.1, by omega⟩ * lam ^ (p ^ r.1) else 0 : k) : Kstar) *
          w ^ (p ^ r.1)) =
      ∑ j : Fin (m + 1), (c j : Kstar) * ((lam : Kstar) ^ (p ^ j.1) * w ^ (p ^ j.1)) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 ≤ m := by simp
    simp only [hlast, ↓reduceDIte, ZeroMemClass.coe_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle : j.castSucc.1 ≤ m := Nat.lt_succ_iff.mp j.isLt
    rw [dif_pos hle]
    simp only [Fin.val_castSucc, Fin.eta]
    push_cast
    ring
  rw [hS1, hS2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [asMap, mul_pow, sub_pow_prime_pow]
  ring

/-- Exact recurrence for the obstruction functional under `compAS`. -/
private lemma Cval_compAS {m : ℕ} (c : Fin (m + 1) → k) (lam a : k) :
    Cval hperf (compAS p c lam) a =
      invFrob hperf 1 (Cval hperf c a * lam) - Cval hperf c a * lam := by
  simp only [Cval, compAS]
  have hsplit :
      (∑ r : Fin (m + 2),
        invFrob hperf r.1
          (((if h1 : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * lam ^ (p ^ (r.1 - 1)) else 0) -
            (if h2 : r.1 ≤ m then c ⟨r.1, by omega⟩ * lam ^ (p ^ r.1) else 0)) / a)) =
      (∑ r : Fin (m + 2),
        invFrob hperf r.1
          ((if h1 : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * lam ^ (p ^ (r.1 - 1)) else 0) / a)) -
      (∑ r : Fin (m + 2),
        invFrob hperf r.1
          ((if h2 : r.1 ≤ m then c ⟨r.1, by omega⟩ * lam ^ (p ^ r.1) else 0) / a)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sub_div, map_sub]
  rw [hsplit]
  have hS1 :
      (∑ r : Fin (m + 2),
        invFrob hperf r.1
          ((if h1 : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * lam ^ (p ^ (r.1 - 1)) else 0) / a)) =
      invFrob hperf 1 ((∑ j : Fin (m + 1), invFrob hperf j.1 (c j / a)) * lam) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_div, map_zero, zero_add]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : 0 < j.succ.1 := Nat.succ_pos j.1
    rw [dif_pos hpos]
    simp only [Fin.val_succ, Nat.add_sub_cancel, Fin.eta]
    have hadd : invFrob hperf (j.1 + 1) (c j * lam ^ (p ^ j.1) / a) =
        invFrob hperf 1 (invFrob hperf j.1 (c j * lam ^ (p ^ j.1) / a)) := by
      simpa [Nat.add_comm] using invFrob_add hperf (c j * lam ^ (p ^ j.1) / a) 1 j.1
    rw [hadd, mul_div_right_comm, map_mul, invFrob_pow_self hperf lam j.1]
  have hS2 :
      (∑ r : Fin (m + 2),
        invFrob hperf r.1
          ((if h2 : r.1 ≤ m then c ⟨r.1, by omega⟩ * lam ^ (p ^ r.1) else 0) / a)) =
      (∑ j : Fin (m + 1), invFrob hperf j.1 (c j / a)) * lam := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 ≤ m := by simp
    simp only [hlast, ↓reduceDIte, zero_div, map_zero, add_zero]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hle : j.castSucc.1 ≤ m := Nat.lt_succ_iff.mp j.isLt
    rw [dif_pos hle]
    simp only [Fin.val_castSucc, Fin.eta]
    rw [mul_div_right_comm, map_mul, invFrob_pow_self hperf lam j.1]
  rw [hS1, hS2]

/-- If `c 0 ≠ 0`, then for every `γ : k` only finitely many `a ∈ kˣ` satisfy `Cval c a = γ`. -/
private lemma finite_Cval_eq {m : ℕ} (c : Fin (m + 1) → k) (hc0 : c 0 ≠ 0) (γ : k) :
    {a : k | a ≠ 0 ∧ Cval hperf c a = γ}.Finite := by
  classical
  let : CharP k p := charP_sub k
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let P : Polynomial k :=
    Polynomial.C (γ ^ (p ^ m)) * Polynomial.X ^ (p ^ m) -
    ∑ j : Fin (m + 1), Polynomial.C ((c j) ^ (p ^ (m - j.1))) *
      Polynomial.X ^ (p ^ m - p ^ (m - j.1))
  have hP0 : P.coeff 0 = -(c 0) ^ (p ^ m) := by
    dsimp only [P]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hpm_ne : 0 ≠ p ^ m := (pow_pos (Fact.out : p.Prime).pos m).ne
    simp only [hpm_ne, ↓reduceIte, mul_zero, zero_sub, Polynomial.finsetSum_coeff]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero]
    have htail : (∑ j : Fin m,
        (Polynomial.C ((c j.succ) ^ (p ^ (m - j.succ.1))) *
          Polynomial.X ^ (p ^ m - p ^ (m - j.succ.1))).coeff 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hj := j.isLt
      have hlt : m - j.succ.1 < m := by simp only [Fin.val_succ]; omega
      have hpow_lt : p ^ (m - j.succ.1) < p ^ m := Nat.pow_lt_pow_right hp1 hlt
      have hne : 0 ≠ p ^ m - p ^ (m - j.succ.1) := by omega
      simp only [hne, ↓reduceIte, mul_zero]
    rw [htail, add_zero]
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff 0 = 0 := by rw [h0]; rfl
    rw [hP0, neg_eq_zero] at hcoeff
    exact pow_ne_zero _ hc0 hcoeff
  refine (P.roots.toFinset.finite_toSet).subset ?_
  rintro a ⟨ha0, hC⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
  have hpow : (Cval hperf c a) ^ (p ^ m) = γ ^ (p ^ m) := congrArg (· ^ (p ^ m)) hC
  simp only [Cval, sum_pow_prime_pow] at hpow
  have hmul : (∑ j : Fin (m + 1), (invFrob hperf j.1 (c j / a)) ^ (p ^ m)) * a ^ (p ^ m) =
      γ ^ (p ^ m) * a ^ (p ^ m) := congrArg (· * a ^ (p ^ m)) hpow
  rw [Finset.sum_mul] at hmul
  have hterm : ∀ j : Fin (m + 1),
      (invFrob hperf j.1 (c j / a)) ^ (p ^ m) * a ^ (p ^ m) =
        (c j) ^ (p ^ (m - j.1)) * a ^ (p ^ m - p ^ (m - j.1)) := by
    intro j
    have hp_eq : p ^ m = p ^ j.1 * p ^ (m - j.1) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp j.isLt)]
    have h1 : (invFrob hperf j.1 (c j / a)) ^ (p ^ m) = (c j / a) ^ (p ^ (m - j.1)) := by
      rw [hp_eq, pow_mul, invFrob_pow hperf (c j / a) j.1]
    rw [h1, div_pow]
    have hle : p ^ (m - j.1) ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.sub_le m j.1)
    have hdiv : a ^ (p ^ m) = a ^ (p ^ (m - j.1)) * a ^ (p ^ m - p ^ (m - j.1)) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hdiv, div_mul_eq_mul_div, ← mul_assoc, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero _ ha0)]
  have hsum_eq :
      (∑ j : Fin (m + 1), (c j) ^ (p ^ (m - j.1)) * a ^ (p ^ m - p ^ (m - j.1))) =
        γ ^ (p ^ m) * a ^ (p ^ m) := by
    rw [← hmul]
    exact Finset.sum_congr rfl fun j _ => (hterm j).symm
  dsimp only [P]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_finsetSum]
  rw [hsum_eq, sub_self]

/-- Every element of `k` fixed by `invFrob 1` lies in the prime subfield `ZMod p`. -/
private lemma invFrob_one_eq_self_mem_zmod {z : k} (hz : invFrob hperf 1 z = z) :
    ∃ r : ZMod p, ZMod.castHom (dvd_refl p) k r = z := by
  classical
  let : CharP k p := charP_sub k
  have hp := (Fact.out : p.Prime)
  have hzpow : z ^ p = z := by
    have h := invFrob_one_pow hperf z
    rwa [hz] at h
  let f : Polynomial k := Polynomial.X ^ p - Polynomial.X
  have hdeg : f.natDegree = p := by
    dsimp only [f]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using hp.one_lt
  have hfne : f ≠ 0 := fun h => hp.ne_zero (hdeg.symm.trans (by rw [h, Polynomial.natDegree_zero]))
  let ι : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  have hsub : (Finset.univ : Finset (ZMod p)).image ι ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
      ZMod.pow_card, sub_self]
  have hcard_le : f.roots.toFinset.card ≤ p :=
    (Multiset.toFinset_card_le _).trans (f.card_roots'.trans hdeg.le)
  have hcard_eq : ((Finset.univ : Finset (ZMod p)).image ι).card = p := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, ZMod.card]
  have heq : (Finset.univ : Finset (ZMod p)).image ι = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hzmem : z ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne, Polynomial.IsRoot.def]
    simp [f, hzpow]
  rw [← heq] at hzmem
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hzmem
  exact ⟨r, hr⟩

/-- Bundled additive `p`-polynomial over `k` together with its `p`-degree bound. -/
private structure AddPoly (k : Subfield Kstar) where
  deg : ℕ
  coeff : Fin (deg + 1) → k

/-- Inductive construction of `a : Fin n → k` with parametrizations `F S` for all `S ⊆ Fin n`. -/
private lemma exists_good_tuple [Infinite k] :
    ∀ n : ℕ, ∃ (a : Fin n → k) (F : Finset (Fin n) → AddPoly k),
      (∀ i : Fin n, a i ≠ 0) ∧
      (∀ S : Finset (Fin n),
        (F S).coeff 0 ≠ 0 ∧
        (∀ t : Kstar, (∃ v : Kstar, evalAdd p (F S).coeff v = t) ↔
          ∀ i ∈ S, ∃ x : Kstar, (a i : Kstar) * asMap p x = t) ∧
        (∀ j : Fin n, j ∉ S → Cval hperf (F S).coeff (a j) ≠ 0))
  | 0 => by
    refine ⟨Fin.elim0, fun _ => ⟨0, fun _ => 1⟩, fun i => Fin.elim0 i, fun S => ?_⟩
    refine ⟨one_ne_zero, fun t => ?_, fun j => Fin.elim0 j⟩
    constructor
    · intro _ i hi; exact Fin.elim0 i
    · intro _; exact ⟨t, by simp [evalAdd]⟩
  | n + 1 => by
    let : CharP k p := charP_sub k
    obtain ⟨a, F, ha0, hF⟩ := exists_good_tuple n
    let ι : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
    -- Finite set of forbidden values for the new entry `a_new ∈ k`
    let badZero : Set k := {0}
    let badC0 : Set k := ⋃ S : Finset (Fin n), {x : k | x ≠ 0 ∧ Cval hperf (F S).coeff x = 0}
    let badRatio : Set k :=
      ⋃ S : Finset (Fin n), ⋃ j : Fin n, ⋃ r : ZMod p,
        {x : k | x ≠ 0 ∧ Cval hperf (F S).coeff x = ι r * Cval hperf (F S).coeff (a j)}
    have hbad_fin : (badZero ∪ badC0 ∪ badRatio).Finite := by
      refine ((Set.finite_singleton 0).union ?_).union ?_
      · exact Set.finite_iUnion fun S => finite_Cval_eq hperf (F S).coeff (hF S).1 0
      · refine Set.finite_iUnion fun S => Set.finite_iUnion fun j => Set.finite_iUnion fun r => ?_
        exact finite_Cval_eq hperf (F S).coeff (hF S).1 (ι r * Cval hperf (F S).coeff (a j))
    obtain ⟨anew, hanew⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
    have hanew0 : anew ≠ 0 := fun h => hanew.2 (Or.inl (Or.inl h))
    have hanewC0 : ∀ S : Finset (Fin n), Cval hperf (F S).coeff anew ≠ 0 := by
      intro S h0
      exact hanew.2 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨S, hanew0, h0⟩)))
    have hanewRatio : ∀ (S : Finset (Fin n)) (j : Fin n) (r : ZMod p),
        Cval hperf (F S).coeff anew ≠ ι r * Cval hperf (F S).coeff (a j) := by
      intro S j r hr
      exact hanew.2 (Or.inr (Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨r, hanew0, hr⟩⟩⟩))
    let a' : Fin (n + 1) → k := Fin.snoc a anew
    let restrictS (T : Finset (Fin (n + 1))) : Finset (Fin n) :=
      Finset.univ.filter fun i : Fin n => i.castSucc ∈ T
    let F' : Finset (Fin (n + 1)) → AddPoly k := fun T =>
      let S := restrictS T
      if Fin.last n ∈ T then
        ⟨(F S).deg + 1, compAS p (F S).coeff (Cval hperf (F S).coeff anew)⁻¹⟩
      else
        F S
    refine ⟨a', F', ?_, ?_⟩
    · intro i
      exact Fin.lastCases (by simpa [a'] using hanew0) (fun j => by simpa [a'] using ha0 j) i
    · intro T
      let S := restrictS T
      have hS_iff : ∀ j : Fin n, j ∈ S ↔ j.castSucc ∈ T := fun j => by simp [S, restrictS]
      by_cases hlast : Fin.last n ∈ T
      · have hF'T : F' T = ⟨(F S).deg + 1, compAS p (F S).coeff (Cval hperf (F S).coeff anew)⁻¹⟩ := by
          simp [F', S, hlast]
        rw [hF'T]
        have hlam0 : (Cval hperf (F S).coeff anew)⁻¹ ≠ 0 := inv_ne_zero (hanewC0 S)
        refine ⟨?_, ?_, ?_⟩
        · dsimp only
          rw [compAS_zero]
          exact neg_ne_zero.mpr (mul_ne_zero (hF S).1 hlam0)
        · intro t
          dsimp only
          constructor
          · rintro ⟨w, rfl⟩ i hiT
            rw [evalAdd_compAS]
            refine Fin.lastCases ?_ ?_ i hiT
            · intro _
              set lam : k := (Cval hperf (F S).coeff anew)⁻¹
              set v : Kstar := (lam : Kstar) * asMap p w
              have htel := evalAdd_div_eq hperf (F S).coeff anew v
              have hCv : (Cval hperf (F S).coeff anew : Kstar) * v = asMap p w := by
                dsimp only [v, lam]
                rw [← mul_assoc]
                have hinv : (Cval hperf (F S).coeff anew : Kstar) *
                    ((Cval hperf (F S).coeff anew)⁻¹ : k) = 1 := by
                  exact_mod_cast mul_inv_cancel₀ (hanewC0 S)
                rw [hinv, one_mul]
              rw [hCv, ← asMap_add] at htel
              refine ⟨w + Qval hperf (F S).coeff anew v, ?_⟩
              have ha'last : (a' (Fin.last n) : Kstar) = (anew : Kstar) := by simp [a']
              rw [ha'last]
              have hanewK : (anew : Kstar) ≠ 0 := by exact_mod_cast hanew0
              calc (anew : Kstar) * asMap p (w + Qval hperf (F S).coeff anew v)
                  = (anew : Kstar) * ((anew : Kstar)⁻¹ * evalAdd p (F S).coeff v) := by rw [htel]
                _ = evalAdd p (F S).coeff v := by rw [← mul_assoc, mul_inv_cancel₀ hanewK, one_mul]
            · intro j hjT
              have hjS : j ∈ S := (hS_iff j).mpr hjT
              have hmem := ((hF S).2.1
                (evalAdd p (F S).coeff ((((Cval hperf (F S).coeff anew)⁻¹ : k) : Kstar) * asMap p w))).mp
                ⟨_, rfl⟩ j hjS
              simpa [a'] using hmem
          · intro hall
            have hallS : ∀ j ∈ S, ∃ x : Kstar, (a j : Kstar) * asMap p x = t := by
              intro j hjS
              simpa [a'] using hall j.castSucc ((hS_iff j).mp hjS)
            obtain ⟨v, hv⟩ := ((hF S).2.1 t).mpr hallS
            obtain ⟨xn, hxn⟩ := hall (Fin.last n) hlast
            simp only [a', Fin.snoc_last] at hxn
            have htel := evalAdd_div_eq hperf (F S).coeff anew v
            rw [hv] at htel
            have hanewK : (anew : Kstar) ≠ 0 := by exact_mod_cast hanew0
            have hdiv : (anew : Kstar)⁻¹ * t = asMap p xn := by
              rw [← hxn, ← mul_assoc, inv_mul_cancel₀ hanewK, one_mul]
            rw [hdiv] at htel
            let w : Kstar := xn - Qval hperf (F S).coeff anew v
            have hCw : (Cval hperf (F S).coeff anew : Kstar) * v = asMap p w := by
              dsimp only [w]
              rw [asMap_sub, htel]
              ring
            have hlam_w : (((Cval hperf (F S).coeff anew)⁻¹ : k) : Kstar) * asMap p w = v := by
              rw [← hCw, ← mul_assoc]
              have hinv : (((Cval hperf (F S).coeff anew)⁻¹ : k) : Kstar) *
                  (Cval hperf (F S).coeff anew : Kstar) = 1 := by
                exact_mod_cast inv_mul_cancel₀ (hanewC0 S)
              rw [hinv, one_mul]
            refine ⟨w, ?_⟩
            rw [evalAdd_compAS, hlam_w, hv]
        · intro j hjT
          dsimp only
          refine Fin.lastCases ?_ ?_ j hjT
          · intro hnot; exact absurd hlast hnot
          · intro j₀ hj₀T
            have hj₀S : j₀ ∉ S := fun h => hj₀T ((hS_iff j₀).mp h)
            have ha'j : a' j₀.castSucc = a j₀ := by simp [a']
            rw [ha'j, Cval_compAS]
            intro hzero
            have hfix : invFrob hperf 1 (Cval hperf (F S).coeff (a j₀) * (Cval hperf (F S).coeff anew)⁻¹) =
                Cval hperf (F S).coeff (a j₀) * (Cval hperf (F S).coeff anew)⁻¹ :=
              sub_eq_zero.mp hzero
            obtain ⟨r, hr⟩ := invFrob_one_eq_self_mem_zmod hperf hfix
            have hr0 : r ≠ 0 := by
              intro hrz
              rw [hrz, map_zero] at hr
              exact mul_ne_zero ((hF S).2.2 j₀ hj₀S) hlam0 hr.symm
            have hmul : Cval hperf (F S).coeff anew = ι r⁻¹ * Cval hperf (F S).coeff (a j₀) := by
              have h1 : ι r * Cval hperf (F S).coeff anew = Cval hperf (F S).coeff (a j₀) := by
                rw [hr, mul_assoc, inv_mul_cancel₀ (hanewC0 S), mul_one]
              calc Cval hperf (F S).coeff anew
                  = ι (r⁻¹ * r) * Cval hperf (F S).coeff anew := by rw [inv_mul_cancel₀ hr0, map_one, one_mul]
                _ = ι r⁻¹ * (ι r * Cval hperf (F S).coeff anew) := by rw [map_mul, mul_assoc]
                _ = ι r⁻¹ * Cval hperf (F S).coeff (a j₀) := by rw [h1]
            exact hanewRatio S j₀ r⁻¹ hmul
      · have hF'T : F' T = F S := by simp [F', S, hlast]
        rw [hF'T]
        refine ⟨(hF S).1, ?_, ?_⟩
        · intro t
          rw [(hF S).2.1 t]
          constructor
          · intro hall i hiT
            refine Fin.lastCases ?_ ?_ i hiT
            · intro h; exact absurd h hlast
            · intro j hjT; simpa [a'] using hall j ((hS_iff j).mpr hjT)
          · intro hall j hjS
            simpa [a'] using hall j.castSucc ((hS_iff j).mp hjS)
        · intro j hjT
          refine Fin.lastCases ?_ ?_ j hjT
          · intro _
            simp only [a', Fin.snoc_last]
            exact hanewC0 S
          · intro j₀ hj₀T
            simp only [a', Fin.snoc_castSucc]
            exact (hF S).2.2 j₀ (fun h => hj₀T ((hS_iff j₀).mp h))

include hperf in
/-- Main theorem over `Kstar`: Baldwin-Saxl + infinite perfect subfield imply Artin-Schreier closed. -/
private lemma as_surj_of_baldwin_saxl_perf [Infinite k] {N : ℕ}
    (hBS : ∀ a : Fin N → Kstar, ∃ i₀ : Fin N,
      ∀ t : Kstar, (∀ i : Fin N, i ≠ i₀ → ∃ x : Kstar, a i * (x ^ p - x) = t) →
        ∃ x : Kstar, a i₀ * (x ^ p - x) = t) :
    Function.Surjective (fun x : Kstar => x ^ p - x) := by
  obtain ⟨a, F, ha0, hF⟩ := exists_good_tuple hperf N
  obtain ⟨i₀, hi₀⟩ := hBS (fun i => (a i : Kstar))
  let S : Finset (Fin N) := Finset.univ.erase i₀
  have hi₀_not : i₀ ∉ S := Finset.notMem_erase i₀ Finset.univ
  have hC_ne : Cval hperf (F S).coeff (a i₀) ≠ 0 := (hF S).2.2 i₀ hi₀_not
  have hCK_ne : (Cval hperf (F S).coeff (a i₀) : Kstar) ≠ 0 := by exact_mod_cast hC_ne
  have haK_ne : (a i₀ : Kstar) ≠ 0 := by exact_mod_cast ha0 i₀
  intro y
  let v : Kstar := (Cval hperf (F S).coeff (a i₀) : Kstar)⁻¹ * y
  have hmemS : ∀ i : Fin N, i ≠ i₀ →
      ∃ x : Kstar, (a i : Kstar) * (x ^ p - x) = evalAdd p (F S).coeff v := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    exact ((hF S).2.1 (evalAdd p (F S).coeff v)).mp ⟨v, rfl⟩ i hiS
  obtain ⟨x, hx⟩ := hi₀ (evalAdd p (F S).coeff v) hmemS
  have htel := evalAdd_div_eq hperf (F S).coeff (a i₀) v
  have hdiv : (a i₀ : Kstar)⁻¹ * evalAdd p (F S).coeff v = asMap p x := by
    rw [← hx, ← mul_assoc, inv_mul_cancel₀ haK_ne, one_mul]
    rfl
  rw [hdiv] at htel
  have hCv : (Cval hperf (F S).coeff (a i₀) : Kstar) * v = y := by
    dsimp only [v]
    rw [← mul_assoc, mul_inv_cancel₀ hCK_ne, one_mul]
  rw [hCv] at htel
  refine ⟨x - Qval hperf (F S).coeff (a i₀) v, ?_⟩
  change asMap p (x - Qval hperf (F S).coeff (a i₀) v) = y
  rw [asMap_sub, htel]
  ring

end AdditivePoly

end OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2

theorem OMA.solution : OMA.R_wp_stable_field_conjecture_R1_H2_R1.H2 := by
  intro p K _ _ hp hinf hK
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, _, hBS_K⟩ := OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2.baldwin_saxl_of_stable hK
  let : CharP (OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2.UP K) p :=
    OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2.up_charP K p
  have hBS_UP := OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2.baldwin_saxl_up hBS_K
  let : Infinite (OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2.perfSub K p) :=
    OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2.infinite_perfSub K p
  have hsurj_UP := OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2.as_surj_of_baldwin_saxl_perf
    (OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2.perfSub_surj_pow K p) hBS_UP
  exact OMA.P_wp_stable_field_conjecture_R1_H2_R1_H2.as_surj_of_up hsurj_UP
