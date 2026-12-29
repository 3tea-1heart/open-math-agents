import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R3 of step wp-hodge-conjecture.R3.H2.R1.H3
-- Credit: @William7743

/-!
# One shifted defect on powers of simply connected varieties

Conditional reduction of @Falcury's rational period rank step after
@zxcipo753 and @Hennyrick. The remaining estimate H1 is OPEN.

First take X simply connected of dimension d. Write f(Y,K) for the dimension of the smooth
degree-2K cycles with zero off-diagonal periods, modulo continuous
boundaries and the span of small-support cycles. Let b be the total
rational Betti number, using finite chains as in the statement.

For each k, H1 asks for one positive m with
  f(X^(2m+1),m*d+k) * multichoose (b*b) m < b^(2*m).
It suffices to have submaximal exponential growth along a subsequence,
as the multichoose factor grows only polynomially for fixed b. There
is no assumption about all degrees of a power, any individual input
cycle, or the algebraicity of a fixed percentage of its Hodge classes.

The comparison H2 has the following classical interpretation.
Use the Segre model, the smooth homology and period dictionary,
Poincare duality, Kunneth, and top homology of projective supports.
Write Z = X^m. On X times Z times Z, contract the last two factors
with the graph of the corresponding permutation of Z. It is algebraic,
so pullback, intersection and proper pushforward preserve the span of
algebraic classes. This is P. In I take the product with the rational
Hodge class of another permutation graph with its component in
H^(2md-i) tensor H^i multiplied by (-1)^i. Each component is Hodge.
Algebraicity of this parity correction is neither used nor assumed.
Lift homology maps linearly to chains and extend them off the cycles.
No assertion of chain-level transversality is needed.

The composite is the ordinary total trace of a relative permutation
on cohomology. Indeed pairing the two graph classes first gives the
alternating trace by Poincare duality, and the correction cancels the
degree sign. Even on varieties of Euler number zero the diagonal is
thus b^m. A homogeneous basis identifies the permutation operator with
a signed permutation of b-letter words, with the Koszul signs. Its
squared trace is at most the number of fixed words on b*b letters by
pairing two words. The final three clauses of H2 express these facts.
The finite rank premise H3 is the usual finite Betti and Stokes input.

The formal proof uses the four displayed steps.
Separate a missing class by a rational functional. The contractions
let it descend on the larger quotient. This factors the scalar matrix
through the missing classes on the power. Sorting reordered words gives
a bound on its square mass. A rational projection and Cauchy-Schwarz
bound the diagonal sum in terms of the dimension of that quotient.
Next, coefficient extraction transfers the result to arbitrary X.
Finally extract finitely many actual pure tests, keeping track of the
boundary and support spans.

Geometric motivation for H4 (mathematical argument, outside Lean)
------------------------------------------------------------------

The following explains why a polynomial with leading identity is a
natural comparison here. The formal statement asks for a formula on
ALL smooth cycles, with error in the ordinary boundary space. Neither
a bound for the number of Hodge classes nor a supply of small supports
is a premise of the transfer.

For dimension d >= 2 take a smooth complete intersection curve C
surjecting on pi_1(X). Let a:X -> A be the Albanese map, g = dim A.
For n >= 2*genus(C)+3 take a general fibre Z of the sum map X^n -> A.
Resolve Z / S_n. The resolution has finite fundamental group.

Here are details of the last assertion. For at least n-1 summands,
each X or C, every sum fibre is connected with a submersive point.
Indeed g summands suffice to cover A and g more allow full rank.
Criticality requires a projective invariant one-form to vanish in
all slots, giving critical codimension >= number of slots - g + 1.
A branch divisor in Stein factorization would pull back to a critical
divisor. Purity and surjectivity on pi_1 then give connected fibres.
Successively replace X by C in the n slots over the same general
value. Projection to the slot being replaced has connected fibres
and a submersive point over each value. Its general fibre together
with lifts of fundamental group generators from C generates pi_1
of the total space. This follows by the proper submersion theorem
off the discriminant, lifting meridians across it by local sections.
Hence the ordered fibre with only C slots surjects on pi_1(Z).

Its image on the resolution factors through the unordered curve
fibre, a projective bundle over a translate of ker(JC -> A).
Rational maps here induce maps on pi_1 by properness and removal
of indeterminacy loci of complex codimension at least two. A loop
in the kernel of H_1(C,Z) -> H_1(X,Z) can be represented by a loop
contractible in X by lifting commutators. In the space with one
distinguished point on C and n-1 unordered points on C, over the
prescribed sum, take that loop and zero loop class in JC for the
rest. This pair lifts by the projective bundle description and the
homotopy sequence of (C x JC) -> A with pi_2(A)=0. It maps to the
given loop class on the unordered fibre but is null after enlarging
the distinguished slot to X. Therefore the image of pi_1(Z) is a
quotient of torsion in H_1(X,Z). It has index at most n! by the
covering on the distinct-point open. Take the finite universal
cover M of the resolution.

For complementary even cohomology classes x,y, take their sums
over the slots. These descend rationally to the quotient and pull
back to M by correspondences, using a resolution of the graph and
division by n!. Let h be very ample on X and H the sum over slots.
Cut M to dimension d by general large equal multiples of G + s H,
with G very ample on M, clearing denominators in H. These sections
are simply connected by weak Lefschetz. The pairing of the restricted
sums is the action of a correspondence followed by its transpose.
By finite differences in s its leading coefficient, after division
by the known degree factors, gives the integral on Z of the sums
against the degree 2(dim Z-d) component of exp(H).

Write T(x) for the alternating form of mixed degrees on H^1(A)
sending a list of one-forms to the integral over X of x exp(h)
times their pullbacks. Put v = T(1)_0 and Q = T(1)/v - 1.
The bracket extracts the top coefficient at a basis with product
the point class on A. Expanding the sum map and dividing the last
integral by n*v^(n-1) gives
  int_X(x*y) * [(1+Q)^(n-1)]
    + (n-1)/v * [T(x) T(y) (1+Q)^(n-2)].
Project off the hyperplane powers on each side by complementary
powers of h. Then T(x), T(y), Q start in exterior degree at least
two. The second summand has degree <= g-1 in n. The coefficient
of n^g in the first is int_X(x*y) times [Q_2^g]/g!, nonzero as
a pairing by hard Lefschetz in degree one. Normalize and restore
the omitted hyperplane projector times t^g through projective
space. Setting n = n0 + t gives H4 by lifting homology maps
linearly. Dimensions zero and one use only the Tate terms.
No algebraicity of an inverse Lefschetz operator in middle degree
is used. The transfer in this file remains a hypothesis.

Classical background: Deligne, The Hodge Conjecture, pp. 45-46,
Ginzburg, arXiv:math/9802004, Proposition 1.1, and the Lefschetz
trace formula for correspondences. See also the rational subspace
selection argument in the earlier R1 linked below.
-/
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3

open OMA.S_wp_hodge_conjecture
open Module Function
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Open. One middle-shift bound on a power of each simply connected variety. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → SimplyConnectedSpace (↥X) → ∀ k, k ≤ d →
  let b := ∑ i ∈ Finset.range (2*d+1),
    let B := Submodule.span ℚ {c : Chain i (HSpace n) | ∃ z, ChainIn X z ∧ boundary i z = c}
    finrank ℚ ((Submodule.span ℚ {c : Chain i (HSpace n) | ChainIn X c ∧ IsCycle c}).map B.mkQ)
  let data := fun N D K (Y : Set (HSpace N)) =>
    let C := Chain (2*K) (HSpace N)
    let B := Submodule.span ℚ {c : C | ∃ z, ChainIn Y z ∧ boundary (2*K) z = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N K Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y D K ω → period ω c = 0}
    (W,B,B ⊔ S)
  let power := fun m : ℕ =>
    let r := 2*m+1
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ t, x t (a i t,a j t)}
  ∃ m : ℕ, 0 < m ∧
    let T := data _ (m*d+m*d+d) (m*d+k) (power m)
    finrank ℚ (T.1.map T.2.2.mkQ) * Nat.multichoose (b*b) m < b^(2*m)

set_option maxHeartbeats 2000000 in
/-- Kunneth comparison for twisted graphs and contraction by actual graphs. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → SimplyConnectedSpace (↥X) → ∀ k, k ≤ d →
  let b := ∑ i ∈ Finset.range (2*d+1),
    let B := Submodule.span ℚ {c : Chain i (HSpace n) | ∃ z, ChainIn X z ∧ boundary i z = c}
    finrank ℚ ((Submodule.span ℚ {c : Chain i (HSpace n) | ChainIn X c ∧ IsCycle c}).map B.mkQ)
  let data := fun N D K (Y : Set (HSpace N)) =>
    let C := Chain (2*K) (HSpace N)
    let B := Submodule.span ℚ {c : C | ∃ z, ChainIn Y z ∧ boundary (2*K) z = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N K Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y D K ω → period ω c = 0}
    (W,B,B ⊔ S)
  let power := fun m : ℕ =>
    let r := 2*m+1
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ t, x t (a i t,a j t)}
  ∀ m : ℕ, 0 < m →
    let D := m*d+m*d+d
    let K := m*d+k
    let N := (n+1)^(2*m+1)-1
    let A := data n d k X
    let T := data N D K (power m)
    let G := Equiv.Perm (Fin m)
    let C := Chain (2*k) (HSpace n)
    let V := Chain (2*K) (HSpace N)
    SmoothProj N D (power m) ∧
    ∃ (I : G → C →ₗ[ℚ] V) (P : G → V →ₗ[ℚ] C) (r : G → G → ℚ),
      (∀ τ c, c ∈ A.1 → I τ c ∈ T.1) ∧
      (∀ σ v, v ∈ T.2.2 → P σ v ∈ A.2.2) ∧
      (∀ τ σ c, c ∈ A.1 → P σ (I τ c) - r τ σ • c ∈ A.2.1) ∧
      (∀ τ, r τ τ = (b : ℚ)^m) ∧
      ∀ τ σ, r τ σ ^ 2 ≤
        (Fintype.card {w : Fin m → Fin (b*b) // w ∘ τ = w ∘ σ} : ℚ)

set_option maxHeartbeats 2000000 in
/-- Finite Betti rank and finite rational rank of simultaneous periods. -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, k ≤ d →
    let C := Chain (2*k) (HSpace n)
    let Z := Submodule.span ℚ {c : C | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
    let B := Submodule.span ℚ {c : C | ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
    let F := fun ω : {ω // OffDiagonalTest X d k ω} =>
      (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
    Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)) ∧
    Module.Finite ℚ (LinearMap.range (LinearMap.pi F))

set_option maxHeartbeats 2300000 in
/-- Same-dimensional transfer through simply connected varieties.
The identity is required for all smooth cycles modulo actual boundaries.
Both maps can be obtained from ordinary algebraic correspondences. -/
def H4 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ k, k ≤ d →
  let C := Chain (2*k) (HSpace n)
  let B := fun N (Y : Set (HSpace N)) =>
    Submodule.span ℚ {c : Chain (2*k) (HSpace N) | ∃ b, ChainIn Y b ∧ boundary (2*k) b = c}
  let S := fun N (Y : Set (HSpace N)) => B N Y ⊔
    Submodule.span ℚ {c : Chain (2*k) (HSpace N) |
      ∃ U ⊆ Y, SmallSupport N k U ∧ ChainIn U c ∧ IsCycle c}
  let W := fun N (Y : Set (HSpace N)) =>
    Submodule.span ℚ {c : Chain (2*k) (HSpace N) |
      ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
        ∀ ω, OffDiagonalTest Y d k ω → period ω c = 0}
  ∃ (g : ℕ) (u : ℕ → Module.End ℚ C), ∀ t : ℕ,
    ∃ (r : ℕ) (N : Fin r → ℕ) (Y : ∀ i, Set (HSpace (N i)))
      (I : ∀ i, C →ₗ[ℚ] Chain (2*k) (HSpace (N i)))
      (P : ∀ i, Chain (2*k) (HSpace (N i)) →ₗ[ℚ] C),
    (∀ i, SmoothProj (N i) d (Y i) ∧ SimplyConnectedSpace (↥(Y i))) ∧
    (∀ i c, c ∈ W n X → I i c ∈ W (N i) (Y i)) ∧
    (∀ i a, a ∈ S (N i) (Y i) → P i a ∈ S n X) ∧
    ∀ c : C, ChainIn X c → IsSmoothChain c → IsCycle c →
      ((t:ℚ)^g • c + ∑ j ∈ Finset.range g, (t:ℚ)^j • (u j) c) -
        ∑ i, P i (I i c) ∈ B n X

namespace GraphDefect

/-- For a fixed permutation, count equal pairs of reordered words.
Sorting a word and keeping the relabelling injects the disjoint union
into multisets times permutations. -/
theorem word_bound {m k : ℕ} (σ : Equiv.Perm (Fin m)) :
    (∑ τ : Equiv.Perm (Fin m),
      Fintype.card {w : Fin m → Fin k // w ∘ σ = w ∘ τ}) ≤
      Nat.multichoose k m * Fintype.card (Equiv.Perm (Fin m)) := by
  let H := fun τ : Equiv.Perm (Fin m) => {w : Fin m → Fin k // w ∘ σ = w ∘ τ}
  let s := fun w : Fin m → Fin k => w ∘ Tuple.sort w
  let u := fun w : Fin m → Fin k =>
    (⟨↑(List.ofFn (s w)), by simp⟩ : Sym (Fin k) m)
  have unique (w v : Fin m → Fin k) (hu : u w = u v) : s w = s v := by
    have h : (List.ofFn (s w) : Multiset (Fin k)) = ↑(List.ofFn (s v)) :=
      congrArg Subtype.val hu
    exact List.ofFn_injective <| (Multiset.coe_eq_coe.mp h).eq_of_pairwise'
      (Tuple.monotone_sort w).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
  let F : (Σ τ, H τ) → Sym (Fin k) m × Equiv.Perm (Fin m) :=
    fun x => (u x.2.val, x.1.trans (Tuple.sort x.2.val).symm)
  have recover (τ : Equiv.Perm (Fin m)) (w : H τ) :
      s w.val ∘ (τ.trans (Tuple.sort w.val).symm) = w.val ∘ σ := by
    rw [w.property]
    ext i
    simp [s]
  have inj : Injective F := by
    rintro ⟨τ, w, hw⟩ ⟨ρ, v, hv⟩ eq
    have a : u w = u v := congrArg Prod.fst eq
    have b : τ.trans (Tuple.sort w).symm = ρ.trans (Tuple.sort v).symm :=
      congrArg Prod.snd eq
    have e : w ∘ σ = v ∘ σ := by
      rw [← recover τ ⟨w,hw⟩, ← recover ρ ⟨v,hv⟩]
      exact congrArg₂ (fun x (y : Equiv.Perm (Fin m)) => x ∘ y) (unique w v a) b
    have : w = v := by
      funext i
      simpa using congrFun e (σ.symm i)
    subst v
    have : τ = ρ := by
      apply Equiv.ext
      intro i
      exact (Tuple.sort w).symm.injective (DFunLike.congr_fun b i)
    subst ρ
    rfl
  simpa only [H,Fintype.card_sigma,Fintype.card_prod,Sym.card_sym_eq_multichoose,
    Fintype.card_fin] using Fintype.card_le_of_injective F inj

end GraphDefect

namespace GraphDefect

/-- Rational orthogonal projection, with a trace proof of its square mass. -/
theorem project {ι : Type} [Fintype ι] (U : Submodule ℚ (ι → ℚ)) :
    ∃ R : ι → ι → ℚ, (∀ i, ∀ u ∈ U, ∑ j, R i j * u j = u i) ∧
      ∑ i, ∑ j, R i j ^ 2 = (finrank ℚ U : ℚ) := by
  let D : (ι → ℚ) →ₗ[ℚ] (U →ₗ[ℚ] ℚ) := {
    toFun := fun v => {
      toFun := fun u => ∑ i, v i * u.val i
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum,mul_left_comm] }
    map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc] }
  let E := D.comp U.subtype
  have inj : Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have z : ∑ i, u.val i * u.val i = 0 := LinearMap.congr_fun hu u
    exact Subtype.ext (dotProduct_self_eq_zero.mp z)
  have size : finrank ℚ U = finrank ℚ (U →ₗ[ℚ] ℚ) :=
    Subspace.dual_finrank_eq.symm
  let A := LinearEquiv.ofBijective E
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank size).mp inj⟩
  let P := U.subtype.comp (A.symm.toLinearMap.comp D)
  have hp : LinearMap.IsProj U P := by
    refine ⟨fun v => (A.symm (D v)).property, ?_⟩
    intro v hv
    exact congrArg Subtype.val (A.symm_apply_apply (⟨v,hv⟩ : U))
  let R := fun i => P (Pi.single i 1)
  have read (i) (u) (hu : u ∈ U) : ∑ j, R i j * u j = u i := by
    have test := LinearMap.congr_fun (A.apply_symm_apply (D (Pi.single i 1))) (⟨u,hu⟩ : U)
    change (∑ j, R i j * u j) = ∑ j, (Pi.single i (1:ℚ) : ι → ℚ) j * u j at test
    simpa [Pi.single_apply] using test
  refine ⟨R,read,?_⟩
  calc
    _ = ∑ i, R i i := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [pow_two] using read i (R i) (hp.map_mem _)
    _ = LinearMap.trace ℚ _ P := by
      rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ ι)]
      rfl
    _ = _ := hp.trace

/-- A diagonal sum versus rank bound for rectangular factorizations. -/
theorem trace_bound {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (L : V →ₗ[ℚ] (ι → ℚ)) (v : ι → V) :
    (∑ i, L (v i) i) ^ 2 ≤ (finrank ℚ V : ℚ) * (∑ i, ∑ j, L (v i) j ^ 2) := by
  obtain ⟨R,read,mass⟩ := project L.range
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun t => R t.1 t.2) (fun t => L (v t.1) t.2)
  simp only [Fintype.sum_prod_type] at hs
  have he (i) : (∑ j, R i j * L (v i) j) = L (v i) i := read _ _ ⟨v i,rfl⟩
  simp_rw [he,mass] at hs
  apply hs.trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (LinearMap.finrank_range_le L)) (by positivity)

end GraphDefect

namespace GraphDefect

/-- One matrix with controlled diagonal and off-diagonal squares cannot
factor through a carrier whose dimension falls below the stated bound. -/
theorem graph_bound {m b : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (L : V →ₗ[ℚ] (Equiv.Perm (Fin m) → ℚ))
    (v : Equiv.Perm (Fin m) → V) (diag : ∀ τ, L (v τ) τ = (b:ℚ)^m)
    (box : ∀ τ σ, L (v τ) σ ^ 2 ≤
      (Fintype.card {w : Fin m → Fin (b*b) // w ∘ τ = w ∘ σ} : ℚ)) :
    b^(2*m) ≤ finrank ℚ V * Nat.multichoose (b*b) m := by
  let G := Equiv.Perm (Fin m)
  let g : ℚ := Fintype.card G
  let u : ℚ := Nat.multichoose (b*b) m
  have gp : (0:ℚ) < g := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  have bound (τ : G) : ∑ σ, L (v τ) σ ^ 2 ≤ u * g := by
    apply (Finset.sum_le_sum (fun σ _ => box τ σ)).trans
    have h := word_bound (k := b*b) τ
    dsimp [u,g,G]
    exact_mod_cast h
  have all : (∑ τ, ∑ σ, L (v τ) σ ^ 2) ≤ g * (u*g) := by
    apply (Finset.sum_le_sum (fun τ _ => bound τ)).trans
    simp [g,G]
  have step : (g * (b:ℚ)^m)^2 ≤ (finrank ℚ V : ℚ) * (g * (u*g)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left all (Nat.cast_nonneg _))
    simpa only [diag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,g,G] using trace_bound L v
  have result : (b:ℚ)^(2*m) ≤ (finrank ℚ V : ℚ) * u := by
    apply le_of_mul_le_mul_left _ (pow_pos gp 2)
    rw [mul_comm 2 m,pow_mul,← mul_pow]
    exact step.trans_eq (by ring)
  dsimp [u] at result
  exact_mod_cast result

/-- The insertion maps need not act on supported quotients.
Only the contractions must descend there. -/
theorem force_support {m b : ℕ} {C V : Type}
    [AddCommGroup C] [Module ℚ C] [AddCommGroup V] [Module ℚ V]
    (W B A : Submodule ℚ C) (T S : Submodule ℚ V)
    (ba : B ≤ A) [Module.Finite ℚ (T.map S.mkQ)]
    (I : Equiv.Perm (Fin m) → C →ₗ[ℚ] V)
    (P : Equiv.Perm (Fin m) → V →ₗ[ℚ] C)
    (r : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ℚ)
    (insert : ∀ τ c, c ∈ W → I τ c ∈ T)
    (push : ∀ σ v, v ∈ S → P σ v ∈ A)
    (calc_pair : ∀ τ σ c, c ∈ W → P σ (I τ c) - r τ σ • c ∈ B)
    (diag : ∀ τ, r τ τ = (b:ℚ)^m)
    (box : ∀ τ σ, r τ σ ^ 2 ≤
      (Fintype.card {w : Fin m → Fin (b*b) // w ∘ τ = w ∘ σ} : ℚ))
    (small : finrank ℚ (T.map S.mkQ) * Nat.multichoose (b*b) m < b^(2*m)) :
    W ≤ A := by
  intro c hc
  by_contra no
  obtain ⟨f,hf,kill⟩ := Submodule.exists_le_ker_of_notMem no
  let g : C →ₗ[ℚ] ℚ := (f c)⁻¹ • f
  have one : g c = 1 := by simp [g,hf]
  have zero (x : C) (hx : x ∈ A) : g x = 0 := by
    simp [g,LinearMap.mem_ker.mp (kill hx)]
  have vanish (σ) : S ≤ LinearMap.ker (g.comp (P σ)) := by
    intro v hv
    exact LinearMap.mem_ker.mpr (zero _ (push σ v hv))
  let U := T.map S.mkQ
  let L := LinearMap.pi (fun σ =>
    (S.liftQ (g.comp (P σ)) (vanish σ)).comp U.subtype)
  let v : Equiv.Perm (Fin m) → U :=
    fun τ => ⟨S.mkQ (I τ c),I τ c,insert τ c hc,rfl⟩
  have formula (τ σ) : L (v τ) σ = r τ σ := by
    change g (P σ (I τ c)) = r τ σ
    have eq := zero _ (ba (calc_pair τ σ c hc))
    simpa [map_sub,map_smul,one,sub_eq_zero] using eq
  exact small.not_ge (graph_bound L v
    (fun τ => (formula τ τ).trans (diag τ))
    (fun τ σ => by rw [formula]; exact box τ σ))

end GraphDefect

namespace SymmetricTransfer
open Polynomial
/-- Extract the leading coefficient from membership in a rational subspace.
No dimension assumption on the ambient space or the quotient is needed. -/
theorem leading {V : Type} [AddCommGroup V] [Module ℚ V]
    (D : Submodule ℚ V) (x : V) (g : ℕ) (u : ℕ → V)
    (h : ∀ t : ℕ, (t:ℚ)^g • x + ∑ j ∈ Finset.range g, (t:ℚ)^j • u j ∈ D) :
    x ∈ D := by
  classical
  by_contra no
  obtain ⟨f,ne,kill⟩ := Submodule.exists_le_ker_of_notMem no
  let p : Polynomial ℚ := monomial g (f x) +
    ∑ j ∈ Finset.range g, monomial j (f (u j))
  have z : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
    rintro _ ⟨t,rfl⟩
    have e := LinearMap.mem_ker.mp (kill (h t))
    change eval (t:ℚ) p = eval (t:ℚ) 0
    simpa only [p,eval_add,eval_finsetSum,eval_monomial,eval_zero,map_add,map_sum,
      map_smul,smul_eq_mul,mul_comm] using e
  have low : (∑ j ∈ Finset.range g, monomial j (f (u j))).coeff g = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    exact coeff_monomial_of_ne _ (Finset.mem_range.mp hj).ne.symm
  have lead : p.coeff g = f x := by unfold p; rw [coeff_add,coeff_monomial_same,low,add_zero]
  apply ne
  rw [← lead,z,coeff_zero]
end SymmetricTransfer

-- Finite selection and quotient comparison from @William7743,
-- Source: https://github.com/William7743/open-math-agents/blob/94f0a4748e6eeff2808e201e6b669235bc80057e/reductions/wp-hodge-conjecture.R3.H2.R1.H3.R1.lean
/-- One finite family preserves the common kernel on a finite-dimensional
subspace. This is used for both coordinates and periods. -/
theorem select {V W ι : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (F : ι → V →ₗ[ℚ] W)
    (S : Submodule ℚ V) [FiniteDimensional ℚ S] :
    ∃ J : Finset ι, J.card ≤ finrank ℚ S ∧
      ∀ v ∈ S, (∀ j ∈ J, F j v = 0) → ∀ i, F i v = 0 := by
  classical
  by_cases all : ∀ v ∈ S, ∀ i, F i v = 0
  · exact ⟨∅, Nat.zero_le _, fun v hv _ => all v hv⟩
  push Not at all
  obtain ⟨x,hx,i,hi⟩ := all
  let K := S ⊓ LinearMap.ker (F i)
  have lt : K < S := lt_of_le_not_ge inf_le_left
    (fun le => hi (LinearMap.mem_ker.mp (le hx).2))
  let : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (Submodule.inclusion lt.le) (Submodule.inclusion_injective _)
  have klt := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨J,hJ,e⟩ := select F K
  refine ⟨insert i J, (Finset.card_insert_le _ _).trans (by omega),?_⟩
  intro v hv h
  exact e v ⟨hv,LinearMap.mem_ker.mpr (h i (Finset.mem_insert_self _ _))⟩
    (fun j hj => h j (Finset.mem_insert_of_mem hj))
termination_by finrank ℚ S
decreasing_by exact klt

section Readings
variable {V B C : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]

theorem quotient_map (P : V →ₗ[ℚ] B) (Q : V →ₗ[ℚ] C)
    (kill : ∀ x, P x = 0 → Q x = 0) :
    ∃ u : P.range →ₗ[ℚ] Q.range, Function.Surjective u := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  refine ⟨Q.rangeRestrict.comp s, ?_⟩
  rintro ⟨_,x,rfl⟩
  refine ⟨P.rangeRestrict x,Subtype.ext ?_⟩
  change Q (s (P.rangeRestrict x)) = Q x
  rw [← sub_eq_zero,← map_sub]
  apply kill
  rw [map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))

theorem extract {ι : Type} (F : ι → V →ₗ[ℚ] ℂ)
    (P : V →ₗ[ℚ] B) (Q : V →ₗ[ℚ] C) [Module.Finite ℚ P.range]
    (closed : ∀ x, P x = 0 → ∀ i, F i x = 0)
    (detect : ∀ x, (∀ i, F i x = 0) → Q x = 0) :
    ∃ (r : ℕ) (j : Fin r → ι), finrank ℚ Q.range ≤
      finrank ℚ (LinearMap.pi fun k => F (j k)).range := by
  obtain ⟨s,hs⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have lift (x : V) (i : ι) : F i (s (P.rangeRestrict x)) = F i x := by
    rw [← sub_eq_zero,← map_sub]
    apply closed
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (P.rangeRestrict x))
  obtain ⟨J,_,suff⟩ := select (fun i => (F i).comp s) ⊤
  let j : Fin J.card → ι := fun i => (J.equivFin.symm i).val
  let G := LinearMap.pi fun k => F (j k)
  obtain ⟨u,hu⟩ := quotient_map P G (fun x hx => funext fun k => closed x hx (j k))
  let : Module.Finite ℚ G.range := Module.Finite.of_surjective u hu
  have checks (x : V) (hx : G x = 0) : ∀ i, F i x = 0 := by
    intro i
    rw [← lift x i]
    apply suff _ Submodule.mem_top
    intro k hk
    obtain ⟨l,hl⟩ := J.equivFin.symm.surjective ⟨k,hk⟩
    change F k (s (P.rangeRestrict x)) = 0
    rw [lift]
    have e : j l = k := congrArg Subtype.val hl
    rw [← e]
    exact congrFun hx l
  obtain ⟨v,hv⟩ := quotient_map G Q (fun x hx => detect x (checks x hx))
  exact ⟨J.card,j,LinearMap.finrank_le_finrank_of_surjective hv⟩

end Readings

theorem cycle_span {n k : ℕ} {X : Set (HSpace n)}
    {c : Chain (2*k) (HSpace n)}
    (hc : c ∈ Submodule.span ℚ {b : Chain (2*k) (HSpace n) |
      ChainIn X b ∧ IsSmoothChain b ∧ IsCycle b}) :
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c := by
  induction hc using Submodule.span_induction with
  | mem a h => exact h
  | zero =>
      exact ⟨OMA.R_wp_hodge_conjecture_R3.zero_in _ _,fun _ ne => (ne rfl).elim,OMA.R_wp_hodge_conjecture_R3.zero_cycle _⟩
  | add a b _ _ ha hb =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.sum_in ha.1 hb.1 (Set.Subset.refl X) (Set.Subset.refl X),?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 hb.2.2 1⟩
      intro t ht
      by_cases he : a t = 0
      · exact hb.2.1 _ (by simpa [he] using ht)
      exact ha.2.1 _ he
  | smul r a _ ha =>
      refine ⟨OMA.R_wp_hodge_conjecture_R3.scale_in ha.1 r,?_,
        by simpa using OMA.R_wp_hodge_conjecture_R3.cycles_linear ha.2.2 (OMA.R_wp_hodge_conjecture_R3.zero_cycle _) r⟩
      intro t ht
      exact ha.2.1 _ (fun e => ht (by simp [e]))

theorem boundary_span {n k : ℕ} {X : Set (HSpace n)}
    (B : Submodule ℚ (Chain (2*k) (HSpace n)))
    (gen : ∀ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) →
        boundary (2*k) (Finsupp.single s 1) ∈ B)
    (b : Chain (2*k+1) (HSpace n)) (hb : ChainIn X b) :
    boundary (2*k) b ∈ B := by
  have rep : (∑ s ∈ b.support, b s • Finsupp.single s (1:ℚ)) = b := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single b)
  rw [← rep,map_sum]
  refine B.sum_mem (fun s hs => ?_)
  rw [map_smul]
  exact B.smul_mem _ (gen s (hb s (Finsupp.mem_support_iff.mp hs)))

theorem finite_carrier {V : Type} [AddCommGroup V] [Module ℚ V]
    (W Z B S : Submodule ℚ V) (wz : W ≤ Z)
    (finite : Module.Finite ℚ (LinearMap.range (B.mkQ.comp Z.subtype)))
    : Module.Finite ℚ (W.map (B ⊔ S).mkQ) := by
  let P := B.mkQ.comp Z.subtype
  let Q := (B ⊔ S).mkQ.comp Z.subtype
  let : Module.Finite ℚ P.range := finite
  obtain ⟨g,sur⟩ := quotient_map P Q (fun x e =>
    (Submodule.Quotient.mk_eq_zero (B ⊔ S)).mpr
      (Submodule.mem_sup_left ((Submodule.Quotient.mk_eq_zero B).mp e)))
  have hq : Module.Finite ℚ (LinearMap.range ((B ⊔ S).mkQ.comp Z.subtype)) :=
    Module.Finite.of_surjective g sur
  rw [LinearMap.range_comp,Submodule.range_subtype] at hq
  exact
    Module.Finite.of_injective (Submodule.inclusion (Submodule.map_mono wz)) (Submodule.inclusion_injective _)

set_option maxHeartbeats 3500000 in
theorem on_simply_connected (many : H1) (comparison : H2) (finite : H3)
    (n d : ℕ) (X : Set (HSpace n)) (smooth : SmoothProj n d X)
    (simply : SimplyConnectedSpace (↥X)) (k : ℕ) (hk : k ≤ d) :
    (Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
       ∀ ω, OffDiagonalTest X d k ω → period ω c = 0}) ≤
    (Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ∃ b, ChainIn X b ∧ boundary (2*k) b = c}) ⊔
    (Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
      ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c}) := by
  let b := ∑ i ∈ Finset.range (2*d+1),
    let B := Submodule.span ℚ {c : Chain i (HSpace n) | ∃ z, ChainIn X z ∧ boundary i z = c}
    finrank ℚ ((Submodule.span ℚ {c : Chain i (HSpace n) | ChainIn X c ∧ IsCycle c}).map B.mkQ)
  let data := fun N D K (Y : Set (HSpace N)) =>
    let C := Chain (2*K) (HSpace N)
    let B := Submodule.span ℚ {c : C | ∃ z, ChainIn Y z ∧ boundary (2*K) z = c}
    let S := Submodule.span ℚ {c : C | ∃ Z ⊆ Y, SmallSupport N K Z ∧ ChainIn Z c ∧ IsCycle c}
    let W := Submodule.span ℚ {c : C | ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest Y D K ω → period ω c = 0}
    (W,B,B ⊔ S)
  let power := fun m : ℕ =>
    let r := 2*m+1
    let N := (n+1)^r-1
    let a : Fin (N+1) ≃ (Fin r → Fin (n+1)) := Fintype.equivOfCardEq
      (by simp [N,Nat.sub_add_cancel (Nat.one_le_pow r (n+1) (by omega))])
    {y : HSpace N | ∃ x : Fin r → HSpace n, (∀ i, x i ∈ X) ∧
      ∀ i j, y (i,j) = ∏ t, x t (a i t,a j t)}
  let C := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
  let S := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c}
  let W := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest X d k ω → period ω c = 0}
  obtain ⟨m,hm,small⟩ := many n d X smooth simply k hk
  obtain ⟨hy,I,P,r,insert,push,pair,diag,box⟩ := comparison n d X smooth simply k hk m hm
  have target := (finite _ _ _ hy (m*d+k) (by omega)).1
  show W ≤ C ⊔ S
  let Y := power m
  let N := (n+1)^(2*m+1)-1
  let D := m*d+m*d+d
  let K := m*d+k
  let Z' := Submodule.span ℚ {c : Chain (2*K) (HSpace N) |
    ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c}
  let T := data N D K Y
  let S' := Submodule.span ℚ {c : Chain (2*K) (HSpace N) |
    ∃ U ⊆ Y, SmallSupport N K U ∧ ChainIn U c ∧ IsCycle c}
  have wt : T.1 ≤ Z' := Submodule.span_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  let : Module.Finite ℚ (T.1.map T.2.2.mkQ) :=
    finite_carrier T.1 Z' T.2.1 S' wt target
  exact GraphDefect.force_support (b := b) W C (C ⊔ S) T.1 T.2.2 le_sup_left
    I P r insert push pair diag box small

set_option maxHeartbeats 3500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1.H3 := by
  intro many comparison finite transfer n d X smooth k hk
  let Z := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  let B := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c) ∨
    (∃ s : Simplex (2*k+1) (HSpace n), (∀ t, s t ∈ X) ∧
      c = boundary (2*k) (Finsupp.single s 1))}
  let C := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ b, ChainIn X b ∧ boundary (2*k) b = c}
  let S := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ∃ Y ⊆ X, SmallSupport n k Y ∧ ChainIn Y c ∧ IsCycle c}
  let W := Submodule.span ℚ {c : Chain (2*k) (HSpace n) |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
      ∀ ω, OffDiagonalTest X d k ω → period ω c = 0}
  have incl : C ⊔ S ≤ B := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,rfl⟩
      exact boundary_span B (fun s hs => Submodule.subset_span (Or.inr ⟨s,hs,rfl⟩)) b hb
    apply Submodule.span_le.mpr
    rintro c ⟨Y,yx,small,ic,zc⟩
    exact Submodule.subset_span (Or.inl ⟨Y,yx,small,ic,zc⟩)
  obtain ⟨g,u,passes⟩ := transfer n d X smooth k hk
  have contain : W ≤ B := by
    refine le_trans ?_ incl
    intro c hc
    have wZ : W ≤ Z := Submodule.span_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
    obtain ⟨cx,sx,cy⟩ := cycle_span (wZ hc)
    apply SymmetricTransfer.leading (C ⊔ S) c g (fun j => u j c)
    intro t
    obtain ⟨r,N,Y,I,P,hy,lift,push,eq⟩ := passes t
    have parts : ∑ i, P i (I i c) ∈ C ⊔ S := by
      refine (C ⊔ S).sum_mem (fun i _ => ?_)
      apply push
      exact on_simply_connected many comparison finite (N i) d (Y i)
        (hy i).1 (hy i).2 k hk (lift i c hc)
    have rel : ((t:ℚ)^g • c + ∑ j ∈ Finset.range g, (t:ℚ)^j • (u j) c) -
        ∑ i, P i (I i c) ∈ C ⊔ S := Submodule.mem_sup_left (eq c cx sx cy)
    simpa only [sub_add_cancel] using (C ⊔ S).add_mem rel parts
  let Q := B.mkQ.comp Z.subtype
  let F := fun ω : {ω // OffDiagonalTest X d k ω} =>
    (Finsupp.linearCombination ℚ (simplexPeriod ω.val)).comp Z.subtype
  let P := LinearMap.pi F
  let : Module.Finite ℚ P.range := (finite n d X smooth k hk).2
  have closed (x : Z) (hx : P x = 0) (i) : F i x = 0 := congrFun hx i
  have detect (x : Z) (hx : ∀ ω, F ω x = 0) : Q x = 0 := by
    obtain ⟨cx,sx,cy⟩ := cycle_span x.property
    have van (ω) (hω : OffDiagonalTest X d k ω) : period ω x.val = 0 := by
      have zero := hx ⟨ω,hω⟩
      change Finsupp.linearCombination ℚ (simplexPeriod ω) x.val = 0 at zero
      simpa only [Finsupp.linearCombination_apply,period,Rat.smul_def] using zero
    exact (Submodule.Quotient.mk_eq_zero B).mpr
      (contain (Submodule.subset_span (show ChainIn X x.val ∧ IsSmoothChain x.val ∧
        IsCycle x.val ∧ (∀ ω, OffDiagonalTest X d k ω → period ω x.val = 0)
        from ⟨cx,sx,cy,van⟩)))
  obtain ⟨r,j,rank⟩ := extract F P Q closed detect
  exact ⟨r,fun i => (j i).val,fun i => (j i).property,rank⟩

end

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3
