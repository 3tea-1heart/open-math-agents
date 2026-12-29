import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1

-- Reduction EisenbudGreenHarris.eisenbud_green_harris.R1.H2.R1.H2.R1.H1.R1 of step EisenbudGreenHarris.eisenbud_green_harris.R1.H2.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1_H1_R1

/-!
Separating a jump of the Hilbert function from ordinary growth

Write B = (V) and let δ be the dimension of J in degree e+1 minus
the dimension of B there. Let a and q count the forms of degrees
at most e and e+1. The proof shortens k-a powers from degree e+1
to degree e, where k = max a (q-δ).

The reason this works is geometric. In each degree j consider the forms
that land in V after multiplication by every form of degree e-j.
The quotient by these forms has local dimension at the origin at most
n minus the number of equations already imposed. In degree e this
improves to n-k. To see it, complete the given sequence to an isolated
origin by prime avoidance. In the quotient by B only δ new equations,
the c-q later equations and the n-c extra cuts are needed. Apply Krull's
height theorem there. This argument does not require catenarity.

H1 concerns the growth of V alone, with the resulting bounds on local
dimensions. It has no regular sequence input or added equations. H2 is
an inequality on two subsets of the n variable indices. It is used once
per restored exponent. We prove the bridge by counting monomial bases,
choosing the first missing monomial, and extending two lex segments to
an ideal. No shadow theorem or growth conjecture is invoked as a lemma.

The comparisons for linear ideals and one-dimensional spaces
are unconditional. In particular all jumps from degree one are settled.
The two imported lemmas are from the original R1 reduction. The lex
divisor argument builds on the parent reduction in PR 290042.
-/

open RingTheory RingTheory.Sequence MvPolynomial
open OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1
  (graded_algEquiv_hilbertFunction mem_monomialIdeal_iff_support)

variable {n c : ℕ} {K : Type} [Field K]

/-- Growth of a single space of forms, with the codimension information
expressed intrinsically by the local dimensions for the spaces W at the origin.
Only powers of degree at most e enter this comparison. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] {c : ℕ} (hc : c ≤ n), 6 ≤ c →
    ∀ (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
    ∀ (e : ℕ), 2 ≤ e →
    ∀ V : Submodule K (MvPolynomial (Fin n) K), V ≤ homogeneousSubmodule (Fin n) K e →
      2 ≤ Module.finrank K V →
      (∀ U : Submodule K (MvPolynomial (Fin n) K), U ≤ homogeneousSubmodule (Fin n) K 1 →
        (Ideal.span (U : Set (MvPolynomial (Fin n) K))).restrictScalars K ⊓
          homogeneousSubmodule (Fin n) K e ≠ V) →
      (∀ j, 1 ≤ j → j ≤ e →
        let W := {p : MvPolynomial (Fin n) K | p.IsHomogeneous j ∧
          ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous (e-j) → q * p ∈ V}
        let M := RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)
        (M.map (Ideal.Quotient.mk (Ideal.span W))).height ≤
          ((n - (Finset.univ.filter (fun i => d i ≤ j)).card : ℕ) : ℕ∞)) →
      let Q := Ideal.span ((fun i : Fin c => (X (Fin.castLE hc i) :
        MvPolynomial (Fin n) K) ^ d i) '' {i | d i ≤ e})
      ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
        hilbertFunction (L + Q) e = Module.finrank K V ∧
        hilbertFunction (L + Q) (e+1) ≤
          hilbertFunction (Ideal.span (V : Set (MvPolynomial (Fin n) K))) (e+1)

/-- The pure monomial at the first jump has at least as many new
variable multiples as the missing boundary monomial v. A candidate
injection fixes indices above t and sends indices at most t to their
predecessors. Freshness rules out a later positive coordinate of v. -/
def H2 : Prop :=
  ∀ {n c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
    ∀ (e : ℕ), 2 ≤ e → ∀ t : Fin c, d t = e+1 → (∀ i < t, d i ≤ e) →
      ∀ v : Fin n →₀ ℕ, v.degree = e →
      toLex (Finsupp.single (Fin.castLE hc t) e) < toLex v →
      (∀ i, v (Fin.castLE hc i) < d i) →
      let base := {w : Fin n →₀ ℕ | w.degree = e+1 ∧
        ((∃ j : Fin c, d j ≤ w (Fin.castLE hc j)) ∨
          ∃ (u : Fin n →₀ ℕ) (j : Fin n), toLex v < toLex u ∧ w = u + Finsupp.single j 1)}
      let fresh := fun u : Fin n →₀ ℕ =>
        {i : Fin n | u + Finsupp.single i 1 ∉ base}
      (fresh v).ncard ≤ (fresh (Finsupp.single (Fin.castLE hc t) e)).ncard

/-- A regular element modulo I is outside every prime minimal over I. -/
lemma avoid_minimal {R : Type} [CommRing R] {I Q : Ideal R} {x : R}
    (minimal : Q ∈ I.minimalPrimes) (reg : IsSMulRegular (R ⧸ I) x) : x ∉ Q := by
  let f := Ideal.Quotient.mk I
  have hm : Q.map f ∈ minimalPrimes (R ⧸ I) := by
    change Q.map f ∈ (⊥ : Ideal (R ⧸ I)).minimalPrimes
    have h := Ideal.minimalPrimes_map_of_surjective (f := f)
      Ideal.Quotient.mk_surjective I
    have hm : Q.map f ∈ (I.map f).minimalPrimes := by
      rw [h]
      exact ⟨Q,by simpa [f] using minimal,rfl⟩
    simpa [f] using hm
  have hx : f x ∈ nonZeroDivisors (R ⧸ I) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro y he
    rw [mul_comm] at he
    exact reg.right_eq_zero_of_smul he
  intro h
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hm)
    (Ideal.mem_map_of_mem f h) hx

/-- At a prime containing a regular sequence its length is a lower
bound on height, by descending to a minimal prime at every prefix. -/
lemma prefix_height {R : Type} [CommRing R] (xs : List R)
    (reg : IsWeaklyRegular R xs) (k : ℕ) (bound : k ≤ xs.length)
    (P : Ideal R) [P.IsPrime] (inc : Ideal.ofList (xs.take k) ≤ P) :
    (k : ℕ∞) ≤ P.height := by
  induction k generalizing P with
  | zero => simp
  | succ i rec =>
    have hi : i < xs.length := bound
    rw [List.take_succ_eq_append_getElem hi, Ideal.ofList_append] at inc
    obtain ⟨le,step⟩ := sup_le_iff.mp inc
    obtain ⟨Q,hQ,sub⟩ := Ideal.exists_minimalPrimes_le le
    let _ : Q.IsPrime := hQ.1.1
    have hx : xs[i] ∈ P :=
      step (Ideal.subset_span (show xs[i] ∈ {x | x ∈ [xs[i]]} by simp))
    have hr := reg.regular_mod_prev i hi
    have top (J : Ideal R) : J • (⊤ : Submodule R R) = J := Ideal.mul_top J
    rw [top] at hr
    have ne := avoid_minimal hQ hr
    have lt : Q < P := lt_of_le_not_ge sub (fun e => ne (e hx))
    have prev := rec hi.le Q hQ.1.2
    rw [Nat.cast_succ]
    exact (add_le_add_left prev 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)

/-- A finite set cutting out a subscheme of a codimension-c complete
intersection must have at least c elements. Only radical containment matters. -/
lemma count_generators {R : Type} [CommRing R] [IsNoetherianRing R]
    {c : ℕ} (f : Fin c → R) (reg : IsRegular R (List.ofFn f))
    (s : Finset R) (proper : Ideal.span (↑s : Set R) ≠ ⊤)
    (vanish : ∀ P : Ideal R, P.IsPrime → Ideal.span (↑s : Set R) ≤ P → ∀ i, f i ∈ P) :
    c ≤ s.card := by
  obtain ⟨M,hM,sub⟩ := Ideal.exists_le_maximal _ proper
  let _ := hM.isPrime
  obtain ⟨P,hP,_⟩ := Ideal.exists_minimalPrimes_le sub
  let _ : P.IsPrime := hP.1.1
  have inc : Ideal.ofList ((List.ofFn f).take c) ≤ P := by
    rw [List.take_of_length_le (by simp)]
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact vanish P hP.1.1 hP.1.2 i
  have lo := prefix_height _ reg.1 c (by simp) P inc
  have hi := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
  exact_mod_cast lo.trans hi

/-- A basis of a finite-dimensional subspace gives a generating set
for every ideal generated by that subspace. -/
lemma pick_basis {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (W : Submodule K R) [Module.Finite K W] :
    ∃ s : Finset R, s.card ≤ Module.finrank K W ∧ (↑s : Set R) ⊆ W ∧
      ∀ I : Ideal R, (↑s : Set R) ⊆ I → W ≤ I.restrictScalars K := by
  classical
  let b := Module.finBasis K W
  let f (j : Fin (Module.finrank K W)) : R := b j
  let s := Finset.univ.image f
  refine ⟨s,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (b j).property
  · intro I hs
    have h : Submodule.span K (Set.range b) ≤
        (I.restrictScalars K).comap W.subtype := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact hs (show f j ∈ s from Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    intro x hx
    exact h (b.mem_span ⟨x,hx⟩)

/-- Adjoin a basis of the new part of Y, then the untested generators.
This many additional equations suffice to recover all f set-theoretically. -/
lemma complete_cuts {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {c : ℕ} (f : Fin c → R) (cuts : Finset (Fin c)) (B : Ideal R)
    (A Y : Submodule K R) [Module.Finite K Y] (inc : A ≤ Y) (span : A ≤ B.restrictScalars K)
    (vanish : ∀ P : Ideal R, P.IsPrime → B ≤ P → ∀ i ∈ cuts, f i ∈ P ∨ f i ∈ Y)
    (M : Ideal R) (hY : Y ≤ M.restrictScalars K) (hf : ∀ i, f i ∈ M) :
    ∃ S : Finset R, S.card ≤ c - cuts.card + (Module.finrank K Y - Module.finrank K A) ∧
      (↑S : Set R) ⊆ M ∧
      ∀ P : Ideal R, P.IsPrime → B ≤ P → (↑S : Set R) ⊆ P → ∀ i, f i ∈ P := by
  classical
  obtain ⟨Z,hZ⟩ := A.exists_isCompl
  let W := Z ⊓ Y
  have hW : A ⊔ W = Y := by
    rw [← sup_inf_assoc_of_le Z inc, hZ.sup_eq_top, top_inf_eq]
  have dis : Disjoint A W := hZ.disjoint.mono_right inf_le_left
  have : Module.Finite K A := Submodule.finiteDimensional_of_le inc
  have : Module.Finite K W := Submodule.finiteDimensional_of_le (inf_le_right : W ≤ Y)
  have eq := Submodule.finrank_sup_add_finrank_inf_eq A W
  rw [hW,dis.eq_bot,finrank_bot,add_zero] at eq
  obtain ⟨t,ht,subt,gen⟩ := pick_basis W
  let S := t ∪ cutsᶜ.image f
  refine ⟨S,?_,?_,?_⟩
  · have ub : S.card ≤ t.card + (c - cuts.card) := by
      refine (Finset.card_union_le ..).trans (Nat.add_le_add_left ?_ _)
      simpa [Finset.card_compl] using (Finset.card_image_le (f := f) (s := cutsᶜ))
    omega
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hY (subt h).2
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hf i
  · intro P hp sp mem i
    by_cases hi : i ∈ cuts
    · rcases vanish P hp sp i hi with h|h
      · exact h
      have subY : Y ≤ P.restrictScalars K := by
        rw [← hW]
        refine sup_le (fun _ ha => sp (span ha)) (gen P ?_)
        exact fun _ h => mem (Finset.mem_union_left _ h)
      exact subY h
    · exact mem (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_compl.mpr hi,rfl⟩))

/-- Once s accounts for the old part A of Y, the remaining dimension
of Y must account for all the remaining codimension of the cut forms. -/
lemma excess_rank {K R : Type} [Field K] [CommRing R] [Algebra K R] [IsNoetherianRing R]
    {c : ℕ} (f : Fin c → R) (reg : IsRegular R (List.ofFn f))
    (cuts : Finset (Fin c)) (s : Finset R) (A Y : Submodule K R) [Module.Finite K Y]
    (inc : A ≤ Y) (span : A ≤ (Ideal.span (↑s : Set R)).restrictScalars K)
    (vanish : ∀ P : Ideal R, P.IsPrime → Ideal.span (↑s : Set R) ≤ P →
      ∀ i ∈ cuts, f i ∈ P ∨ f i ∈ Y)
    (M : Ideal R) (proper : M ≠ ⊤) (hM : (↑s : Set R) ⊆ M)
    (hY : Y ≤ M.restrictScalars K) (hf : ∀ i, f i ∈ M) :
    cuts.card + Module.finrank K A ≤ s.card + Module.finrank K Y := by
  classical
  obtain ⟨T,size,sub,ok⟩ := complete_cuts f cuts _ A Y inc span vanish M hY hf
  have le : Ideal.span (↑(s ∪ T) : Set R) ≤ M := Ideal.span_le.mpr fun _ h =>
    (Finset.mem_union.mp h).elim (fun hs => hM hs) fun ht => sub ht
  have bound := count_generators f reg (s ∪ T) (ne_top_of_le_ne_top proper le) (by
    intro P hp incP
    have mem := Ideal.span_le.mp incP
    exact ok P hp (Ideal.span_le.mpr fun _ h => mem (Finset.mem_union_left _ h))
      (fun _ h => mem (Finset.mem_union_right _ h)))
  have ub := Finset.card_union_le s T
  have hcuts : cuts.card ≤ c := by simpa using Finset.card_le_univ cuts
  have dim := Submodule.finrank_mono inc
  omega

/-- Cut an ideal down to an isolated point of a local spectrum.
Each new cut is chosen off every minimal prime strictly below M. -/
lemma isolate {R : Type} [CommRing R] [IsNoetherianRing R]
    (M : Ideal R) [M.IsPrime] (n : ℕ) (ht : M.height ≤ n)
    (r : ℕ) (I : Ideal R)
    (lo : ∀ P : Ideal R, P.IsPrime → I ≤ P → P ≤ M → (n : ℕ∞) ≤ P.height + r) :
    ∃ s : Finset R, s.card ≤ r ∧ (↑s : Set R) ⊆ M ∧
      ∀ P : Ideal R, P.IsPrime → I ≤ P → (↑s : Set R) ⊆ P → P ≤ M → M ≤ P := by
  classical
  induction r generalizing I with
  | zero =>
    refine ⟨∅,by simp,by simp,?_⟩
    intro P hp inc _ le
    by_contra ne
    have h := lo P hp inc le
    rw [Nat.cast_zero,add_zero] at h
    have lt := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge le ne)
    have big : ((n+1 : ℕ) : ℕ∞) ≤ n := by
      rw [Nat.cast_succ]
      exact (add_le_add_left h _).trans (lt.trans ht)
    exact (Nat.not_succ_le_self n) (ENat.natCast_le_natCast.mp big)
  | succ r ih =>
    let S := {P ∈ I.minimalPrimes | P < M}
    have fin : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).subset
      fun _ h => h.1
    have avoid : ¬ (↑M : Set R) ⊆ ⋃ P ∈ S, (↑P : Set R) := by
      intro h
      obtain ⟨P,hP,le⟩ := (Ideal.subset_union_prime_finite fin (f := id) M M
        (fun _ hp _ _ => hp.1.1.1)).mp h
      exact hP.2.not_ge le
    obtain ⟨x,hx,h⟩ := Set.not_subset.mp avoid
    let J := I ⊔ Ideal.span {x}
    by_cases done : ∀ P : Ideal R, P.IsPrime → J ≤ P → P ≤ M → M ≤ P
    · refine ⟨{x},by simp,by simpa,?_⟩
      intro P hp inc sx sub
      exact done P hp (sup_le inc (Ideal.span_le.mpr (by simpa using sx))) sub
    have step (P : Ideal R) (hp : P.IsPrime) (inc : J ≤ P) (le : P ≤ M) :
        (n : ℕ∞) ≤ P.height + r := by
      obtain ⟨il,xl⟩ := sup_le_iff.mp inc
      obtain ⟨Q,hQ,qle⟩ := Ideal.exists_minimalPrimes_le il
      let _ : Q.IsPrime := hQ.1.1
      have qlt : Q < M := by
        refine lt_of_le_not_ge (qle.trans le) ?_
        intro mq
        apply done
        intro P' hp' sub pm
        exact mq.trans (hQ.2 ⟨hp',le_sup_left.trans sub⟩ (pm.trans mq))
      have lt : Q < P := by
        refine lt_of_le_not_ge qle ?_
        intro pq
        exact h (Set.mem_iUnion₂.mpr ⟨Q,⟨hQ,qlt⟩,pq (xl (Ideal.subset_span rfl))⟩)
      have hh := lo Q hQ.1.1 hQ.1.2 qlt.le
      rw [Nat.cast_succ,add_comm (r : ℕ∞),← add_assoc] at hh
      exact hh.trans (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime lt) _)
    obtain ⟨s,sz,sm,ok⟩ := ih J step
    refine ⟨insert x s,(Finset.card_insert_le ..).trans (Nat.succ_le_succ sz),?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hs
      · exact hx
      · exact sm hs
    · intro P hp inc sub pm
      refine ok P hp (sup_le inc (Ideal.span_le.mpr ?_)) (fun _ h => sub (Finset.mem_insert_of_mem h)) pm
      exact Set.singleton_subset_iff.mpr (sub (Finset.mem_insert_self ..))

lemma quotient_height {R : Type} [CommRing R] [IsNoetherianRing R]
    (M : Ideal R) [M.IsPrime] (B : Ideal R) (bm : B ≤ M)
    (s : Finset R) (sm : (↑s : Set R) ⊆ M)
    (cut : ∀ P : Ideal R, P.IsPrime → B ≤ P → (↑s : Set R) ⊆ P → P ≤ M → M ≤ P) :
    (M.map (Ideal.Quotient.mk B)).height ≤ s.card := by
  classical
  let g := Ideal.Quotient.mk B
  have ker : RingHom.ker g = B := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have mp := Ideal.map_isPrime_of_surjective (f := g) Ideal.Quotient.mk_surjective
    (show RingHom.ker g ≤ M by rwa [ker])
  have minp : M.map g ∈ (Ideal.span (↑(s.image g) : Set (R ⧸ B))).minimalPrimes := by
    refine ⟨⟨mp,Ideal.span_le.mpr ?_⟩,?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact Ideal.mem_map_of_mem _ (sm hy)
    · intro P hP sub
      let _ : P.IsPrime := hP.1
      apply Ideal.map_le_iff_le_comap.mpr
      apply cut _ (Ideal.IsPrime.comap g)
      · intro x hx
        change g x ∈ P
        rw [show g x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact P.zero_mem
      · exact fun x hx => hP.2 (Ideal.subset_span (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
      · have h := Ideal.comap_mono (f := g) sub
        rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,ker,sup_eq_left.mpr bm] at h
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset minp).trans
    (ENat.natCast_le_natCast.mpr Finset.card_image_le)

lemma origin_bound (M : Ideal (MvPolynomial (Fin n) K)) [M.IsPrime] :
    M.height ≤ n := by
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := M)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_isField
    (Field.toIsField K),zero_add,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  exact WithBot.coe_le_coe.mp h

/-- Dimension at the origin after quotienting by B. This costs at most
one dimension per independent new equation, plus the unused codimension. -/
lemma intrinsic (hc : c ≤ n) (f : Fin c → MvPolynomial (Fin n) K)
    (reg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f))
    (cuts : Finset (Fin c)) (B : Ideal (MvPolynomial (Fin n) K))
    (A Y : Submodule K (MvPolynomial (Fin n) K)) [Module.Finite K Y]
    (inc : A ≤ Y) (span : A ≤ B.restrictScalars K)
    (vanish : ∀ P : Ideal (MvPolynomial (Fin n) K), P.IsPrime → B ≤ P →
      ∀ i ∈ cuts, f i ∈ P ∨ f i ∈ Y)
    (M : Ideal (MvPolynomial (Fin n) K)) [M.IsPrime] (bm : B ≤ M)
    (hY : Y ≤ M.restrictScalars K) (hf : ∀ i, f i ∈ M) :
    (M.map (Ideal.Quotient.mk B)).height ≤
      ((n - cuts.card + (Module.finrank K Y - Module.finrank K A) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨T,sz,sub,ok⟩ := complete_cuts f cuts B A Y inc span vanish M hY hf
  obtain ⟨s,sz',sub',ok'⟩ := isolate M n (origin_bound M) (n-c) (Ideal.span (Set.range f)) (by
    intro P hp incP _
    have le : Ideal.ofList ((List.ofFn f).take c) ≤ P := by
      rw [List.take_of_length_le (by simp)]
      exact Ideal.span_le.mpr fun _ h => Ideal.span_le.mp incP (List.mem_ofFn.mp h)
    have low := prefix_height _ reg.1 c (by simp) P le
    calc
      (n : ℕ∞) = ((c + (n-c) : ℕ) : ℕ∞) := by rw [Nat.add_sub_of_le hc]
      _ ≤ _ := by rw [Nat.cast_add]; exact add_le_add_left low _)
  have inM : (↑(s ∪ T) : Set (MvPolynomial (Fin n) K)) ⊆ M := fun _ h =>
    (Finset.mem_union.mp h).elim (fun hs => sub' hs) fun ht => sub ht
  refine (quotient_height M B bm _ inM ?_).trans (ENat.natCast_le_natCast.mpr ?_)
  · intro P hp bp mem pm
    apply ok' P hp _ (fun _ h => mem (Finset.mem_union_left _ h)) pm
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ok P hp bp (fun _ h => mem (Finset.mem_union_right _ h)) i
  · have ub := Finset.card_union_le s T
    have hcuts : cuts.card ≤ c := by simpa using Finset.card_le_univ cuts
    omega

lemma slice_finite (I : Ideal (MvPolynomial (Fin n) K)) (e : ℕ) :
    Module.Finite K ↥(I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e) := by
  have : Module.Finite K ↥(homogeneousSubmodule (Fin n) K e) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) K e)
  exact Submodule.finiteDimensional_of_le inf_le_right

lemma slice_mono {I J : Ideal (MvPolynomial (Fin n) K)} (inc : I ≤ J) (e : ℕ) :
    Module.finrank K ↥(I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e) ≤
    Module.finrank K ↥(J.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e) := by
  have := slice_finite J e
  exact Submodule.finrank_mono (fun _ h => ⟨inc h.1,h.2⟩)

lemma index_lt_count {d : Fin c → ℕ} (mono : Monotone d) {r : ℕ} {i : Fin c}
    (hi : d i ≤ r) : i.val < (Finset.univ.filter (fun j => d j ≤ r)).card := by
  have sub : Finset.Iic i ⊆ Finset.univ.filter (fun j => d j ≤ r) :=
    fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mono (Finset.mem_Iic.mp hj)).trans hi⟩
  simpa [Fin.card_Iic] using Finset.card_le_card sub

lemma count_remaining {d : Fin c → ℕ} (mono : Monotone d) (t r : ℕ) :
    (Finset.univ.filter (fun i : Fin c => t ≤ i.val ∧ d i ≤ r)).card ≤
      (Finset.univ.filter (fun i => d i ≤ r)).card - t := by
  rw [← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
  intro i hi
  obtain ⟨_,lo,up⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_Ico.mpr ⟨lo,index_lt_count mono up⟩

lemma constant_zero {p : MvPolynomial (Fin n) K} {m : ℕ} (hp : p.IsHomogeneous m)
    (hm : 0 < m) : constantCoeff p = 0 := by
  rw [constantCoeff_eq]
  exact hp.coeff_eq_zero (by simpa using hm.ne)

/-- The common zero set of a positive degree slice still sees the earlier
generators. At the origin use positive degree; elsewhere use a variable
outside the prime to raise the degree. -/
lemma old_in_prime {p : MvPolynomial (Fin n) K} {m e : ℕ} (hp : p.IsHomogeneous m)
    (pos : 0 < m) (hm : m ≤ e) (P : Ideal (MvPolynomial (Fin n) K)) (prime : P.IsPrime)
    (mul : ∀ q : MvPolynomial (Fin n) K, (q * p).IsHomogeneous e → q * p ∈ P) :
    p ∈ P := by
  by_cases h : ∀ i : Fin n, X i ∈ P
  · have sub : Ideal.span (X '' (Set.univ : Set (Fin n))) ≤ P := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,_,rfl⟩
      exact h i
    apply sub
    rw [mem_ideal_span_X_image]
    intro u hu
    have un : u ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hu) (hp.coeff_eq_zero (by simpa using pos.ne))
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr un
    exact ⟨i,Set.mem_univ _,Finsupp.mem_support_iff.mp hi⟩
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have mem := mul (X i ^ (e-m)) (by
      simpa only [one_mul,Nat.sub_add_cancel hm] using
        ((isHomogeneous_X K i).pow (e-m)).mul hp)
    exact (prime.mem_or_mem mem).resolve_left fun hn => hi (prime.mem_of_pow_mem _ hn)

lemma layer_before (hc : c ≤ n) {d : Fin c → ℕ} (pos : ∀ i, 2 ≤ d i)
    {f : Fin c → MvPolynomial (Fin n) K}
    (hom : ∀ i, (f i).IsHomogeneous (d i))
    (reg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) {e : ℕ}
    {V : Submodule K (MvPolynomial (Fin n) K)}
    (old : (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ V)
    (j : ℕ) (hj : 1 ≤ j) (je : j ≤ e) :
        let W := {p : MvPolynomial (Fin n) K | p.IsHomogeneous j ∧
          ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous (e-j) → q * p ∈ V}
        let M := RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)
        (M.map (Ideal.Quotient.mk (Ideal.span W))).height ≤
          ((n - (Finset.univ.filter (fun i => d i ≤ j)).card : ℕ) : ℕ∞) := by
  intro W M
  have pm : M.IsPrime := RingHom.ker_isPrime _
  let D := Finset.univ.filter (fun i => d i ≤ j)
  let Z : Submodule K (MvPolynomial (Fin n) K) := ⊥
  have sub : Ideal.span W ≤ M := Ideal.span_le.mpr (fun _ h => constant_zero h.1 hj)
  have h := intrinsic hc f reg D (Ideal.span W) Z Z le_rfl bot_le (by
    intro P hp bp i hi
    have di := (Finset.mem_filter.mp hi).2
    apply Or.inl
    apply old_in_prime (hom i) (by have := pos i; omega) di P hp
    intro p h
    apply bp
    apply Ideal.subset_span
    refine ⟨h,?_⟩
    intro q hq
    refine old ⟨(Ideal.span (Set.range f)).mul_mem_left _ ((Ideal.span (Set.range f)).mul_mem_left _
      (Ideal.subset_span (Set.mem_range_self i))), (mem_homogeneousSubmodule _ _).mpr ?_⟩
    simpa only [Nat.sub_add_cancel je] using hq.mul h)
    M sub bot_le (fun i => constant_zero (hom i) (by have := pos i; omega))
  rwa [Nat.sub_self,add_zero] at h

/-- To bound a slice of a generated ideal it suffices to check just the
monomial multiples of the generators of the correct total degree. -/
lemma slice_le {S : Set (MvPolynomial (Fin n) K)} {e : ℕ}
    (W : Submodule K (MvPolynomial (Fin n) K))
    (h : ∀ p ∈ S, ∃ d, p.IsHomogeneous d ∧ ∀ (u : Fin n →₀ ℕ) (a : K),
      u.degree + d = e → monomial u a * p ∈ W) :
    (Ideal.span S).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ W := by
  classical
  intro x hx
  have sub : x ∈ Submodule.span (MvPolynomial (Fin n) K) S := hx.1
  have aux : ∀ q : MvPolynomial (Fin n) K, homogeneousComponent e (q * x) ∈ W := by
    clear hx
    induction sub using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨d,hd,m⟩ := h p hp
      intro q
      rw [q.as_sum,Finset.sum_mul,map_sum]
      apply W.sum_mem
      intro u _
      have hh := (isHomogeneous_monomial (d := u) (coeff u q) rfl).mul hd
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hh)]
      split
      · exact m _ _ (by omega)
      · exact W.zero_mem
    | zero => simp
    | add p r _ _ a b =>
      intro q
      rw [mul_add,map_add]
      exact W.add_mem (a q) (b q)
    | smul a p _ ih =>
      intro q
      rw [smul_eq_mul,← mul_assoc]
      exact ih _
  simpa only [one_mul,homogeneousComponent_of_mem hx.2,if_true] using aux 1

lemma first_slice {V : Submodule K (MvPolynomial (Fin n) K)} {e : ℕ}
    (hV : V ≤ homogeneousSubmodule (Fin n) K e)
    (S : Set (MvPolynomial (Fin n) K))
    (hS : ∀ p ∈ S, ∃ d, e < d ∧ p.IsHomogeneous d) :
    (Ideal.span (S ∪ (V : Set (MvPolynomial (Fin n) K)))).restrictScalars K ⊓
      homogeneousSubmodule (Fin n) K e = V := by
  apply le_antisymm
  · apply slice_le
    intro p hp
    rcases hp with h|h
    · obtain ⟨d,hd,hh⟩ := hS p h
      exact ⟨d,hh,fun _ _ he => by omega⟩
    · refine ⟨e,(mem_homogeneousSubmodule _ _).mp (hV h),?_⟩
      intro u a he
      have hu := (Finsupp.degree_eq_zero_iff u).mp (by omega)
      rw [hu,monomial_zero',C_mul']
      exact V.smul_mem _ h
  · exact fun _ hx => ⟨Ideal.subset_span (Or.inr hx),hV hx⟩

lemma linear_slice {U : Submodule K (MvPolynomial (Fin n) K)} {e : ℕ}
    (hU : U ≤ homogeneousSubmodule (Fin n) K e) :
    (Ideal.span (U : Set (MvPolynomial (Fin n) K))).restrictScalars K ⊓
      homogeneousSubmodule (Fin n) K e = U := by
  simpa using first_slice hU ∅ (by simp)

lemma layer_next (hc : c ≤ n) {d : Fin c → ℕ} (pos : ∀ i, 2 ≤ d i)
    {f : Fin c → MvPolynomial (Fin n) K}
    (hom : ∀ i, (f i).IsHomogeneous (d i))
    (reg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) {e : ℕ} (he : 1 ≤ e)
    {V : Submodule K (MvPolynomial (Fin n) K)}
    (hv : V ≤ homogeneousSubmodule (Fin n) K e)
    (old : (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ V)
    (J : Ideal (MvPolynomial (Fin n) K))
    (sub : Ideal.span (V : Set (MvPolynomial (Fin n) K)) ≤ J)
    (newforms : ∀ i, d i = e+1 → f i ∈ J) :
    let j := e
    let W := {p : MvPolynomial (Fin n) K | p.IsHomogeneous j ∧
          ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous (e-j) → q * p ∈ V}
        let M := RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)
        (M.map (Ideal.Quotient.mk (Ideal.span W))).height
        ≤ ((n - (Finset.univ.filter (fun i => d i ≤ e+1)).card +
          (hilbertFunction J (e+1) -
            hilbertFunction (Ideal.span (V : Set (MvPolynomial (Fin n) K))) (e+1)) : ℕ) : ℕ∞) := by
  intro j W M
  have pm : M.IsPrime := RingHom.ker_isPrime _
  let D := Finset.univ.filter (fun i => d i ≤ e+1)
  let B := Ideal.span (V : Set (MvPolynomial (Fin n) K))
  let A := B.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e+1)
  let Y := J.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e+1)
  have fin : Module.Finite K Y := slice_finite _ _
  have inc : B ≤ Ideal.span W := by
    apply Ideal.span_mono
    intro p hp
    refine ⟨(mem_homogeneousSubmodule _ _).mp (hv hp),?_⟩
    intro q hq
    have h0 : q ∈ homogeneousSubmodule (Fin n) K 0 := by
      simpa only [show e-j = 0 from Nat.sub_self e] using
        (mem_homogeneousSubmodule _ _).mpr hq
    have eq : q = C (coeff 0 q) := by
      simpa only [homogeneousComponent_of_mem h0,if_true] using homogeneousComponent_zero q
    rw [eq,C_mul']
    exact V.smul_mem _ hp
  refine intrinsic hc f reg D (Ideal.span W) A Y
    (fun _ h => ⟨sub h.1,h.2⟩) (fun _ h => inc h.1) ?_ M
    (Ideal.span_le.mpr (fun _ h => constant_zero h.1 he))
    (fun _ h => constant_zero ((mem_homogeneousSubmodule _ _).mp h.2) (Nat.succ_pos e))
    (fun i => constant_zero (hom i) (by have := pos i; omega))
  intro P hp bp i hi
  rcases (Finset.mem_filter.mp hi).2.lt_or_eq with lt|eq
  · apply Or.inl
    refine old_in_prime (hom i) (by have := pos i; omega) (Nat.le_of_lt_succ lt) P hp ?_
    intro q hq
    exact bp (inc (Ideal.subset_span (old ⟨(Ideal.span (Set.range f)).mul_mem_left _
      (Ideal.subset_span (Set.mem_range_self i)),(mem_homogeneousSubmodule _ _).mpr hq⟩)))
  · exact Or.inr ⟨newforms i eq,(mem_homogeneousSubmodule _ _).mpr (eq ▸ hom i)⟩

/-- A simultaneous estimate in terms of any finite-dimensional generating
space U of an ideal covering V. The second inequality also works for
a subspace A of the successor slice contained in that covering ideal. -/
lemma lower {d : Fin c → ℕ} (pos : ∀ i, 2 ≤ d i)
    {f : Fin c → MvPolynomial (Fin n) K}
    (hom : ∀ i, (f i).IsHomogeneous (d i))
    (reg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) {e : ℕ}
    {V : Submodule K (MvPolynomial (Fin n) K)}
    (old : (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ V)
    (U : Submodule K (MvPolynomial (Fin n) K)) [Module.Finite K U]
    (positive : ∀ u ∈ U, constantCoeff u = 0)
    (cover : V ≤ (Ideal.span (U : Set (MvPolynomial (Fin n) K))).restrictScalars K)
    (A : Submodule K (MvPolynomial (Fin n) K))
    (inU : A ≤ (Ideal.span (U : Set (MvPolynomial (Fin n) K))).restrictScalars K)
    (J : Ideal (MvPolynomial (Fin n) K))
    (inJ : A ≤ J.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e+1))
    (newforms : ∀ i, d i = e+1 → f i ∈ J) :
    (Finset.univ.filter (fun i => d i ≤ e)).card ≤ Module.finrank K U ∧
    Module.finrank K A + ((Finset.univ.filter (fun i => d i ≤ e+1)).card - Module.finrank K U) ≤
      Module.finrank K ↥(J.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e+1)) := by
  classical
  obtain ⟨s,hs,sub,gen⟩ := pick_basis U
  let B := Ideal.span (↑s : Set (MvPolynomial (Fin n) K))
  have le : Ideal.span (U : Set (MvPolynomial (Fin n) K)) ≤ B :=
    Ideal.span_le.mpr (gen B (fun _ h => Ideal.subset_span h))
  let M := RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)
  have proper : M ≠ ⊤ := RingHom.ker_ne_top _
  have sm : (↑s : Set (MvPolynomial (Fin n) K)) ⊆ M := fun _ h => positive _ (sub h)
  have fm : ∀ i, f i ∈ M := fun i => constant_zero (hom i) (by have := pos i; omega)
  have prev (P : Ideal (MvPolynomial (Fin n) K)) (hp : P.IsPrime) (hb : B ≤ P)
      (i : Fin c) (hi : d i ≤ e) : f i ∈ P := by
    refine old_in_prime (hom i) (by have := pos i; omega) hi P hp ?_
    intro q hq
    exact hb (le (cover (old ⟨(Ideal.span (Set.range f)).mul_mem_left _
      (Ideal.subset_span (Set.mem_range_self i)),(mem_homogeneousSubmodule _ _).mpr hq⟩)))
  constructor
  · let D := Finset.univ.filter (fun i => d i ≤ e)
    have h := excess_rank f reg D s (⊥ : Submodule K (MvPolynomial (Fin n) K))
      ⊥ le_rfl bot_le (fun P hp hb i hi => Or.inl (prev P hp hb i (Finset.mem_filter.mp hi).2))
      M proper sm bot_le fm
    exact (Nat.le_of_add_le_add_right h).trans hs
  · let D := Finset.univ.filter (fun i => d i ≤ e+1)
    have := slice_finite J (e+1)
    have h := excess_rank f reg D s A _ inJ (fun _ h => le (inU h)) (by
      intro P hp hb i hi
      rcases (Finset.mem_filter.mp hi).2.lt_or_eq with lt|eq
      · exact Or.inl (prev P hp hb i (Nat.le_of_lt_succ lt))
      · exact Or.inr ⟨newforms i eq,(mem_homogeneousSubmodule _ _).mpr (eq ▸ hom i)⟩)
      M proper sm (fun _ h => constant_zero ((mem_homogeneousSubmodule _ _).mp h.2)
        (Nat.succ_pos e)) fm
    have dim := Submodule.finrank_mono inJ
    change Module.finrank K A + (D.card - Module.finrank K U) ≤ _
    omega

/-- Taking just the e-th piece and multiplying by all variables recovers
the next piece if all generators have degree at most e. -/
lemma propagate {S : Set (MvPolynomial (Fin n) K)} {e : ℕ}
    (deg : ∀ p ∈ S, ∃ m, p.IsHomogeneous m ∧ m ≤ e)
    (J : Ideal (MvPolynomial (Fin n) K))
    (sub : (Ideal.span S).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤
      J.restrictScalars K) :
    (Ideal.span S).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e+1) ≤
      J.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e+1) := by
  refine le_inf (slice_le _ ?_) inf_le_right
  intro p hp
  obtain ⟨m,hm,hme⟩ := deg p hp
  refine ⟨m,hm,?_⟩
  intro u a hu
  have hn : u ≠ 0 := by
    intro h
    rw [h,map_zero] at hu
    omega
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have le : Finsupp.single i (1 : ℕ) ≤ u :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  let v := u - Finsupp.single i 1
  have eq : v + Finsupp.single i 1 = u := tsub_add_cancel_of_le le
  have hd : v.degree + m = e := by
    rw [← eq,map_add,Finsupp.degree_single] at hu
    omega
  have h : monomial v a * p ∈ J := sub
    ⟨(Ideal.span S).mul_mem_left _ (Ideal.subset_span hp),
     (mem_homogeneousSubmodule _ _).mpr (hd ▸ (isHomogeneous_monomial (d := v) a rfl).mul hm)⟩
  rw [← eq,monomial_add_single,pow_one,mul_right_comm]
  exact J.mul_mem_right _ h

lemma count_iff {d : Fin c → ℕ} (mono : Monotone d) {r : ℕ} (i : Fin c) :
    d i ≤ r ↔ i.val < (Finset.univ.filter (fun j => d j ≤ r)).card := by
  refine ⟨index_lt_count mono,?_⟩
  intro hi
  by_contra h
  have sub : Finset.univ.filter (fun j => d j ≤ r) ⊆ Finset.Iio i := by
    intro j hj
    exact Finset.mem_Iio.mpr (lt_of_not_ge fun hle => h
      ((mono hle).trans (Finset.mem_filter.mp hj).2))
  have h' := Finset.card_le_card sub
  rw [Fin.card_Iio] at h'
  omega

lemma shorter {d : Fin c → ℕ} (mono : Monotone d) (pos : ∀ i, 2 ≤ d i)
    {e : ℕ} (he : 2 ≤ e) (k : ℕ) (hk : k ≤ (Finset.univ.filter (fun i => d i ≤ e+1)).card) :
    let b := fun i : Fin c => if i.val < k then min (d i) e else d i
    Monotone b ∧ (∀ i, 2 ≤ b i) ∧
    (∀ j, j < e → Finset.univ.filter (fun i => b i ≤ j) =
        Finset.univ.filter (fun i => d i ≤ j)) ∧
    Finset.univ.filter (fun i => b i ≤ e+1) =
      Finset.univ.filter (fun i => d i ≤ e+1) := by
  intro b
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij
    have dv := mono hij
    have iv := Fin.le_def.mp hij
    unfold b
    split_ifs <;> omega
  · intro i
    have hi := pos i
    unfold b
    split <;> omega
  · intro j hj
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,b]
    split <;> omega
  · ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,b]
    split
    · rename_i hi
      have := (count_iff mono i).mpr (lt_of_lt_of_le hi hk)
      omega
    · rfl

lemma last_count {d : Fin c → ℕ} (mono : Monotone d) {e k : ℕ}
    (hk : k ≤ c) (h : (Finset.univ.filter (fun i => d i ≤ e)).card ≤ k) :
    let b := fun i : Fin c => if i.val < k then min (d i) e else d i
    (Finset.univ.filter (fun i => b i ≤ e)).card = k := by
  intro b
  apply le_antisymm
  · rw [← Finset.card_range k]
    refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro i hi
    have v := (Finset.mem_filter.mp hi).2
    apply Finset.mem_range.mpr
    by_contra hn
    have le : d i ≤ e := by simpa only [b,if_neg hn] using v
    exact hn (lt_of_lt_of_le (index_lt_count mono le) h)
  · rw [← Finset.card_fin k]
    refine Finset.card_le_card_of_injOn (Fin.castLE hk) ?_ (Fin.castLE_injective hk).injOn
    intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      simp only [b,if_pos (show (Fin.castLE hk i).val < k from i.isLt)]
      exact min_le_right _ _⟩

/-- In degree r only the powers of degree r outside the first t
generators can contribute, provided all earlier powers are covered. -/
lemma upper (hc : c ≤ n) {d : Fin c → ℕ} (mono : Monotone d)
    (r t : ℕ) (old : ∀ i : Fin c, d i < r → i.val < t)
    (S : Set (MvPolynomial (Fin n) K)) (hom : ∀ p ∈ S, ∃ m, p.IsHomogeneous m)
    (vars : ∀ i : Fin c, i.val < t → X (Fin.castLE hc i) ^ d i ∈ Ideal.span S) :
    let P := Ideal.span (Set.range (fun i : Fin c =>
      (X (Fin.castLE hc i) : MvPolynomial (Fin n) K) ^ d i))
    Module.finrank K ↥(((Ideal.span S) + P).restrictScalars K ⊓
      homogeneousSubmodule (Fin n) K r) ≤
    Module.finrank K ↥((Ideal.span S).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K r) +
      ((Finset.univ.filter (fun i => d i ≤ r)).card - t) := by
  classical
  let L := Ideal.span S
  let A := L.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K r
  let T := Finset.univ.filter (fun i : Fin c => t ≤ i.val ∧ d i ≤ r)
  let g (i : Fin c) : MvPolynomial (Fin n) K := X (Fin.castLE hc i) ^ d i
  let B := Submodule.span K (↑(T.image g) : Set (MvPolynomial (Fin n) K))
  have hA : Module.Finite K A := slice_finite _ _
  have hB : Module.Finite K B := Module.Finite.span_of_finite _ (Finset.finite_toSet _)
  have b : Module.finrank K B ≤ (Finset.univ.filter (fun i => d i ≤ r)).card - t :=
    (finrank_span_finset_le_card (R := K) (T.image g)).trans
      (Finset.card_image_le.trans (count_remaining mono _ _))
  have sub : (Ideal.span (S ∪ Set.range g)).restrictScalars K ⊓
      homogeneousSubmodule (Fin n) K r ≤ A ⊔ B := by
    apply slice_le
    intro p hp
    rcases hp with h|⟨i,rfl⟩
    · obtain ⟨m,hm⟩ := hom p h
      refine ⟨m,hm,?_⟩
      intro u a he
      apply Submodule.mem_sup_left
      exact ⟨L.mul_mem_left _ (Ideal.subset_span h),(mem_homogeneousSubmodule _ _).mpr
        (he ▸ (isHomogeneous_monomial (d := u) a rfl).mul hm)⟩
    · have hg : (g i).IsHomogeneous (d i) := by
        simpa [g] using (isHomogeneous_X K (Fin.castLE hc i)).pow (d i)
      refine ⟨d i,hg,?_⟩
      intro u a he
      by_cases hi : i.val < t
      · have v : g i ∈ L := vars i hi
        apply Submodule.mem_sup_left
        exact ⟨L.mul_mem_left _ v,(mem_homogeneousSubmodule _ _).mpr
          (he ▸ (isHomogeneous_monomial (d := u) a rfl).mul hg)⟩
      · have hlt := mt (old i) hi
        have hu := (Finsupp.degree_eq_zero_iff u).mp (by omega)
        apply Submodule.mem_sup_right
        rw [hu,monomial_zero',C_mul']
        apply B.smul_mem
        apply Submodule.subset_span
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,le_of_not_gt hi,by omega⟩,rfl⟩
  rw [Ideal.span_union] at sub
  have dim := Submodule.finrank_sup_add_finrank_inf_eq A B
  exact (Submodule.finrank_mono sub).trans
    ((Nat.le_add_right _ _).trans (dim.le.trans (Nat.add_le_add_left b _)))

/-- Realize a linear automorphism of the first graded piece as a
substitution, with explicit control of all degrees. -/
lemma extend_one (E : ↥(homogeneousSubmodule (Fin n) K 1) ≃ₗ[K]
      ↥(homogeneousSubmodule (Fin n) K 1)) :
    ∃ F : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K,
      (∀ x : ↥(homogeneousSubmodule (Fin n) K 1), F x = E x) ∧
      (∀ p d, p.IsHomogeneous d → (F p).IsHomogeneous d) := by
  let D := homogeneousSubmodule (Fin n) K 1
  let g (i : Fin n) : MvPolynomial (Fin n) K :=
    E ⟨X i,(mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K i)⟩
  refine ⟨aeval g,?_,?_⟩
  · have h : ∀ p : MvPolynomial (Fin n) K, ∀ hp : p ∈ D,
        aeval g p = (E ⟨p,hp⟩ : MvPolynomial (Fin n) K) := by
      intro p hp
      have hs : p ∈ Submodule.span K (Set.range X) := by
        rwa [← homogeneousSubmodule_one_eq_span_X]
      revert hp
      induction hs using Submodule.span_induction with
      | mem p hm =>
        obtain ⟨i,rfl⟩ := hm
        exact fun _ => aeval_X g _
      | zero =>
        intro _
        exact (map_zero _).trans (congrArg D.subtype (map_zero E)).symm
      | add p q hp hq ih₁ ih₂ =>
        rw [← homogeneousSubmodule_one_eq_span_X] at hp hq
        intro _
        rw [map_add,ih₁ hp,ih₂ hq]
        exact (congrArg D.subtype (map_add E ⟨p,hp⟩ ⟨q,hq⟩)).symm
      | smul a p hp ih =>
        rw [← homogeneousSubmodule_one_eq_span_X] at hp
        intro _
        rw [map_smul,ih hp]
        exact (congrArg D.subtype (map_smul E a ⟨p,hp⟩)).symm
    exact fun x => h x x.property
  · intro p d hp
    have hg : ∀ i, (g i).IsHomogeneous 1 := fun i =>
      (mem_homogeneousSubmodule _ _).mp (E ⟨X i,
        (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K i)⟩).property
    simpa only [one_mul] using hp.aeval g hg

lemma equiv_one (E : ↥(homogeneousSubmodule (Fin n) K 1) ≃ₗ[K]
      ↥(homogeneousSubmodule (Fin n) K 1)) :
    ∃ F : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K,
      (∀ x : ↥(homogeneousSubmodule (Fin n) K 1), F x = E x) ∧
      (∀ p d, p.IsHomogeneous d → (F p).IsHomogeneous d) ∧
      (∀ p d, p.IsHomogeneous d → (F.symm p).IsHomogeneous d) := by
  obtain ⟨F,hF,dF⟩ := extend_one E
  obtain ⟨G,hG,dG⟩ := extend_one E.symm
  have inv : F.comp G = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    let x : ↥(homogeneousSubmodule (Fin n) K 1) :=
      ⟨X i,(mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K i)⟩
    change F (G x) = x
    rw [hG,hF,E.apply_symm_apply]
  have rev : G.comp F = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    let x : ↥(homogeneousSubmodule (Fin n) K 1) :=
      ⟨X i,(mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K i)⟩
    change G (F x) = x
    rw [hF,hG,E.symm_apply_apply]
  exact ⟨AlgEquiv.ofAlgHom F G inv rev,hF,dF,dG⟩

lemma align {U W : Submodule K (MvPolynomial (Fin n) K)}
    (hU : U ≤ homogeneousSubmodule (Fin n) K 1)
    (hW : W ≤ homogeneousSubmodule (Fin n) K 1)
    (eq : Module.finrank K U = Module.finrank K W) :
    ∃ F : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K,
      (F '' (U : Set (MvPolynomial (Fin n) K)) : Set (MvPolynomial (Fin n) K)) = W ∧
      (∀ p d, p.IsHomogeneous d → (F p).IsHomogeneous d) ∧
      (∀ p d, p.IsHomogeneous d → (F.symm p).IsHomogeneous d) := by
  let D := homogeneousSubmodule (Fin n) K 1
  have : Module.Finite K D := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let A := U.comap D.subtype
  let B := W.comap D.subtype
  have er : Module.finrank K A = Module.finrank K B :=
    (Submodule.comapSubtypeEquivOfLe hU).finrank_eq.trans
      (eq.trans (Submodule.comapSubtypeEquivOfLe hW).finrank_eq.symm)
  have fa : Module.Free K A := Module.Free.of_divisionRing K ↥A
  have fb : Module.Free K B := Module.Free.of_divisionRing K ↥B
  let e := LinearEquiv.ofFinrankEq (R := K) A B er
  obtain ⟨E,hE⟩ := Submodule.exists_linearEquiv_restrict_eq e
  obtain ⟨F,hF,dF,dG⟩ := equiv_one E
  refine ⟨F,?_,dF,dG⟩
  have he (x : A) : F x.val.val = (e x).val.val := by
    rw [hF,← hE]
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    let x : A := ⟨⟨p,hU hp⟩,hp⟩
    change F x.val.val ∈ W
    rw [he]
    exact (e x).property
  · intro p hp
    let y : B := ⟨⟨p,hW hp⟩,hp⟩
    refine ⟨(e.symm y).val.val,(e.symm y).property,?_⟩
    rw [he,e.apply_symm_apply]

/-- The ideal generated by t independent linear equations has the
same graded dimensions as the ideal of the first t variables. -/
lemma coordinates {U : Submodule K (MvPolynomial (Fin n) K)}
    (hU : U ≤ homogeneousSubmodule (Fin n) K 1) :
    let t := Module.finrank K U
    let L := Ideal.span ((X : Fin n → MvPolynomial (Fin n) K) '' {i | i.val < t})
    ∀ r, hilbertFunction L r = hilbertFunction (Ideal.span (U : Set (MvPolynomial (Fin n) K))) r := by
  let t := Module.finrank K U
  have df : Module.Finite K ↥(homogeneousSubmodule (Fin n) K 1) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  have ht : t ≤ n := by
    have h := Submodule.finrank_mono hU
    rwa [homogeneousSubmodule_one_eq_span_X,finrank_span_eq_card (linearIndependent_X _ _),
      Fintype.card_fin] at h
  let S := (X : Fin n → MvPolynomial (Fin n) K) '' {i | i.val < t}
  let W := Submodule.span K S
  have hW : W ≤ homogeneousSubmodule (Fin n) K 1 := by
    rw [homogeneousSubmodule_one_eq_span_X]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  have eq : Module.finrank K U = Module.finrank K W := by
    have hs : S = Set.range ((X : Fin n → MvPolynomial (Fin n) K) ∘ Fin.castLE ht) := by
      ext x
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i.val,hi⟩,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨Fin.castLE ht i,i.isLt,rfl⟩
    unfold W
    rw [hs,finrank_span_eq_card ((linearIndependent_X _ _).comp _ (Fin.castLE_injective ht)),
      Fintype.card_fin]
  obtain ⟨F,hF,dF,dG⟩ := align hU hW eq
  have hi : Ideal.map F.toRingHom (Ideal.span (U : Set (MvPolynomial (Fin n) K))) =
      Ideal.span S := by
    rw [Ideal.map_span]
    change Ideal.span (F '' (U : Set (MvPolynomial (Fin n) K))) = Ideal.span S
    rw [hF]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      have sub : W ≤ (Ideal.span S).restrictScalars K :=
        Submodule.span_le.mpr fun _ h => Ideal.subset_span h
      exact fun _ h => sub h
    · exact Ideal.span_mono Submodule.subset_span
  intro _ _ r
  have hf := graded_algEquiv_hilbertFunction F dF dG (Ideal.span
    (U : Set (MvPolynomial (Fin n) K))) r
  rw [hi] at hf
  exact hf

lemma initial_lex (t : ℕ) :
    IsLexIdeal (Ideal.span ((X : Fin n → MvPolynomial (Fin n) K) '' {i | i.val < t})) := by
  classical
  constructor
  · refine ⟨(fun i : Fin n => Finsupp.single i (1 : ℕ)) '' {i | i.val < t},?_⟩
    rw [Set.image_image]
    rfl
  · intro u v _ hlt hv
    rw [mem_ideal_span_X_image] at hv ⊢
    obtain ⟨i,hi,ne⟩ := hv v (by simp)
    obtain ⟨j,eq,gt⟩ := Finsupp.Lex.lt_iff.mp hlt
    change i.val < t at hi
    change v j < u j at gt
    intro w hw
    have hw' : w = u := by rw [support_monomial,if_neg one_ne_zero,Finset.mem_singleton] at hw; exact hw
    subst w
    by_cases h : i < j
    · exact ⟨i,hi,ne_of_eq_of_ne (eq i h).symm ne⟩
    · exact ⟨j,lt_of_le_of_lt (Fin.le_def.mp (le_of_not_gt h)) hi,by omega⟩

lemma initial_bound (hc : c ≤ n) {d : Fin c → ℕ} (mono : Monotone d) (pos : ∀ i, 2 ≤ d i)
    {e : ℕ} {U : Submodule K (MvPolynomial (Fin n) K)}
    (hU : U ≤ homogeneousSubmodule (Fin n) K 1)
    (old : (Finset.univ.filter (fun i => d i ≤ e)).card ≤ Module.finrank K U) :
    let B := Ideal.span (U : Set (MvPolynomial (Fin n) K))
    ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      hilbertFunction (L + purePowersIdeal hc d) e = hilbertFunction B e ∧
      hilbertFunction (L + purePowersIdeal hc d) (e+1) ≤ hilbertFunction B (e+1) +
        ((Finset.univ.filter (fun i => d i ≤ e+1)).card - Module.finrank K U) := by
  let t := Module.finrank K U
  let S := (X : Fin n → MvPolynomial (Fin n) K) '' {i | i.val < t}
  let L := Ideal.span S
  let P : Ideal (MvPolynomial (Fin n) K) := purePowersIdeal hc d
  intro B
  have cmp (r : ℕ) (hr : r ≤ e+1) :
      hilbertFunction (L+P) r ≤ hilbertFunction B r +
        ((Finset.univ.filter (fun i => d i ≤ r)).card - t) := by
    have eq : hilbertFunction L r = hilbertFunction B r := coordinates hU r
    rw [← eq]
    apply upper hc mono r t _ S
    · rintro _ ⟨i,_,rfl⟩
      exact ⟨1,isHomogeneous_X K _⟩
    · exact fun i hi => L.pow_mem_of_mem (Ideal.subset_span ⟨Fin.castLE hc i,hi,rfl⟩)
        _ (by have := pos i; omega)
    · intro i hi
      exact lt_of_lt_of_le (index_lt_count mono (show d i ≤ e by omega)) old
  refine ⟨L,initial_lex t,?_,cmp _ le_rfl⟩
  apply le_antisymm
  · have h := cmp e (Nat.le_succ _)
    rwa [Nat.sub_eq_zero_of_le old,add_zero] at h
  · have eq : hilbertFunction L e = hilbertFunction B e := coordinates hU e
    rw [← eq]
    exact slice_mono (show L ≤ L + P by rw [Submodule.add_eq_sup]; exact le_sup_left) _

/-- Unconditional solution for every degree-e slice cut out by linear
forms. This includes all V when e = 1. -/
theorem linear_case (hc : c ≤ n) {d : Fin c → ℕ} (mono : Monotone d) (pos : ∀ i, 2 ≤ d i)
    {f : Fin c → MvPolynomial (Fin n) K}
    (hom : ∀ i, (f i).IsHomogeneous (d i))
    (reg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) {e : ℕ} (he : 1 ≤ e)
    {V : Submodule K (MvPolynomial (Fin n) K)}
    (hv : V ≤ homogeneousSubmodule (Fin n) K e)
    (old : (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ V)
    (U : Submodule K (MvPolynomial (Fin n) K)) (hU : U ≤ homogeneousSubmodule (Fin n) K 1)
    (eq : (Ideal.span (U : Set (MvPolynomial (Fin n) K))).restrictScalars K ⊓
      homogeneousSubmodule (Fin n) K e = V) :
    let J := Ideal.span (f '' {i | d i = e+1} ∪ (V : Set (MvPolynomial (Fin n) K)))
    ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      hilbertFunction J e = hilbertFunction (L + purePowersIdeal hc d) e ∧
      hilbertFunction (L + purePowersIdeal hc d) (e+1) ≤ hilbertFunction J (e+1) := by
  intro J
  let S := (U : Set (MvPolynomial (Fin n) K))
  let B := Ideal.span S
  let A := B.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e+1)
  have df : Module.Finite K ↥(homogeneousSubmodule (Fin n) K 1) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  have fu : Module.Finite K U := Submodule.finiteDimensional_of_le hU
  have inJ : A ≤ J.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e+1) := by
    apply propagate (S := S)
    · exact fun p hp => ⟨1,(mem_homogeneousSubmodule _ _).mp (hU hp),he⟩
    · rw [eq]
      exact fun p hp => Ideal.subset_span (Or.inr hp)
  obtain ⟨le,lb⟩ := lower pos hom reg old U
    (fun u hu => constant_zero ((mem_homogeneousSubmodule _ _).mp (hU hu)) (by decide))
    (eq ▸ inf_le_left) A inf_le_left J inJ
    (fun i hi => Ideal.subset_span (Or.inl ⟨i,hi,rfl⟩))
  obtain ⟨L,lex,lo,hi⟩ := initial_bound hc mono pos hU le
  refine ⟨L,lex,?_,hi.trans lb⟩
  rw [lo]
  have h := first_slice hv (f '' {i | d i = e+1}) (by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨d i,by rw [show d i = e+1 from hi]; omega,hom i⟩)
  unfold hilbertFunction
  rw [eq]
  exact congrArg (fun W : Submodule K (MvPolynomial (Fin n) K) => Module.finrank K W) h

lemma principal_rank {p : MvPolynomial (Fin n) K} {m r : ℕ}
    (hom : p.IsHomogeneous m) (ne : p ≠ 0) (le : m ≤ r) :
    hilbertFunction (Ideal.span {p}) r =
      Module.finrank K ↥(homogeneousSubmodule (Fin n) K (r-m)) := by
  let g := LinearMap.mulRight K p
  let W := homogeneousSubmodule (Fin n) K (r-m)
  have inj : Function.Injective g := fun _ _ h => mul_right_cancel₀ ne h
  have eq : (Ideal.span {p}).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K r =
      W.map g := by
    apply le_antisymm
    · apply slice_le
      rintro _ rfl
      refine ⟨m,hom,?_⟩
      intro u a hu
      refine Submodule.mem_map.mpr ⟨monomial u a,?_,rfl⟩
      exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ (by omega))
    · intro y hy
      obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨(Ideal.span {p}).mul_mem_left _ (Ideal.subset_span rfl),
        (mem_homogeneousSubmodule _ _).mpr (by
          simpa only [g,LinearMap.mulRight_apply,Nat.sub_add_cancel le] using ((mem_homogeneousSubmodule _ _).mp hq).mul hom)⟩
  unfold hilbertFunction
  rw [eq]
  exact (Submodule.equivMapOfInjective g inj W).finrank_eq.symm

lemma many_monomials (K : Type) [Field K] {m : ℕ} (hm : 0 < m) (n : ℕ) :
    n ≤ Module.finrank K ↥(homogeneousSubmodule (Fin n) K m) := by
  let g (i : Fin n) := monomial (Finsupp.single i m) (1 : K)
  have li : LinearIndependent K g := (basisMonomials (Fin n) K).linearIndependent.comp
    _ (Finsupp.single_left_injective hm.ne')
  have : Module.Finite K ↥(homogeneousSubmodule (Fin n) K m) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  have le : Submodule.span K (Set.range g) ≤ homogeneousSubmodule (Fin n) K m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ (Finsupp.degree_single _ _))
  simpa only [finrank_span_eq_card li,Fintype.card_fin] using Submodule.finrank_mono le

lemma power_lex [NeZero n] (e : ℕ) :
    IsLexIdeal (Ideal.span {(X (0 : Fin n) : MvPolynomial (Fin n) K) ^ e}) := by
  refine ⟨⟨{Finsupp.single (0 : Fin n) e},?_⟩,?_⟩
  · rw [Set.image_singleton,X_pow_eq_monomial]
  · intro u v _ lt h
    rw [Ideal.mem_span_singleton,X_pow_eq_monomial,monomial_one_dvd_monomial_one,
      Finsupp.single_le_iff] at h ⊢
    obtain ⟨i,hi,gt⟩ := Finsupp.Lex.lt_iff.mp lt
    rcases (Fin.zero_le i).eq_or_lt with eq|lt
    · subst i
      exact h.trans (le_of_lt gt)
    · exact h.trans (hi 0 lt).le

lemma form_ne {d : Fin c → ℕ} (pos : ∀ i, 2 ≤ d i)
    {f : Fin c → MvPolynomial (Fin n) K} (hom : ∀ i, (f i).IsHomogeneous (d i))
    (reg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) (i : Fin c) : f i ≠ 0 := by
  intro h
  let M := RingHom.ker (constantCoeff : MvPolynomial (Fin n) K →+* K)
  have a := excess_rank f reg {i} ∅ (⊥ : Submodule K (MvPolynomial (Fin n) K)) ⊥ le_rfl
    bot_le (by
      intro P _ _ j hj
      obtain rfl := Finset.mem_singleton.mp hj
      exact Or.inl (h.symm ▸ P.zero_mem))
    M (RingHom.ker_ne_top _) (by simp) bot_le (fun j =>
      constant_zero (hom j) (by have := pos j; omega))
  simp at a

lemma no_earlier {d : Fin c → ℕ} (hn : 2 ≤ n) (pos : ∀ i, 2 ≤ d i)
    {f : Fin c → MvPolynomial (Fin n) K} (hom : ∀ i, (f i).IsHomogeneous (d i))
    (reg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) {e : ℕ}
    {V : Submodule K (MvPolynomial (Fin n) K)} [Module.Finite K V]
    (rank : Module.finrank K V = 1)
    (old : (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ V)
    (i : Fin c) : e ≤ d i := by
  by_contra! h
  have sub : Ideal.span {f i} ≤ Ideal.span (Set.range f) :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self i))
  have le : hilbertFunction (Ideal.span {f i}) e ≤ Module.finrank K V :=
    (slice_mono sub _).trans (Submodule.finrank_mono old)
  rw [rank,principal_rank (hom i) (form_ne pos hom reg i) h.le] at le
  have hh := (many_monomials K (Nat.sub_pos_of_lt h) n).trans le
  omega

/-- A one-dimensional space is principal. Its shadow has the same
dimension as that of the first pure monomial, in every degree.
The codimension estimate controls all the remaining jumping powers. -/
theorem principal_case (hc : c ≤ n) (hn : 2 ≤ n)
    {d : Fin c → ℕ} (mono : Monotone d) (pos : ∀ i, 2 ≤ d i)
    {f : Fin c → MvPolynomial (Fin n) K}
    (hom : ∀ i, (f i).IsHomogeneous (d i))
    (reg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) {e : ℕ} (he : 1 ≤ e)
    {V : Submodule K (MvPolynomial (Fin n) K)}
    (hv : V ≤ homogeneousSubmodule (Fin n) K e)
    (old : (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ V)
    (rank : Module.finrank K V = 1) :
    let J := Ideal.span (f '' {i | d i = e+1} ∪ (V : Set (MvPolynomial (Fin n) K)))
    ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      hilbertFunction J e = hilbertFunction (L + purePowersIdeal hc d) e ∧
      hilbertFunction (L + purePowersIdeal hc d) (e+1) ≤ hilbertFunction J (e+1) := by
  intro J
  have : NeZero n := ⟨by omega⟩
  have df : Module.Finite K ↥(homogeneousSubmodule (Fin n) K e) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  have fin : Module.Finite K V := Submodule.finiteDimensional_of_le hv
  let B := Ideal.span (V : Set (MvPolynomial (Fin n) K))
  let A := B.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K (e+1)
  have bj : B ≤ J := Ideal.span_mono Set.subset_union_right
  obtain ⟨le,lb⟩ := lower pos hom reg old V
    (fun u hu => constant_zero ((mem_homogeneousSubmodule _ _).mp (hv hu)) he)
    (fun _ h => Ideal.subset_span h) A inf_le_left J (fun _ h => ⟨bj h.1,h.2⟩)
    (fun i hi => Ideal.subset_span (Or.inl ⟨i,hi,rfl⟩))
  rw [rank] at le lb
  obtain ⟨p,hp,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show V ≠ ⊥ by
    intro h
    rw [h,finrank_bot] at rank
    omega)
  have sp : Submodule.span K {p} = V := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp)) ((finrank_span_singleton np).trans rank.symm)
  have eqB : B = Ideal.span {p} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      have inc : V ≤ (Ideal.span {p}).restrictScalars K := by
        rw [← sp]
        exact Submodule.span_le.mpr fun _ h => Ideal.subset_span h
      exact fun _ h => inc h
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr hp)
  let x := (X (0 : Fin n) : MvPolynomial (Fin n) K) ^ e
  let L := Ideal.span {x}
  let P : Ideal (MvPolynomial (Fin n) K) := purePowersIdeal hc d
  have hx : x.IsHomogeneous e := by simpa only [one_mul] using (isHomogeneous_X K (0 : Fin n)).pow e
  have eq (r : ℕ) (hr : e ≤ r) : hilbertFunction L r = hilbertFunction B r := by
    rw [eqB,principal_rank ((mem_homogeneousSubmodule _ _).mp (hv hp)) np hr]
    exact principal_rank hx (pow_ne_zero _ (X_ne_zero _)) hr
  have up (r : ℕ) (hr : r ≤ e+1) : hilbertFunction (L+P) r ≤ hilbertFunction L r +
      ((Finset.univ.filter (fun i => d i ≤ r)).card - 1) := by
    apply upper hc mono r 1 _ {x}
    · rintro _ rfl
      exact ⟨e,hx⟩
    · intro i hi
      have hz : Fin.castLE hc i = 0 := Fin.ext (show i.val = 0 by omega)
      rw [hz,Ideal.mem_span_singleton]
      exact pow_dvd_pow _ (no_earlier hn pos hom reg rank old i)
    · exact fun i hi => lt_of_lt_of_le
        (index_lt_count mono (show d i ≤ e by omega)) le
  refine ⟨L,power_lex e,?_,?_⟩
  · have same : hilbertFunction J e = hilbertFunction L e := by
      rw [eq _ le_rfl]
      have h := first_slice hv (f '' {i | d i = e+1}) (by
        rintro _ ⟨i,hi,rfl⟩
        exact ⟨d i,by rw [show d i = e+1 from hi]; omega,hom i⟩)
      exact congrArg (fun W : Submodule K (MvPolynomial (Fin n) K) => Module.finrank K W)
        (h.trans (linear_slice hv).symm)
    rw [same]
    apply le_antisymm
    · exact slice_mono (show L ≤ L + P by rw [Submodule.add_eq_sup]; exact le_sup_left) _
    · have h := up e (Nat.le_succ _)
      rwa [Nat.sub_eq_zero_of_le le,add_zero] at h
  · have h := up (e+1) le_rfl
    rw [eq _ (Nat.le_succ e)] at h
    exact h.trans lb

/-- Add just the omitted powers. At the successor degree their cost
is bounded by the number of remaining jump indices. -/
lemma top_up (hc : c ≤ n) {d : Fin c → ℕ} (mono : Monotone d) (e : ℕ)
    {L : Ideal (MvPolynomial (Fin n) K)} (hL : IsLexIdeal L) :
    let Q := Ideal.span ((fun i : Fin c => (X (Fin.castLE hc i) :
        MvPolynomial (Fin n) K) ^ d i) '' {i | d i ≤ e})
    hilbertFunction (L + purePowersIdeal hc d) e = hilbertFunction (L + Q) e ∧
    hilbertFunction (L + purePowersIdeal hc d) (e+1) ≤ hilbertFunction (L + Q) (e+1) +
      ((Finset.univ.filter (fun i => d i ≤ e+1)).card -
       (Finset.univ.filter (fun i => d i ≤ e)).card) := by
  intro Q
  let g (i : Fin c) : MvPolynomial (Fin n) K := X (Fin.castLE hc i) ^ d i
  let P : Ideal (MvPolynomial (Fin n) K) := purePowersIdeal hc d
  have sub : Q ≤ P := Ideal.span_mono (Set.image_subset_range _ _)
  obtain ⟨T,hT⟩ := hL.1
  let S := ((fun u => monomial u (1 : K)) '' T) ∪ (g '' {i | d i ≤ e})
  have eq : Ideal.span S = L + Q := by
    rw [hT,Submodule.add_eq_sup,← Ideal.span_union]
  have eq' : Ideal.span S + P = L + P := by
    rw [eq,add_assoc,Submodule.add_eq_sup Q,sup_eq_right.mpr sub]
  have up (r : ℕ) (hr : r ≤ e+1) :
      hilbertFunction (L+P) r ≤ hilbertFunction (L+Q) r +
        ((Finset.univ.filter (fun i => d i ≤ r)).card -
         (Finset.univ.filter (fun i => d i ≤ e)).card) := by
    rw [← eq',← eq]
    apply upper hc mono r _ _ S
    · rintro _ (⟨u,_,rfl⟩|⟨i,_,rfl⟩)
      · exact ⟨u.degree,isHomogeneous_monomial _ rfl⟩
      · exact ⟨_,(isHomogeneous_X K _).pow _⟩
    · exact fun i hi => Ideal.subset_span (Or.inr ⟨i,(count_iff mono i).mpr hi,rfl⟩)
    · exact fun i hi => index_lt_count mono (by omega)
  refine ⟨le_antisymm ?_ ?_,up _ le_rfl⟩
  · simpa using up e (Nat.le_succ _)
  · exact slice_mono (show L + Q ≤ L + P by
      rw [Submodule.add_eq_sup,Submodule.add_eq_sup]
      exact sup_le_sup_left sub _) _

/-- Count the monomial basis of one degree using its support. -/
lemma count_monomials (I : Ideal (MvPolynomial (Fin n) K)) (S : Set (Fin n →₀ ℕ))
    (mem : ∀ p : MvPolynomial (Fin n) K, p ∈ I ↔ ∀ u ∈ p.support, u ∈ S) (r : ℕ) :
    hilbertFunction I r = {u : Fin n →₀ ℕ | u.degree = r ∧ u ∈ S}.ncard := by
  classical
  let T := {u : Fin n →₀ ℕ | u.degree = r ∧ u ∈ S}
  have fin : T.Finite := (Finsupp.finite_of_degree_eq r).subset (fun _ h => h.1)
  let _ := fin.fintype
  let g (u : T) := monomial u.val (1 : K)
  have li : LinearIndependent K g :=
    (basisMonomials (Fin n) K).linearIndependent.comp (fun u : T => u.val) Subtype.val_injective
  have eq : I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K r =
      Submodule.span K (Set.range g) := by
    apply le_antisymm
    · intro p hp
      have hom := (mem_homogeneousSubmodule _ _).mp hp.2
      rw [p.as_sum]
      apply Submodule.sum_mem
      intro u hu
      have deg : u.degree = r := by
        by_contra h
        exact (mem_support_iff.mp hu) (hom.coeff_eq_zero h)
      let x : T := ⟨u,deg,(mem p).mp hp.1 u hu⟩
      have hm : g x ∈ Submodule.span K (Set.range g) :=
        Submodule.subset_span (Set.mem_range_self x)
      simpa only [g,x,smul_monomial,smul_eq_mul,mul_one] using
        (Submodule.span K (Set.range g)).smul_mem (coeff u p) hm
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      refine ⟨(mem _).mpr ?_,(mem_homogeneousSubmodule _ _).mpr
        (isHomogeneous_monomial _ u.property.1)⟩
      intro v hv
      change v ∈ (monomial u.val (1 : K)).support at hv
      rw [support_monomial,if_neg one_ne_zero,Finset.mem_singleton] at hv
      exact hv ▸ u.property.2
  unfold hilbertFunction
  rw [eq,finrank_span_eq_card li]
  exact (Nat.card_eq_fintype_card (α := T)).symm.trans (Nat.card_coe_set_eq T)

lemma with_powers (hc : c ≤ n) (d : Fin c → ℕ)
    {L : Ideal (MvPolynomial (Fin n) K)} (hl : IsLexIdeal L) (r : ℕ) :
    hilbertFunction (L + purePowersIdeal hc d) r =
      {u : Fin n →₀ ℕ | u.degree = r ∧ (monomial u (1 : K) ∈ L ∨
        ∃ i : Fin c, d i ≤ u (Fin.castLE hc i))}.ncard := by
  let S := {u : Fin n →₀ ℕ | monomial u (1 : K) ∈ L ∨ ∃ i : Fin c, d i ≤ u (Fin.castLE hc i)}
  let g (u : Fin n →₀ ℕ) := monomial u (1 : K)
  let P : Ideal (MvPolynomial (Fin n) K) := purePowersIdeal hc d
  have closed : ∀ u ∈ S, ∀ i, u + Finsupp.single i 1 ∈ S := by
    intro u hu i
    rcases hu with h|⟨j,h⟩
    · left
      simpa only [monomial_add_single,pow_one] using L.mul_mem_right (X i) h
    · exact Or.inr ⟨j,by rw [Finsupp.add_apply]; exact h.trans (Nat.le_add_right _ _)⟩
  have eq : L + P = Ideal.span (g '' S) := by
    rw [Submodule.add_eq_sup]
    apply le_antisymm
    · apply sup_le
      · obtain ⟨T,ht⟩ := hl.1
        conv_lhs => rw [ht]
        apply Ideal.span_mono
        apply Set.image_mono
        intro u hu
        left
        rw [ht]
        exact Ideal.subset_span ⟨u,hu,rfl⟩
      · apply Ideal.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change X (Fin.castLE hc i) ^ d i ∈ Ideal.span (g '' S)
        rw [X_pow_eq_monomial]
        exact Ideal.subset_span ⟨Finsupp.single (Fin.castLE hc i) (d i),
          Or.inr ⟨i,by rw [Finsupp.single_eq_same]⟩,rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨u,h,rfl⟩
      rcases h with h|⟨i,hi⟩
      · exact (le_sup_left : L ≤ L ⊔ P) h
      · apply (le_sup_right : P ≤ L ⊔ P)
        let v := Finsupp.single (Fin.castLE hc i) (d i)
        have le : v ≤ u := Finsupp.single_le_iff.mpr hi
        have p : (X (Fin.castLE hc i) : MvPolynomial (Fin n) K) ^ d i ∈ P :=
          Ideal.subset_span (Set.mem_range_self i)
        have hm := P.mul_mem_left (monomial (u-v) (1 : K)) p
        rw [← monomial_add_single,tsub_add_cancel_of_le le] at hm
        exact hm
  apply count_monomials _ S
  intro p
  change p ∈ L + P ↔ _
  rw [eq]
  exact mem_monomialIdeal_iff_support closed p

/-- At degree e shortening one power adds precisely its own pure
monomial to the covered set, unless it was covered already. -/
lemma changed_degree (hc : c ≤ n) (d : Fin c → ℕ) (e : ℕ) (t : Fin c)
    (dt : d t = e+1) (S : Set (Fin n →₀ ℕ)) :
    let b := fun i => if i = t then e else d i
    {u : Fin n →₀ ℕ | u.degree = e ∧ (u ∈ S ∨ ∃ i, b i ≤ u (Fin.castLE hc i))} =
      insert (Finsupp.single (Fin.castLE hc t) e)
      {u : Fin n →₀ ℕ | u.degree = e ∧ (u ∈ S ∨ ∃ i, d i ≤ u (Fin.castLE hc i))} := by
  intro b
  let p := Finsupp.single (Fin.castLE hc t) e
  have bd (i : Fin c) : b i ≤ d i := by
    by_cases h : i = t
    · subst i
      simp [b,dt]
    · simp [b,h]
  ext u
  constructor
  · rintro ⟨hu,h|⟨i,h⟩⟩
    · exact Or.inr ⟨hu,Or.inl h⟩
    by_cases eq : i = t
    · subst i
      have le : p ≤ u := Finsupp.single_le_iff.mpr (by simpa only [b,if_pos rfl] using h)
      have diff := congrArg Finsupp.degree (tsub_add_cancel_of_le le)
      have hp : p.degree = e := Finsupp.degree_single _ _
      rw [map_add,hp,hu] at diff
      have hz : u-p = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
      exact Or.inl (le_antisymm (tsub_eq_zero_iff_le.mp hz) le)
    · exact Or.inr ⟨hu,Or.inr ⟨i,by simpa [b,eq] using h⟩⟩
  · rintro (rfl|⟨hu,h|⟨i,h⟩⟩)
    · exact ⟨by rw [Finsupp.degree_single],Or.inr ⟨t,by simp [b]⟩⟩
    · exact ⟨hu,Or.inl h⟩
    · exact ⟨hu,Or.inr ⟨i,(bd i).trans h⟩⟩

lemma lex_add {v u : Fin n →₀ ℕ} (h : toLex v ≤ toLex u) (i : Fin n) :
    toLex (v + Finsupp.single i 1) ≤ toLex (u + Finsupp.single i 1) := by
  rw [toLex_add,toLex_add]
  exact add_le_add_left h _

/-- Select the lexicographically largest uncovered monomial. Cutting
the lex segment there increases the covered cardinality by precisely one. -/
lemma boundary (hc : c ≤ n) (d : Fin c → ℕ) (e : ℕ) (S : Set (Fin n →₀ ℕ))
    (lex : ∀ u ∈ S, ∀ v : Fin n →₀ ℕ, v.degree = u.degree → toLex u < toLex v → v ∈ S)
    (p : Fin n →₀ ℕ) (deg : p.degree = e) :
    let C := {u : Fin n →₀ ℕ | u.degree = e ∧ (u ∈ S ∨ ∃ i, d i ≤ u (Fin.castLE hc i))}
    p ∉ C → ∃ v : Fin n →₀ ℕ, v.degree = e ∧ toLex p ≤ toLex v ∧
      (∀ i, v (Fin.castLE hc i) < d i) ∧
      (∀ u : Fin n →₀ ℕ, u.degree = e → toLex v < toLex u → u ∈ C) ∧
      {u : Fin n →₀ ℕ | u.degree = e ∧ (toLex v ≤ toLex u ∨ ∃ i, d i ≤ u (Fin.castLE hc i))}.ncard =
        (insert p C).ncard := by
  classical
  intro C hp
  let D := {u : Fin n →₀ ℕ | u.degree = e ∧ u ∉ C}
  have fin : D.Finite := (Finsupp.finite_of_degree_eq e).subset (fun _ h => h.1)
  have ne : fin.toFinset.Nonempty := ⟨p,fin.mem_toFinset.mpr ⟨deg,hp⟩⟩
  obtain ⟨v,hv,mx⟩ := Finset.exists_max_image fin.toFinset toLex ne
  obtain ⟨dv,nv⟩ := fin.mem_toFinset.mp hv
  have above (u : Fin n →₀ ℕ) (hu : u.degree = e) (gt : toLex v < toLex u) : u ∈ C := by
    by_contra h
    exact gt.not_ge (mx u (fin.mem_toFinset.mpr ⟨hu,h⟩))
  refine ⟨v,dv,mx p (fin.mem_toFinset.mpr ⟨deg,hp⟩),?_,above,?_⟩
  · exact fun i => lt_of_not_ge (fun h => nv ⟨dv,Or.inr ⟨i,h⟩⟩)
  · have eq : {u : Fin n →₀ ℕ | u.degree = e ∧ (toLex v ≤ toLex u ∨
        ∃ i, d i ≤ u (Fin.castLE hc i))} = insert v C := by
      ext u
      constructor
      · rintro ⟨hu,h|h⟩
        · rcases h.eq_or_lt with h|h
          · exact Or.inl (toLex.injective h.symm)
          · exact Or.inr (above u hu h)
        · exact Or.inr ⟨hu,Or.inr h⟩
      · rintro (rfl|⟨hu,h|h⟩)
        · exact ⟨dv,Or.inl le_rfl⟩
        · exact ⟨hu,Or.inl (le_of_not_gt fun gt => nv
            ⟨dv,Or.inl (lex u h v (dv.trans hu.symm) gt)⟩)⟩
        · exact ⟨hu,Or.inr h⟩
    have cf : C.Finite := (Finsupp.finite_of_degree_eq e).subset fun _ h => h.1
    rw [eq,Set.ncard_insert_of_notMem nv cf,Set.ncard_insert_of_notMem hp cf]

/-- Degree-one lex lifting. The first-difference argument is adapted
from the parent reduction in PR 290042, whose divisor lemma is private.
It suffices to start with the strict comparison between the two degrees. -/
lemma peel {v w : Fin n →₀ ℕ} (hd : w.degree = v.degree+1) (lt : toLex v < toLex w) :
    ∃ (u : Fin n →₀ ℕ) (i : Fin n), toLex v ≤ toLex u ∧ w = u + Finsupp.single i 1 := by
  obtain ⟨j,prev,inc⟩ := Finsupp.Lex.lt_iff.mp lt
  change ∀ i < j, v i = w i at prev
  change v j < w j at inc
  obtain ⟨k,hk,top⟩ := Finset.exists_max_image w.support id
    ⟨j,Finsupp.mem_support_iff.mpr (by omega)⟩
  have jk : j ≤ k := top j (Finsupp.mem_support_iff.mpr (by omega))
  let u := w - Finsupp.single k 1
  have eq : u + Finsupp.single k 1 = w :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp hk)))
  refine ⟨u,k,?_,eq.symm⟩
  have before (i : Fin n) (h : i < j) : v i = u i := by
    rw [prev i h,← eq,Finsupp.add_apply,Finsupp.single_eq_of_ne (h.trans_le jk).ne,add_zero]
  by_cases grow : v j < u j
  · exact (Finsupp.Lex.lt_iff.mpr ⟨j,before,grow⟩).le
  have same : j = k := by
    by_contra h
    rw [← eq,Finsupp.add_apply,Finsupp.single_eq_of_ne h,add_zero] at inc
    exact grow inc
  have sub : u ≤ v := by
    intro i
    rcases lt_trichotomy i j with hi|rfl|hi
    · exact (before _ hi).ge
    · exact le_of_not_gt grow
    · have hz : w i = 0 := by
        by_contra h
        exact hi.not_ge ((show i ≤ k from top i (Finsupp.mem_support_iff.mpr h)).trans same.ge)
      exact (tsub_le_self.trans (hz.le.trans (Nat.zero_le _)))
  have du := congrArg Finsupp.degree eq
  have diff := congrArg Finsupp.degree (tsub_add_cancel_of_le sub)
  rw [map_add,Finsupp.degree_single,hd] at du
  rw [map_add] at diff
  have hz : v-u = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  exact (congrArg toLex (le_antisymm (tsub_eq_zero_iff_le.mp hz) sub)).le

lemma count_fresh (B : Set (Fin n →₀ ℕ)) (fin : B.Finite) (v : Fin n →₀ ℕ) :
    (B ∪ Set.range (fun i => v + Finsupp.single i 1)).ncard =
      B.ncard + {i : Fin n | v + Finsupp.single i 1 ∉ B}.ncard := by
  let g (i : Fin n) := v + Finsupp.single i 1
  let A := {i : Fin n | g i ∉ B}
  have inj : Function.Injective g := fun i j h =>
    Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) (add_left_cancel h)
  have dis : Disjoint B (g '' A) := by
    apply Set.disjoint_left.mpr
    rintro _ hb ⟨i,hi,rfl⟩
    exact hi hb
  have eq : B ∪ Set.range g = B ∪ g '' A := by
    refine Set.Subset.antisymm ?_ (Set.union_subset_union_right B (Set.image_subset_range _ _))
    rintro x (h|⟨i,rfl⟩)
    · exact Or.inl h
    by_cases h : g i ∈ B
    · exact Or.inl h
    · exact Or.inr ⟨i,h,rfl⟩
  change (B ∪ Set.range g).ncard = _
  rw [eq,Set.ncard_union_eq dis fin ((Set.toFinite A).image g),Set.ncard_image_of_injective _ inj]

lemma numerical (test : H2) :
  ∀ {n c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
    ∀ (e : ℕ), 2 ≤ e → ∀ t : Fin c, d t = e+1 → (∀ i < t, d i ≤ e) →
      ∀ v : Fin n →₀ ℕ, v.degree = e →
      toLex (Finsupp.single (Fin.castLE hc t) e) ≤ toLex v →
      (∀ i, v (Fin.castLE hc i) < d i) →
      let b := fun i => if i = t then e else d i
      let outside := fun (a : Fin c → ℕ) (w : Fin n →₀ ℕ) =>
        ∃ i : Fin c, a i ≤ w (Fin.castLE hc i)
      {w : Fin n →₀ ℕ | w.degree = e+1 ∧ (outside d w ∨
        ∃ i : Fin n, toLex (v + Finsupp.single i 1) ≤ toLex w)}.ncard ≤
      {w : Fin n →₀ ℕ | w.degree = e+1 ∧ (outside b w ∨
        ∃ (u : Fin n →₀ ℕ) (i : Fin n), toLex v < toLex u ∧ w = u + Finsupp.single i 1)}.ncard := by
  intro n c hc d mono pos e he t dt prev v dv le std b out
  let p := Finsupp.single (Fin.castLE hc t) e
  let base := {w : Fin n →₀ ℕ | w.degree = e+1 ∧
        ((∃ j : Fin c, d j ≤ w (Fin.castLE hc j)) ∨
          ∃ (u : Fin n →₀ ℕ) (j : Fin n), toLex v < toLex u ∧ w = u + Finsupp.single j 1)}
  have fin : base.Finite := (Finsupp.finite_of_degree_eq _).subset fun _ h => h.1
  let extn (u : Fin n →₀ ℕ) := base ∪ Set.range (fun i => u + Finsupp.single i 1)
  have cmp : (extn v).ncard ≤ (extn p).ncard := by
    rcases le.eq_or_lt with eq|lt
    · exact le_of_eq (congrArg (fun x => (extn x).ncard) (toLex.injective eq.symm))
    · unfold extn
      rw [count_fresh _ fin,count_fresh _ fin]
      exact Nat.add_le_add_left (test hc d mono pos e he t dt prev v dv lt std) _
  refine le_trans ?_ (cmp.trans ?_)
  · apply Set.ncard_le_ncard
    · rintro w ⟨hw,h|⟨i,h⟩⟩
      · exact Or.inl ⟨hw,Or.inl h⟩
      have lt : toLex v < toLex w := lt_of_lt_of_le (Finsupp.Lex.lt_iff.mpr
        ⟨i,fun j hj => by simp [hj.ne'],by simp⟩) h
      obtain ⟨u,k,vu,eq⟩ := peel (hw.trans (congrArg (· + 1) dv.symm)) lt
      rcases vu.eq_or_lt with same|gt
      · have uv := toLex.injective same
        subst u
        exact Or.inr ⟨k,eq.symm⟩
      · exact Or.inl ⟨hw,Or.inr ⟨u,k,gt,eq⟩⟩
    · exact fin.union (Set.finite_range _)
  · apply Set.ncard_le_ncard
    · rintro w (⟨hw,⟨i,hi⟩|h⟩|⟨i,rfl⟩)
      · have h : b i ≤ d i := by
          by_cases it : i = t
          · subst i
            simp [b,dt]
          · simp [b,it]
        exact ⟨hw,Or.inl ⟨i,h.trans hi⟩⟩
      · exact ⟨hw,Or.inr h⟩
      · refine ⟨by simp [p],Or.inl ⟨t,?_⟩⟩
        simp [b,p]
    · exact (Finsupp.finite_of_degree_eq _).subset fun _ h => h.1

/-- Turn the single numerical shadow comparison into compression of
two consecutive segments. If the pure power is already covered then
the old segments work unchanged. Otherwise use the first uncovered
monomial and the smallest upper segment containing its multiples. -/
lemma compress (num : H2) :
  ∀ {n c : ℕ} (hc : c ≤ n) (d : Fin c → ℕ), Monotone d → (∀ i, 2 ≤ d i) →
    ∀ (e : ℕ), 2 ≤ e → ∀ t : Fin c, d t = e+1 → (∀ i < t, d i ≤ e) →
      let valid := fun S : Set (Fin n →₀ ℕ) =>
        (∀ u ∈ S, u.degree = e ∨ u.degree = e+1) ∧
        (∀ u ∈ S, ∀ v : Fin n →₀ ℕ, v.degree = u.degree → toLex u < toLex v → v ∈ S) ∧
        (∀ u ∈ S, u.degree = e → ∀ i, u + Finsupp.single i 1 ∈ S)
      let count := fun (a : Fin c → ℕ) (S : Set (Fin n →₀ ℕ)) (r : ℕ) =>
        {u : Fin n →₀ ℕ | u.degree = r ∧ (u ∈ S ∨
          ∃ i : Fin c, a i ≤ u (Fin.castLE hc i))}.ncard
      let b := fun i => if i = t then e else d i
      ∀ S, valid S → ∃ T, valid T ∧ count d T e = count b S e ∧
        count d T (e+1) ≤ count b S (e+1) := by
  classical
  intro n c hc d mono pos e he t dt prev valid count b S hs
  let C := {u : Fin n →₀ ℕ | u.degree = e ∧ (u ∈ S ∨ ∃ i, d i ≤ u (Fin.castLE hc i))}
  let p := Finsupp.single (Fin.castLE hc t) e
  have base : count b S e = (insert p C).ncard :=
    congrArg Set.ncard (changed_degree hc d e t dt S)
  have bd (i : Fin c) : b i ≤ d i := by
    by_cases h : i = t
    · subst i
      simp [b,dt]
    · simp [b,h]
  by_cases hp : p ∈ C
  · refine ⟨S,hs,?_,?_⟩
    · rw [base,Set.insert_eq_of_mem hp]
    · apply Set.ncard_le_ncard
      · exact fun u h => ⟨h.1,h.2.imp id (fun ⟨i,hi⟩ => ⟨i,(bd i).trans hi⟩)⟩
      · exact (Finsupp.finite_of_degree_eq _).subset (fun _ h => h.1)
  obtain ⟨v,dv,pv,inside,above,eq⟩ :=
    boundary hc d e S hs.2.1 p (Finsupp.degree_single _ _) hp
  let T := {u : Fin n →₀ ℕ | (u.degree = e ∧ toLex v ≤ toLex u) ∨
    (u.degree = e+1 ∧ ∃ i, toLex (v + Finsupp.single i 1) ≤ toLex u)}
  refine ⟨T,?_,?_,?_⟩
  · refine ⟨fun _ h => h.imp And.left And.left,?_,?_⟩
    · rintro u (⟨du,le⟩|⟨du,i,le⟩) w dw gt
      · exact Or.inl ⟨dw.trans du,le.trans gt.le⟩
      · exact Or.inr ⟨dw.trans du,i,le.trans gt.le⟩
    · rintro u (⟨_,le⟩|⟨du,_⟩) hu i
      · exact Or.inr ⟨by rw [map_add,hu,Finsupp.degree_single],i,lex_add le i⟩
      · omega
  · rw [base,← eq]
    apply congrArg Set.ncard
    ext u
    simp only [T,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu,(⟨_,le⟩|⟨du,_⟩)|h⟩
      · exact ⟨hu,Or.inl le⟩
      · omega
      · exact ⟨hu,Or.inr h⟩
    · exact fun h => ⟨h.1,h.2.imp (fun le => Or.inl ⟨h.1,le⟩) id⟩
  · have cmp := numerical num hc d mono pos e he t dt prev v dv pv inside
    refine le_trans ?_ (cmp.trans ?_)
    · apply Set.ncard_le_ncard
      · rintro w ⟨hw,(⟨du,_⟩|⟨_,le⟩)|h⟩
        · omega
        · exact ⟨hw,Or.inr le⟩
        · exact ⟨hw,Or.inl h⟩
      · exact (Finsupp.finite_of_degree_eq _).subset (fun _ h => h.1)
    · apply Set.ncard_le_ncard
      · rintro w ⟨hw,h|⟨u,i,gt,rfl⟩⟩
        · exact ⟨hw,Or.inr h⟩
        · have du : u.degree = e := by
            rw [map_add,Finsupp.degree_single] at hw
            omega
          rcases (above u du gt).2 with h|⟨j,h⟩
          · exact ⟨hw,Or.inl (hs.2.2 u h du i)⟩
          · exact ⟨hw,Or.inr ⟨j,by rw [Finsupp.add_apply]; exact ((bd j).trans h).trans (Nat.le_add_right _ _)⟩⟩
      · exact (Finsupp.finite_of_degree_eq _).subset (fun _ h => h.1)

/-- The one-power comparison is independent of the ground field.
Truncate a lex ideal to two degrees, then extend the resulting pair
by taking all higher monomials and none of the lower ones. -/
lemma pair_exchange (exchange : H2) (hc : c ≤ n)
    (d : Fin c → ℕ) (mono : Monotone d) (pos : ∀ i, 2 ≤ d i)
    (e : ℕ) (he : 2 ≤ e) (t : Fin c) (dt : d t = e+1) (prev : ∀ i < t, d i ≤ e)
    (L : Ideal (MvPolynomial (Fin n) K)) (hL : IsLexIdeal L) :
    let b := fun i => if i = t then e else d i
    ∃ L' : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L' ∧
      hilbertFunction (L' + purePowersIdeal hc d) e =
        hilbertFunction (L + purePowersIdeal hc b) e ∧
      hilbertFunction (L' + purePowersIdeal hc d) (e+1) ≤
        hilbertFunction (L + purePowersIdeal hc b) (e+1) := by
  classical
  intro b
  let S := {u : Fin n →₀ ℕ | (u.degree = e ∨ u.degree = e+1) ∧ monomial u (1 : K) ∈ L}
  obtain ⟨T,ht,eq,le⟩ := compress exchange hc d mono pos e he t dt prev S (by
    refine ⟨fun _ hu => hu.1,?_,?_⟩
    · intro u hu v hd hl
      exact ⟨hd.symm ▸ hu.1,hL.2 v u hd hl hu.2⟩
    · intro u hu hd i
      refine ⟨Or.inr (by rw [map_add,hd,Finsupp.degree_single]),?_⟩
      simpa only [monomial_add_single,pow_one] using L.mul_mem_right (X i) hu.2)
  let U := {u : Fin n →₀ ℕ | u ∈ T ∨ e+1 < u.degree}
  let M := Ideal.span ((fun u => monomial u (1 : K)) '' U)
  have closed : ∀ u ∈ U, ∀ i, u + Finsupp.single i 1 ∈ U := by
    intro u hu i
    rcases hu with h|h
    · rcases ht.1 u h with hd|hd
      · exact Or.inl (ht.2.2 u h hd i)
      · exact Or.inr (by rw [map_add,Finsupp.degree_single,hd]; omega)
    · exact Or.inr (by rw [map_add,Finsupp.degree_single]; omega)
  have mem (u : Fin n →₀ ℕ) : monomial u (1 : K) ∈ M ↔ u ∈ U := by
    unfold M
    rw [mem_monomialIdeal_iff_support closed]
    simp
  have hm : IsLexIdeal M := by
    refine ⟨⟨U,rfl⟩,?_⟩
    intro v u hd hl h
    apply (mem v).mpr
    rcases (mem u).mp h with hu|hu
    · exact Or.inl (ht.2.1 u hu v hd hl)
    · exact Or.inr (hd.symm ▸ hu)
  let N (a : Fin c → ℕ) (A : Set (Fin n →₀ ℕ)) (r : ℕ) :=
    {u : Fin n →₀ ℕ | u.degree = r ∧ (u ∈ A ∨ ∃ i : Fin c, a i ≤ u (Fin.castLE hc i))}.ncard
  have orig (r : ℕ) (hr : r = e ∨ r = e+1) :
      hilbertFunction (L + purePowersIdeal hc b) r = N b S r := by
    rw [with_powers hc b hL]
    apply congrArg Set.ncard
    ext u
    simp only [S,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h,h'|h'⟩
      · exact ⟨h,Or.inl ⟨h.symm ▸ hr,h'⟩⟩
      · exact ⟨h,Or.inr h'⟩
    · exact fun h => ⟨h.1,h.2.imp (fun m => m.2) id⟩
  have out (r : ℕ) (hr : r ≤ e+1) :
      hilbertFunction (M + purePowersIdeal hc d) r = N d T r := by
    rw [with_powers hc d hm]
    apply congrArg Set.ncard
    ext u
    simp only [mem,U,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h,(h'|h')|h'⟩
      · exact ⟨h,Or.inl h'⟩
      · omega
      · exact ⟨h,Or.inr h'⟩
    · exact fun h => ⟨h.1,h.2.imp Or.inl id⟩
  refine ⟨M,hm,?_,?_⟩
  · rw [orig e (Or.inl rfl),out e (Nat.le_succ _)]
    exact eq
  · rw [orig (e+1) (Or.inr rfl),out (e+1) le_rfl]
    exact le

/-- Restore a prefix of shortened powers by successive single-power
comparisons. The next power to restore is always the first jump. -/
lemma restore (exchange : H2) (hc : c ≤ n) {d : Fin c → ℕ}
    (mono : Monotone d) (pos : ∀ i, 2 ≤ d i) {e : ℕ} (he : 2 ≤ e)
    (k : ℕ) (hk : k ≤ (Finset.univ.filter (fun i => d i ≤ e+1)).card) :
    let b := fun i : Fin c => if i.val < k then min (d i) e else d i
    ∀ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L →
      ∃ L' : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L' ∧
        hilbertFunction (L' + purePowersIdeal hc d) e =
          hilbertFunction (L + purePowersIdeal hc b) e ∧
        hilbertFunction (L' + purePowersIdeal hc d) (e+1) ≤
          hilbertFunction (L + purePowersIdeal hc b) (e+1) := by
  induction k with
  | zero =>
    intro b L hL
    have eq : b = d := by ext; simp [b]
    rw [eq]
    exact ⟨L,hL,rfl,le_rfl⟩
  | succ k ih =>
    intro b L hL
    let a := fun i : Fin c => if i.val < k then min (d i) e else d i
    have hk' := (Nat.le_succ k).trans hk
    have hi : k < c := lt_of_lt_of_le (show k < _ from hk)
      (by simpa using Finset.card_le_univ (Finset.univ.filter (fun i => d i ≤ e+1)))
    let t : Fin c := ⟨k,hi⟩
    by_cases old : d t ≤ e
    · have eq : b = a := by
        funext i
        by_cases it : i = t
        · subst i
          simp [b,a,show t.val = k from rfl,min_eq_left old]
        · have ne : i.val ≠ k := fun h => it (Fin.ext h)
          unfold b a
          split_ifs <;> omega
      rw [eq]
      exact ih hk' L hL
    have dt : d t = e+1 := by
      have h : d t ≤ e+1 := (count_iff mono t).mpr hk
      omega
    have eq : b = (fun i => if i = t then e else a i) := by
      funext i
      by_cases it : i = t
      · subst i
        simp [b,show t.val = k from rfl,dt]
      · have ne : i.val ≠ k := fun h => it (Fin.ext h)
        unfold b a
        split_ifs <;> omega
    obtain ⟨ma,pa,_⟩ := shorter mono pos he k hk'
    obtain ⟨M,hm,eqm,lem⟩ := pair_exchange exchange hc a ma pa e he t
      (by simp [a,show t.val = k from rfl,dt])
      (fun i h => by simp [a,show i.val < k from h]) L hL
    obtain ⟨L',hl,eq',le'⟩ := ih hk' M hm
    rw [eq]
    exact ⟨L',hl,eq'.trans eqm,le'.trans lem⟩

/-- The new forms contribute delta dimensions beyond the shadow. Shorten
enough jumping powers that at most delta are still missing, compare the
shadow, then restore the original exponents one at a time. -/
theorem jump [CharZero K] (shadow : H1) (exchange : H2)
    (hc : c ≤ n) (h6 : 6 ≤ c) {d : Fin c → ℕ} (mono : Monotone d) (pos : ∀ i, 2 ≤ d i)
    {f : Fin c → MvPolynomial (Fin n) K}
    (hom : ∀ i, (f i).IsHomogeneous (d i))
    (reg : IsRegular (MvPolynomial (Fin n) K) (List.ofFn f)) {e : ℕ} (he : 2 ≤ e)
    {V : Submodule K (MvPolynomial (Fin n) K)}
    (hv : V ≤ homogeneousSubmodule (Fin n) K e)
    (old : (Ideal.span (Set.range f)).restrictScalars K ⊓ homogeneousSubmodule (Fin n) K e ≤ V)
    (rank : 2 ≤ Module.finrank K V)
    (nl : (∀ U : Submodule K (MvPolynomial (Fin n) K), U ≤ homogeneousSubmodule (Fin n) K 1 →
        (Ideal.span (U : Set (MvPolynomial (Fin n) K))).restrictScalars K ⊓
          homogeneousSubmodule (Fin n) K e ≠ V)) :
    let J := Ideal.span (f '' {i | d i = e+1} ∪ (V : Set (MvPolynomial (Fin n) K)))
    ∃ L : Ideal (MvPolynomial (Fin n) K), IsLexIdeal L ∧
      hilbertFunction J e = hilbertFunction (L + purePowersIdeal hc d) e ∧
      hilbertFunction (L + purePowersIdeal hc d) (e+1) ≤ hilbertFunction J (e+1) := by
  intro J
  let B := Ideal.span (V : Set (MvPolynomial (Fin n) K))
  have bj : B ≤ J := Ideal.span_mono Set.subset_union_right
  have dim : hilbertFunction B (e+1) ≤ hilbertFunction J (e+1) := slice_mono bj _
  let δ := hilbertFunction J (e+1) - hilbertFunction B (e+1)
  let a := (Finset.univ.filter (fun i => d i ≤ e)).card
  let q := (Finset.univ.filter (fun i => d i ≤ e+1)).card
  let k := max a (q-δ)
  have aq : a ≤ q := Finset.card_le_card (fun i h => Finset.mem_filter.mpr
    ⟨Finset.mem_univ i,Nat.le_succ_of_le (Finset.mem_filter.mp h).2⟩)
  have qc : q ≤ c := by
    simpa using Finset.card_le_univ (Finset.univ.filter (fun i => d i ≤ e+1))
  have hk : k ≤ q := max_le aq (Nat.sub_le ..)
  let b := fun i : Fin c => if i.val < k then min (d i) e else d i
  obtain ⟨mb,pb,before,next⟩ := shorter mono pos he k hk
  have last : (Finset.univ.filter (fun i => b i ≤ e)).card = k :=
    last_count mono (hk.trans qc) (le_max_left _ _)
  have hj : 1 ≤ e := by omega
  have newforms (i : Fin c) (hi : d i = e+1) : f i ∈ J :=
    Ideal.subset_span (Or.inl ⟨i,hi,rfl⟩)
  obtain ⟨L,lex,eq,up⟩ := shadow n K hc h6 b mb pb e he V hv rank nl (by
    intro j hj' je W M
    change (M.map (Ideal.Quotient.mk (Ideal.span W))).height ≤
      ((n - (Finset.univ.filter (fun i => b i ≤ j)).card : ℕ) : ℕ∞)
    rcases je.lt_or_eq with lt|rfl
    · rw [before j lt]
      exact layer_before hc pos hom reg old j hj' je
    · rw [last]
      by_cases ha : q-δ ≤ a
      · rw [show k = a from max_eq_left ha]
        exact layer_before hc pos hom reg old _ hj le_rfl
      · refine (layer_next hc pos hom reg hj hv old J bj newforms).trans
          (ENat.natCast_le_natCast.mpr ?_)
        change n-q+δ ≤ n-k
        omega)
  obtain ⟨eq₁,up₁⟩ := top_up hc mb e lex
  obtain ⟨L',lex',eq₂,up₂⟩ := restore exchange hc mono pos he k hk L lex
  refine ⟨L',lex',?_,up₂.trans (up₁.trans ?_)⟩
  · rw [eq₂,eq₁,eq]
    have h := first_slice hv (f '' {i | d i = e+1}) (by
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨d i,by rw [show d i = e+1 from hi]; omega,hom i⟩)
    exact congrArg (fun W : Submodule K (MvPolynomial (Fin n) K) => Module.finrank K W) h
  · refine (Nat.add_le_add_right up _).trans ?_
    rw [last,next]
    change hilbertFunction B (e+1) + (q-k) ≤ hilbertFunction J (e+1)
    omega

theorem main : H1 → H2 → OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1.H1 := by
  intro shadow exchange n K _ _ c hc h6 d mono pos _ f hom reg e jumpdeg V hv old J _
  obtain ⟨i,hi⟩ := jumpdeg
  have he : 1 ≤ e := by have := pos i; omega
  by_cases possible : ∃ U : Submodule K (MvPolynomial (Fin n) K),
      U ≤ homogeneousSubmodule (Fin n) K 1 ∧
      (Ideal.span (U : Set (MvPolynomial (Fin n) K))).restrictScalars K ⊓
        homogeneousSubmodule (Fin n) K e = V
  · obtain ⟨U,hU,eq⟩ := possible
    exact linear_case hc mono pos hom reg he hv old U hU eq
  have nl : (∀ U : Submodule K (MvPolynomial (Fin n) K), U ≤ homogeneousSubmodule (Fin n) K 1 →
        (Ideal.span (U : Set (MvPolynomial (Fin n) K))).restrictScalars K ⊓
          homogeneousSubmodule (Fin n) K e ≠ V) :=
    fun U hU eq => possible ⟨U,hU,eq⟩
  have he' : 2 ≤ e := by
    by_contra hn
    have eq : e = 1 := by omega
    subst e
    exact nl V hv (linear_slice hv)
  by_cases one : Module.finrank K V = 1
  · exact principal_case hc (by omega) mono pos hom reg he hv old one
  have rank : 2 ≤ Module.finrank K V := by
    have df : Module.Finite K ↥(homogeneousSubmodule (Fin n) K e) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
    have fin : Module.Finite K V := Submodule.finiteDimensional_of_le hv
    by_contra small
    have zero : V = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply nl ⊥ bot_le
    rw [zero]
    simp
  exact jump shadow exchange hc h6 mono pos hom reg he' hv old rank nl

end OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1_H2_R1_H2_R1_H1_R1
