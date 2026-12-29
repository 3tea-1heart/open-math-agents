import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1

/-! ## Prime supports of gcds from odd unitary components

We bound the union of supports by extracting an irredundant cover.
Each member contributes a prime absent from every other member of the
cover, so bounded exponent choices give distinct products. -/

-- Credit: @kumagi
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H4_R1
open Finset

/-- Choose a smallest cover of the prime support. -/
theorem private_primes (G : Finset ℕ) :
    ∃ U ⊆ G, G.biUnion Nat.primeFactors ⊆ U.biUnion Nat.primeFactors ∧
      ∀ x ∈ U, ∃ q ∈ x.primeFactors, ∀ y ∈ U, y ≠ x → q ∉ y.primeFactors := by
  let C := G.powerset.filter (fun V =>
    G.biUnion Nat.primeFactors ⊆ V.biUnion Nat.primeFactors)
  have hg : G ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),by rfl⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image C Finset.card ⟨G,hg⟩
  obtain ⟨hs,hcover⟩ := mem_filter.mp hu
  have hsub := mem_powerset.mp hs
  refine ⟨U,hsub,hcover,?_⟩
  intro x hx
  by_contra! hbad
  have hsmall : U.erase x ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),?_⟩
    intro q hq
    obtain ⟨y,hy,hqy⟩ := mem_biUnion.mp (hcover hq)
    by_cases e : y = x
    · subst y
      obtain ⟨z,hz,hne,hqz⟩ := hbad q hqy
      exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨hne,hz⟩,hqz⟩
    · exact mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨e,hy⟩,hqy⟩
  exact (not_le_of_gt (card_erase_lt_of_mem hx)) (hmin _ hsmall)

/-- Give the selected generators independent exponents, and extend by
zero outside the cover. A private valuation recovers each exponent. -/
theorem product_injection {G U : Finset ℕ} (hn : ∀ g ∈ G, g ≠ 0) (hu : U ⊆ G)
    (hpriv : ∀ x ∈ U, ∃ q ∈ x.primeFactors, ∀ y ∈ U, y ≠ x → q ∉ y.primeFactors)
    {t : ℕ} (ht : 1 < t) :
    t^U.card ≤ (univ.image (fun e : G → Fin t => ∏ x : G, x.val ^ (e x).val)).card := by
  let extend (e : U → Fin t) (x : G) : Fin t :=
    if h : x.val ∈ U then e ⟨x.val,h⟩ else ⟨0,by omega⟩
  let M (e : U → Fin t) := ∏ x : G, x.val ^ (extend e x).val
  have hinj : Function.Injective M := by
    intro e f he
    funext a
    obtain ⟨q,hq,hunique⟩ := hpriv a.val a.property
    let i : G := ⟨a.val,hu a.property⟩
    have value (b : U → Fin t) :
        (M b).factorization q = (b a).val * a.val.factorization q := by
      unfold M
      rw [Nat.factorization_prod_apply (fun x _ => pow_ne_zero _ (hn x.val x.property))]
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [Nat.factorization_pow, extend, i, a.property]
      · intro x _ hne
        by_cases h : x.val ∈ U
        · have ne : x.val ≠ a.val := fun eq => hne (Subtype.ext eq)
          have hnd : ¬ q ∣ x.val := fun hd =>
            hunique x.val h ne (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors hq,hd,hn _ x.property⟩)
          simp [Nat.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hnd]
        · simp [extend,h]
    have hpos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      (hn _ (hu a.property)) (Nat.dvd_of_mem_primeFactors hq)
    apply Fin.ext
    apply Nat.mul_right_cancel hpos
    rw [← value e,← value f,he]
  have hsub : univ.image M ⊆
      univ.image (fun e : G → Fin t => ∏ x : G, x.val ^ (e x).val) := by
    intro m hm
    obtain ⟨e,_,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨extend e,mem_univ _,rfl⟩
  have h := card_le_card hsub
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_coe] at h
  exact h

/-- A uniform local support bound and a single product count control all
distinct prime factors of the family, with no disjointness assumption. -/
theorem support_bound (G : Finset ℕ) (hn : ∀ g ∈ G, g ≠ 0)
    {K D t : ℕ} (hk : ∀ g ∈ G, g.primeFactors.card ≤ K) (ht : 1 < t)
    (hd : (univ.image (fun e : G → Fin t => ∏ x : G, x.val ^ (e x).val)).card ≤ t^D) :
    (G.biUnion Nat.primeFactors).card ≤ D*K := by
  obtain ⟨U,hu,hcover,hpriv⟩ := private_primes G
  have hsize := (Nat.pow_le_pow_iff_right ht).mp
    ((product_injection hn hu hpriv ht).trans hd)
  calc
    _ ≤ (U.biUnion Nat.primeFactors).card := card_le_card hcover
    _ ≤ ∑ x ∈ U, x.primeFactors.card := card_biUnion_le
    _ ≤ ∑ _x ∈ U, K := sum_le_sum (fun x hx => hk x (hu hx))
    _ = U.card*K := by simp
    _ ≤ _ := Nat.mul_le_mul_right K hsize

/-- Both components supply q, so the product formula forces q² into n. -/
theorem square_in_n {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : r ≠ p)
    (hs : n.factorization p = 1) (hq : q.Prime) (h5 : 5 ≤ q)
    (hpq : q ∣ p+1) (hrq : q ∣ 1+r^n.factorization r) : q^2 ∣ n := by
  have hco : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  apply (hco.pow_left 2).dvd_of_dvd_mul_left
  rw [← (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2,
      OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne',
      ← prod_erase_mul _ _ hp, pow_two]
  apply mul_dvd_mul
  · exact hrq.trans (dvd_prod_of_mem (fun x => 1+x^n.factorization x)
      (mem_erase.mpr ⟨hne,hr⟩))
  · rwa [hs,pow_one,add_comm]

/-- The local gcd supports recover exactly the set in the target.
The extra coprimality clause follows from the order lemma in the parent. -/
theorem local_supports {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    let O := R.filter (fun r => Odd (n.factorization r))
    let F := (S ×ˢ O).image (fun i =>
      ((Nat.gcd (i.1+1) ((1+i.2^n.factorization i.2)/(i.2+1))).primeFactors.filter
        (fun q => 5 ≤ q ∧ ¬ q ∣ i.2+1 ∧ ∀ s ∈ S, q ∣ s+1 → s = i.1)))
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p+1)).card = 1 ∧ ∃ p ∈ S, 2*q ∣ p+1)
    let W := T.filter (fun q => ∃ r ∈ R, Odd (n.factorization r) ∧
      q ∣ 1+r^n.factorization r ∧ ¬ q ∣ r+1 ∧ ¬ Nat.Coprime (n.factorization r) (q-1))
    (∀ U ∈ F, ∀ q ∈ U, Nat.Prime q) ∧ W = F.biUnion id := by
  intro S R O F T W
  constructor
  · intro U hU q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hU
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  ext q
  constructor
  · intro hq
    obtain ⟨ht,r,hr,ho,hd,hl,-⟩ := mem_filter.mp hq
    obtain ⟨hrq,h5,-,huniq,p,hp,hp2⟩ := mem_filter.mp ht
    have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp hrq).1
    have hpq := (dvd_mul_left q 2).trans hp2
    have hdiv : r+1 ∣ 1+r^n.factorization r := by
      simpa [add_comm] using ho.nat_add_dvd_pow_add_pow r 1
    have hd' : q ∣ (1+r^n.factorization r)/(r+1) := by
      apply (qp.coprime_iff_not_dvd.mpr hl).dvd_of_dvd_mul_left
      rwa [Nat.mul_div_cancel' hdiv]
    refine mem_biUnion.mpr ⟨_,mem_image_of_mem (a := (p,r)) _ (mem_product.mpr
      ⟨hp,show r ∈ O from mem_filter.mpr ⟨hr,ho⟩⟩),?_⟩
    apply mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨qp,Nat.dvd_gcd hpq hd',
      (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos p)).ne'⟩,h5,hl,?_⟩
    intro s hs hsq
    obtain ⟨a,ha⟩ := card_eq_one.mp huniq
    have eq (b : ℕ) (hb : b ∈ S) (hbq : q ∣ b+1) : b = a :=
      mem_singleton.mp (ha ▸ (show b ∈ S.filter (fun x => q ∣ x+1) from mem_filter.mpr ⟨hb,hbq⟩))
    exact (eq _ hs hsq).trans (eq _ hp hpq).symm
  · intro hq
    obtain ⟨U,hU,hq⟩ := mem_biUnion.mp hq
    obtain ⟨⟨p,r⟩,hpr,rfl⟩ := mem_image.mp hU
    obtain ⟨hp,ho⟩ := mem_product.mp hpr
    obtain ⟨hr,hod⟩ := mem_filter.mp ho
    obtain ⟨hpf,h5,hl,hu⟩ := mem_filter.mp hq
    obtain ⟨qp,hg,-⟩ := Nat.mem_primeFactors.mp hpf
    have hpq : q ∣ p+1 := hg.trans (Nat.gcd_dvd_left _ _)
    have hdiv : r+1 ∣ 1+r^n.factorization r := by
      simpa [add_comm] using hod.nat_add_dvd_pow_add_pow r 1
    have hd : q ∣ 1+r^n.factorization r :=
      (hg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.div_dvd_of_dvd hdiv)
    obtain ⟨hpm,hp2,hpe⟩ := mem_filter.mp hp
    obtain ⟨hrm,-,hre⟩ := mem_filter.mp hr
    have sq := square_in_n hn hpm hrm (fun e => hre (e ▸ hpe)) hpe qp h5 hpq hd
    have hv := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have hmem : q ∈ R := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨qp,(dvd_pow_self q (by decide : 2 ≠ 0)).trans sq,hn.2.ne'⟩,by omega,by omega⟩
    have huniq : S.filter (fun x => q ∣ x+1) = {p} := by
      ext s
      simp only [mem_filter,mem_singleton]
      exact ⟨fun h => hu s h.1 h.2, fun e => e.symm ▸ And.intro hp hpq⟩
    have hodd := (Nat.prime_of_mem_primeFactors hpm).eq_two_or_odd.resolve_left hp2
    have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two qp).mpr (by omega)
    have hp2q := hcop.mul_dvd_of_dvd_of_dvd (show 2 ∣ p+1 by omega) hpq
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hmem,h5,hv,card_eq_one.mpr ⟨p,huniq⟩,p,hp,hp2q⟩,
      r,hr,hod,hd,hl,?_⟩
    exact OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.not_coprime_of_nonlinear_supplier qp hod hd hl

/-- Apply the prime support bound to squarefree products associated to
a family of sets of primes. -/
theorem family_bound (F : Finset (Finset ℕ)) (hp : ∀ U ∈ F, ∀ q ∈ U, Nat.Prime q)
    {K D t : ℕ} (hk : ∀ U ∈ F, U.card ≤ K) (ht : 1 < t)
    (hg : let G := F.image (fun U => ∏ q ∈ U, q)
          (univ.image (fun e : G → Fin t => ∏ x : G, x.val ^ (e x).val)).card ≤ t^D) :
    (F.biUnion id).card ≤ D*K := by
  let G := F.image (fun U => ∏ q ∈ U, q)
  have hn : ∀ g ∈ G, g ≠ 0 := by
    intro g h
    obtain ⟨U,hU,rfl⟩ := mem_image.mp h
    exact prod_ne_zero_iff.mpr fun q hq => (hp _ hU _ hq).ne_zero
  have hh : ∀ g ∈ G, g.primeFactors.card ≤ K := by
    intro g h
    obtain ⟨U,hU,rfl⟩ := mem_image.mp h
    rw [Nat.primeFactors_prod (hp _ hU)]
    exact hk _ hU
  have hsub : F.biUnion id ⊆ G.biUnion Nat.primeFactors := by
    intro q hq
    obtain ⟨U,hU,hq⟩ := mem_biUnion.mp hq
    refine mem_biUnion.mpr ⟨_,mem_image_of_mem (fun U => ∏ p ∈ U, p) hU,?_⟩
    rw [Nat.primeFactors_prod (hp _ hU)]
    exact hq
  exact (card_le_card hsub).trans (support_bound G hn hh ht hg)

/-- Bound the number of eligible prime factors in each individual
overlap of a simple component and an odd higher power. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    let O := R.filter (fun r => Odd (n.factorization r))
    let F := (S ×ˢ O).image (fun i =>
      ((Nat.gcd (i.1+1) ((1+i.2^n.factorization i.2)/(i.2+1))).primeFactors.filter
        (fun q => 5 ≤ q ∧ ¬ q ∣ i.2+1 ∧ ∀ s ∈ S, q ∣ s+1 → s = i.1)))
    4 ≤ S.card → ∀ U ∈ F, U.card ≤ K

/-- A uniform exponent for the number of distinct products. The side
length of the exponent box can depend on the unitary perfect number. -/
def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    let O := R.filter (fun r => Odd (n.factorization r))
    let F := (S ×ˢ O).image (fun i =>
      ((Nat.gcd (i.1+1) ((1+i.2^n.factorization i.2)/(i.2+1))).primeFactors.filter
        (fun q => 5 ≤ q ∧ ¬ q ∣ i.2+1 ∧ ∀ s ∈ S, q ∣ s+1 → s = i.1)))
    let G := F.image (fun U => ∏ q ∈ U, q)
    4 ≤ S.card → ∃ t : ℕ, 1 < t ∧
      (univ.image (fun e : G → Fin t => ∏ x : G, x.val ^ (e x).val)).card ≤ t^D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.H4 := by
  rintro ⟨K,hk⟩ ⟨D,hd⟩
  refine ⟨D*K,?_⟩
  intro n hn S R T hs
  obtain ⟨hp,hW⟩ := local_supports hn
  obtain ⟨t,ht,hg⟩ := hd n hn hs
  exact (le_of_eq (congrArg Finset.card hW)).trans
    (family_bound _ hp (hk n hn hs) ht hg)

/-- Neither condition adds a conjectural strengthening. A bound for
the original support implies both, using the binary box for H2. -/
theorem converse : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.H4 → H1 ∧ H2 := by
  rintro ⟨K,hk⟩
  constructor
  · refine ⟨K,?_⟩
    intro n hn S R O F hs U hU
    have hsub : U ⊆ F.biUnion id := fun q hq => mem_biUnion.mpr ⟨U,hU,hq⟩
    have h := hk n hn hs
    have he := (local_supports hn).2
    exact (card_le_card hsub).trans ((le_of_eq (congrArg Finset.card he.symm)).trans h)
  · refine ⟨2^K,?_⟩
    intro n hn S R O F G hs
    refine ⟨2,by decide,?_⟩
    have hsub : F ⊆ (F.biUnion id).powerset := by
      intro U hU
      exact mem_powerset.mpr fun q hq => mem_biUnion.mpr ⟨U,hU,hq⟩
    have hsize : (F.biUnion id).card ≤ K :=
      (le_of_eq (congrArg Finset.card (local_supports hn).2.symm)).trans (hk n hn hs)
    have hG : G.card ≤ 2^K := by
      calc
        _ ≤ F.card := card_image_le
        _ ≤ (F.biUnion id).powerset.card := card_le_card hsub
        _ = 2^(F.biUnion id).card := card_powerset _
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hsize
    apply le_trans card_image_le
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) hG

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1_H4_R1
