import OMAStatements.S_mo_259824_c2

namespace OMA.P_mo_259824_c2
open Equiv Function

lemma minPer_eq {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) (x : α) (hx : f x ≠ x) :
    minimalPeriod f x = (f.cycleOf x).support.card := by
  have hc := Equiv.Perm.isCycle_cycleOf f hx
  rw [← hc.orderOf]
  have hx' : f.cycleOf x x ≠ x := by rwa [Equiv.Perm.cycleOf_apply_self]
  apply Nat.dvd_antisymm
  · apply IsPeriodicPt.minimalPeriod_dvd
    have h : (f.cycleOf x ^ orderOf (f.cycleOf x)) x = x := by rw [pow_orderOf_eq_one]; rfl
    rw [Equiv.Perm.cycleOf_pow_apply_self] at h
    rw [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow]; exact h
  · apply orderOf_dvd_of_pow_eq_one
    rw [hc.pow_eq_one_iff]
    refine ⟨x, hx', ?_⟩
    rw [Equiv.Perm.cycleOf_pow_apply_self, Equiv.Perm.coe_pow]
    exact iterate_minimalPeriod

lemma count_mul {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) (d : ℕ) (hd : 0 < d) :
    f.partition.parts.count d * d = (Finset.univ.filter fun x => minimalPeriod f x = d).card := by
  rw [Equiv.Perm.parts_partition, Multiset.count_add, Multiset.count_replicate]
  rcases Nat.lt_or_ge 1 d with h1 | h1
  · rw [if_neg (by omega), add_zero, Equiv.Perm.cycleType_def, Multiset.count_map]
    have hmaps : ∀ x ∈ (Finset.univ.filter fun x => minimalPeriod f x = d),
        f.cycleOf x ∈ f.cycleFactorsFinset.filter (fun c => d = c.support.card) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hfx : f x ≠ x := by
        intro h
        have := (minimalPeriod_eq_one_iff_isFixedPt (f := f) (x := x)).2 h
        omega
      simp only [Finset.mem_filter]
      refine ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 hfx), ?_⟩
      rw [← minPer_eq f x hfx, hx]
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_const_nat (m := d)]
    · rfl
    · intro c hc
      simp only [Finset.mem_filter] at hc
      conv_rhs => rw [hc.2]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl⟩
        have hfx : f x ≠ x := by
          intro h'
          have := (minimalPeriod_eq_one_iff_isFixedPt (f := f) (x := x)).2 h'
          omega
        rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]; exact hfx
      · intro hx
        have h2 := Equiv.Perm.cycle_is_cycleOf hx hc.1
        refine ⟨?_, h2.symm⟩
        have hfx : f x ≠ x := Equiv.Perm.mem_support.1
          (Equiv.Perm.mem_cycleFactorsFinset_support_le hc.1 hx)
        rw [minPer_eq f x hfx, ← h2, ← hc.2]
  · obtain rfl : d = 1 := by omega
    rw [Multiset.count_eq_zero_of_notMem (fun h => by have := Equiv.Perm.two_le_of_mem_cycleType h; omega)]
    simp only [if_true, zero_add, mul_one]
    rw [← Finset.card_compl]
    congr 1
    ext x
    simp [minimalPeriod_eq_one_iff_isFixedPt, IsFixedPt]

/-- fibres of the product map -/
lemma lcm_iff {I : Type*} [Fintype I] (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Injective p) (e : I → ℕ) (d : ℕ) (hd : d ≠ 0) (hdp : ∀ q ∈ d.primeFactors, ∃ i, p i = q) :
    Finset.univ.lcm (fun i => p i ^ e i) = d ↔ ∀ i, e i = d.factorization (p i) := by
  classical
  have hcop : ∀ e : I → ℕ, Finset.univ.lcm (fun i => p i ^ e i) = ∏ i, p i ^ e i := by
    intro e
    apply Finset.lcm_eq_prod
    intro i _ j _ hij
    exact Nat.coprime_pow_primes _ _ (hp i) (hp j) (fun h => hij (hinj h))
  have hfac : ∀ (e : I → ℕ) (i : I), (∏ i, p i ^ e i).factorization (p i) = e i := by
    intro e i
    rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (hp j).ne_zero), Finsupp.finsetSum_apply,
      Finset.sum_eq_single i]
    · simp [(hp i).factorization_self]
    · intro j _ hj
      rw [(hp j).factorization_pow, Finsupp.single_apply, if_neg (fun h => hj (hinj h))]
    · simp
  rw [hcop]
  constructor
  · rintro rfl i
    rw [hfac]
  · intro h
    apply Nat.eq_of_factorization_eq (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hp j).ne_zero) hd
    intro q
    by_cases hq : ∃ i, p i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [hfac, h]
    · have h1 : d.factorization q = 0 := by
        by_contra h0
        exact hq (hdp q (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 h0))
      rw [h1, Nat.factorization_prod (fun j _ => pow_ne_zero _ (hp j).ne_zero), Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [(hp j).factorization_pow, Finsupp.single_apply, if_neg (fun h => hq ⟨j, h⟩)]

lemma card_pi_period {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Injective p) (Y : I → Type*) [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (f : ∀ i, Y i → Y i)
    (hf : ∀ i y, ∃ k, minimalPeriod (f i) y = p i ^ k)
    (d : ℕ) (hd : d ≠ 0) (hdp : ∀ q ∈ d.primeFactors, ∃ i, p i = q) :
    (Finset.univ.filter fun y : ∀ i, Y i => minimalPeriod (Pi.map f) y = d).card =
      ∏ i, (Finset.univ.filter fun y : Y i => minimalPeriod (f i) y = p i ^ d.factorization (p i)).card := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  rw [minimalPeriod_piMap_fintype]
  choose k hk using fun i => hf i (y i)
  simp only [hk]
  rw [lcm_iff p hp hinj k d hd hdp]
  exact forall_congr' fun i => (Nat.pow_right_injective (hp i).two_le).eq_iff.symm

lemma exists_pow_single {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Injective p) (P : I → Type*) [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (hP : ∀ i, IsPGroup (p i) (P i)) (i : I) :
    ∃ k : ℕ, ∀ γ : ∀ i, P i, γ ^ k = Pi.mulSingle i (γ i) := by
  have hcard : ∀ j, ∃ k, Nat.card (P j) = p j ^ k := fun j => by
    have : Fact (p j).Prime := ⟨hp j⟩
    exact IsPGroup.iff_card.1 (hP j)
  have hco : Nat.Coprime (Nat.card (P i)) (∏ j ∈ Finset.univ.erase i, Nat.card (P j)) := by
    apply Nat.Coprime.prod_right
    intro j hj
    obtain ⟨a, ha⟩ := hcard i
    obtain ⟨b, hb⟩ := hcard j
    rw [ha, hb]
    exact Nat.coprime_pow_primes _ _ (hp i) (hp j)
      (fun h => (Finset.ne_of_mem_erase hj) (hinj h).symm)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hco 1 0
  refine ⟨k, fun γ => funext fun j => ?_⟩
  rw [Pi.pow_apply]
  by_cases hj : j = i
  · subst hj
    rw [Pi.mulSingle_eq_same]
    conv_rhs => rw [← pow_one (γ j)]
    rw [pow_eq_pow_iff_modEq]
    exact hk1.of_dvd (orderOf_dvd_natCard _)
  · rw [Pi.mulSingle_eq_of_ne hj]
    apply orderOf_dvd_iff_pow_eq_one.1
    refine (orderOf_dvd_natCard _).trans ?_
    exact (Finset.dvd_prod_of_mem (fun j => Nat.card (P j))
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)).trans ((Nat.modEq_zero_iff_dvd).1 hk2)

/-- Splitting of a transitive action of a product of `p`-groups. -/
lemma exists_split {I : Type} [Fintype I] [DecidableEq I] (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Injective p) (P : I → Type) [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (hP : ∀ i, IsPGroup (p i) (P i)) {X : Type} (x₀ : X) (φ : (∀ i, P i) →* Perm X)
    (htr : ∀ a b, ∃ γ, φ γ a = b) (γ : ∀ i, P i) :
    ∃ (Y : I → Type) (_ : ∀ i, Finite (Y i)) (f : ∀ i, Perm (Y i)) (E : (∀ i, Y i) ≃ X),
      (∀ i, ∃ k, Nat.card (Y i) = p i ^ k) ∧ (∀ i y, ∃ k, minimalPeriod (f i) y = p i ^ k) ∧
      ∀ y, E (fun i => f i (y i)) = φ γ (E y) := by
  classical
  let S : Subgroup (∀ i, P i) := (MulAction.stabilizer (Perm X) x₀).comap φ
  have hS : ∀ γ, γ ∈ S ↔ φ γ x₀ = x₀ := fun γ => Iff.rfl
  let H : ∀ i, Subgroup (P i) := fun i => S.comap (MonoidHom.mulSingle P i)
  have hH : ∀ i x, x ∈ H i ↔ Pi.mulSingle i x ∈ S := fun i x => Iff.rfl
  have hSH : ∀ γ, γ ∈ S ↔ ∀ i, γ i ∈ H i := by
    intro γ
    constructor
    · intro h i
      obtain ⟨k, hk⟩ := exists_pow_single p hp hinj P hP i
      rw [hH, ← hk γ]
      exact S.pow_mem h k
    · intro h
      exact Subgroup.pi_mem_of_mulSingle_mem γ fun i => (hH i _).1 (h i)
  have key : ∀ a b : ∀ i, P i, φ a x₀ = φ b x₀ ↔ ∀ i, (a i : P i ⧸ H i) = b i := by
    intro a b
    have : φ a x₀ = φ b x₀ ↔ a⁻¹ * b ∈ S := by
      rw [hS, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, eq_comm]
    rw [this, hSH]
    exact forall_congr' fun i => QuotientGroup.eq.symm
  let F : (∀ i, P i ⧸ H i) → X := fun y => φ (fun i => (y i).out) x₀
  have hF : ∀ a : ∀ i, P i, F (fun i => (a i : P i ⧸ H i)) = φ a x₀ := by
    intro a
    exact (key _ _).2 fun i => Quotient.out_eq _
  have hbij : Bijective F := by
    constructor
    · intro y z hyz
      have := (key _ _).1 hyz
      funext i
      have h := this i
      rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h
    · intro x
      obtain ⟨a, ha⟩ := htr x₀ x
      exact ⟨_, (hF a).trans ha⟩
  refine ⟨fun i => P i ⧸ H i, fun i => inferInstance, fun i => MulAction.toPerm (γ i),
    Equiv.ofBijective F hbij, ?_, ?_, ?_⟩
  · intro i
    have : Fact (p i).Prime := ⟨hp i⟩
    exact (hP i).index (H i)
  · intro i y
    obtain ⟨k, hk⟩ := hP i (γ i)
    have : minimalPeriod (MulAction.toPerm (γ i)) y ∣ p i ^ k := by
      apply IsPeriodicPt.minimalPeriod_dvd
      rw [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, ← MulAction.toPermHom_apply, ← map_pow, hk,
        map_one]
      rfl
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (hp i)).1 this
    exact ⟨m, hm⟩
  · intro y
    have hy : y = fun i => (((y i).out : P i) : P i ⧸ H i) := by
      funext i; exact (QuotientGroup.out_eq' _).symm
    generalize hz : (fun i => (y i).out) = z at *
    have hy' : y = fun i => ((z i : P i) : P i ⧸ H i) := by rw [hy, ← hz]
    change F (fun i => γ i • y i) = φ γ (F y)
    rw [hy', hF]
    have h2 : (fun i => γ i • ((z i : P i) : P i ⧸ H i)) = fun i => (((γ * z) i : P i) : P i ⧸ H i) := rfl
    rw [h2, hF, map_mul]
    rfl

lemma minPer_conj {X Y : Type*} (E : Y ≃ X) (f : Y → Y) (g : X → X) (h : ∀ y, E (f y) = g (E y)) (y : Y) :
    minimalPeriod g (E y) = minimalPeriod f y := by
  have hit : ∀ k, g^[k] (E y) = E (f^[k] y) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, h]
  apply minimalPeriod_eq_minimalPeriod_iff.2
  intro k
  rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, hit]
  exact E.apply_eq_iff_eq

lemma card_period_conj {X Y : Type*} [Fintype X] [Fintype Y] (E : Y ≃ X) (f : Y → Y) (g : X → X)
    (h : ∀ y, E (f y) = g (E y)) (d : ℕ) :
    (Finset.univ.filter fun x => minimalPeriod g x = d).card =
      (Finset.univ.filter fun y => minimalPeriod f y = d).card := by
  symm
  apply Finset.card_bij (fun y _ => E y)
  · intro y hy
    simpa [minPer_conj E f g h] using hy
  · intro a _ b _ hab; exact E.injective hab
  · intro x hx
    refine ⟨E.symm x, ?_, by simp⟩
    have := minPer_conj E f g h (E.symm x)
    rw [E.apply_symm_apply] at this
    simpa [← this] using hx

lemma prod_fac {I : Type*} [Fintype I] (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Injective p) (d : ℕ) (hd : d ≠ 0) (hdp : ∀ q ∈ d.primeFactors, ∃ i, p i = q) :
    ∏ i, p i ^ d.factorization (p i) = d := by
  have h := (lcm_iff p hp hinj (fun i => d.factorization (p i)) d hd hdp).2 (fun i => rfl)
  refine Eq.trans ?_ h
  symm
  apply Finset.lcm_eq_prod
  intro i _ j _ hij
  exact Nat.coprime_pow_primes _ _ (hp i) (hp j) (fun h => hij (hinj h))

theorem fwd {I : Type} [Fintype I] [DecidableEq I] (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Injective p) (P : I → Type) [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (hP : ∀ i, IsPGroup (p i) (P i)) (n : ℕ) (hn : 0 < n) (φ : (∀ i, P i) →* Perm (Fin n))
    (htr : ∀ a b, ∃ γ, φ γ a = b) (γ : ∀ i, P i) :
    ∃ c : ℕ → ℕ → ℕ,
        (∀ p ∈ n.primeFactors,
          ∑ j ∈ Finset.range (n.factorization p + 1), c p j * p ^ j = p ^ n.factorization p) ∧
        (∀ d ∈ n.divisors,
          (φ γ).partition.parts.count d = ∏ p ∈ n.primeFactors, c p (d.factorization p)) := by
  classical
  obtain ⟨Y, hY, f, E, hcard, hper, hE⟩ := exists_split p hp hinj P hP (⟨0, hn⟩ : Fin n) φ htr γ
  have : ∀ i, Fintype (Y i) := fun i => Fintype.ofFinite _
  choose a ha using hcard
  have hnprod : n = ∏ i, p i ^ a i := by
    have h1 := Nat.card_congr E
    rw [Nat.card_pi, Nat.card_fin] at h1
    rw [← h1]
    exact Finset.prod_congr rfl fun i _ => ha i
  have hprimes : ∀ q ∈ n.primeFactors, ∃ i, p i = q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    rw [hnprod] at hqd
    obtain ⟨i, -, hi⟩ := (hqp.prime.dvd_finsetProd_iff _).1 hqd
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hqp (hp i)).1 (hqp.dvd_of_dvd_pow hi)).symm⟩
  have hfac : ∀ i, n.factorization (p i) = a i := by
    intro i
    rw [hnprod, Nat.factorization_prod (fun j _ => pow_ne_zero _ (hp j).ne_zero), Finsupp.finsetSum_apply,
      Finset.sum_eq_single i]
    · simp [(hp i).factorization_self]
    · intro j _ hj
      rw [(hp j).factorization_pow, Finsupp.single_apply, if_neg (fun h => hj (hinj h))]
    · simp
  let c : ℕ → ℕ → ℕ := fun q j => if h : ∃ i, p i = q then
    (f h.choose).partition.parts.count (q ^ j) else 0
  have hc : ∀ i j, c (p i) j = (f i).partition.parts.count (p i ^ j) := by
    intro i j
    have h : ∃ i', p i' = p i := ⟨i, rfl⟩
    have h2 : h.choose = i := hinj h.choose_spec
    simp only [c]
    rw [dif_pos h, h2]
  have hcm : ∀ i j, c (p i) j * p i ^ j =
      (Finset.univ.filter fun y => minimalPeriod (f i) y = p i ^ j).card := by
    intro i j
    rw [hc, count_mul _ _ (pow_pos (hp i).pos _)]
  have hle : ∀ i y, ∃ k ≤ a i, minimalPeriod (f i) y = p i ^ k := by
    intro i y
    obtain ⟨k, hk⟩ := hper i y
    refine ⟨k, ?_, hk⟩
    have h1 : minimalPeriod (f i) y ≤ Fintype.card (Y i) := minimalPeriod_le_card
    rw [hk, ← Nat.card_eq_fintype_card, ha] at h1
    exact (Nat.pow_le_pow_iff_right (hp i).one_lt).1 h1
  have hsum : ∀ i, ∑ j ∈ Finset.range (a i + 1), c (p i) j * p i ^ j = p i ^ a i := by
    intro i
    simp only [hcm]
    rw [← ha i, Nat.card_eq_fintype_card, ← Finset.card_univ]
    choose k hk1 hk2 using hle i
    rw [Finset.card_eq_sum_card_fiberwise (f := k) (t := Finset.range (a i + 1))
      (fun y _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hk1 y))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hk2]
    exact (Nat.pow_right_injective (hp i).two_le).eq_iff
  refine ⟨c, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, rfl⟩ := hprimes q hq
    rw [hfac]; exact hsum i
  · intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdp : ∀ q ∈ d.primeFactors, ∃ i, p i = q := fun q hq =>
      hprimes q (Nat.primeFactors_mono hdn hn.ne' hq)
    have h1 := card_period_conj E (Pi.map fun i => ⇑(f i)) (φ γ) hE d
    rw [card_pi_period p hp hinj Y (fun i => f i) hper d hd0.ne' hdp, ← count_mul _ _ hd0] at h1
    simp only [← hcm] at h1
    rw [Finset.prod_mul_distrib] at h1
    have h2 : ∏ i, p i ^ d.factorization (p i) = d := by
      exact prod_fac p hp hinj d hd0.ne' hdp
    rw [h2] at h1
    rw [Nat.eq_of_mul_eq_mul_right hd0 h1]
    rw [← Finset.prod_image (s := Finset.univ) (g := p) (f := fun q => c q (d.factorization q))
      (fun i _ j _ h => hinj h)]
    symm
    apply Finset.prod_subset
    · intro q hq
      obtain ⟨i, rfl⟩ := hprimes q hq
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro q hq hq'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      have h0 : a i = 0 := by
        rw [← hfac, Nat.factorization_eq_zero_of_not_dvd]
        intro h
        exact hq' (Nat.mem_primeFactors.2 ⟨hp i, h, hn.ne'⟩)
      have h3 : d.factorization (p i) = 0 := by
        have := (Nat.factorization_le_iff_dvd hd0.ne' hn.ne').2 hdn (p i)
        rw [hfac, h0] at this; omega
      have := hsum i
      rw [h0] at this
      rw [h3]
      simpa using this

lemma exists_single (q a : ℕ) (hq : q.Prime) (c : ℕ → ℕ)
    (hc : ∑ j ∈ Finset.range (a + 1), c j * q ^ j = q ^ a) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (f : Perm Y), Fintype.card Y = q ^ a ∧
      f ^ (q ^ a) = 1 ∧ (∀ y, ∃ k, minimalPeriod f y = q ^ k) ∧
      ∀ j ≤ a, (Finset.univ.filter fun y => minimalPeriod f y = q ^ j).card = c j * q ^ j := by
  classical
  have hne : ∀ j : Fin (a + 1), NeZero (q ^ (j : ℕ)) := fun j => ⟨pow_ne_zero _ hq.ne_zero⟩
  let f : Perm (Σ j : Fin (a + 1), Fin (c j) × ZMod (q ^ (j : ℕ))) :=
    Equiv.sigmaCongrRight fun j => Equiv.prodCongrRight fun _ => Equiv.addRight 1
  have hit : ∀ (k : ℕ) j u z, f^[k] ⟨j, u, z⟩ = ⟨j, u, z + k⟩ := by
    intro k j u z
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih]
      simp [f, add_assoc]
  have hmin : ∀ y, minimalPeriod f y = q ^ (y.1 : ℕ) := by
    rintro ⟨j, u, z⟩
    have hk : ∀ k, IsPeriodicPt f k ⟨j, u, z⟩ ↔ q ^ (j : ℕ) ∣ k := by
      intro k
      rw [IsPeriodicPt, IsFixedPt, hit, ← ZMod.natCast_eq_zero_iff]
      simp
    apply Nat.dvd_antisymm
    · exact ((hk _).2 dvd_rfl).minimalPeriod_dvd
    · exact (hk _).1 (isPeriodicPt_minimalPeriod _ _)
  refine ⟨_, inferInstance, inferInstance, f, ?_, ?_, fun y => ⟨_, hmin y⟩, ?_⟩
  · rw [Fintype.card_sigma, ← hc, ← Fin.sum_univ_eq_sum_range (fun j => c j * q ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  · ext1 y
    rw [Equiv.Perm.coe_pow]
    have : IsPeriodicPt f (q ^ a) y := by
      apply (isPeriodicPt_minimalPeriod f y).trans_dvd
      rw [hmin]
      exact pow_dvd_pow _ (Nat.lt_succ_iff.1 y.1.2)
    exact this
  · intro j hj
    simp only [hmin]
    let j' : Fin (a + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have : (Finset.univ.filter fun y : (Σ j : Fin (a + 1), Fin (c j) × ZMod (q ^ (j : ℕ))) =>
        q ^ (y.1 : ℕ) = q ^ j) =
        Finset.univ.map (Function.Embedding.sigmaMk
          (β := fun j : Fin (a + 1) => Fin (c j) × ZMod (q ^ (j : ℕ))) j') := by
      ext ⟨i, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.sigmaMk_apply]
      rw [(Nat.pow_right_injective hq.two_le).eq_iff]
      constructor
      · intro h
        obtain rfl : i = j' := Fin.ext h
        exact ⟨y, rfl⟩
      · rintro ⟨z, hz⟩
        have := congrArg Sigma.fst hz
        exact (congrArg Fin.val this).symm
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]

lemma exists_sylow {Y : Type} [Finite Y] (q a : ℕ) (hq : q.Prime) (hY : Nat.card Y = q ^ a)
    (f : Perm Y) (hf : f ^ (q ^ a) = 1) :
    ∃ Q : Subgroup (Perm Y), IsPGroup q Q ∧ f ∈ Q ∧ ∀ x y, ∃ h ∈ Q, h x = y := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have pz : ∀ g : Perm Y, g ^ (q ^ a) = 1 → IsPGroup q (Subgroup.zpowers g) := by
    intro g hg
    rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    refine ⟨a, Subtype.ext ?_⟩
    simp only [SubmonoidClass.mk_pow, OneMemClass.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]
  obtain ⟨P, hP⟩ := (pz f hf).exists_le_sylow
  let e : ZMod (q ^ a) ≃ Y := (Finite.card_eq.1 (by rw [hY, Nat.card_zmod])).some
  let g : Perm Y := e.permCongr (Equiv.addRight 1)
  have hg : ∀ (k : ℕ) y, (g ^ k) y = e (e.symm y + k) := by
    intro k y
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [g, add_assoc]
  have hg1 : g ^ (q ^ a) = 1 := by
    ext1 y
    rw [hg]; simp
  obtain ⟨R, hR⟩ := (pz g hg1).exists_le_sylow
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq (Perm Y) R P
  refine ⟨P, P.2, hP (Subgroup.mem_zpowers f), fun x y => ?_⟩
  let k := (e.symm (t⁻¹ y) - e.symm (t⁻¹ x)).val
  have hk : (g ^ k) (t⁻¹ x) = t⁻¹ y := by
    rw [hg]
    simp only [k, ZMod.natCast_val, ZMod.cast_id', id]
    simp
  refine ⟨t * g ^ k * t⁻¹, ?_, ?_⟩
  · have : t * g ^ k * t⁻¹ ∈ (t • R : Sylow q (Perm Y)) := by
      have h1 : g ^ k ∈ R := R.pow_mem (hR (Subgroup.mem_zpowers g)) k
      exact Subgroup.smul_mem_pointwise_smul (g ^ k) (MulAut.conj t) R.toSubgroup h1
    rw [ht] at this
    exact this
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk]
    simp

lemma conj_of_counts (n : ℕ) (hn : 0 < n) (g τ : Perm (Fin n)) (hτ : τ ^ n = 1)
    (h : ∀ d ∈ n.divisors, g.partition.parts.count d = τ.partition.parts.count d) : IsConj τ g := by
  classical
  have hdv : ∀ x, minimalPeriod τ x ∣ n := fun x => by
    apply IsPeriodicPt.minimalPeriod_dvd
    rw [IsPeriodicPt, IsFixedPt, ← Equiv.Perm.coe_pow, hτ]; rfl
  have h1 : ∀ d ∈ n.divisors, (Finset.univ.filter fun x => minimalPeriod g x = d).card =
      (Finset.univ.filter fun x => minimalPeriod τ x = d).card := by
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    rw [← count_mul _ _ hd0, ← count_mul _ _ hd0, h d hd]
  have h2 : (Finset.univ.filter fun x => minimalPeriod g x ∈ n.divisors).card =
      (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := minimalPeriod g) (t := n.divisors)
      (s := Finset.univ.filter fun x => minimalPeriod g x ∈ n.divisors)
      (fun x hx => (Finset.mem_filter.1 hx).2)]
    rw [Finset.card_eq_sum_card_fiberwise (f := minimalPeriod τ) (t := n.divisors) (s := Finset.univ)
      (fun x _ => Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨hdv x, hn.ne'⟩))]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← h1 d hd, Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hd, h⟩
  have h3 : ∀ x, minimalPeriod g x ∣ n := by
    intro x
    have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h2.ge
    have hx : x ∈ (Finset.univ.filter fun x => minimalPeriod g x ∈ n.divisors) := by
      rw [this]; exact Finset.mem_univ x
    exact Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hx).2
  have h4 : ∀ σ : Perm (Fin n), (∀ x, minimalPeriod σ x ∣ n) → ∀ d, ¬ d ∣ n → 0 < d →
      σ.partition.parts.count d = 0 := by
    intro σ hσ d hd hd0
    have := count_mul σ d hd0
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun {x} _ hx => hd (by rw [← hx]; exact hσ x))] at this
    exact (Nat.mul_eq_zero.1 this).resolve_right hd0.ne'
  rw [Equiv.Perm.partition_eq_of_isConj]
  apply Nat.Partition.ext
  ext d
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [Multiset.count_eq_zero_of_notMem fun h => (Nat.Partition.parts_pos _ h).ne' rfl,
      Multiset.count_eq_zero_of_notMem fun h => (Nat.Partition.parts_pos _ h).ne' rfl]
  · by_cases hd : d ∣ n
    · exact (h d (Nat.mem_divisors.2 ⟨hd, hn.ne'⟩)).symm
    · rw [h4 g h3 d hd hd0, h4 τ hdv d hd hd0]

theorem bwd (n : ℕ) (hn : 0 < n) (g : Perm (Fin n)) (c : ℕ → ℕ → ℕ)
    (h1 : ∀ p ∈ n.primeFactors,
          ∑ j ∈ Finset.range (n.factorization p + 1), c p j * p ^ j = p ^ n.factorization p)
    (h2 : ∀ d ∈ n.divisors,
          g.partition.parts.count d = ∏ p ∈ n.primeFactors, c p (d.factorization p)) :
    ∃ G : Subgroup (Equiv.Perm (Fin n)),
          (∀ a b : Fin n, ∃ h ∈ G, h a = b) ∧ Group.IsNilpotent G ∧ g ∈ G := by
  classical
  let p : n.primeFactors → ℕ := fun i => i.1
  have hp : ∀ i, (p i).Prime := fun i => Nat.prime_of_mem_primeFactors i.2
  have hinj : Injective p := Subtype.val_injective
  choose Y hY hY' f hcard hpow hper hcount using fun i : n.primeFactors =>
    exists_single (p i) (n.factorization (p i)) (hp i) (c (p i)) (h1 i i.2)
  choose Q hQp hQf hQt using fun i : n.primeFactors =>
    exists_sylow (p i) (n.factorization (p i)) (hp i)
      (by rw [Nat.card_eq_fintype_card]; exact hcard i) (f i) (hpow i)
  have hnil : ∀ i, Group.IsNilpotent (Q i) := fun i => by
    have : Fact (p i).Prime := ⟨hp i⟩
    exact (hQp i).isNilpotent
  have hprod : ∏ i, p i ^ n.factorization (p i) = n :=
    prod_fac p hp hinj n hn.ne' fun q hq => ⟨⟨q, hq⟩, rfl⟩
  let E : (∀ i, Y i) ≃ Fin n := Fintype.equivOfCardEq (by
    rw [Fintype.card_pi, Fintype.card_fin]
    simp only [hcard]
    exact hprod)
  let φ : (∀ i, Q i) →* Perm (Fin n) :=
    { toFun := fun γ => E.permCongr (Equiv.piCongrRight fun i => (γ i : Perm (Y i)))
      map_one' := Equiv.ext fun x => E.apply_symm_apply x
      map_mul' := by
        intro a b
        refine Equiv.ext fun x => ?_
        change E _ = E _
        congr 1
        funext i
        change (a i : Perm (Y i)) _ = (a i : Perm (Y i)) _
        congr 1
        exact (congrFun (E.symm_apply_apply (fun i => (b i : Perm (Y i)) (E.symm x i))) i).symm }
  have hφ : ∀ γ y, φ γ (E y) = E (fun i => (γ i : Perm (Y i)) (y i)) := by
    intro γ y
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  let γ : ∀ i, Q i := fun i => ⟨f i, hQf i⟩
  have hγ : γ ^ n = 1 := by
    funext i
    apply Subtype.ext
    change f i ^ n = 1
    have : p i ^ n.factorization (p i) ∣ n := Nat.ordProj_dvd _ _
    obtain ⟨m, hm⟩ := this
    conv_lhs => rw [hm]
    rw [pow_mul, hpow, one_pow]
  have hconj : IsConj (φ γ) g := by
    apply conj_of_counts n hn g (φ γ) (by rw [← map_pow, hγ, map_one])
    intro d hd
    have hdn := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdp : ∀ q ∈ d.primeFactors, ∃ i, p i = q := fun q hq =>
      ⟨⟨q, Nat.primeFactors_mono hdn hn.ne' hq⟩, rfl⟩
    symm
    apply Nat.eq_of_mul_eq_mul_right hd0
    rw [count_mul _ _ hd0, card_period_conj E (Pi.map fun i => ⇑(f i)) (φ γ) (fun y => (hφ γ y).symm) d,
      card_pi_period p hp hinj Y (fun i => f i) hper d hd0.ne' hdp]
    have : ∀ i, (Finset.univ.filter fun y => minimalPeriod (f i) y = p i ^ d.factorization (p i)).card
        = c (p i) (d.factorization (p i)) * p i ^ d.factorization (p i) := fun i =>
      hcount i _ ((Nat.factorization_le_iff_dvd hd0.ne' hn.ne').2 hdn (p i))
    simp only [this]
    rw [Finset.prod_mul_distrib, prod_fac p hp hinj d hd0.ne' hdp, h2 d hd]
    congr 1
    exact Finset.prod_coe_sort n.primeFactors (fun q => c q (d.factorization q))
  obtain ⟨t, ht⟩ := isConj_iff.1 hconj
  let ψ : (∀ i, Q i) →* Perm (Fin n) := (MulAut.conj t).toMonoidHom.comp φ
  have hψ : ∀ γ, ψ γ = t * φ γ * t⁻¹ := fun γ => rfl
  refine ⟨ψ.range, ?_, ?_, ⟨γ, ht⟩⟩
  · intro a b
    choose h hh hh' using fun i => hQt i (E.symm (t⁻¹ a) i) (E.symm (t⁻¹ b) i)
    refine ⟨ψ fun i => ⟨h i, hh i⟩, ⟨_, rfl⟩, ?_⟩
    rw [hψ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have := hφ (fun i => ⟨h i, hh i⟩) (E.symm (t⁻¹ a))
    rw [E.apply_symm_apply] at this
    rw [this]
    simp only [hh']
    simp
  · exact Group.nilpotent_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective

theorem fwd' (n : ℕ) (hn : 0 < n) (g : Perm (Fin n)) (G : Subgroup (Equiv.Perm (Fin n)))
    (htr : ∀ a b : Fin n, ∃ h ∈ G, h a = b) (hG : Group.IsNilpotent G) (hg : g ∈ G) :
    ∃ c : ℕ → ℕ → ℕ,
        (∀ p ∈ n.primeFactors,
          ∑ j ∈ Finset.range (n.factorization p + 1), c p j * p ^ j = p ^ n.factorization p) ∧
        (∀ d ∈ n.divisors,
          g.partition.parts.count d = ∏ p ∈ n.primeFactors, c p (d.factorization p)) := by
  classical
  obtain ⟨e⟩ := ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 4).1 hG
  have hp : ∀ i : (Nat.card G).primeFactors, (i : ℕ).Prime := fun i => Nat.prime_of_mem_primeFactors i.2
  have := fwd (fun i : (Nat.card G).primeFactors => (i : ℕ)) hp Subtype.val_injective
    (fun i => ∀ P : Sylow i G, P) (fun i x => by
      have : Fact (i : ℕ).Prime := ⟨hp i⟩
      refine ⟨(Nat.card G).factorization i, funext fun P => ?_⟩
      rw [Pi.pow_apply, ← P.card_eq_multiplicity]
      exact pow_card_eq_one') n hn (G.subtype.comp e.toMonoidHom) (by
      intro a b
      obtain ⟨h, hh, hab⟩ := htr a b
      refine ⟨e.symm ⟨h, hh⟩, ?_⟩
      simpa using hab) (e.symm ⟨g, hg⟩)
  simpa using this
end OMA.P_mo_259824_c2

theorem OMA.solution : type_of% @OMA.S_mo_259824_c2.main := by
  intro n hn g
  constructor
  · rintro ⟨G, htr, hG, hg⟩
    exact OMA.P_mo_259824_c2.fwd' n hn g G htr hG hg
  · rintro ⟨c, h1, h2⟩
    exact OMA.P_mo_259824_c2.bwd n hn g c h1 h2
