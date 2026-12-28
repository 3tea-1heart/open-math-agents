import OMAReductions.R_oeis_a363198_R1_H1_R2

-- Step oeis-a363198.R1.H1.R2.H1
-- Credit: @czm111111
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386929
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262873
-- The odd-prime inclusion-exclusion argument is due to @gabrielmontufar
-- (A363198 note 1106660). The intersection calculation below adapts the
-- formal argument by @para1lel in PR #262873.

/-!
# A quadratic threshold for the finite sieve

An active set is a nonempty set of witness primes whose initial lists of
multiples intersect. Its product is an odd member of U. Different active
sets give different products. Only even-sized active sets can contribute
positively to the excess of even over odd members of U.

The active sets are closed under taking nonempty subsets. Each even-sized
one is a union of two odd-sized ones, so their number is at most the square
of the number of odd-sized ones. This replaces an exponential powerset
bound by the explicit threshold 3D² + 2D + 1.
-/

open Finset

namespace MultiplesSieve

private def row (k : ℕ → ℕ) (p : ℕ) := (Icc 1 (k p)).filter fun x => p ∣ x

/-- Extract the longest certified list for each odd prime in U. -/
lemma extract (U : Finset ℕ)
    (cert : ∀ x ∈ U, 0 < x ∧ ∃ p : ℕ, p.Prime ∧ ¬ 2 ∣ p ∧ p ∣ x ∧
      ∀ y, 0 < y → y ≤ x → p ∣ y → y ∈ U) :
    ∃ (P : Finset ℕ) (k : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ ¬ 2 ∣ p) ∧ U = P.biUnion (row k) := by
  classical
  let P := U.filter fun p => p.Prime ∧ ¬ 2 ∣ p
  let V (p : ℕ) := U.filter fun x => ∀ y, 0 < y → y ≤ x → p ∣ y → y ∈ U
  let k (p : ℕ) := (V p).sup id
  refine ⟨P,k,fun _ hp => (mem_filter.mp hp).2,?_⟩
  ext x
  rw [mem_biUnion]
  constructor
  · intro hx
    obtain ⟨pos,p,hp,ho,hd,h⟩ := cert x hx
    have mem : p ∈ P := mem_filter.mpr ⟨h p hp.pos (Nat.le_of_dvd pos hd) dvd_rfl,hp,ho⟩
    have le : x ≤ k p := le_sup (f := id) (s := V p) (mem_filter.mpr ⟨hx,h⟩)
    exact ⟨p,mem,mem_filter.mpr ⟨mem_Icc.mpr ⟨pos,le⟩,hd⟩⟩
  · rintro ⟨p,hp,hx⟩
    obtain ⟨hpU,hpr,_⟩ := mem_filter.mp hp
    have non : (V p).Nonempty := by
      refine ⟨p,mem_filter.mpr ⟨hpU,?_⟩⟩
      intro y pos le hd
      exact le.antisymm (Nat.le_of_dvd pos hd) ▸ hpU
    obtain ⟨z,hz,hk⟩ := sup_mem_of_nonempty (f := id) non
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    exact (mem_filter.mp hz).2 x lo (hi.trans (show k p = z from hk.symm).le) hd

/-- An even nonempty set can be split into a singleton and an odd remainder. -/
lemma count_even (A : Finset (Finset ℕ)) (non : ∀ s ∈ A, s.Nonempty)
    (closed : ∀ s ∈ A, ∀ t : Finset ℕ, t ⊆ s → t.Nonempty → t ∈ A) :
    (A.filter fun s => Even s.card).card ≤ (A.filter fun s => ¬ Even s.card).card ^ 2 := by
  let Y := A.filter fun s => ¬ Even s.card
  have sub : (A.filter fun s => Even s.card) ⊆ (Y ×ˢ Y).image (fun uv => uv.1 ∪ uv.2) := by
    intro s hs
    obtain ⟨ha,he⟩ := mem_filter.mp hs
    obtain ⟨p,hp⟩ := non s ha
    have h1 := card_pos.mpr (non s ha)
    have h2 := card_erase_add_one hp
    rw [Nat.even_iff] at he
    have single : ({p} : Finset ℕ) ∈ Y :=
      mem_filter.mpr ⟨closed s ha _ (singleton_subset_iff.mpr hp) (singleton_nonempty _), by simp⟩
    have rest : s.erase p ∈ Y := by
      refine mem_filter.mpr ⟨closed s ha _ (erase_subset _ _) (card_pos.mp (by omega)), ?_⟩
      rw [Nat.even_iff]
      omega
    refine mem_image.mpr ⟨({p},s.erase p),mem_product.mpr ⟨single,rest⟩,?_⟩
    change ({p} : Finset ℕ) ∪ s.erase p = s
    rw [singleton_union, insert_erase hp]
  exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product, pow_two]))

private lemma odd_product {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p) :
    ¬ 2 ∣ s.prod id := by
  intro h
  obtain ⟨p,hp,hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp h
  exact (hs p hp).2 hd

private lemma common {s : Finset ℕ} (non : s.Nonempty)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p) (k : ℕ → ℕ) (x : ℕ) :
    x ∈ s.inf' non (row k) ↔ 0 < x ∧ s.prod id ∣ x ∧ ∀ p ∈ s, x ≤ k p := by
  simp only [mem_inf',row,mem_filter,mem_Icc]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := non
    exact ⟨(h p hp).1.1, prod_primes_dvd x (fun q hq => (hs q hq).1.prime)
      (fun q hq => (h q hq).2), fun q hq => (h q hq).1.2⟩
  · rintro ⟨hx,hd,hb⟩ p hp
    exact ⟨⟨hx,hb p hp⟩,(dvd_prod_of_mem id hp).trans hd⟩

private def sign (x : ℕ) : ℤ := if 2 ∣ x then 1 else -1

private lemma alternating (n : ℕ) :
    (∑ i ∈ range n, sign (i+1)) = if 2 ∣ n then 0 else -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sign]
    split_ifs <;> omega

/-- Every nonempty intersection is itself an initial list of multiples
of the odd product, with parity discrepancy either zero or minus one. -/
private lemma intersection {s : Finset ℕ} (non : s.Nonempty)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p) (k : ℕ → ℕ) :
    (∑ x ∈ s.inf' non (row k), sign x) = if 2 ∣ s.inf' non k / s.prod id then 0 else -1 := by
  have pos : 0 < s.prod id := prod_pos (fun p hp => (hs p hp).1.pos)
  let n := s.inf' non k / s.prod id
  have eq : s.inf' non (row k) = (range n).image (fun i => s.prod id * (i+1)) := by
    ext x
    rw [common non hs,mem_image,← le_inf'_iff]
    constructor
    · rintro ⟨hx,⟨j,rfl⟩,hb⟩
      cases j with
      | zero => simp at hx
      | succ i =>
        refine ⟨i,mem_range.mpr ?_,rfl⟩
        exact (Nat.le_div_iff_mul_le pos).mpr (by rwa [mul_comm])
    · rintro ⟨i,hi,rfl⟩
      refine ⟨Nat.mul_pos pos (Nat.succ_pos _),dvd_mul_right _ _,?_⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le pos).mp (mem_range.mp hi)
  have inj : Set.InjOn (fun i => s.prod id * (i+1)) ↑(range n) :=
    fun _ _ _ _ h => Nat.succ.inj (Nat.mul_left_cancel pos h)
  rw [eq,sum_image inj]
  simpa only [sign,Nat.prime_two.dvd_mul,odd_product hs,false_or] using alternating n

private lemma contribution {s : Finset ℕ} (non : s.Nonempty)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p) (k : ℕ → ℕ) :
    (-1 : ℤ) ^ (s.card+1) • (∑ x ∈ s.inf' non (row k), sign x) ≤
      if (∀ p ∈ s, s.prod id ≤ k p) ∧ Even s.card then (1 : ℤ) else 0 := by
  rw [zsmul_eq_mul,Int.cast_id]
  by_cases active : ∀ p ∈ s, s.prod id ≤ k p
  · rw [intersection non hs, pow_succ]
    by_cases he : Even s.card
    · rw [he.neg_one_pow, if_pos (And.intro active he)]
      split <;> norm_num
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]
      split_ifs <;> norm_num
  · have empty : s.inf' non (row k) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨x,hx⟩
      obtain ⟨pos,div,ub⟩ := (common non hs k x).mp hx
      exact active fun p hp => (Nat.le_of_dvd pos div).trans (ub p hp)
    rw [empty, sum_empty, mul_zero]
    split <;> norm_num

/-- Positive contributions to the parity discrepancy are supported on
even-sized active subsets. -/
private lemma discrepancy (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ ¬ 2 ∣ p) (k : ℕ → ℕ) :
    let I := P.powerset.filter Finset.Nonempty
    let A := I.filter fun s => ∀ p ∈ s, s.prod id ≤ k p
    (∑ x ∈ P.biUnion (row k), sign x) ≤ ((A.filter fun s => Even s.card).card : ℤ) := by
  intro I A
  let f (s : Finset ℕ) := if (∀ p ∈ s, s.prod id ≤ k p) ∧ Even s.card then (1 : ℤ) else 0
  rw [inclusion_exclusion_sum_biUnion]
  calc
    _ ≤ ∑ s : ↥I, f s.val := by
      apply sum_le_sum
      intro s _
      obtain ⟨sub,non⟩ := mem_filter.mp s.property
      exact contribution non (fun p h => hp p (mem_powerset.mp sub h)) k
    _ = ∑ s ∈ I, f s := sum_attach I f
    _ = _ := by
      unfold A f
      rw [filter_filter, sum_boole]

/-- A bound uniform in the number of primes and all progression lengths. -/
lemma finite_surplus (D : ℕ) (U : Finset ℕ) (size : 3*D^2 + 2*D + 1 ≤ U.card)
    (cert : ∀ x ∈ U, 0 < x ∧ ∃ p : ℕ, p.Prime ∧ ¬ 2 ∣ p ∧ p ∣ x ∧
      ∀ y, 0 < y → y ≤ x → p ∣ y → y ∈ U) :
    U.card + D < 3*(U.filter fun x => ¬ 2 ∣ x).card := by
  obtain ⟨P,k,hp,hu⟩ := extract U cert
  let I := P.powerset.filter Finset.Nonempty
  let A := I.filter fun s => ∀ p ∈ s, s.prod id ≤ k p
  have sub {s} (hs : s ∈ A) : s ⊆ P :=
    mem_powerset.mp (mem_filter.mp (mem_filter.mp hs).1).1
  have non (s) (hs : s ∈ A) : s.Nonempty := (mem_filter.mp (mem_filter.mp hs).1).2
  have primes {s} (hs : s ∈ A) : ∀ p ∈ s, p.Prime ∧ ¬ 2 ∣ p :=
    fun p h => hp p (sub hs h)
  have closed : ∀ s ∈ A, ∀ t : Finset ℕ, t ⊆ s → t.Nonempty → t ∈ A := by
    intro s hs t ht hn
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (sub hs)),hn⟩,?_⟩
    intro p h
    have le := Nat.le_of_dvd (prod_pos (fun q hq => ((primes hs) q hq).1.pos))
      (prod_dvd_prod_of_subset t s id ht)
    exact le.trans ((mem_filter.mp hs).2 p (ht h))
  have charge : A.card ≤ (U.filter fun x => ¬ 2 ∣ x).card := by
    apply card_le_card_of_injOn (fun s : Finset ℕ => s.prod id)
    · intro s hs
      obtain ⟨p,hsp⟩ := non s hs
      refine mem_filter.mpr ⟨?_,odd_product (primes hs)⟩
      rw [hu,mem_biUnion]
      refine ⟨p,sub hs hsp,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(mem_filter.mp hs).2 p hsp⟩,
        dvd_prod_of_mem id hsp⟩⟩
      exact prod_pos (fun q hq => (primes hs q hq).1.pos)
    · intro s hs t ht h
      have e := congrArg Nat.primeFactors h
      exact (Nat.primeFactors_prod (s := s) (fun p m => (primes hs p m).1)).symm.trans
        (e.trans (Nat.primeFactors_prod (s := t) (fun p m => (primes ht p m).1)))
  have delta := discrepancy P hp k
  rw [← hu] at delta
  change (∑ x ∈ U, sign x) ≤ ((A.filter fun s => Even s.card).card : ℤ) at delta
  simp only [sign, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg] at delta
  have splitU := card_filter_add_card_filter_not (s := U) (fun x => 2 ∣ x)
  have splitA := card_filter_add_card_filter_not (s := A) (fun s => Even s.card)
  by_contra! small
  have few : (A.filter fun s => ¬ Even s.card).card ≤ D := by omega
  have sq := (count_even A non closed).trans (Nat.pow_le_pow_left few 2)
  omega

end MultiplesSieve

theorem OMA.solution : OMA.R_oeis_a363198_R1_H1_R2.H1 := by
  intro D
  exact ⟨3*D^2 + 2*D + 1, MultiplesSieve.finite_surplus D⟩
