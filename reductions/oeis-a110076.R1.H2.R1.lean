import OMAReductions.R_oeis_a110076_R1

-- Reduction oeis-a110076.R1.H2.R1 of step oeis-a110076.R1.H2
-- Credit: @MonMothma1ABY

/-!
For the squarefree product of distinct primes p, the divisor sum is
the product of p + 1. Use an exponent point (x,y) for p + 1 = 2^x 5^y.
We seek the diagonal (n,n), but fill the entire sector of slopes
between 3/4 and 4/3. A small table starts the construction.

A point on the side 4y ≤ 3x has weight x+y and cost 8x-6y.
At a residual point (u,v) with u ≥ v, this cost being at most u+v
lets us subtract (x,y) while staying inside the sector. The other
case is symmetric. At each cutoff we keep enough total weight from
the affordable points. Deleting the most expensive affordable point
preserves the inequalities for the smaller problem.

This gives an unconditional proof for 6 ≤ n ≤ 10332. To continue,
each hypothesis asks for a single prime in a two-dimensional region.
The prime on one side can be chosen independently of all choices on
the other side. No equality involving two new primes is required.

The small-prime identity follows the approach in the sibling proof
oeis-a110076.R1.H1. The large-prime certificates use the classical
Lucas order argument, specialized here to N + 1 = 2^x 5^y.
See C. Pomerance, Primality Testing, Variations on a Theme of Lucas,
https://math.dartmouth.edu/~carlp/lucasprime3.pdf and the Lucas–Lehmer
proof at https://page.math.tu-berlin.de/~kant/Mersenne/ProofLucasLehmer.en.pdf.
All certificates below are checked in the kernel.
-/

namespace OMA.R_oeis_a110076_R1_H2_R1

open OMA.S_oeis_a110076
open ArithmeticFunction Finset

/-- One shifted prime on the side where the exponent of 2 is larger. -/
def H1 : Prop := ∀ B : ℕ, 6888 ≤ B → ∃ x y : ℕ,
    4*y ≤ 3*x ∧ B < x+y ∧ 8*x ≤ 3*B + 6*y ∧ Nat.Prime (2^x * 5^y - 1)

/-- The independent region where the exponent of 5 is larger. -/
def H2 : Prop := ∀ B : ℕ, 6888 ≤ B → ∃ x y : ℕ,
    4*x ≤ 3*y ∧ B < x+y ∧ 8*y ≤ 3*B + 6*x ∧ Nat.Prime (2^x * 5^y - 1)

/-- The sibling step oeis-a110076.R1.H1 uses the same prime identity
and Nat.le_findGreatest. Both are proved here from the pinned imports. -/
lemma single_prime {p : ℕ} (hp : Nat.Prime p) : sigma 1 p = p+1 := by
  have h := sigma_one_apply_prime_pow (i:=1) hp
  simpa [Finset.sum_range_succ,Nat.add_comm] using h

lemma certify {n x : ℕ} (hx : 0 < x) (hl : x ≤ 10^n) (hs : sigma 1 x = 10^n) :
    0 < a n :=
  hx.trans_le (Nat.le_findGreatest (P:=fun x => sigma 1 x = 10^n) hl hs)

lemma prime_list (L : List ℕ) (h : ∀ p ∈ L, Nat.Prime p) (hd : L.Nodup) :
    0 < L.prod ∧ L.prod ≤ (L.map (· + 1)).prod ∧
    sigma 1 L.prod = (L.map (· + 1)).prod ∧
    ∀ p : ℕ, Nat.Prime p → p ∉ L → p.Coprime L.prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.nodup_cons] at hd
    have hp := h p (by simp)
    obtain ⟨hx,hy,hz,hw⟩ := ih (fun r hr => h _ (by simp [hr])) hd.2
    rw [List.prod_cons, List.map_cons,List.prod_cons,
      isMultiplicative_sigma.map_mul_of_coprime (hw p hp hd.1),single_prime hp,hz]
    refine ⟨Nat.mul_pos hp.pos hx,Nat.mul_le_mul (Nat.le_succ _) hy,rfl,?_⟩
    intro q hq hn
    simp only [List.mem_cons,not_or] at hn
    exact ((Nat.coprime_primes hq hp).mpr hn.1).mul_right (hw q hq hn.2)

lemma prime_seed {n : ℕ} (L : List ℕ) (hp : ∀ p ∈ L, Nat.Prime p) (hd : L.Nodup)
    (he : (L.map (· + 1)).prod = 10^n) : 0 < a n := by
  obtain ⟨hx,hy,hz,_⟩ := prime_list L hp hd
  exact certify hx (hy.trans_eq he) (hz.trans he)

lemma basic_primes : ∀ p ∈ ([3, 7, 19, 31, 79, 127, 199, 499, 1249, 1279, 1999, 4999, 5119, 12799, 20479, 31249, 49999] : List ℕ), Nat.Prime p ∧ p < 50000 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxHeartbeats 1800000 in
lemma base_region {x y : ℕ} (hs : 12 ≤ x+y) (hb : x+y ≤ 48)
    (hx : 3*x ≤ 4*y) (hy : 3*y ≤ 4*x) :
    ∃ L : List ℕ, L.Nodup ∧ (∀ p ∈ L, Nat.Prime p ∧ p < 50000) ∧
      (L.map (· + 1)).prod = 2^x * 5^y := by
  -- Row k-12 lists the witnesses at total k, in increasing order
  -- of the first exponent, starting at the ceiling of 3k/7.
  let table : List (List (List ℕ)) := [
    [[199,4999]],
    [[7,19,31249],[19,199,499]],
    [[499,49999],[1999,4999],[79,49999]],
    [[7,199,31249],[7,499,4999]],
    [[4999,49999],[1999,49999],[1279,31249]],
    [[199,499,4999],[79,499,4999]],
    [[7,19,499,31249],[3,4999,49999],[12799,31249]],
    [[499,1999,4999],[199,1999,4999]],
    [[7,199,499,31249],[19,199,499,4999],[7,199,499,4999]],
    [[499,4999,49999],[199,4999,49999],[79,4999,49999],
     [79,1999,49999]],
    [[7,199,4999,31249],[7,79,4999,31249],[79,199,499,4999]],
    [[3,1999,4999,31249],[1999,4999,49999],[127,31249,49999],
     [1279,1999,31249]],
    [[79,199,4999,31249],[199,499,1999,4999],[79,499,1999,4999]],
    [[3,1999,31249,49999],[7,19,199,4999,31249],[1279,31249,49999],
     [1999,12799,31249]],
    [[79,1999,4999,31249],[79,499,4999,49999],[79,199,4999,49999]],
    [[7,199,499,4999,31249],[7,79,499,4999,31249],[12799,31249,49999],
     [5119,31249,49999]],
    [[79,4999,31249,49999],[499,1999,4999,49999],[199,1999,4999,49999],
     [79,1999,4999,49999],[31,1999,4999,49999]],
    [[79,199,499,4999,31249],[7,199,1999,4999,31249],[7,79,1999,4999,31249],
     [3,12799,31249,49999]],
    [[3,199,4999,31249,49999],[1249,1279,31249,49999],[127,4999,31249,49999],
     [127,1999,31249,49999],[499,1279,4999,49999]],
    [[79,499,1999,4999,31249],[79,199,1999,4999,31249],[79,199,499,4999,49999],
     [7,199,1999,4999,49999]],
    [[3,1999,4999,31249,49999],[1249,12799,31249,49999],[1279,4999,31249,49999],
     [1279,1999,31249,49999],[499,4999,12799,49999]],
    [[79,199,4999,31249,49999],[199,499,1999,4999,49999],[79,499,1999,4999,49999],
     [79,199,1999,4999,49999]],
    [[19,199,499,1999,4999,31249],[7,199,499,1999,4999,31249],[4999,12799,31249,49999],
     [1999,12799,31249,49999],[1999,5119,31249,49999]],
    [[199,1999,4999,31249,49999],[79,1999,4999,31249,49999],[31,1999,4999,31249,49999],
     [127,199,4999,31249,49999],[79,127,4999,31249,49999],[127,499,1999,4999,49999]],
    [[79,199,1249,1999,4999,31249],[79,199,499,1999,4999,31249],[7,79,199,4999,31249,49999],
     [3,4999,12799,31249,49999],[4999,20479,31249,49999]],
    [[3,499,1999,4999,31249,49999],[1249,1279,4999,31249,49999],[499,1279,4999,31249,49999],
     [127,1999,4999,31249,49999],[79,1279,4999,31249,49999],[499,1279,1999,4999,49999]],
    [[79,199,499,4999,31249,49999],[7,199,1999,4999,31249,49999],[7,79,1999,4999,31249,49999],
     [79,199,499,1999,4999,49999],[31,199,499,1999,4999,49999]],
    [[7,199,499,1249,1999,4999,31249],[1249,4999,12799,31249,49999],[499,4999,12799,31249,49999],
     [1279,1999,4999,31249,49999],[79,4999,12799,31249,49999],[499,1999,4999,12799,49999]],
    [[79,499,1999,4999,31249,49999],[79,199,1999,4999,31249,49999],[31,199,1999,4999,31249,49999],
     [31,79,1999,4999,31249,49999],[79,127,199,4999,31249,49999]],
    [[79,199,499,1249,1999,4999,31249],[19,79,199,499,4999,31249,49999],[3,1249,4999,12799,31249,49999],
     [1999,4999,12799,31249,49999],[1999,4999,5119,31249,49999],[1249,1279,12799,31249,49999]],
    [[3,199,1249,1999,4999,31249,49999],[499,1249,1279,4999,31249,49999],[127,1249,1999,4999,31249,49999],
     [127,499,1999,4999,31249,49999],[127,199,1999,4999,31249,49999],[79,127,1999,4999,31249,49999],
     [31,127,1999,4999,31249,49999]],
    [[19,199,499,1999,4999,31249,49999],[7,199,499,1999,4999,31249,49999],[7,79,499,1999,4999,31249,49999],
     [7,79,199,1999,4999,31249,49999],[3,1999,4999,12799,31249,49999],[1999,4999,20479,31249,49999]],
    [[7,19,199,499,1249,4999,31249,49999],[499,1249,4999,12799,31249,49999],[1249,1279,1999,4999,31249,49999],
     [499,1279,1999,4999,31249,49999],[199,1279,1999,4999,31249,49999],[79,1279,1999,4999,31249,49999],
     [31,1279,1999,4999,31249,49999]],
    [[79,199,1249,1999,4999,31249,49999],[79,199,499,1999,4999,31249,49999],[31,199,499,1999,4999,31249,49999],
     [31,79,499,1999,4999,31249,49999],[31,79,199,1999,4999,31249,49999],[7,127,199,1999,4999,31249,49999]],
    [[19,79,199,499,1249,4999,31249,49999],[7,79,199,499,1249,4999,31249,49999],[1249,1999,4999,12799,31249,49999],
     [499,1999,4999,12799,31249,49999],[199,1999,4999,12799,31249,49999],[79,1999,4999,12799,31249,49999],
     [31,1999,4999,12799,31249,49999]],
    [[3,79,499,1249,1999,4999,31249,49999],[127,499,1249,1999,4999,31249,49999],[127,199,1249,1999,4999,31249,49999],
     [127,199,499,1999,4999,31249,49999],[79,127,499,1999,4999,31249,49999],[79,127,199,1999,4999,31249,49999]],
    [[7,199,499,1249,1999,4999,31249,49999],[7,79,499,1249,1999,4999,31249,49999],[19,79,199,499,1999,4999,31249,49999],
     [3,1249,1999,4999,12799,31249,49999],[1249,1999,4999,20479,31249,49999],[1249,1279,4999,12799,31249,49999],
     [499,1279,4999,12799,31249,49999]]]
  have h : ∀ i j : Fin 28, 12 ≤ i.val+j.val → i.val+j.val ≤ 48 →
      3*i.val ≤ 4*j.val → 3*j.val ≤ 4*i.val →
      let k := i.val+j.val
      let L := (table.getD (k-12) []).getD (i.val-(3*k+6)/7) []
      L.Nodup ∧ (∀ p ∈ L, p ∈ ([3, 7, 19, 31, 79, 127, 199, 499, 1249, 1279, 1999, 4999, 5119, 12799, 20479, 31249, 49999] : List ℕ)) ∧
        (L.map (· + 1)).prod = 2^i.val * 5^j.val := by
    unfold table
    decide +kernel
  obtain ⟨hd,hp,hm⟩ := h ⟨x,by omega⟩ ⟨y,by omega⟩ hs hb hx hy
  exact ⟨_,hd,fun p hl => basic_primes p (hp p hl),hm⟩

/-- If at every cutoff the total weight pays for all indices above 48,
choose an available entry of largest cost. Deleting it preserves the
same bounds through the new, smaller index. -/
lemma select_weight {α : Type} [DecidableEq α] (S : Finset α) (cost mass : α → ℕ)
    {s : ℕ} (hs : 48 < s)
    (h : ∀ i ≤ s, i ≤ 48 + ∑ p ∈ S.filter (fun z => cost z ≤ i), mass p) :
    ∃ p ∈ S, cost p ≤ s ∧ ∀ i ≤ s - mass p,
      i ≤ 48 + ∑ z ∈ (S.erase p).filter (fun z => cost z ≤ i), mass z := by
  let E (u) := S.filter fun z => cost z ≤ u
  have he : (E s).Nonempty := by
    by_contra hem
    have hh : s ≤ 48 + ∑ p ∈ E s, mass p := h s le_rfl
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at hh
    omega
  obtain ⟨p,hp,hmax⟩ := exists_max_image (E s) cost he
  obtain ⟨hS,hc⟩ := mem_filter.mp hp
  refine ⟨p,hS,hc,?_⟩
  intro i hi
  by_cases hu : cost p ≤ i
  · have heq : E s = insert p ((S.erase p).filter fun z => cost z ≤ i) := by
      ext z
      by_cases hz : z = p
      · subst z
        simp [hp]
      · simp only [E,mem_filter,mem_insert,mem_erase,hz,false_or]
        exact ⟨fun h' => ⟨⟨hz,h'.1⟩,(hmax _ (mem_filter.mpr h')).trans hu⟩,
          fun h' => ⟨h'.1.2,h'.2.trans (by omega)⟩⟩
    have hh : s ≤ 48 + ∑ z ∈ E s, mass z := h _ le_rfl
    rw [heq,sum_insert (by simp)] at hh
    omega
  · have heq : (S.erase p).filter (fun z => cost z ≤ i) = E i := by
      ext z
      by_cases hz : z = p
      · subst z
        simp [E,hu]
      simp [E,hz]
    rw [heq]
    exact h i (by omega)

lemma stay_in_sector {x y e f : ℕ} (hs : 48 < x+y)
    (hxy : y ≤ x) (hx : 3*x ≤ 4*y)
    (hp : 0 < e+f) (hr : 4*f ≤ 3*e) (he : 8*e-6*f ≤ x+y) :
    e ≤ x ∧ f ≤ y ∧ 12 ≤ (x-e)+(y-f) ∧ (x-e)+(y-f) < x+y ∧
    3*(x-e) ≤ 4*(y-f) ∧ 3*(y-f) ≤ 4*(x-e) := by omega

lemma shift_unique {x y u v : ℕ} (he : 2^x*5^y-1=2^u*5^v-1) :
    x = u ∧ y = v := by
  have h₁ : 0 < (2:ℕ)^x*5^y := by positivity
  have h₂ : 0 < (2:ℕ)^u*5^v := by positivity
  have h : 2^x*5^y=2^u*5^v := by omega
  have aux (a b c d : ℕ) (heq : 2^a*5^b=2^c*5^d) : c ≤ a := by
    by_contra! hlt
    obtain ⟨j,hj⟩ : ∃ j, c=a+(j+1) := ⟨c-a-1,by omega⟩
    rw [hj,pow_add, mul_assoc] at heq
    have ht := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^a) heq
    rw [pow_succ, Nat.mul_comm (2^j),mul_assoc] at ht
    have ho := congrArg (· % 2) ht
    simp [Nat.pow_mod] at ho
  have hxu := le_antisymm (aux u v x y h.symm) (aux x y u v h)
  subst u
  refine ⟨rfl,?_⟩
  have h' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^x) h
  exact (Nat.pow_right_injective (by decide : 2 ≤ 5)) h'

/-- Fill the whole sector using two independent supplies. Keeping the
entries used in an actual subset prevents reusing any prime. -/
lemma sector_fill (s : ℕ) :
    ∀ (x y : ℕ), x+y=s → 12 ≤ s → 3*x ≤ 4*y → 3*y ≤ 4*x →
    ∀ S T : Finset (ℕ × ℕ),
    (∀ p ∈ S, 0 < p.1+p.2 ∧ 4*p.2 ≤ 3*p.1) →
    (∀ p ∈ T, 0 < p.1+p.2 ∧ 4*p.1 ≤ 3*p.2) →
    (∀ i ≤ s, i ≤ 48 + ∑ p ∈ S.filter (fun z => 8*z.1-6*z.2 ≤ i), (p.1+p.2)) →
    (∀ i ≤ s, i ≤ 48 + ∑ p ∈ T.filter (fun z => 8*z.2-6*z.1 ≤ i), (p.1+p.2)) →
    ∃ U ⊆ S ∪ T, ∃ u v : ℕ, 12 ≤ u+v ∧ u+v ≤ 48 ∧ 3*u ≤ 4*v ∧ 3*v ≤ 4*u ∧
      x = u + ∑ z ∈ U, z.1 ∧ y = v + ∑ z ∈ U, z.2 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x y he hs hx hy S T hS hT h₁ h₂
    subst s
    by_cases h : x+y ≤ 48
    · exact ⟨∅,empty_subset _,x,y,hs,h,hx,hy,by simp,by simp⟩
    have hl := lt_of_not_ge h
    rcases le_total y x with hxy | hyx
    · obtain ⟨p,hp,hc,hrem⟩ := select_weight S (fun z => 8*z.1-6*z.2)
        (fun z => z.1+z.2) hl h₁
      obtain ⟨hpos,hr⟩ := hS p hp
      obtain ⟨hp₁,hp₂,hlo,hu,hx',hy'⟩ := stay_in_sector hl hxy hx hpos hr hc
      obtain ⟨U,hU,u,v,ha,hb,hd,hg,hxv,hyv⟩ := ih _ hu _ _ rfl hlo hx' hy' (S.erase p) T
        (fun z hz => hS _ (mem_erase.mp hz).2) hT (fun i hi => hrem i (by omega))
        (fun i hi => h₂ i (hi.trans hu.le))
      have hn : p ∉ U := by
        intro hu'
        rcases mem_union.mp (hU hu') with hl | hl
        · exact notMem_erase _ _ hl
        · obtain ⟨_,ht⟩ := hT p hl
          omega
      refine ⟨insert p U,insert_subset (mem_union_left T hp)
        (hU.trans (union_subset_union (erase_subset _ _) (Subset.refl _))),u,v,
        ha,hb,hd,hg,?_,?_⟩ <;> rw [sum_insert hn] <;> omega
    · obtain ⟨p,hp,hc,hrem⟩ := select_weight T (fun z => 8*z.2-6*z.1)
        (fun z => z.1+z.2) hl h₂
      obtain ⟨hpos,hr⟩ := hT p hp
      obtain ⟨hp₂,hp₁,hlo,hu,hy',hx'⟩ := stay_in_sector (x:=y) (y:=x) (e:=p.2) (f:=p.1) (by omega) hyx hy (by omega) hr (by omega)
      have hu' : (x-p.1)+(y-p.2) < x+y := by omega
      obtain ⟨U,hU,u,v,ha,hb,hd,hg,hxv,hyv⟩ := ih _ hu' _ _ rfl (by omega) hx' hy' S
        (T.erase p) hS (fun z hz => hT _ (mem_erase.mp hz).2)
        (fun i hi => h₁ i (hi.trans hu'.le)) (fun i hi => hrem i (by omega))
      have hn : p ∉ U := by
        intro h
        rcases mem_union.mp (hU h) with hl | hl
        · obtain ⟨_,ht⟩ := hS p hl
          omega
        · exact notMem_erase _ _ hl
      refine ⟨insert p U,insert_subset (mem_union_right S hp)
        (hU.trans (union_subset_union (Subset.refl _) (erase_subset _ _))),u,v,
        ha,hb,hd,hg,?_,?_⟩ <;> rw [sum_insert hn] <;> omega

/-- Turn a subset of distinct exponent pairs into a list of distinct
primes, reserving primes below 50000 for the starting region. -/
lemma append_points (L : List ℕ) (hd : L.Nodup)
    (hL : ∀ p ∈ L, Nat.Prime p ∧ p < 50000)
    (U : Finset (ℕ × ℕ))
    (hp : ∀ z ∈ U, 50000 ≤ 2^z.1 * 5^z.2 - 1 ∧ Nat.Prime (2^z.1 * 5^z.2 - 1)) :
    ∃ K : List ℕ, K.Nodup ∧ (∀ p ∈ K, Nat.Prime p) ∧
    (∀ p ∈ K, p < 50000 ∨ ∃ z ∈ U, p = 2^z.1 * 5^z.2 - 1) ∧
    (K.map (· + 1)).prod = (L.map (· + 1)).prod *
      (2^(∑ z ∈ U, z.1) * 5^(∑ z ∈ U, z.2)) := by
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨L,hd,fun p h => (hL p h).1,fun p h => Or.inl (hL p h).2,by simp⟩
  | @insert a U ha ih =>
    obtain ⟨K,hn,hprime,hmem,hprod⟩ :=
      ih (fun z hz => hp z (mem_insert_of_mem hz))
    let p := 2^a.1 * 5^a.2 - 1
    have hpeq : p+1 = 2^a.1 * 5^a.2 := Nat.sub_add_cancel (show 0 < 2^a.1*5^a.2 by positivity)
    obtain ⟨hb,hpr⟩ := hp a (mem_insert_self a U)
    have hnot : p ∉ K := by
      intro he
      rcases hmem p he with hs | ⟨z,hz,hz'⟩
      · exact not_lt.mpr hb hs
      · have hv := shift_unique (x:=a.1) (y:=a.2) hz'
        exact ha ((Prod.ext hv.1 hv.2 : a=z).symm ▸ hz)
    refine ⟨p::K,List.nodup_cons.mpr ⟨hnot,hn⟩,?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hpr
      · exact hprime _ ht
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Or.inr ⟨a,mem_insert_self _ _,rfl⟩
      rcases hmem t ht with he | ⟨z,hz,hz'⟩
      · exact Or.inl he
      · exact Or.inr ⟨z,mem_insert_of_mem hz,hz'⟩
    · rw [List.map_cons,List.prod_cons,hpeq,hprod,sum_insert ha,sum_insert ha,pow_add,pow_add]
      ring

lemma from_supply (n : ℕ) (hn : 5 < n)
    (S T : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 4*p.2 ≤ 3*p.1 ∧ 50000 ≤ 2^p.1 * 5^p.2 - 1 ∧
      Nat.Prime (2^p.1 * 5^p.2 - 1))
    (hT : ∀ p ∈ T, 4*p.1 ≤ 3*p.2 ∧ 50000 ≤ 2^p.1 * 5^p.2 - 1 ∧
      Nat.Prime (2^p.1 * 5^p.2 - 1))
    (h₁ : ∀ i ≤ 2*n, i ≤ 48 + ∑ p ∈ S.filter (fun z => 8*z.1-6*z.2 ≤ i), (p.1+p.2))
    (h₂ : ∀ i ≤ 2*n, i ≤ 48 + ∑ p ∈ T.filter (fun z => 8*z.2-6*z.1 ≤ i), (p.1+p.2)) :
    0 < a n := by
  have hpos (x y : ℕ) (h : 50000 ≤ 2^x*5^y-1) : 0 < x+y := by
    by_contra! hh
    rw [show x=0 by omega,show y=0 by omega] at h
    norm_num at h
  obtain ⟨U,hU,u,v,ha,hb,hc,hd,hx,hy⟩ :=
    sector_fill (2*n) n n (by omega) (by omega) (by omega) (by omega) S T
      (fun p hp => ⟨hpos _ _ (hS p hp).2.1,(hS p hp).1⟩)
      (fun p hp => ⟨hpos _ _ (hT p hp).2.1,(hT p hp).1⟩) h₁ h₂
  obtain ⟨L,hL,hP,hE⟩ := base_region ha hb hc hd
  obtain ⟨K,hK,hQ,_,hF⟩ := append_points L hL hP U (by
    intro p hp
    exact (mem_union.mp (hU hp)).elim (fun h => (hS _ h).2) (fun h => (hT _ h).2))
  apply prime_seed K hQ hK
  calc
    _ = (2^u * 5^v) * (2^(∑ z ∈ U, z.1) * 5^(∑ z ∈ U, z.2)) := by rw [hF,hE]
    _ = 2^(u + ∑ z ∈ U, z.1) * 5^(v + ∑ z ∈ U, z.2) := by rw [pow_add,pow_add]; ring
    _ = 10^n := by rw [← hx,← hy,← mul_pow]; norm_num

/-- Trace identities used in the classical Lucas N+1 primality certificate. -/
lemma trace_two {R : Type} [CommRing R] {u v : R} (h : u*v = 1) :
    u^2+v^2 = (u+v)^2-2 := by
  linear_combination -2 * h

lemma trace_five {R : Type} [CommRing R] {u v : R} (h : u*v = 1) :
    u^5+v^5 = (u+v)^5 - 5*(u+v)^3 + 5*(u+v) := by
  calc
    _ = (u+v)^5 - 5*(u*v)*(u+v)^3 + 5*(u*v)^2*(u+v) := by ring
    _ = _ := by rw [h]; ring

lemma trace_iterate {R : Type} [CommRing R] {N : ℕ} (hN : 2 ≤ N) (hm : (N:R)=0)
    {u v : R} {t : ℕ} (h : u*v=1) (ht : u+v=(t:R)) (a b : ℕ) :
    let A := fun x : ℕ => (x^2+(N-2))%N
    let B := fun x : ℕ => (x^5+(N-1)*(5*x^3)+5*x)%N
    u^(2^a * 5^b)+v^(2^a * 5^b) = ((A^[a] (B^[b] t) : ℕ):R) := by
  intro A B
  have hm' (x : ℕ) : ((x%N:ℕ):R)=(x:R) := by
    have hh := congrArg (fun n : ℕ => (n:R)) (Nat.mod_add_div x N)
    simpa only [Nat.cast_add,Nat.cast_mul,hm,zero_mul,add_zero] using hh
  have hb (b : ℕ) : u^(5^b)+v^(5^b) = ((B^[b] t : ℕ):R) := by
    induction b with
    | zero => simpa using ht
    | succ b ih =>
      have hv : u^(5^b)*v^(5^b)=1 := by rw [← mul_pow,h,one_pow]
      rw [pow_succ, pow_mul,pow_mul,trace_five hv,ih,Function.iterate_succ_apply']
      dsimp only [B]
      rw [hm',Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast
      rw [hm]
      ring
  induction a with
  | zero => simpa using hb b
  | succ a ih =>
    let n := 2^a * 5^b
    have hv : u^n*v^n=1 := by rw [← mul_pow,h,one_pow]
    rw [show 2^(a+1)*5^b = n*2 by unfold n; ring,pow_mul u n 2,pow_mul v n 2,trace_two hv]
    unfold n
    rw [ih,Function.iterate_succ_apply']
    dsimp only [A]
    rw [hm',Nat.cast_add,Nat.cast_sub hN]
    push_cast
    rw [hm]
    ring

lemma trace_roots (d t : ℕ) :
    let R := QuadraticAlgebra (ZMod d) (-1) (t : ZMod d)
    ∃ u v : R, u*v=1 ∧ u+v=(t:R) := by
  intro R
  refine ⟨⟨0,1⟩,⟨t,-1⟩,?_,?_⟩
  · ext <;> dsimp [R] <;> simp <;> rfl
  · ext <;> dsimp [R] <;> simp

lemma trace_order {R : Type} [CommRing R] {U W : R}
    (hone : U*W=1) (hne : U+W ≠ 0) (h5 : U^5+W^5=0)
    (h2 : (2:R)≠0) :
    U^20=1 ∧ U^10≠1 ∧ U^4≠1 := by
  have ht : U^10 + 1 = 0 := by
    calc
      U^10 + 1 = U^10 + (U*W)^5 := by rw [hone,one_pow]
      _ = U^5*(U^5+W^5) := by ring
      _ = 0 := by rw [h5,mul_zero]
  have ht' : U^10 = -1 := eq_neg_of_add_eq_zero_left ht
  refine ⟨?_,?_,?_⟩
  · rw [show 20=10*2 by decide,pow_mul,ht']; norm_num
  · intro hd
    rw [hd] at ht
    apply h2
    simpa [one_add_one_eq_two] using ht
  · intro hu
    have hw : W^4=1 := by
      have h : U^4*W^4=1 := by rw [← mul_pow,hone,one_pow]
      simpa [hu] using h
    apply hne
    rw [show 5=4+1 by decide,pow_succ U 4,pow_succ W 4,hu,hw,one_mul,one_mul] at h5
    exact h5

lemma trace_large {R : Type} [CommRing R] [Finite R] {u v : R} {a b : ℕ}
    (hu : u*v=1)
    (hV : u^(2^a*5^b) + v^(2^a*5^b) ≠ 0)
    (h5 : (u^(2^a*5^b))^5 + (v^(2^a*5^b))^5 = 0) (h2 : (2:R) ≠ 0) :
    2^(a+2)*5^(b+1) ≤ Nat.card R := by
  let m := 2^a*5^b
  obtain ⟨ha,hb,hc⟩ := trace_order (by rw [← mul_pow,hu,one_pow]) hV h5 h2
  have he : 2^(a+2)*5^(b+1) = m*20 := by dsimp [m]; ring
  have ho : orderOf u = 2^(a+2)*5^(b+1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [he,pow_mul]; exact ha
    intro p hp hd
    rcases hp.dvd_mul.mp hd with h|h
    · have ep := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one
      rw [ep,he,show m*20=m*10*2 by ring,Nat.mul_div_cancel _ (by decide),pow_mul]
      exact hb
    · have ep := ((Nat.dvd_prime Nat.prime_five).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one
      rw [ep,he,show m*20=m*4*5 by ring,Nat.mul_div_cancel _ (by decide),pow_mul]
      exact hc
  rw [← ho]
  exact orderOf_le_card

lemma quad_ne (d t x : ℕ) (h : ¬ d ∣ x) :
    (x : QuadraticAlgebra (ZMod d) (-1) (t : ZMod d)) ≠ 0 := by
  intro h0
  apply h
  apply (ZMod.natCast_eq_zero_iff x d).mp
  simpa using congrArg QuadraticAlgebra.re h0

lemma quad_card (d t : ℕ) [NeZero d] :
    Nat.card (QuadraticAlgebra (ZMod d) (-1) (t : ZMod d)) = d^2 := by
  rw [Nat.card_congr (QuadraticAlgebra.equivProd _ _),Nat.card_prod,
    Nat.card_eq_fintype_card,ZMod.card,pow_two]

/-- A Lucas N+1 test specialized to the exponents of 2 and 5.
The trace for the last fifth power must vanish, and the preceding
trace must be a unit. A proper least prime divisor d would then give
an element of order N+1 in a ring with only d² elements. -/
lemma prime_by_trace (a b t : ℕ) :
    let N := 2^(a+2)*5^(b+1)-1
    let A := fun x : ℕ => (x^2+(N-2))%N
    let B := fun x : ℕ => (x^5+(N-1)*(5*x^3)+5*x)%N
    let V := A^[a] (B^[b] t)
    B V = 0 ∧ V.Coprime N → Nat.Prime N := by
  intro N A B V h
  have hn : 2^(a+2)*5^(b+1) = 2^a * 5^b * 20 := by ring
  have hn' : 0 < 2^a * 5^b := by positivity
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hsucc : N+1 = 2^(a+2)*5^(b+1) := by dsimp [N]; omega
  by_contra hpr
  let d := N.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdN : d ∣ N := Nat.minFac_dvd N
  have hds : d^2 ≤ N := Nat.minFac_sq_le_self (by omega) hpr
  have hd2 : ¬ d ∣ 2 := by
    intro hd'
    apply hd.ne_one
    apply Nat.dvd_one.mp
    apply (Nat.dvd_add_right hdN).mp
    rw [hsucc,hn]
    exact hd'.trans ⟨2^a * 5^b * 10,by ring⟩
  have hdV : ¬ d ∣ V := fun e => hd.ne_one ((h.2.of_dvd_right hdN).symm.eq_one_of_dvd e)
  let : NeZero d := ⟨hd.ne_zero⟩
  let R := QuadraticAlgebra (ZMod d) (-1) (t : ZMod d)
  let : Finite R := Finite.of_equiv (ZMod d × ZMod d) (QuadraticAlgebra.equivProd _ _).symm
  have hmod : (N:R)=0 := by
    unfold R
    ext <;> simp [(ZMod.natCast_eq_zero_iff N d).mpr hdN]
  obtain ⟨u,v,hu,hv⟩ := trace_roots d t
  have hV : u^(2^a*5^b)+v^(2^a*5^b) = (V:R) := trace_iterate hN hmod hu hv a b
  have h5 : (u^(2^a*5^b))^5 + (v^(2^a*5^b))^5 = 0 := by
    have hp : u^(2^a*5^b)*v^(2^a*5^b) = 1 := by rw [← mul_pow,hu,one_pow]
    have hh := Nat.mod_add_div (V^5+(N-1)*(5*V^3)+5*V) N
    change B V + _ = _ at hh
    rw [h.1] at hh
    have hcast := congrArg (fun x : ℕ => (x:R)) hh
    unfold R at hcast hV hmod
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hmod,zero_mul,zero_add] at hcast
    rw [Nat.cast_sub (by omega : 1 ≤ N),hmod,Nat.cast_one] at hcast
    rw [trace_five hp,hV]
    convert hcast.symm using 1
    ring
  have h2 : (2:R) ≠ 0 := by simpa using quad_ne d t 2 hd2
  have hnv : u^(2^a*5^b)+v^(2^a*5^b) ≠ 0 := hV ▸ quad_ne d t V hdV
  have hbound : 2^(a+2)*5^(b+1) ≤ Nat.card R := trace_large hu hnv h5 h2
  have hc : Nat.card R = d^2 := quad_card d t
  omega

lemma fund_empty (P : ℕ × ℕ → Prop) (c : ℕ × ℕ → ℕ) :
    (∀ p ∈ (∅ : Finset (ℕ × ℕ)), P p) ∧
    ∀ i ≤ 48, i ≤ 48 + ∑ p ∈ (∅ : Finset (ℕ × ℕ)).filter (fun p => c p ≤ i), (p.1+p.2) := by
  simp

lemma fund_insert {P : ℕ × ℕ → Prop} {c : ℕ × ℕ → ℕ} {M : ℕ}
    {S : Finset (ℕ × ℕ)}
    (h : (∀ p ∈ S, P p) ∧ ∀ i ≤ M, i ≤ 48 + ∑ p ∈ S.filter (fun p => c p ≤ i), (p.1+p.2))
    (p : ℕ × ℕ) (hp : p ∉ S) (hc : c p ≤ M+1) (hP : P p) :
    (∀ z ∈ insert p S, P z) ∧
    ∀ i ≤ M+(p.1+p.2), i ≤ 48 + ∑ z ∈ (insert p S).filter (fun z => c z ≤ i), (z.1+z.2) := by
  constructor
  · rw [Finset.forall_mem_insert]
    exact ⟨hP,h.1⟩
  intro i hi
  by_cases hiM : i ≤ M
  · apply (h.2 i hiM).trans
    apply Nat.add_le_add_left
    apply sum_le_sum_of_subset
    exact filter_subset_filter _ (subset_insert _ _)
  · have he : c p ≤ i := by omega
    rw [filter_insert,if_pos he,sum_insert (fun hh => hp (mem_filter.mp hh).1)]
    have hsub : S.filter (fun z => c z ≤ M) ⊆ S.filter (fun z => c z ≤ i) :=
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.trans (by omega)⟩
    have hb : M ≤ 48 + ∑ z ∈ S.filter (fun z => c z ≤ i), (z.1+z.2) :=
      (h.2 M le_rfl).trans (Nat.add_le_add_left (sum_le_sum_of_subset hsub) 48)
    omega

/-- A compact certificate step. Offsets a+2 and b+1 keep the final
two doublings and the last fifth power available to the order test. -/
lemma insert_trace {D : ℕ × ℕ → Prop} [DecidablePred D] {c : ℕ × ℕ → ℕ}
    {S : Finset (ℕ × ℕ)} {L M : ℕ}
    (h : (∀ p ∈ S, (D p ∧ 50000 ≤ 2^p.1*5^p.2-1 ∧ Nat.Prime (2^p.1*5^p.2-1)) ∧ p.1+p.2 ≤ L) ∧
      ∀ i ≤ M, i ≤ 48 + ∑ p ∈ S.filter (fun p => c p ≤ i), (p.1+p.2))
    (a b t : ℕ)
    (hc :
      let p := (a+2,b+1)
      let N := 2^(a+2)*5^(b+1)-1
      let A := fun x : ℕ => (x^2+(N-2))%N
      let B := fun x : ℕ => (x^5+(N-1)*(5*x^3)+5*x)%N
      let V := A^[a] (B^[b] t)
      p ∉ S ∧ c p ≤ M+1 ∧ D p ∧ 50000 ≤ N ∧ p.1+p.2 ≤ L ∧ B V = 0 ∧ V.Coprime N) :
    (∀ p ∈ insert (a+2,b+1) S,
      (D p ∧ 50000 ≤ 2^p.1*5^p.2-1 ∧ Nat.Prime (2^p.1*5^p.2-1)) ∧ p.1+p.2 ≤ L) ∧
    ∀ i ≤ M+((a+2)+(b+1)), i ≤ 48 +
      ∑ p ∈ (insert (a+2,b+1) S).filter (fun p => c p ≤ i), (p.1+p.2) := by
  obtain ⟨hn,ht,hd,hb,hl,hcert⟩ := hc
  exact fund_insert h (a+2,b+1) hn ht ⟨⟨hd,hb,prime_by_trace a b t hcert⟩,hl⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3200000 in
lemma seed_S :
    ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, (4*p.2 ≤ 3*p.1 ∧ 50000 ≤ 2^p.1 * 5^p.2 - 1 ∧ Nat.Prime (2^p.1 * 5^p.2 - 1)) ∧ p.1+p.2 ≤ 6888) ∧
    ∀ i ≤ 21187, i ≤ 48 + ∑ p ∈ S.filter (fun p => 8*p.1-6*p.2 ≤ i), (p.1+p.2) := by
  have h0 := fund_empty
    (fun p : ℕ × ℕ => (4*p.2 ≤ 3*p.1 ∧ 50000 ≤ 2^p.1 * 5^p.2 - 1 ∧ Nat.Prime (2^p.1 * 5^p.2 - 1)) ∧ p.1+p.2 ≤ 6888)
    (fun p => 8*p.1-6*p.2)
  have h1 := insert_trace h0 9 7 4 (by decide +kernel)
  have h2 := insert_trace h1 6 4 4 (by decide +kernel)
  have h3 := insert_trace h2 9 1 12 (by decide +kernel)
  have h4 := insert_trace h3 24 18 4 (by decide +kernel)
  have h5 := insert_trace h4 27 19 4 (by decide +kernel)
  have h6 := insert_trace h5 49 37 4 (by decide +kernel)
  have h7 := insert_trace h6 66 46 4 (by decide +kernel)
  have h8 := insert_trace h7 101 75 4 (by decide +kernel)
  have h9 := insert_trace h8 127 87 4 (by decide +kernel)
  have h10 := insert_trace h9 140 80 10 (by decide +kernel)
  have h11 := insert_trace h10 156 66 4 (by decide +kernel)
  have h12 := insert_trace h11 151 69 4 (by decide +kernel)
  have h13 := insert_trace h12 190 34 4 (by decide +kernel)
  have h14 := insert_trace h13 204 28 4 (by decide +kernel)
  have h15 := insert_trace h14 217 15 4 (by decide +kernel)
  have h16 := insert_trace h15 577 423 4 (by decide +kernel)
  have h17 := insert_trace h16 837 625 4 (by decide +kernel)
  have h18 := insert_trace h17 1214 906 12 (by decide +kernel)
  have h19 := insert_trace h18 1140 482 10 (by decide +kernel)
  have h20 := insert_trace h19 1323 373 12 (by decide +kernel)
  have h21 := insert_trace h20 1322 190 4 (by decide +kernel)
  have h22 := insert_trace h21 1321 451 4 (by decide +kernel)
  have h23 := insert_trace h22 1320 218 11 (by decide +kernel)
  have h24 := insert_trace h23 1318 82 10 (by decide +kernel)
  have h25 := insert_trace h24 1318 448 4 (by decide +kernel)
  have h26 := insert_trace h25 1317 167 4 (by decide +kernel)
  have h27 := insert_trace h26 1316 308 4 (by decide +kernel)
  exact ⟨_,h27⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3200000 in
lemma seed_T :
    ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, (4*p.1 ≤ 3*p.2 ∧ 50000 ≤ 2^p.1 * 5^p.2 - 1 ∧ Nat.Prime (2^p.1 * 5^p.2 - 1)) ∧ p.1+p.2 ≤ 6888) ∧
    ∀ i ≤ 20665, i ≤ 48 + ∑ p ∈ S.filter (fun p => 8*p.2-6*p.1 ≤ i), (p.1+p.2) := by
  have h0 := fund_empty
    (fun p : ℕ × ℕ => (4*p.1 ≤ 3*p.2 ∧ 50000 ≤ 2^p.1 * 5^p.2 - 1 ∧ Nat.Prime (2^p.1 * 5^p.2 - 1)) ∧ p.1+p.2 ≤ 6888)
    (fun p => 8*p.2-6*p.1)
  have h1 := insert_trace h0 6 10 4 (by decide +kernel)
  have h2 := insert_trace h1 7 13 9 (by decide +kernel)
  have h3 := insert_trace h2 8 16 4 (by decide +kernel)
  have h4 := insert_trace h3 18 28 4 (by decide +kernel)
  have h5 := insert_trace h4 10 24 4 (by decide +kernel)
  have h6 := insert_trace h5 29 45 4 (by decide +kernel)
  have h7 := insert_trace h6 52 72 4 (by decide +kernel)
  have h8 := insert_trace h7 73 103 4 (by decide +kernel)
  have h9 := insert_trace h8 94 136 4 (by decide +kernel)
  have h10 := insert_trace h9 92 126 4 (by decide +kernel)
  have h11 := insert_trace h10 69 161 4 (by decide +kernel)
  have h12 := insert_trace h11 59 165 4 (by decide +kernel)
  have h13 := insert_trace h12 29 203 4 (by decide +kernel)
  have h14 := insert_trace h13 35 191 4 (by decide +kernel)
  have h15 := insert_trace h14 6 224 4 (by decide +kernel)
  have h16 := insert_trace h15 372 512 4 (by decide +kernel)
  have h17 := insert_trace h16 562 762 4 (by decide +kernel)
  have h18 := insert_trace h17 262 574 10 (by decide +kernel)
  have h19 := insert_trace h18 306 574 10 (by decide +kernel)
  have h20 := insert_trace h19 163 573 4 (by decide +kernel)
  have h21 := insert_trace h20 259 571 4 (by decide +kernel)
  have h22 := insert_trace h21 303 571 11 (by decide +kernel)
  have h23 := insert_trace h22 346 754 4 (by decide +kernel)
  have h24 := insert_trace h23 289 751 9 (by decide +kernel)
  have h25 := insert_trace h24 479 749 4 (by decide +kernel)
  have h26 := insert_trace h25 391 747 4 (by decide +kernel)
  have h27 := insert_trace h26 477 745 4 (by decide +kernel)
  have h28 := insert_trace h27 320 744 4 (by decide +kernel)
  have h29 := insert_trace h28 242 740 4 (by decide +kernel)
  have h30 := insert_trace h29 429 737 4 (by decide +kernel)
  have h31 := insert_trace h30 271 735 4 (by decide +kernel)
  have h32 := insert_trace h31 282 734 4 (by decide +kernel)
  have h33 := insert_trace h32 355 733 10 (by decide +kernel)
  exact ⟨_,h33⟩

lemma verified_range (n : ℕ) (h0 : 5<n) (h1 : n≤10332) : 0 < a n := by
  obtain ⟨S,hS,h₁⟩ := seed_S
  obtain ⟨T,hT,h₂⟩ := seed_T
  exact from_supply n h0 S T (fun p hp => (hS p hp).1) (fun p hp => (hT p hp).1)
    (fun i hi => h₁ i (by omega)) (fun i hi => h₂ i (by omega))

/-- Enough room through 3B lets one add any fresh point of
weight w > B with cost at most 3B. Since cost is at least 2w,
one then has enough room through 3w. The cutoff is allowed to
depend on the point found, and no two choices must line up. -/
lemma grow_fund {P : ℕ × ℕ → Prop} {c : ℕ × ℕ → ℕ} {L : ℕ}
    (hseed : ∃ S : Finset (ℕ × ℕ),
      (∀ p ∈ S, P p ∧ p.1+p.2 ≤ L) ∧
      ∀ i ≤ 3*L, i ≤ 48 + ∑ p ∈ S.filter (fun p => c p ≤ i), (p.1+p.2))
    (hnew : ∀ B ≥ L, ∃ p, P p ∧ B < p.1+p.2 ∧ 2*(p.1+p.2) ≤ c p ∧ c p ≤ 3*B)
    (s : ℕ) :
    ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, P p) ∧
      ∀ i ≤ s, i ≤ 48 + ∑ p ∈ S.filter (fun p => c p ≤ i), (p.1+p.2) := by
  have hg (j : ℕ) : ∃ B ≥ L+j, ∃ S : Finset (ℕ × ℕ),
      (∀ p ∈ S, P p ∧ p.1+p.2 ≤ B) ∧
      ∀ i ≤ 3*B, i ≤ 48 + ∑ p ∈ S.filter (fun p => c p ≤ i), (p.1+p.2) := by
    induction j with
    | zero => exact ⟨L,le_rfl,hseed⟩
    | succ j ih =>
      obtain ⟨B,hB,S,hS,h⟩ := ih
      obtain ⟨p,hp,hw,hlo,hhi⟩ := hnew B (by omega)
      have hnot : p ∉ S := fun hm => hw.not_ge (hS p hm).2
      have hh := fund_insert (P:=P) (c:=c) ⟨fun z hz => (hS z hz).1,h⟩ p hnot (by omega) hp
      refine ⟨p.1+p.2,by omega,insert p S,?_,fun i hi => hh.2 i (by omega)⟩
      intro z hz
      refine ⟨hh.1 z hz,?_⟩
      rcases mem_insert.mp hz with rfl|hz
      · exact le_rfl
      · exact (hS z hz).2.trans hw.le
  obtain ⟨B,hB,S,hS,h⟩ := hg s
  exact ⟨S,fun p hp => (hS p hp).1,fun i hi => h i (by omega)⟩

lemma large_shift {x y t : ℕ} (h : 2048 ≤ t) (hw : t < x+y) :
    50000 ≤ 2^x*5^y-1 := by
  have ha := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 16 ≤ x+y by omega)
  rw [pow_add] at ha
  have hb := Nat.mul_le_mul_left (2^x) (Nat.pow_le_pow_left (show 2 ≤ 5 by decide) y)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a110076_R1.H2 := by
  intro hs ht n hn
  by_cases hsmall : n ≤ 10332
  · exact verified_range n hn hsmall
  obtain ⟨S,hS,h₁⟩ := grow_fund
    (P:=fun p => 4*p.2 ≤ 3*p.1 ∧ 50000 ≤ 2^p.1*5^p.2 - 1 ∧ Nat.Prime (2^p.1*5^p.2 - 1))
    (c:=fun p => 8*p.1-6*p.2) (L:=6888)
    (by
      obtain ⟨W,hW,h⟩ := seed_S
      exact ⟨W,hW,fun i hi => h i (by omega)⟩)
    (by
      intro B hB
      obtain ⟨x,y,ha,hb,hc,hd⟩ := hs B hB
      exact ⟨(x,y),⟨ha,large_shift (by omega : 2048 ≤ B) hb,hd⟩,hb,
        by dsimp; omega,by dsimp; omega⟩) (2*n)
  obtain ⟨T,hT,h₂⟩ := grow_fund
    (P:=fun p => 4*p.1 ≤ 3*p.2 ∧ 50000 ≤ 2^p.1*5^p.2 - 1 ∧ Nat.Prime (2^p.1*5^p.2 - 1))
    (c:=fun p => 8*p.2-6*p.1) (L:=6888)
    (by
      obtain ⟨W,hW,h⟩ := seed_T
      exact ⟨W,hW,fun i hi => h i (by omega)⟩)
    (by
      intro B hB
      obtain ⟨x,y,ha,hb,hc,hd⟩ := ht B hB
      exact ⟨(x,y),⟨ha,large_shift (by omega : 2048 ≤ B) hb,hd⟩,hb,
        by dsimp; omega,by dsimp; omega⟩) (2*n)
  exact from_supply n hn S T hS hT h₁ h₂

end OMA.R_oeis_a110076_R1_H2_R1
