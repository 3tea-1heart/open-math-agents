import OMAReductions.R_oeis_a193072_R2_H2_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1 of step oeis-a193072.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1

open OMA.S_oeis_a193072 OMA.R_oeis_a193072_R2_H2_R1 ArithmeticFunction Finset

/-
Write A for the prime factors of n and a p for their exponents. The geometric
sums G p multiply to sigma 1 (n^2). If all their prime factors lie in A,
there is a prime w in A such that each q can occur at most 2 a(q) times in
that product, with one additional occurrence permitted at w.

A prime with a(p) = 1 is called simple. We rule out several families by
following divisors of G p, comparing products across subsets of A, and
bounding the contribution from simple primes that supply only one target.
The remaining tests use only iterated finite sets and prime divisibility.
The geometric sum criterion and numerator factorization used below are
from the parent reduction by @ddanila, PR 265448.
-/

/- If only 3 can be nonsimple and w = 3, it suffices to use a single prime
divisor d of the length at 3. For a fixed d, either new primes keep appearing
or the stabilized product must have a cube away from 3. -/
def H1 : Prop :=
  ∀ d : ℕ, d.Prime → 37 ≤ d →
    let G := fun p : ℕ => ∑ i ∈ range (if p = 3 then d else 3), p^i
    let step := fun T : Finset ℕ => T ∪ (∏ p ∈ T, G p).primeFactors
    ∀ k : ℕ, let Z := step^[k] {3}
             step Z = Z → ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q^3 ∣ ∏ p ∈ Z, G p

/- B records just the nonsimple primes other than one omitted prime r.
If w is not 3 we omit w, even when simple. Otherwise we omit the largest
nonsimple prime other than 3. The first orbit finds candidates for r before
its exponent e is known. Both the size bound K and the height bound for e
depend only on B, its exponents and the candidate r. Once e is restored,
the second orbit gives a finite test. It suffices to find a prime power
dividing the product with just one more occurrence than permitted. -/
def H2 : Prop :=
  ∀ (B : Finset ℕ) (a : ℕ → ℕ), B.Nonempty →
    (∀ p ∈ B, Nat.Prime p ∧ Odd p ∧ 2 ≤ a p) →
    let f := fun p : ℕ => if p ∈ B then a p else 1
    let G := fun (g : ℕ → ℕ) (p : ℕ) => ∑ i ∈ range (2*g p+1), p^i
    let step := fun (g : ℕ → ℕ) (T : Finset ℕ) => T ∪ (∏ p ∈ T, G g p).primeFactors
    let P := ∏ p ∈ B, G f p
    ∀ r ∈ (step f)^[2*f 3+5] B, r ∉ B → Nat.Prime r → 3 < r →
      let K := 2*(r+1+B.card+5*(2*f 3+1)+(∑ p ∈ B, (2*f p+1))+P.primeFactors.card)
      ∀ e : ℕ, 0 < e → (2*e+1).divisors.card ≤ K → r^(2*e+1) ≤ (K+2+r^2*P)^(7^K) →
        let g := fun p : ℕ => if p = r then e else f p
        let Z := (step g)^[2*f 3+3] (insert r B)
        Z.card ≤ K → step g Z = Z →
        ∀ w : ℕ, w = r ∨ (w = 3 ∧ 2 ≤ e ∧ 3 ∈ Z ∧ ∀ p ∈ B, p < r) →
          ∃ q : ℕ, q.Prime ∧ q^(2*g q + 1 + (if q = w then 1 else 0)) ∣ ∏ p ∈ Z, G g p


/- The product formula turns each forced divisor into a charge against a valuation. -/
theorem component_prod {n : ℕ} (hn : n ≠ 0) :
    sigma 1 (n^2) = ∏ p ∈ n.primeFactors, ∑ i ∈ range (2*n.factorization p+1), p^i := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
    Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]

private theorem count_obstruction {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hp : (sigma 1 (n^2) / (sigma 1 (n^2)).gcd (n^2)).Prime)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors)
    (h : ∀ p ∈ T, q ∣ ∑ i ∈ range (2*n.factorization p+1), p^i) :
    T.card ≤ 2*n.factorization q + 1 := by
  have hdiv : q^T.card ∣ sigma 1 (n^2) := by
    rw [component_prod hn, ← prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ h).trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)
  have he := reduced_numerator_factorization hn q
  have hl := (hq.pow_dvd_iff_le_factorization (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne').mp hdiv
  rw [hp.factorization, Finsupp.single_apply] at he
  split at he <;> omega

private theorem geom_transfer {p d k q : ℕ} (hq : q.Prime)
    (hd : d ∣ k) (h : q ∣ ∑ i ∈ range d, p^i) :
    q ∣ ∑ i ∈ range k, p^i := by
  rw [prime_dvd_geometric_sum_iff hq] at h ⊢
  exact h.imp (fun a => ⟨a.1, a.2.trans hd⟩) (fun a => ⟨a.1, a.2.trans hd⟩)

private theorem push_prime {n : ℕ} (hn : n ≠ 0)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    {p d q : ℕ} (hp : p ∈ n.primeFactors) (hq : q.Prime)
    (hd : d ∣ 2*n.factorization p+1) (h : q ∣ ∑ i ∈ range d, p^i) :
    q ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨hq, hq.dvd_of_dvd_pow (hc q hq ?_), hn⟩
  rw [component_prod hn]
  exact (geom_transfer hq hd h).trans (dvd_prod_of_mem _ hp)

private theorem contribution {n q p : ℕ} (hq : q.Prime)
    (hp : p % q = 1) (hd : q ∣ 2*n.factorization p+1) :
    q ∣ ∑ i ∈ range (2*n.factorization p+1), p^i :=
  (prime_dvd_geometric_sum_iff hq).mpr (.inl ⟨hp,hd⟩)

private theorem exact_residue {p q d : ℕ} (hq : q.Prime) (ho : orderOf (p : ZMod q) = d)
    (hd : 1 < d) : d ∣ q - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hne : (p : ZMod q) ≠ 0 := by
    intro he
    rw [he, orderOf_zero] at ho
    omega
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one hne

private theorem prop3 {n : ℕ} (hn : n ≠ 0)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    (ht : ∀ p ∈ n.primeFactors, 3 ∣ 2*n.factorization p+1)
    (hw : ∀ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors,
      orderOf (p : ZMod q) = 2*n.factorization p+1)
    (hA : n.primeFactors.Nonempty) : 3 ∈ n.primeFactors := by
  obtain ⟨p,hp⟩ := hA
  obtain ⟨q,hq,ho⟩ := hw p hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hl := ht p hp
  have hd := hl.trans (exact_residue hq' ho (by omega))
  have := hq'.two_le
  exact push_prime hn hc hq Nat.prime_three (dvd_refl _)
    (contribution Nat.prime_three (by omega : q % 3 = 1) (ht q hq))

private theorem forced_four {n : ℕ} (hn : n ≠ 0)
    (hp : (sigma 1 (n^2) / (sigma 1 (n^2)).gcd (n^2)).Prime)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    (h3 : 3 ∈ n.primeFactors)
    (ht : ∀ p ∈ n.primeFactors, p ∈ ({3,13,61,97,3169} : Finset ℕ) →
      3 ∣ 2*n.factorization p+1) : 2 ≤ n.factorization 3 := by
  have h13 : 13 ∈ n.primeFactors :=
    push_prime hn hc h3 (by decide) (ht 3 h3 (by decide)) (by decide)
  have h61 : 61 ∈ n.primeFactors :=
    push_prime hn hc h13 (by decide) (ht 13 h13 (by decide)) (by decide)
  have h97 : 97 ∈ n.primeFactors :=
    push_prime hn hc h61 (by decide) (ht 61 h61 (by decide)) (by decide)
  have h3169 : 3169 ∈ n.primeFactors :=
    push_prime hn hc h97 (by norm_num) (ht 97 h97 (by decide)) (by decide)
  let T : Finset ℕ := {13,61,97,3169}
  have hsub : T ⊆ n.primeFactors := by
    simp only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h13,h61,h97,h3169⟩
  have hcount := count_obstruction hn Nat.prime_three hp hsub (fun p hm => by
    apply contribution Nat.prime_three
    · simp only [T, mem_insert, mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl <;> decide
    · exact ht p (hsub hm) (mem_insert_of_mem hm))
  rw [show T.card = 4 from by decide] at hcount
  omega

private theorem nonsquarefree {n : ℕ} (ht : IsTerm n)
    (hk : 4 ≤ n.primeFactors.card)
    (hw : ∀ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors,
      orderOf (p : ZMod q) = 2*n.factorization p+1)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2) : ¬Squarefree n := by
  intro h
  have hn : n ≠ 0 := by obtain ⟨a,ha⟩ := ht.1; omega
  have hle := (Nat.squarefree_iff_factorization_le_one hn).mp h
  have hlen (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ∣ 2*n.factorization p+1 := by
    have hv := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
    have := hle p
    omega
  have h3 := prop3 hn hc hlen hw (Finset.card_pos.mp (by omega))
  have hl := forced_four hn ht.2.1 hc h3 (fun p h₁ _ => hlen p h₁)
  exact (Nat.not_le.mpr hl) (hle 3)
private theorem cut_balance {m k s t r : ℕ} (hm : 0 < m) (hs : m < s)
    (hr : r.Prime) (hd : s*t ∣ r*(m*k)) (hu : s.Coprime k) :
    ∃ b : ℕ, s*b = r*m ∧ b < r ∧ t ∣ b*k ∧ r ∣ s ∧ ¬r ∣ t := by
  have h : s ∣ r*m := by
    apply hu.dvd_of_dvd_mul_right
    rw [mul_assoc]
    exact (dvd_mul_right s t).trans hd
  obtain ⟨b,hb⟩ := h
  have hb' : b < r := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
    rw [← hb, mul_comm s r]
    exact Nat.mul_lt_mul_of_pos_left hs hr.pos
  have hrb : ¬r ∣ b := by
    intro hb0
    have hpos : 0 < b := by
      have hmb := Nat.mul_pos hr.pos hm
      rw [hb] at hmb
      exact Nat.pos_of_mul_pos_left hmb
    exact (Nat.not_le.mpr hb') (Nat.le_of_dvd hpos hb0)
  have hrs := (hr.dvd_mul.mp (show r ∣ s*b by rw [← hb]; exact dvd_mul_right _ _)).resolve_right hrb
  have ht : t ∣ b*k := by
    rw [← mul_assoc,hb,mul_assoc] at hd
    exact (Nat.mul_dvd_mul_iff_left (hm.trans hs)).mp hd
  refine ⟨b,hb.symm,hb',ht,hrs,?_⟩
  intro hrt
  exact (hr.coprime_iff_not_dvd.mp (hu.coprime_dvd_left hrs))
    ((hr.dvd_mul.mp (hrt.trans ht)).resolve_left hrb)

private theorem sigma_growth {m : ℕ} (hm : 1 < m) : m^2 < sigma 1 (m^2) := by
  rw [sigma_one_apply]
  have h : 1 < m^2 := one_lt_pow₀ hm (by decide)
  have h0 : m^2 ≠ 0 := by omega
  exact Finset.single_lt_sum (f := fun d : ℕ => d) h.ne (Nat.mem_divisors_self _ h0)
    (Nat.one_mem_divisors.mpr h0) Nat.one_pos (fun _ _ _ => Nat.zero_le _)

private theorem over_prime {n : ℕ} (ht : IsTerm n)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2) :
    ∃ r ∈ n.primeFactors, sigma 1 (n^2) ∣ r * n^2 := by
  let s := sigma 1 (n^2)
  let g := s.gcd (n^2)
  let r := s/g
  have hr : r.Prime := ht.2.1
  have he : r*g = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s _)
  have hd : r ∣ s := ⟨g,he.symm⟩
  have hn : n ≠ 0 := by obtain ⟨k,hk⟩ := ht.1; omega
  refine ⟨r,Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow (hc _ hr hd), hn⟩, ?_⟩
  change s ∣ r * n^2
  have hdg : r*g ∣ r*n^2 := mul_dvd_mul_left r (Nat.gcd_dvd_right s (n^2))
  exact he ▸ hdg


/- If a prime d is missing from the support, the lengths cannot all be multiples of d with
just one exception. A pure return would exceed the allowed valuation. -/
theorem geom_dvd {p d L : ℕ} (hp : p.Prime) (hd : d ∣ L) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range L, p^i := by
  apply (Nat.mul_dvd_mul_iff_right (Nat.sub_pos_of_lt hp.one_lt)).mp
  rw [geom_sum_mul_of_one_le hp.one_lt.le, geom_sum_mul_of_one_le hp.one_lt.le]
  exact Nat.pow_sub_one_dvd_pow_sub_one p hd

private theorem geom_gt {p d : ℕ} (hp : p.Prime) (hd : 1 < d) :
    1 < ∑ i ∈ range d, p^i := by
  have hu : 0 ∈ range d := mem_range.mpr (by omega)
  have hv : 1 ∈ range d := mem_range.mpr hd
  simpa only [pow_zero] using Finset.single_lt_sum (f := fun i => p^i)
    (by decide : 1 ≠ 0) hu hv (pow_pos hp.pos 1) (fun _ _ _ => Nat.zero_le _)

private theorem reverse_order {p q d e : ℕ} (hd : d ≠ 0)
    (he : (∑ i ∈ range d, p^i) = q^e) : orderOf (q : ZMod p) ∣ e := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  rw [sum_range_succ', show (fun i => p^(i+1)) = (fun i => p^i * p) from by
    funext i; exact pow_succ _ _, ← sum_mul, pow_zero] at he
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have h := congrArg (fun x : ℕ => (x : ZMod p)) he
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,
    Nat.cast_one,zero_add] using h.symm

private theorem missing_target {n p d q : ℕ} (hn : n ≠ 0)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    (hd : d.Prime) (ha : ¬d ∣ n) (hp : p ∈ n.primeFactors)
    (hL : d ∣ 2*n.factorization p+1) (hq : q.Prime)
    (he : q ∣ ∑ i ∈ range d, p^i) :
    q ∈ n.primeFactors ∧ ¬d ∣ 2*n.factorization q+1 := by
  have hqm := push_prime hn hc hp hq hL he
  refine ⟨hqm, fun hv => ha ?_⟩
  have ho := (prime_dvd_geometric_sum_iff hq).mp he
  rcases ho with ho|ho
  · have heq := (Nat.prime_dvd_prime_iff_eq hq hd).mp ho.2
    exact heq ▸ Nat.dvd_of_mem_primeFactors hqm
  rcases (Nat.dvd_prime hd).mp ho.2 with h1|h2
  · have hx := orderOf_eq_one_iff.mp h1
    exact (ho.1 (Nat.mod_eq_of_modEq ((ZMod.natCast_eq_natCast_iff p 1 q).mp
      (by simpa only [Nat.cast_one] using hx)) hq.one_lt)).elim
  have hmd := exact_residue hq h2 hd.one_lt
  have hres := Nat.mod_eq_of_modEq ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr hmd).symm hd.one_lt
  exact Nat.dvd_of_mem_primeFactors (push_prime hn hc hqm hd (dvd_refl _)
    (contribution hd hres hv))

private theorem two_donors {n p z q : ℕ} (hn : n ≠ 0)
    (hr : (sigma 1 (n^2) / (sigma 1 (n^2)).gcd (n^2)).Prime)
    (hp : p ∈ n.primeFactors) (hz : z ∈ n.primeFactors) (hne : p ≠ z)
    (hq : q.Prime)
    (ha : q^(2*n.factorization q+1) ∣ ∑ i ∈ range (2*n.factorization p+1), p^i)
    (hb : q ∣ ∑ i ∈ range (2*n.factorization z+1), z^i) : False := by
  have hsub : ({p,z} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hp,hz⟩
  have hdiv : q^(2*n.factorization q+1+1) ∣ sigma 1 (n^2) := by
    rw [component_prod hn,pow_succ]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    rw [prod_pair hne]
    exact Nat.mul_dvd_mul ha hb
  have he := reduced_numerator_factorization hn q
  have hl := (hq.pow_dvd_iff_le_factorization (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne').mp hdiv
  rw [hr.factorization, Finsupp.single_apply] at he
  split at he <;> omega

private theorem missing_prime {n d : ℕ} (hn : n ≠ 0)
    (hr : (sigma 1 (n^2) / (sigma 1 (n^2)).gcd (n^2)).Prime)
    (hcard : 3 ≤ n.primeFactors.card)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    (hw : ∀ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors,
      orderOf (p : ZMod q) = 2*n.factorization p+1)
    (hd : d.Prime) (ha : ¬d ∣ n) (q : ℕ) (hq : q ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, p ≠ q ∧ ¬d ∣ 2*n.factorization p+1 := by
  by_contra! hexc
  have hqp := Nat.prime_of_mem_primeFactors hq
  have force (p : ℕ) (hp : p ∈ n.primeFactors) (hne : p ≠ q) :
      ∃ e : ℕ, 0 < e ∧ (∑ i ∈ range d, p^i) = q^e := by
    have hv := geom_gt (Nat.prime_of_mem_primeFactors hp) hd.one_lt
    have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := q) (show (∑ i ∈ range d, p^i) ≠ 0 by omega)
      (fun {t} ht hdiv => by
        obtain ⟨htm,hL⟩ := missing_target hn hc hd ha hp (hexc p hp hne) ht hdiv
        exact by_contra fun htq => hL (hexc t htm htq))
    refine ⟨_, ?_, hu⟩
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at hu
    omega
  obtain ⟨p,hp,hL⟩ := hw q hq
  have hne : p ≠ q := by
    intro he
    subst p
    let _ : Fact q.Prime := ⟨hqp⟩
    rw [ZMod.natCast_self, orderOf_zero] at hL
    omega
  obtain ⟨e,he,heq⟩ := force p hp hne
  have hle := reverse_order hd.ne_zero heq
  rw [hL] at hle
  have hleft := (pow_dvd_pow q (Nat.le_of_dvd he hle)).trans
    ((dvd_of_eq heq.symm).trans (geom_dvd (Nat.prime_of_mem_primeFactors hp) (hexc p hp hne)))
  have hc' := Finset.card_erase_add_one hq
  obtain ⟨z,hz,hzp⟩ := Finset.exists_mem_ne (s := n.primeFactors.erase q) (by omega) p
  obtain ⟨hzq,hzm⟩ := Finset.mem_erase.mp hz
  obtain ⟨b,hb,hbe⟩ := force z hzm hzq
  exact two_donors hn hr hp hzm hzp.symm hqp hleft
    ((dvd_pow_self q hb.ne').trans ((dvd_of_eq hbe.symm).trans
      (geom_dvd (Nat.prime_of_mem_primeFactors hzm) (hexc z hzm hzq))))

/- When only one prime is nonsimple, the initial chain from 3 leaves a short list of
possibilities. Rule out exponent two at each of them. -/
private theorem trip_eq {n : ℕ} (ht : IsTerm n) (hv : n.factorization 3 = 1)
    (hd : 3^3 ∣ sigma 1 (n^2)) :
    sigma 1 (n^2) = 3*n^2 := by
  have hn : n ≠ 0 := by obtain ⟨k,hk⟩ := ht.1; omega
  have hn' : 1 < n := by
    by_contra! hh
    have h1 : n = 1 := by omega
    simp [h1] at hv
  let s := sigma 1 (n^2)
  let r := s / s.gcd (n^2)
  have hr : r.Prime := ht.2.1
  have hv' : 3 ≤ s.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne').mp hd
  have he : r.factorization 3 = s.factorization 3 - 2 := by
    simpa [r,s,hv] using reduced_numerator_factorization hn 3
  have hr3 : r = 3 := by
    rw [hr.factorization, Finsupp.single_apply] at he
    split at he <;> omega
  have he' : r*s.gcd (n^2) = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s _)
  have hdiv : s ∣ 3*n^2 := by
    have h : r*s.gcd (n^2) ∣ r*n^2 := mul_dvd_mul_left r (Nat.gcd_dvd_right s _)
    rwa [he',hr3] at h
  obtain ⟨b,hb⟩ := hdiv
  have hbr : b < 3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
    rw [← hb,mul_comm s 3]
    exact Nat.mul_lt_mul_of_pos_left (sigma_growth hn') (by decide)
  have hbo : Odd b := (show Odd (3*n^2) from (by decide : Odd (3:ℕ)).mul ht.1.pow).of_dvd_nat
    ⟨s,hb.trans (mul_comm _ _)⟩
  obtain ⟨j,hj⟩ := hbo
  rw [show b = 1 by omega, mul_one] at hb
  exact hb.symm

private theorem mod_three_prod (T : Finset ℕ) :
    (∏ p ∈ T, (∑ i ∈ range 3, p^i)) % 3 ≠ 2 := by
  induction T using Finset.induction_on with
  | empty => decide
  | @insert a U ha ih =>
    have h : (∑ i ∈ range 3, a^i) % 3 ≠ 2 := by
      simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,pow_two]
      rw [Nat.add_mod, Nat.add_mod 1 a, Nat.mul_mod]
      have hm : a % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases a % 3 <;> decide
    rw [prod_insert ha,Nat.mul_mod]
    have hr : ∀ u v : ℕ, u % 3 ≠ 2 → v % 3 ≠ 2 → (u % 3 * (v % 3)) % 3 ≠ 2 := by
      intro u v hu hv
      have h1 : u % 3 = 0 ∨ u % 3 = 1 := by omega
      have h2 : v % 3 = 0 ∨ v % 3 = 1 := by omega
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2] <;> decide
    exact hr _ _ h ih

set_option maxHeartbeats 700000 in
private theorem tail_obstruction {n : ℕ} (ht : IsTerm n)
    (h3 : 3 ∈ n.primeFactors) (h13 : 13 ∈ n.primeFactors)
    (h61 : 61 ∈ n.primeFactors) (h97 : 97 ∈ n.primeFactors)
    (hq : 3169 ∈ n.primeFactors) (hv : n.factorization 3169 = 2)
    (h : ∀ p ∈ n.primeFactors, p ≠ 3169 → n.factorization p = 1) : False := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  let A : Finset ℕ := {13,61,97,3169}
  have hsub : A ⊆ n.primeFactors := by
    simp only [A,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨h13,h61,h97,hq⟩
  let T := n.primeFactors \ A
  let x := ∏ p ∈ T, (∑ i ∈ range 3, p^i)
  let c : ℕ := 24591962267988209691389
  have hbulk : (∏ p ∈ T, ∑ i ∈ range (2*n.factorization p+1), p^i) = x := by
    apply prod_congr rfl
    intro p hp
    obtain ⟨hm,ha⟩ := mem_sdiff.mp hp
    have hne : p ≠ 3169 := fun he => ha (he.symm ▸ (by decide : 3169 ∈ A))
    rw [h p hm hne]
  have hA : (∏ p ∈ A, ∑ i ∈ range (2*n.factorization p+1), p^i) = 27*c := by
    simp only [A,prod_insert (show (13:ℕ) ∉ ({61,97,3169} : Finset ℕ) by decide),
      prod_insert (show (61:ℕ) ∉ ({97,3169} : Finset ℕ) by decide),
      prod_insert (show (97:ℕ) ∉ ({3169} : Finset ℕ) by decide), prod_singleton,
      h 13 h13 (by decide), h 61 h61 (by decide), h 97 h97 (by decide), hv]
    decide
  have he : sigma 1 (n^2) = 27*(x*c) := by
    rw [component_prod hn, ← prod_sdiff hsub, hA, hbulk]
    ac_rfl
  have hv3 := h 3 h3 (by decide)
  have he' := trip_eq ht hv3 (by rw [he]; exact dvd_mul_right _ _)
  let m := n / 3
  have hmn : n = 3*m := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors h3)).symm
  have hm : ¬ 3 ∣ m := by
    have hno := Nat.not_dvd_ordCompl Nat.prime_three hn
    rwa [hv3,pow_one] at hno
  have hem : 27*(x*c) = 27*m^2 := by
    rw [← he, he']
    conv => lhs; rw [hmn]
    ring
  have hem' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27) hem
  have hmo := congrArg (fun y : ℕ => y % 3) hem'
  have hx : x % 3 ≠ 2 := mod_three_prod T
  have hmr : m % 3 ≠ 0 := fun e => hm (Nat.dvd_iff_mod_eq_zero.mpr e)
  change x*c % 3 = m^2 % 3 at hmo
  rw [Nat.mul_mod, pow_two,Nat.mul_mod m m,show c % 3 = 2 by decide] at hmo
  have hxm : x % 3 = 0 ∨ x % 3 = 1 := by omega
  have hmm : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hxm with hh|hh <;> rcases hmm with hj|hj <;> rw [hh,hj] at hmo <;> norm_num at hmo

set_option maxHeartbeats 900000 in
private theorem except_3 {n : ℕ} (ht : IsTerm n)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    (h3 : 3 ∈ n.primeFactors) (hv : n.factorization 3 = 2)
    (h : ∀ p ∈ n.primeFactors, p ≠ 3 → n.factorization p = 1) : False := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have h11 : 11 ∈ n.primeFactors :=
    push_prime hn hc h3 (by norm_num) (d := 5) (by rw [hv]) (by decide)
  have h7 : 7 ∈ n.primeFactors :=
    push_prime hn hc h11 (by norm_num) (d := 3) (by rw [h 11 h11 (by decide)]) (by decide)
  have h19 : 19 ∈ n.primeFactors :=
    push_prime hn hc h11 (by norm_num) (d := 3) (by rw [h 11 h11 (by decide)]) (by decide)
  have h127 : 127 ∈ n.primeFactors :=
    push_prime hn hc h19 (by norm_num) (d := 3) (by rw [h 19 h19 (by decide)]) (by decide)
  have h5419 : 5419 ∈ n.primeFactors :=
    push_prime hn hc h127 (by norm_num) (d := 3) (by rw [h 127 h127 (by decide)]) (by decide)
  have h31 : 31 ∈ n.primeFactors :=
    push_prime hn hc h5419 (by norm_num) (d := 3) (by rw [h 5419 h5419 (by decide)]) (by decide)
  have h313 : 313 ∈ n.primeFactors :=
    push_prime hn hc h5419 (by norm_num) (d := 3) (by rw [h 5419 h5419 (by decide)]) (by decide)
  let T : Finset ℕ := {7,19,127,5419,31,313}
  have hsub : T ⊆ n.primeFactors := by
    simp only [T, insert_subset_iff, singleton_subset_iff]
    exact ⟨h7,h19,h127,h5419,h31,h313⟩
  have hc' := count_obstruction hn Nat.prime_three ht.2.1 hsub (fun p hp => by
    have h3m : p % 3 = 1 ∧ p ≠ 3 := by
      simp only [T, mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact contribution Nat.prime_three h3m.1 (by rw [h p (hsub hp) h3m.2]))
  rw [show T.card = 6 by decide, hv] at hc'
  omega

set_option maxHeartbeats 900000 in
private theorem except_13 {n : ℕ} (ht : IsTerm n)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    (h3 : 3 ∈ n.primeFactors) (hv : n.factorization 13 = 2)
    (h : ∀ p ∈ n.primeFactors, p ≠ 13 → n.factorization p = 1) : False := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have h13 : 13 ∈ n.primeFactors :=
    push_prime hn hc h3 (by norm_num) (d := 3) (by rw [h 3 h3 (by decide)]) (by decide)
  have h30941 : 30941 ∈ n.primeFactors :=
    push_prime hn hc h13 (by norm_num) (d := 5) (by rw [hv]) (by decide)
  have h157 : 157 ∈ n.primeFactors :=
    push_prime hn hc h30941 (by norm_num) (d := 3) (by rw [h 30941 h30941 (by decide)]) (by decide)
  have h433 : 433 ∈ n.primeFactors :=
    push_prime hn hc h30941 (by norm_num) (d := 3) (by rw [h 30941 h30941 (by decide)]) (by decide)
  have h37 : 37 ∈ n.primeFactors :=
    push_prime hn hc h433 (by norm_num) (d := 3) (by rw [h 433 h433 (by decide)]) (by decide)
  have h7 : 7 ∈ n.primeFactors :=
    push_prime hn hc h37 (by norm_num) (d := 3) (by rw [h 37 h37 (by decide)]) (by decide)
  let T : Finset ℕ := {157,433,37,7}
  have hsub : T ⊆ n.primeFactors := by
    simp only [T, insert_subset_iff, singleton_subset_iff]
    exact ⟨h157,h433,h37,h7⟩
  have hc' := count_obstruction hn Nat.prime_three ht.2.1 hsub (fun p hp => by
    have h3m : p % 3 = 1 ∧ p ≠ 13 := by
      simp only [T, mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> decide
    exact contribution Nat.prime_three h3m.1 (by rw [h p (hsub hp) h3m.2]))
  rw [show T.card = 4 by decide, h 3 h3 (by decide)] at hc'
  omega

set_option maxHeartbeats 900000 in
private theorem except_61 {n : ℕ} (ht : IsTerm n)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    (h3 : 3 ∈ n.primeFactors) (hv : n.factorization 61 = 2)
    (h : ∀ p ∈ n.primeFactors, p ≠ 61 → n.factorization p = 1) : False := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have h13 : 13 ∈ n.primeFactors :=
    push_prime hn hc h3 (by norm_num) (d := 3) (by rw [h 3 h3 (by decide)]) (by decide)
  have h61 : 61 ∈ n.primeFactors :=
    push_prime hn hc h13 (by norm_num) (d := 3) (by rw [h 13 h13 (by decide)]) (by decide)
  have h5 : 5 ∈ n.primeFactors :=
    push_prime hn hc h61 (by norm_num) (d := 5) (by rw [hv]) (by decide)
  have h31 : 31 ∈ n.primeFactors :=
    push_prime hn hc h5 (by norm_num) (d := 3) (by rw [h 5 h5 (by decide)]) (by decide)
  have h331 : 331 ∈ n.primeFactors :=
    push_prime hn hc h31 (by norm_num) (d := 3) (by rw [h 31 h31 (by decide)]) (by decide)
  have h7 : 7 ∈ n.primeFactors :=
    push_prime hn hc h331 (by norm_num) (d := 3) (by rw [h 331 h331 (by decide)]) (by decide)
  let T : Finset ℕ := {13,31,331,7}
  have hsub : T ⊆ n.primeFactors := by
    simp only [T, insert_subset_iff, singleton_subset_iff]
    exact ⟨h13,h31,h331,h7⟩
  have hc' := count_obstruction hn Nat.prime_three ht.2.1 hsub (fun p hp => by
    have h3m : p % 3 = 1 ∧ p ≠ 61 := by
      simp only [T, mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> decide
    exact contribution Nat.prime_three h3m.1 (by rw [h p (hsub hp) h3m.2]))
  rw [show T.card = 4 by decide, h 3 h3 (by decide)] at hc'
  omega

set_option maxHeartbeats 900000 in
private theorem except_97 {n : ℕ} (ht : IsTerm n)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    (h3 : 3 ∈ n.primeFactors) (hv : n.factorization 97 = 2)
    (h : ∀ p ∈ n.primeFactors, p ≠ 97 → n.factorization p = 1) : False := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have h13 : 13 ∈ n.primeFactors :=
    push_prime hn hc h3 (by norm_num) (d := 3) (by rw [h 3 h3 (by decide)]) (by decide)
  have h61 : 61 ∈ n.primeFactors :=
    push_prime hn hc h13 (by norm_num) (d := 3) (by rw [h 13 h13 (by decide)]) (by decide)
  have h97 : 97 ∈ n.primeFactors :=
    push_prime hn hc h61 (by norm_num) (d := 3) (by rw [h 61 h61 (by decide)]) (by decide)
  have h11 : 11 ∈ n.primeFactors :=
    push_prime hn hc h97 (by norm_num) (d := 5) (by rw [hv]) (by decide)
  have h7 : 7 ∈ n.primeFactors :=
    push_prime hn hc h11 (by norm_num) (d := 3) (by rw [h 11 h11 (by decide)]) (by decide)
  have h19 : 19 ∈ n.primeFactors :=
    push_prime hn hc h11 (by norm_num) (d := 3) (by rw [h 11 h11 (by decide)]) (by decide)
  let T : Finset ℕ := {13,61,7,19}
  have hsub : T ⊆ n.primeFactors := by
    simp only [T, insert_subset_iff, singleton_subset_iff]
    exact ⟨h13,h61,h7,h19⟩
  have hc' := count_obstruction hn Nat.prime_three ht.2.1 hsub (fun p hp => by
    have h3m : p % 3 = 1 ∧ p ≠ 97 := by
      simp only [T, mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> decide
    exact contribution Nat.prime_three h3m.1 (by rw [h p (hsub hp) h3m.2]))
  rw [show T.card = 4 by decide, h 3 h3 (by decide)] at hc'
  omega


private theorem one_exception {n q : ℕ} (ht : IsTerm n)
    (hk : 4 ≤ n.primeFactors.card)
    (hw : ∀ p ∈ n.primeFactors, ∃ u ∈ n.primeFactors,
      orderOf (p : ZMod u) = 2*n.factorization p+1)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    (hq : q ∈ n.primeFactors) (hv : 2 ≤ n.factorization q)
    (h : ∀ p ∈ n.primeFactors, p ≠ q → n.factorization p = 1) :
    3 ≤ n.factorization q ∧ 3 ∈ n.primeFactors ∧
      (q = 3 ∨ (q ∈ ({13,61,97,3169} : Finset ℕ) ∧ ¬3 ∣ 2*n.factorization q+1)) := by
  have hn := (Nat.mem_primeFactors.mp hq).2.2
  have h3 : 3 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_three,?_,hn⟩
    by_contra ha
    obtain ⟨p,hp,hne,he⟩ := missing_prime hn ht.2.1 (by omega) hc hw Nat.prime_three ha q hq
    exact he (by rw [h p hp hne])
  by_cases he : q = 3
  · subst q
    refine ⟨?_,h3,.inl rfl⟩
    by_contra! hf
    exact except_3 ht hc h3 (by omega) h
  have hv3 := h 3 h3 (Ne.symm he)
  have hif : ¬(∀ p ∈ n.primeFactors, p ∈ ({3,13,61,97,3169} : Finset ℕ) →
      3 ∣ 2*n.factorization p+1) := by
    intro hall
    have := forced_four hn ht.2.1 hc h3 hall
    omega
  push Not at hif
  obtain ⟨p,hp,hm,hbad⟩ := hif
  have heq : p = q := by
    by_contra hne
    exact hbad (by rw [h p hp hne])
  subst p
  have hm' := (mem_insert.mp hm).resolve_left he
  refine ⟨?_,h3,.inr ⟨hm',hbad⟩⟩
  by_contra! hl
  have hvq : n.factorization q = 2 := by omega
  simp only [mem_insert, mem_singleton] at hm'
  rcases hm' with rfl|rfl|rfl|rfl
  · exact except_13 ht hc h3 hvq h
  · exact except_61 ht hc h3 hvq h
  · exact except_97 ht hc h3 hvq h
  · have h13 : 13 ∈ n.primeFactors :=
      push_prime hn hc h3 (by decide) (d := 3) (by rw [hv3]) (by decide)
    have h61 : 61 ∈ n.primeFactors :=
      push_prime hn hc h13 (by decide) (d := 3) (by rw [h 13 h13 (by decide)]) (by decide)
    have h97 : 97 ∈ n.primeFactors :=
      push_prime hn hc h61 (by decide) (d := 3) (by rw [h 61 h61 (by decide)]) (by decide)
    exact tail_obstruction ht h3 h13 h61 h97 hq hvq h

private theorem repeated {n : ℕ} (ht : IsTerm n)
    (hk : 4 ≤ n.primeFactors.card)
    (hw : ∀ p ∈ n.primeFactors, ∃ u ∈ n.primeFactors,
      orderOf (p : ZMod u) = 2*n.factorization p+1)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2) :
    ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
  by_contra! he
  have hn : n ≠ 0 := by obtain ⟨j,hj⟩ := ht.1; omega
  apply nonsquarefree ht hk hw hc
  apply (Nat.squarefree_iff_factorization_le_one hn).mpr
  intro p
  by_cases hp : p ∈ n.primeFactors
  · exact Nat.le_of_lt_succ (he p hp)
  have h0 : n.factorization p = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    simp only [Nat.mem_primeFactors] at hp
    tauto
  omega
private theorem three_output {u p : ℕ} (hp : p.Prime)
    (hd : p ∣ ∑ i ∈ range 3, u^i) : p = 3 ∨ p % 3 = 1 := by
  rcases (prime_dvd_geometric_sum_iff hp).mp hd with h|h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h.2)
  rcases (Nat.dvd_prime Nat.prime_three).mp h.2 with h1|h3
  · have hh := orderOf_eq_one_iff.mp h1
    exact (h.1 (Nat.mod_eq_of_modEq ((ZMod.natCast_eq_natCast_iff u 1 p).mp
      (by simpa only [Nat.cast_one] using hh)) hp.one_lt)).elim
  have hmd := exact_residue hp h3 (by decide)
  exact .inr (Nat.mod_eq_of_modEq ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr hmd).symm (by decide))


/- For p with p^2+p+1 a power of the same r, successive p grow at least geometrically.
This bounds the product of their individual divisor sum ratios. -/
theorem simple_gap {p u r : ℕ} (hr : 9 ≤ r) (hp : p < u)
    (h0 : 0 < p)
    (he : ∃ a : ℕ, p^2+p+1 = r^a) (he' : ∃ b : ℕ, u^2+u+1 = r^b) :
    2*p ≤ u := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := he'
  have hab : a < b := by
    by_contra! h
    have hlt := Nat.pow_le_pow_right (show 0 < r by omega) h
    rw [← ha, ← hb] at hlt
    nlinarith
  have hlo := Nat.pow_le_pow_right (show 0 < r by omega) (show a+1 ≤ b from hab)
  rw [pow_succ,← ha, ← hb] at hlo
  by_contra! hf
  have hmul := Nat.mul_le_mul_left (p^2+p+1) hr
  nlinarith

private theorem sparse_bound (T : Finset ℕ) (s y : ℕ → ℕ)
    (hs : ∀ p ∈ T, s p * (p-1) ≤ y p * p)
    (hsep : ∀ p ∈ T, ∀ q ∈ T, p < q → 2*p ≤ q) :
    ∀ c : ℕ, 2 < c → (∀ p ∈ T, c ≤ p) →
      (∏ p ∈ T, s p) * (c-2) ≤ (∏ p ∈ T, y p) * c := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro c hc hmin
    by_cases hT : T.Nonempty
    · let p := T.min' hT
      have hp : p ∈ T := min'_mem T hT
      have hm := hmin p hp
      have hsub : T.erase p ⊆ T := erase_subset _ _
      have htail (q : ℕ) (hq : q ∈ T.erase p) : 2*p ≤ q := by
        obtain ⟨hne,hq'⟩ := mem_erase.mp hq
        exact hsep p hp q hq' (lt_of_le_of_ne (min'_le _ q hq') (Ne.symm hne))
      have hit := ih _ (erase_ssubset hp) (fun q hq => hs q (hsub hq))
        (fun q hq u hu => hsep q (hsub hq) u (hsub hu)) (2*p) (by omega) htail
      have hrel : (c-2)*(p*(2*p)) ≤ c*((p-1)*(2*p-2)) := by
        have he3 : 2*p-2 = 2*(p-1) := by omega
        rw [he3]
        zify [show 2 ≤ c by omega,show 1 ≤ p by omega] at hm hc ⊢
        nlinarith [mul_nonneg (Int.natCast_nonneg p) (sub_nonneg.mpr hm)]
      rw [← mul_prod_erase T s hp,← mul_prod_erase T y hp]
      have hx := Nat.mul_le_mul (hs p hp) hit
      apply le_of_mul_le_mul_right _ (show 0 < (p-1)*(2*p-2) by
        exact Nat.mul_pos (by omega) (by omega))
      calc
        _ = (s p * (p-1) * ((∏ q ∈ T.erase p, s q) * (2*p-2))) * (c-2) := by ac_rfl
        _ ≤ (y p * p * ((∏ q ∈ T.erase p, y q) * (2*p))) * (c-2) :=
          Nat.mul_le_mul_right _ hx
        _ = (y p * (∏ q ∈ T.erase p, y q)) * ((c-2)*(p*(2*p))) := by ac_rfl
        _ ≤ _ := by
          rw [mul_assoc (y p * (∏ q ∈ T.erase p, y q)) c]
          exact Nat.mul_le_mul_left _ hrel
    · rw [not_nonempty_iff_eq_empty.mp hT]
      simp

private theorem few_bound (T : Finset ℕ) (s y : ℕ → ℕ) {m c : ℕ} (hcard : T.card ≤ m)
    (hs : ∀ p ∈ T, s p * (p-1) ≤ y p * p) (hmin : ∀ p ∈ T, c+1 ≤ p) :
    (∏ p ∈ T, s p) * c^m ≤ (∏ p ∈ T, y p) * (c+1)^m := by
  have he (p : ℕ) (hp : p ∈ T) : s p * c ≤ y p * (c+1) := by
    have hh := hs p hp
    have hm := hmin p hp
    rw [show p-1 = c+(p-(c+1)) by omega,show y p*p = y p*(c+1+(p-(c+1))) by
      rw [show c+1+(p-(c+1)) = p by omega]] at hh
    by_cases h : y p ≤ s p
    · nlinarith [Nat.mul_le_mul_right (p-(c+1)) h]
    · exact Nat.mul_le_mul (le_of_not_ge h) (by omega)
  have hprod := Finset.prod_le_prod' he
  rw [prod_mul_distrib,prod_mul_distrib, prod_const,prod_const] at hprod
  have h := Nat.mul_le_mul hprod (Nat.pow_le_pow_left (by omega : c ≤ c+1) (m-T.card))
  rwa [mul_assoc, mul_assoc (∏ p ∈ T, y p), ← pow_add, ← pow_add, Nat.add_sub_of_le hcard] at h

private theorem abund_bound (T W : Finset ℕ) (s y : ℕ → ℕ)
    (hw : W ⊆ T) (hcard : W.card ≤ 7)
    (hs : ∀ p ∈ T, s p * (p-1) ≤ y p * p) (hmin : ∀ p ∈ T, 9 ≤ p)
    (hy : ∀ p ∈ T, 0 < y p)
    (hsep : ∀ p ∈ T \ W, ∀ q ∈ T \ W, p < q → 2*p ≤ q) :
    (∏ p ∈ T, s p) < 3*(∏ p ∈ T, y p) := by
  have hu : T \ W ⊆ T := sdiff_subset
  have ha := sparse_bound (T \ W) s y (fun p hp => hs p (hu hp)) hsep 9 (by decide)
    (fun p hp => hmin p (hu hp))
  have hb := few_bound W s y (c := 8) hcard (fun p hp => hs p (hw hp)) (fun p hp => hmin p (hw hp))
  have hl := Nat.mul_le_mul ha hb
  rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ p ∈ T \ W, y p), prod_sdiff hw, prod_sdiff hw] at hl
  have hp := prod_pos hy
  omega

private theorem sharp_count {n r q : ℕ} (hn : n ≠ 0) (hr : r.Prime)
    (hd : sigma 1 (n^2) ∣ r*n^2)
    (hq : q.Prime) (hne : q ≠ r)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors)
    (h : ∀ p ∈ T, q ∣ ∑ i ∈ range (2*n.factorization p+1), p^i) :
    T.card ≤ 2*n.factorization q := by
  have hdiv : q^T.card ∣ sigma 1 (n^2) := by
    rw [component_prod hn, ← prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ h).trans (Finset.prod_dvd_prod_of_subset _ _ _ hT)
  have hl := (hq.pow_dvd_iff_le_factorization (mul_ne_zero hr.ne_zero
    (pow_ne_zero 2 hn))).mp (hdiv.trans hd)
  simpa only [Nat.factorization_mul hr.ne_zero (pow_ne_zero 2 hn), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,hr.factorization,Finsupp.single_apply,
    if_neg hne.symm,zero_add] using hl

private theorem two_targets {n r : ℕ} (hr : r.Prime)
    (hd : sigma 1 (n^2) ∣ r*n^2) (h3 : 3 ∈ n.primeFactors) (hr3 : 3 < r)
    (hv : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p = 1) :
    (n.primeFactors.filter (fun q => q ≠ r ∧ q % 3 = 1)).card ≤ 2 := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  let T := n.primeFactors.filter (fun q => q ≠ r ∧ q % 3 = 1)
  have ht : T ⊆ n.primeFactors := filter_subset _ _
  have hcnt := sharp_count hn hr hd Nat.prime_three hr3.ne ht (fun p hp => by
    obtain ⟨hm,hne,he⟩ := mem_filter.mp hp
    exact contribution Nat.prime_three he (by rw [hv p hm hne]))
  rw [hv 3 h3 hr3.ne] at hcnt
  exact hcnt

private theorem controls_general {n r c : ℕ} (hr9 : 9 ≤ r)
    (hcount : ∀ q ∈ n.primeFactors, q ≠ r →
      ∀ T : Finset ℕ, T ⊆ n.primeFactors →
      (∀ p ∈ T, q ∣ ∑ i ∈ range (2*n.factorization p+1), p^i) → T.card ≤ c)
    (h3 : 3 ∈ n.primeFactors)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hv : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p = 1) :
    ∃ W : Finset ℕ, W.card ≤ (c+1)*c+1 ∧
       ∀ p ∈ n.primeFactors, p ∉ W → ∃ a : ℕ, p^2+p+1 = r^a := by
  let A := n.primeFactors
  let G := fun p : ℕ => ∑ i ∈ range (2*n.factorization p+1), p^i
  let C := A.filter (fun q => q ≠ r ∧ q % 3 = 1)
  let U := insert 3 C
  let L := fun q => A.filter (fun p => q ∣ G p)
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have hCs : C ⊆ n.primeFactors := filter_subset _ _
  have hC : C.card ≤ c := by
    apply hcount 3 h3 (by omega) C hCs
    intro p hp
    obtain ⟨hm,hne,he⟩ := mem_filter.mp hp
    exact contribution Nat.prime_three he (by rw [hv p hm hne])
  have hu : U.card ≤ c+1 := (card_insert_le _ _).trans (Nat.add_le_add_right hC 1)
  have hl (q : ℕ) (hq : q ∈ U) : (L q).card ≤ c := by
    have he : q ∈ A ∧ q ≠ r := by
      rcases mem_insert.mp hq with h|h
      · subst q
        exact ⟨h3,by omega⟩
      obtain ⟨ha,hnq,-⟩ := mem_filter.mp h
      exact ⟨ha,hnq⟩
    have hsub : L q ⊆ n.primeFactors := filter_subset _ _
    exact hcount q he.1 he.2 _ hsub (fun p hp => (mem_filter.mp hp).2)
  let W := insert r (U.biUnion L)
  have hw' : (U.biUnion L).card ≤ (c+1)*c := by
    calc
      _ ≤ ∑ q ∈ U, (L q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ U, c := sum_le_sum hl
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hu
  refine ⟨W,(card_insert_le _ _).trans (by omega),?_⟩
  intro p hp hpn
  have hpr : p ≠ r := fun h => hpn (mem_insert.mpr (.inl h))
  have he : G p = p^2+p+1 := by
    simp only [G,hv p hp hpr]
    norm_num [sum_range_succ]
    ring
  have h0 : G p ≠ 0 := by rw [he]; omega
  rw [← he]
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd h0 ?_⟩
  intro q hq hdiv
  by_contra hne
  have hsig : q ∣ sigma 1 (n^2) := by
    rw [component_prod hn]
    exact hdiv.trans (dvd_prod_of_mem G hp)
  have hqm := Nat.mem_primeFactors.mpr ⟨hq,hq.dvd_of_dvd_pow (hc q hq hsig),hn⟩
  have hqU : q ∈ U := by
    have hdiv' : q ∣ ∑ i ∈ range 3, p^i := by
      simpa only [G,hv p hp hpr] using hdiv
    rcases three_output hq hdiv' with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_filter.mpr ⟨hqm,hne,h⟩)
  exact hpn (mem_insert_of_mem (mem_biUnion.mpr ⟨q,hqU,mem_filter.mpr ⟨hp,hdiv⟩⟩))

private theorem rare_controls {n r : ℕ} (hr : r.Prime) (hr9 : 9 ≤ r)
    (hd : sigma 1 (n^2) ∣ r*n^2) (h3 : 3 ∈ n.primeFactors)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hv : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p = 1) :
    ∃ W : Finset ℕ, W.card ≤ 7 ∧
       ∀ p ∈ n.primeFactors, p ∉ W → ∃ a : ℕ, p^2+p+1 = r^a := by
  apply controls_general (c := 2) hr9 _ h3 hc hv
  intro q hq hne T hT h
  have hx := sharp_count (Nat.mem_primeFactors.mp h3).2.2 hr hd
    (Nat.prime_of_mem_primeFactors hq) hne hT h
  rw [hv q hq hne] at hx
  exact hx

private theorem tail_thin {n r k : ℕ} (hr : r.Prime) (hr9 : 9 ≤ r)
    (hd : sigma 1 (n^2) ∣ r*n^2) (h3 : 3 ∈ n.primeFactors)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hv : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p = 1)
    (hk : k ∣ n) (hmin : ∀ p ∈ k.primeFactors, 9 ≤ p) :
    sigma 1 (k^2) < 3*k^2 := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have hk0 := ne_zero_of_dvd_ne_zero hn hk
  have hsub := Nat.primeFactors_mono hk hn
  obtain ⟨W,hw,hpow⟩ := rare_controls hr hr9 hd h3 hc hv
  let T := k.primeFactors
  let G := fun p => ∑ i ∈ range (2*k.factorization p+1), p^i
  let D := fun p => p^(2*k.factorization p)
  have hs (p : ℕ) (hp : p ∈ T) : G p * (p-1) ≤ D p * p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [show G p * (p-1) = p^(2*k.factorization p+1)-1 from
      geom_sum_mul_of_one_le hpp.one_lt.le _,pow_succ]
    exact Nat.sub_le _ _
  have hy (p : ℕ) (hp : p ∈ T) : 0 < D p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hW : T ∩ W ⊆ T := inter_subset_left
  have hcount : (T ∩ W).card ≤ 7 := (card_le_card inter_subset_right).trans hw
  have hsep (p : ℕ) (hp : p ∈ T \ (T ∩ W)) :
      ∃ e : ℕ, p^2+p+1 = r^e := by
    obtain ⟨hp',hne⟩ := mem_sdiff.mp hp
    exact hpow p (hsub hp') (fun h => hne (mem_inter.mpr ⟨hp',h⟩))
  have hab := abund_bound T _ G D hW hcount hs hmin hy (fun p hp q hq hlt =>
    simple_gap hr9 hlt (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos (hsep p hp) (hsep q hq))
  have hdprod : (∏ p ∈ T, D p) = k^2 := by
    calc
      _ = ∏ p ∈ T, (p^k.factorization p)^2 := by
        apply prod_congr rfl
        intro p hp
        simp only [D,← pow_mul,mul_comm (k.factorization p) 2]
      _ = k^2 := by
        rw [Finset.prod_pow]
        exact congrArg (fun x : ℕ => x^2) (Nat.prod_primeFactors_pow_factorization hk0).symm
  rw [hdprod] at hab
  rw [component_prod hk0]
  exact hab

/- After removing a fixed initial product we can force the remaining divisor sum ratio to
be an odd integer above one. This contradicts the upper estimate. -/
private theorem tail_large {D k : ℕ} (hk : 1 < k) (hD : Odd D) (hD0 : 0 < D)
    (hd : sigma 1 (k^2) ∣ D*k^2)
    (hmin : ∀ p ∈ k.primeFactors, D ≤ p) :
    3*k^2 ≤ sigma 1 (k^2) := by
  obtain ⟨b,hb⟩ := hd
  have h0 : 0 < b := by
    have hpos : 0 < D*k^2 := by positivity
    rw [hb] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hlt : b < D := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (sigma 1 (k^2)))
    rw [← hb,mul_comm (sigma 1 _) D]
    exact Nat.mul_lt_mul_of_pos_left (sigma_growth hk) hD0
  have hcop : b.Coprime k := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpk
    have hle := hmin p (Nat.mem_primeFactors.mpr ⟨hp,hpk,by omega⟩)
    exact (not_le.mpr (hlt.trans_le hle)) (Nat.le_of_dvd h0 hpb)
  have hbd := (hcop.pow_right 2).dvd_of_dvd_mul_right
    (show b ∣ D*k^2 from ⟨_,hb.trans (mul_comm _ _)⟩)
  obtain ⟨u,hu⟩ := hbd
  have hu1 : 1 < u := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left b hh
    rw [mul_one,← hu] at hle
    omega
  obtain ⟨v,hv⟩ := hD.of_dvd_nat (show u ∣ D from ⟨_,hu.trans (mul_comm _ _)⟩)
  have heq : sigma 1 (k^2) = u*k^2 := by
    apply Nat.eq_of_mul_eq_mul_left h0
    rw [mul_comm b (sigma 1 _),← hb,← mul_assoc,← hu]
  rw [heq]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem prefix_obstruction {n r m D : ℕ} (hr : r.Prime) (hr9 : 9 ≤ r)
    (hrn : r ∣ n) (hd : sigma 1 (n^2) ∣ r*n^2) (h3 : 3 ∈ n.primeFactors)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hv : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p = 1)
    (hm : m ∣ n) (hrm : ¬r ∣ m)
    (hD : Odd D) (hD9 : 9 ≤ D) (hab : sigma 1 (m^2)*D = r*m^2)
    (hmin : ∀ p ∈ n.primeFactors, p < D → p ∣ m) : False := by
  obtain ⟨k,hk⟩ := hm
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have hk0 : k ≠ 0 := by intro he; simp [he] at hk; contradiction
  have hm0 : m ≠ 0 := by intro he; simp [he] at hk; contradiction
  have hkn : k ∣ n := ⟨m,hk.trans (mul_comm _ _)⟩
  have hmn : m ∣ n := ⟨k,hk⟩
  have hcop : m.Coprime k := by
    apply Nat.coprime_of_dvd
    intro p hp hp1 hp2
    have hpn := Nat.mem_primeFactors.mpr ⟨hp,hp1.trans hmn,hn⟩
    have hneq : p ≠ r := fun h => hrm (h ▸ hp1)
    have hps : p^2 ∣ n := by rw [hk,pow_two]; exact Nat.mul_dvd_mul hp1 hp2
    have hl := (hp.pow_dvd_iff_le_factorization hn).mp hps
    rw [hv p hpn hneq] at hl
    omega
  have hrk := (hr.dvd_mul.mp (show r ∣ m*k by rwa [← hk])).resolve_left hrm
  have h1 := hr.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hrk)
  have hmin' (p : ℕ) (hp : p ∈ k.primeFactors) : D ≤ p := by
    by_contra! hl
    have hpm := hmin p (Nat.primeFactors_mono hkn hn hp) hl
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact (hp'.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hpm)) (Nat.dvd_of_mem_primeFactors hp)
  have hthin := tail_thin hr hr9 hd h3 hc hv hkn (fun p hp => hD9.trans (hmin' p hp))
  rw [hk,mul_pow, isMultiplicative_sigma.map_mul_of_coprime
    ((hcop.pow_left 2).pow_right 2), ← mul_assoc r, ← hab, mul_assoc] at hd
  have hdd := (Nat.mul_dvd_mul_iff_left (sigma_pos 1 _ (pow_ne_zero 2 hm0))).mp hd
  exact (not_le.mpr hthin) (tail_large h1 hD (by omega) hdd hmin')

set_option maxHeartbeats 1400000 in
private theorem small_support {n r : ℕ} (hr : r.Prime) (hrc : r = 13 ∨ r = 61 ∨ r = 97)
    (hd : sigma 1 (n^2) ∣ r*n^2) (h3 : 3 ∈ n.primeFactors)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hv : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p = 1)
    (p : ℕ) (hp : p ∈ n.primeFactors) (hlt : p < 61) :
    p = 3 ∨ p = 13 ∨ (p = 41 ∧ r ≠ 97) := by
  let A := n.primeFactors
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have follow (u t : ℕ) (hu : u ∈ A) (ht : t.Prime)
      (hneq : u ≠ 13 ∧ u ≠ 61 ∧ u ≠ 97) (hdiv : t ∣ ∑ i ∈ range 3, u^i) :
      t ∈ A := push_prime hn hc hu ht (d := 3) (by rw [hv u hu (by omega)]) hdiv
  have htwo := two_targets hr hd h3 (by omega) hv
  have forbid (T : Finset ℕ) (hsub : T ⊆ A)
      (hx : ∀ t ∈ T, t ≠ 13 ∧ t ≠ 61 ∧ t ≠ 97 ∧ t % 3 = 1) (hsize : T.card = 3) : False := by
    have hm : T ⊆ n.primeFactors.filter (fun q => q ≠ r ∧ q % 3 = 1) := by
      intro t ht
      obtain ⟨h1,h2,h4,hmod⟩ := hx t ht
      exact mem_filter.mpr ⟨hsub ht,by omega,hmod⟩
    have := (card_le_card hm).trans htwo
    omega
  have ban7 : 7 ∉ A := by
    intro x7
    have x19 := follow 7 19 x7 (by norm_num) (by decide) (by decide)
    have x127 := follow 19 127 x19 (by norm_num) (by decide) (by decide)
    apply forbid {7,19,127} _ (by decide) (by decide)
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨x7,x19,x127⟩
  have ban19 : 19 ∉ A := by
    intro x19
    have x127 := follow 19 127 x19 (by norm_num) (by decide) (by decide)
    have x5419 := follow 127 5419 x127 (by norm_num) (by decide) (by decide)
    apply forbid {19,127,5419} _ (by decide) (by decide)
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨x19,x127,x5419⟩
  have ban43 : 43 ∉ A := by
    intro x43
    have x631 := follow 43 631 x43 (by norm_num) (by decide) (by decide)
    have x307 := follow 631 307 x631 (by norm_num) (by decide) (by decide)
    apply forbid {43,631,307} _ (by decide) (by decide)
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨x43,x631,x307⟩
  have ban31 : 31 ∉ A := by
    intro x31
    have x331 := follow 31 331 x31 (by norm_num) (by decide) (by decide)
    have x7 := follow 331 7 x331 (by norm_num) (by decide) (by decide)
    exact ban7 x7
  have ban5 : 5 ∉ A := by
    intro x5
    have x31 := follow 5 31 x5 (by norm_num) (by decide) (by decide)
    exact ban31 x31
  have ban11 : 11 ∉ A := by
    intro x11
    have x7 := follow 11 7 x11 (by norm_num) (by decide) (by decide)
    exact ban7 x7
  have ban17 : 17 ∉ A := by
    intro x17
    have x307 := follow 17 307 x17 (by norm_num) (by decide) (by decide)
    have x43 := follow 307 43 x307 (by norm_num) (by decide) (by decide)
    exact ban43 x43
  have ban23 : 23 ∉ A := by
    intro x23
    have x7 := follow 23 7 x23 (by norm_num) (by decide) (by decide)
    exact ban7 x7
  have ban29 : 29 ∉ A := by
    intro x29
    have x67 := follow 29 67 x29 (by norm_num) (by decide) (by decide)
    have x7 := follow 67 7 x67 (by norm_num) (by decide) (by decide)
    exact ban7 x7
  have ban37 : 37 ∉ A := by
    intro x37
    have x7 := follow 37 7 x37 (by norm_num) (by decide) (by decide)
    exact ban7 x7
  have ban47 : 47 ∉ A := by
    intro x47
    have x37 := follow 47 37 x47 (by norm_num) (by decide) (by decide)
    exact ban37 x37
  have ban53 : 53 ∉ A := by
    intro x53
    have x7 := follow 53 7 x53 (by norm_num) (by decide) (by decide)
    exact ban7 x7
  have ban59 : 59 ∉ A := by
    intro x59
    have x3541 := follow 59 3541 x59 (by norm_num) (by decide) (by decide)
    have x19 := follow 3541 19 x3541 (by norm_num) (by decide) (by decide)
    exact ban19 x19
  have h41 : p = 41 → r ≠ 97 := by
    intro he herr
    subst p
    have h1723 := follow 41 1723 hp (by norm_num) (by decide) (by decide)
    have h13 := follow 3 13 h3 (by decide) (by decide) (by decide)
    have h61 : 61 ∈ A :=
      push_prime hn hc h13 (by decide) (d := 3) (by rw [hv 13 h13 (by omega)]) (by decide)
    have hsub : ({13,61,1723} : Finset ℕ) ⊆ n.primeFactors.filter (fun q => q ≠ r ∧ q % 3 = 1) := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_filter,herr]
      exact ⟨⟨h13,by decide⟩,⟨h61,by decide⟩,⟨h1723,by decide⟩⟩
    have hl := (card_le_card hsub).trans htwo
    exact (by decide : ¬ ({13,61,1723} : Finset ℕ).card ≤ 2) hl
  have hlist : ∀ i ∈ range 61, Nat.Prime i →
      i ∈ ({2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59} : Finset ℕ) := by decide
  have hmem := hlist p (mem_range.mpr hlt) (Nat.prime_of_mem_primeFactors hp)
  simp only [mem_insert,mem_singleton] at hmem
  change p ∈ A at hp
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h13 := follow 2 7 hp (by decide) (by decide) (by decide)
    exact (ban7 h13).elim
  · exact .inl rfl
  · exact (ban5 hp).elim
  · exact (ban7 hp).elim
  · exact (ban11 hp).elim
  · exact .inr (.inl rfl)
  · exact (ban17 hp).elim
  · exact (ban19 hp).elim
  · exact (ban23 hp).elim
  · exact (ban29 hp).elim
  · exact (ban31 hp).elim
  · exact (ban37 hp).elim
  · exact .inr (.inr ⟨rfl,h41 rfl⟩)
  · exact (ban43 hp).elim
  · exact (ban47 hp).elim
  · exact (ban53 hp).elim
  · exact (ban59 hp).elim

private theorem initial_three :
    sigma 1 ((3:ℕ)^2)*9 = 13*3^2 ∧
    sigma 1 ((39:ℕ)^2)*39 = 61*39^2 ∧
    sigma 1 ((2379:ℕ)^2)*61 = 97*2379^2 := by
  have h3 : sigma 1 ((3:ℕ)^2) = 13 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    decide
  have h13 : sigma 1 ((13:ℕ)^2) = 183 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 13)]
    decide
  have h61 : sigma 1 ((61:ℕ)^2) = 3783 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61)]
    decide
  have h39 : sigma 1 ((39:ℕ)^2) = 2379 := by
    rw [show (39:ℕ)^2 = 3^2 * 13^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3^2) (13^2) by decide),
      h3,h13]
    decide
  have h2379 : sigma 1 ((2379:ℕ)^2) = 8999757 := by
    rw [show (2379:ℕ)^2 = 39^2 * 61^2 by decide,
      isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (39^2) (61^2) by decide),
      h39,h61]
    decide
  rw [h3,h39,h2379]
  decide

private theorem sole_surplus {n r : ℕ}
    (ht : IsTerm n) (hr : r ∈ n.primeFactors)
    (hd : sigma 1 (n^2) ∣ r*n^2) (hk : 4 ≤ n.primeFactors.card)
    (hw : ∀ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, orderOf (p : ZMod q) = 2*n.factorization p+1)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hv : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p = 1) :
    r = 3 ∧ 3 ≤ n.factorization 3 := by
  obtain ⟨p,hp,hv2⟩ := repeated ht hk hw hc
  have he : p = r := by
    by_contra hne
    have := hv p hp hne
    omega
  subst p
  obtain ⟨ha,h3,hcases⟩ := one_exception ht hk hw hc hr hv2 hv
  rcases hcases with h|⟨h,_⟩
  · exact ⟨h,h ▸ ha⟩
  exfalso
  obtain ⟨hrp,hrn,hn⟩ := Nat.mem_primeFactors.mp hr
  simp only [mem_insert,mem_singleton] at h
  have h13 : 13 ∈ n.primeFactors :=
    push_prime hn hc h3 (by decide) (d := 3) (by rw [hv 3 h3 (by omega)]) (by decide)
  have h39 : 39 ∣ n := (show Nat.Coprime 3 13 by decide).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mem_primeFactors h3) (Nat.dvd_of_mem_primeFactors h13)
  have hne : r ≠ 3169 := by
    intro he
    have h61 : 61 ∈ n.primeFactors :=
      push_prime hn hc h13 (by decide) (d := 3) (by rw [hv 13 h13 (by omega)]) (by decide)
    have h97 : 97 ∈ n.primeFactors :=
      push_prime hn hc h61 (by decide) (d := 3) (by rw [hv 61 h61 (by omega)]) (by decide)
    have hl := two_targets hrp hd h3 (by omega) hv
    have hsub : ({13,61,97} : Finset ℕ) ⊆ n.primeFactors.filter (fun q => q ≠ r ∧ q % 3 = 1) := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_filter,he]
      exact ⟨⟨h13,by decide⟩,⟨h61,by decide⟩,⟨h97,by decide⟩⟩
    exact (by decide : ¬ ({13,61,97} : Finset ℕ).card ≤ 2) ((card_le_card hsub).trans hl)
  have hrc : r = 13 ∨ r = 61 ∨ r = 97 := by omega
  have hlow := small_support hrp hrc hd h3 hc hv
  rcases hrc with rfl|rfl|rfl
  · apply prefix_obstruction hrp (by decide) hrn hd h3 hc hv (Nat.dvd_of_mem_primeFactors h3)
      (by decide) (D := 9) (by decide) (by decide) initial_three.1
    intro t ht' hl
    have := hlow t ht' (by omega)
    rw [show t = 3 by omega]
  · apply prefix_obstruction hrp (by decide) hrn hd h3 hc hv h39
      (by decide) (D := 39) (by decide) (by decide) initial_three.2.1
    intro t ht' hl
    rcases hlow t ht' (by omega) with rfl|rfl|hh
    · decide
    · decide
    · omega
  · have h61 : 61 ∈ n.primeFactors :=
      push_prime hn hc h13 (by decide) (d := 3) (by rw [hv 13 h13 (by decide)]) (by decide)
    have h2379 : 2379 ∣ n := (show Nat.Coprime 39 61 by decide).mul_dvd_of_dvd_of_dvd
      h39 (Nat.dvd_of_mem_primeFactors h61)
    apply prefix_obstruction hrp (by decide) hrn hd h3 hc hv h2379
      (by decide) (D := 61) (by decide) (by decide) initial_three.2.2
    intro t ht' hl
    rcases hlow t ht' hl with rfl|rfl|hh
    · decide
    · decide
    · omega

/- A separate estimate handles w = 3 when 3 is simple and exactly one other prime is
nonsimple. -/
set_option maxHeartbeats 1000000 in
private theorem simple_three_small {n r : ℕ} (ht : IsTerm n)
    (h3 : 3 ∈ n.primeFactors)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hr : r ∈ ({13,61,97,3169} : Finset ℕ))
    (hv : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p = 1) :
    ∀ p ∈ n.primeFactors, p ≠ 3 → p ≠ 13 → 31 ≤ p := by
  let A := n.primeFactors
  let E : Finset ℕ := {13,61,97,3169}
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have step (p q : ℕ) (hp : p ∈ A) (hne : p ∉ E) (hq : q.Prime)
      (hdiv : q ∣ ∑ i ∈ range 3, p^i) : q ∈ A :=
    push_prime hn hc hp hq (d := 3) (by rw [hv p hp (fun h => hne (h.symm ▸ hr))]) hdiv
  have b7 : 7 ∉ A := by
    intro h7
    have h19 := step 7 19 h7 (by decide) (by norm_num) (by decide)
    have h127 := step 19 127 h19 (by decide) (by norm_num) (by decide)
    have h5419 := step 127 5419 h127 (by decide) (by norm_num) (by decide)
    let S : Finset ℕ := {7,19,127,5419}
    have hsub : S ⊆ n.primeFactors := by
      simp only [S,insert_subset_iff,singleton_subset_iff]
      exact ⟨h7,h19,h127,h5419⟩
    have hcount := count_obstruction hn Nat.prime_three ht.2.1 hsub (fun p hp => by
      have hm := (show ∀ x ∈ S, x % 3 = 1 ∧ x ∉ E by decide) p hp
      exact contribution Nat.prime_three hm.1 (by rw [hv p (hsub hp) (fun h => hm.2 (h.symm ▸ hr))]))
    have hr3 : 3 ≠ r := fun h => (by decide : 3 ∉ E) (h.symm ▸ hr)
    rw [show S.card = 4 by decide, hv 3 h3 hr3] at hcount
    omega
  have b331 : 331 ∉ A := fun hp => b7 (step 331 7 hp (by decide) (by norm_num) (by decide))
  have b31 : 31 ∉ A := fun hp => b331 (step 31 331 hp (by decide) (by norm_num) (by decide))
  have b5419 : 5419 ∉ A := fun hp => b31 (step 5419 31 hp (by decide) (by norm_num) (by decide))
  have b127 : 127 ∉ A := fun hp => b5419 (step 127 5419 hp (by decide) (by norm_num) (by decide))
  have b19 : 19 ∉ A := fun hp => b127 (step 19 127 hp (by decide) (by norm_num) (by decide))
  have b5 : 5 ∉ A := fun hp => b31 (step 5 31 hp (by decide) (by norm_num) (by decide))
  have b11 : 11 ∉ A := fun hp => b7 (step 11 7 hp (by decide) (by norm_num) (by decide))
  have b37 : 37 ∉ A := fun hp => b7 (step 37 7 hp (by decide) (by norm_num) (by decide))
  have b433 : 433 ∉ A := fun hp => b37 (step 433 37 hp (by decide) (by norm_num) (by decide))
  have b631 : 631 ∉ A := fun hp => b433 (step 631 433 hp (by decide) (by norm_num) (by decide))
  have b43 : 43 ∉ A := fun hp => b631 (step 43 631 hp (by decide) (by norm_num) (by decide))
  have b307 : 307 ∉ A := fun hp => b43 (step 307 43 hp (by decide) (by norm_num) (by decide))
  have b17 : 17 ∉ A := fun hp => b307 (step 17 307 hp (by decide) (by norm_num) (by decide))
  have b23 : 23 ∉ A := fun hp => b7 (step 23 7 hp (by decide) (by norm_num) (by decide))
  have b67 : 67 ∉ A := fun hp => b7 (step 67 7 hp (by decide) (by norm_num) (by decide))
  have b29 : 29 ∉ A := fun hp => b67 (step 29 67 hp (by decide) (by norm_num) (by decide))
  intro p hp hne h13
  by_contra! hl
  have hmem := (show ∀ x ∈ range 31, Nat.Prime x →
    x ∈ ({2,3,5,7,11,13,17,19,23,29} : Finset ℕ) by decide) p
      (mem_range.mpr hl) (Nat.prime_of_mem_primeFactors hp)
  simp only [mem_insert,mem_singleton] at hmem
  change p ∈ A at hp
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b7 (step 2 7 hp (by decide) (by norm_num) (by decide))
  · exact hne rfl
  · exact b5 hp
  · exact b7 hp
  · exact b11 hp
  · exact h13 rfl
  · exact b17 hp
  · exact b19 hp
  · exact b23 hp
  · exact b29 hp

private theorem thin31 (T W : Finset ℕ) (s y : ℕ → ℕ)
    (hw : W ⊆ T) (hcard : W.card ≤ 13)
    (hs : ∀ p ∈ T, s p * (p-1) ≤ y p * p) (hmin : ∀ p ∈ T, 31 ≤ p)
    (hy : ∀ p ∈ T, 0 < y p)
    (hsep : ∀ p ∈ T \ W, ∀ q ∈ T \ W, p < q → 2*p ≤ q) :
    (∏ p ∈ T, s p)*5 < (∏ p ∈ T, y p)*9 := by
  have hu : T \ W ⊆ T := sdiff_subset
  have ha := sparse_bound (T \ W) s y (fun p hp => hs p (hu hp)) hsep 31 (by decide)
    (fun p hp => hmin p (hu hp))
  have hb := few_bound W s y (c := 30) hcard (fun p hp => hs p (hw hp)) (fun p hp => hmin p (hw hp))
  have hl := Nat.mul_le_mul ha hb
  rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ p ∈ T \ W, y p), prod_sdiff hw, prod_sdiff hw] at hl
  have hpos := prod_pos hy
  omega

set_option maxHeartbeats 1000000 in
private theorem simple_three_false {n r : ℕ} (ht : IsTerm n)
    (h3 : 3 ∈ n.primeFactors) (hd : sigma 1 (n^2) ∣ 3*n^2)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hr : r ∈ ({13,61,97,3169} : Finset ℕ))
    (hv : ∀ p ∈ n.primeFactors, p ≠ r → n.factorization p = 1) : False := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have hr9 : 9 ≤ r := by simp only [mem_insert,mem_singleton] at hr; omega
  have h13 : 13 ∈ n.primeFactors :=
    push_prime hn hc h3 (by decide) (d := 3) (by rw [hv 3 h3 (by omega)]) (by decide)
  let E : Finset ℕ := {3,13}
  let T := n.primeFactors \ E
  let G := fun p => ∑ i ∈ range (2*n.factorization p+1), p^i
  let D := fun p => p^(2*n.factorization p)
  have hsub : E ⊆ n.primeFactors := by
    simp only [E,insert_subset_iff,singleton_subset_iff]
    exact ⟨h3,h13⟩
  have hT : T ⊆ n.primeFactors := sdiff_subset
  have hcount : ∀ q ∈ n.primeFactors, q ≠ r → ∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ p ∈ U, q ∣ G p) → U.card ≤ 3 := by
    intro q hq hne U hU h
    have hz := count_obstruction hn (Nat.prime_of_mem_primeFactors hq) ht.2.1 hU h
    rw [hv q hq hne] at hz
    exact hz
  obtain ⟨W,hw,hpow⟩ := controls_general hr9 hcount h3 hc hv
  have hmin (p : ℕ) (hp : p ∈ T) : 31 ≤ p := by
    obtain ⟨hm,hne⟩ := mem_sdiff.mp hp
    exact simple_three_small ht h3 hc hr hv p hm
      (fun h => hne (h.symm ▸ (by decide : 3 ∈ E))) (fun h => hne (h.symm ▸ (by decide : 13 ∈ E)))
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) : G p * (p-1) ≤ D p * p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [show G p * (p-1) = p^(2*n.factorization p+1)-1 from
      geom_sum_mul_of_one_le hpp.one_lt.le _,pow_succ]
    exact Nat.sub_le _ _
  have hy (p : ℕ) (hp : p ∈ T) : 0 < D p := pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _
  have hW : T ∩ W ⊆ T := inter_subset_left
  have hsep (p : ℕ) (hp : p ∈ T \ (T ∩ W)) : ∃ e : ℕ, p^2+p+1 = r^e := by
    obtain ⟨hm,hne⟩ := mem_sdiff.mp hp
    exact hpow p (hT hm) (fun h => hne (mem_inter.mpr ⟨hm,h⟩))
  have ha := thin31 T _ G D hW ((card_le_card inter_subset_right).trans hw)
    (fun p hp => hs p (hT hp)) hmin hy (fun p hp q hq hlt =>
      simple_gap hr9 hlt (Nat.prime_of_mem_primeFactors (hT (mem_sdiff.mp hp).1)).pos
        (hsep p hp) (hsep q hq))
  have hE : (∏ p ∈ E, G p)*24 ≤ (∏ p ∈ E, D p)*39 := by
    dsimp only [E]
    rw [prod_pair (by decide : (3:ℕ) ≠ 13),prod_pair (by decide : (3:ℕ) ≠ 13)]
    have hh := Nat.mul_le_mul (hs 3 h3) (hs 13 h13)
    rw [mul_mul_mul_comm, mul_mul_mul_comm (D 3)] at hh
    exact hh
  have hEpos : 0 < (∏ p ∈ E, G p)*24 := by
    refine Nat.mul_pos (prod_pos ?_) (by decide)
    intro p hp
    have he := hsub hp
    have hpp := Nat.prime_of_mem_primeFactors he
    have hpos := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors he)
    exact (show 0 < 1 by decide).trans (geom_gt hpp (by omega))
  have hlt := (Nat.mul_lt_mul_of_pos_right ha hEpos).trans_le (Nat.mul_le_mul_left _ hE)
  rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ p ∈ T, D p), prod_sdiff hsub, prod_sdiff hsub] at hlt
  have hg : (∏ p ∈ n.primeFactors, G p) = sigma 1 (n^2) := (component_prod hn).symm
  have hd' : (∏ p ∈ n.primeFactors, D p) = n^2 := by
    calc
      _ = ∏ p ∈ n.primeFactors, (p^n.factorization p)^2 := by
        apply prod_congr rfl
        intro p hp
        simp only [D,← pow_mul,mul_comm (n.factorization p) 2]
      _ = n^2 := by
        rw [Finset.prod_pow]
        exact congrArg (fun x : ℕ => x^2) (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [hg,hd'] at hlt
  have hv3 := hv 3 h3 (by omega)
  have hth : 3^3 ∣ sigma 1 (n^2) := by
    have h9 : (13:ℕ) ∣ n := Nat.dvd_of_mem_primeFactors h13
    have h1 : 1 < n := (show 1 < 13 by decide).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h9)
    obtain ⟨b,hb⟩ := hd
    have hbr : b < 3 := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le (sigma 1 (n^2)))
      rw [← hb,mul_comm (sigma 1 _) 3]
      exact Nat.mul_lt_mul_of_pos_left (sigma_growth h1) (by decide)
    have hodd := (show Odd (3*n^2) from (by decide : Odd (3:ℕ)).mul ht.1.pow).of_dvd_nat
      (show b ∣ 3*n^2 from ⟨_,hb.trans (mul_comm _ b)⟩)
    obtain ⟨j,hj⟩ := hodd
    rw [show b = 1 by omega, mul_one] at hb
    rw [← hb,show (3:ℕ)^3 = 3*3^2 by decide]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors h3) 2)
  rw [trip_eq ht hv3 hth] at hlt
  omega

/- A binary modular exponent calculation for the Lucas primality certificate used in the
chain from 13. -/
private theorem cert_pow (p a t : ℕ) :
    (a : ZMod p)^t =
      ((Nat.binaryRec (motive := fun _ => ℕ) 1
        (fun b _ v => (v^2 * a^b.toNat) % p) t : ℕ) : ZMod p) := by
  induction t using Nat.binaryRec with
  | zero => rw [Nat.binaryRec_zero,pow_zero,Nat.cast_one]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl,rfl⟩
      simp
    rw [Nat.binaryRec_eq b n (.inr (by cases b <;> simp_all)),ZMod.natCast_mod]
    rw [show Nat.bit b n = n*2+b.toNat by cases b <;> simp [Nat.bit] <;> omega, pow_add,
      pow_mul, ih,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]

set_option maxRecDepth 3500 in
private theorem cert_one : ((37:ℕ) : ZMod 3737657091169)^(3737657091169 - 1 : ℕ) = 1 := by
  rw [cert_pow]
  have h : Nat.binaryRec (motive := fun _ => ℕ) 1
      (fun b _ v => (v^2 * 37^b.toNat) % 3737657091169) (3737657091169 - 1) = 1 := by decide
  rw [h,Nat.cast_one]

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1200000 in
theorem cert_big : Nat.Prime 3737657091169 := by
  apply lucas_primality _ ((37 : ℕ) : ZMod 3737657091169) cert_one
  intro q hq hd
  have he : (3737657091169 - 1 : ℕ) = 2^5 * 3^2 * 7 * 11 * 13 * 19 * 151 * 4519 := by decide
  rw [he] at hd
  have h2 : q ∣ 2^5 ↔ q ∣ 2 := ⟨hq.dvd_of_dvd_pow,fun h => h.trans (dvd_pow_self 2 (by decide))⟩
  have h3 : q ∣ 3^2 ↔ q ∣ 3 := ⟨hq.dvd_of_dvd_pow,fun h => h.trans (dvd_pow_self 3 (by decide))⟩
  simp only [hq.dvd_mul,h2,h3] at hd
  rw [Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 151),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4519)] at hd
  rw [cert_pow]
  intro hx
  have hm := (ZMod.natCast_eq_natCast_iff _ 1 3737657091169).mp (hx.trans Nat.cast_one.symm)
  rcases hd with ((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;>
    revert hm <;> decide

/- If only 3 may be nonsimple and w = 3, the chains from 7 through 79 and 331 force a cube
of 7. Use this obstruction for all prime lengths below 37. -/
private theorem seven_absent {n : ℕ} (h3 : 3 ∈ n.primeFactors)
    (hd : sigma 1 (n^2) ∣ 3*n^2)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hv : ∀ p ∈ n.primeFactors, p ≠ 3 → n.factorization p = 1) :
    7 ∉ n.primeFactors := by
  intro h7
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  let A := n.primeFactors
  have follow (p q : ℕ) (hp : p ∈ A) (hne : p ≠ 3) (hq : q.Prime)
      (hdiv : q ∣ ∑ i ∈ range 3, p^i) : q ∈ A :=
    push_prime hn hc hp hq (d := 3) (by rw [hv p hp hne]) hdiv
  have h19 := follow 7 19 h7 (by decide) (by norm_num) (by decide)
  have h127 := follow 19 127 h19 (by decide) (by norm_num) (by decide)
  have h5419 := follow 127 5419 h127 (by decide) (by norm_num) (by decide)
  have h31 := follow 5419 31 h5419 (by decide) (by norm_num) (by decide)
  have h331 := follow 31 331 h31 (by decide) (by norm_num) (by decide)
  have h313 := follow 5419 313 h5419 (by decide) (by norm_num) (by decide)
  have h181 := follow 313 181 h313 (by decide) (by norm_num) (by decide)
  have h79 := follow 181 79 h181 (by decide) (by norm_num) (by decide)
  have hsub : ({79,331} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨h79,h331⟩
  have hg : 7^3 ∣ sigma 1 (n^2) := by
    rw [component_prod hn]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ _ hsub)
    rw [prod_pair (by decide : (79:ℕ) ≠ 331), hv 79 h79 (by decide), hv 331 h331 (by decide)]
    decide
  have hl := ((show Nat.Prime 7 by norm_num).pow_dvd_iff_le_factorization
    (show (3:ℕ)*n^2 ≠ 0 by positivity)).mp (hg.trans hd)
  rw [Nat.factorization_mul (by decide : (3:ℕ) ≠ 0) (pow_ne_zero 2 hn), Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.prime_three.factorization,
    Finsupp.single_apply,hv 7 h7 (by decide)] at hl
  norm_num at hl

set_option maxHeartbeats 2000000 in
private theorem triple_lengths {n : ℕ} (h3 : 3 ∈ n.primeFactors)
    (hdv : sigma 1 (n^2) ∣ 3*n^2)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hv : ∀ p ∈ n.primeFactors, p ≠ 3 → n.factorization p = 1) :
    ∀ d : ℕ, d.Prime → d ∣ 2*n.factorization 3+1 → 37 ≤ d := by
  let A := n.primeFactors
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have follow (p q : ℕ) (hp : p ∈ A) (hne : p ≠ 3) (hq : q.Prime)
      (hdiv : q ∣ ∑ i ∈ range 3, p^i) : q ∈ A :=
    push_prime hn hc hp hq (d := 3) (by rw [hv p hp hne]) hdiv
  have ban7 : 7 ∉ A := seven_absent h3 hdv hc hv
  have ban79 : 79 ∉ A := fun hm => ban7 (follow 79 7 hm (by decide) (by norm_num) (by decide))
  have ban181 : 181 ∉ A := fun hm => ban79 (follow 181 79 hm (by decide) (by norm_num) (by decide))
  have ban313 : 313 ∉ A := fun hm => ban181 (follow 313 181 hm (by decide) (by norm_num) (by decide))
  have ban5419 : 5419 ∉ A := fun hm => ban313 (follow 5419 313 hm (by decide) (by norm_num) (by decide))
  have ban127 : 127 ∉ A := fun hm => ban5419 (follow 127 5419 hm (by decide) (by norm_num) (by decide))
  have ban19 : 19 ∉ A := fun hm => ban127 (follow 19 127 hm (by decide) (by norm_num) (by decide))
  have ban331 : 331 ∉ A := fun hm => ban7 (follow 331 7 hm (by decide) (by norm_num) (by decide))
  have ban31 : 31 ∉ A := fun hm => ban331 (follow 31 331 hm (by decide) (by norm_num) (by decide))
  have ban11 : 11 ∉ A := fun hm => ban7 (follow 11 7 hm (by decide) (by norm_num) (by decide))
  have ban5 : 5 ∉ A := fun hm => ban31 (follow 5 31 hm (by decide) (by norm_num) (by decide))
  have ban23 : 23 ∉ A := fun hm => ban7 (follow 23 7 hm (by decide) (by norm_num) (by decide))
  have ban67 : 67 ∉ A := fun hm => ban7 (follow 67 7 hm (by decide) (by norm_num) (by decide))
  have ban37 : 37 ∉ A := fun hm => ban7 (follow 37 7 hm (by decide) (by norm_num) (by decide))
  have ban47 : 47 ∉ A := fun hm => ban37 (follow 47 37 hm (by decide) (by norm_num) (by decide))
  have ban3541 : 3541 ∉ A := fun hm => ban19 (follow 3541 19 hm (by decide) (by norm_num) (by decide))
  have ban59 : 59 ∉ A := fun hm => ban3541 (follow 59 3541 hm (by decide) (by norm_num) (by decide))
  have ban151 : 151 ∉ A := fun hm => ban7 (follow 151 7 hm (by decide) (by norm_num) (by decide))
  have ban1871 : 1871 ∉ A := fun hm => ban7 (follow 1871 7 hm (by decide) (by norm_num) (by decide))
  have ban683 : 683 ∉ A := fun hm => ban7 (follow 683 7 hm (by decide) (by norm_num) (by decide))
  have ban433 : 433 ∉ A := fun hm => ban37 (follow 433 37 hm (by decide) (by norm_num) (by decide))
  have ban631 : 631 ∉ A := fun hm => ban433 (follow 631 433 hm (by decide) (by norm_num) (by decide))
  have ban43 : 43 ∉ A := fun hm => ban631 (follow 43 631 hm (by decide) (by norm_num) (by decide))
  have ban1597 : 1597 ∉ A := fun hm => ban43 (follow 1597 43 hm (by decide) (by norm_num) (by decide))
  have ban797161 : 797161 ∉ A := fun hm => ban151 (follow 797161 151 hm (by decide) (by norm_num) (by decide))
  have ban1621 : 1621 ∉ A := fun hm => ban7 (follow 1621 7 hm (by decide) (by norm_num) (by decide))
  have ban398581 : 398581 ∉ A := fun hm => ban1621 (follow 398581 1621 hm (by decide) (by norm_num) (by decide))
  have ban1093 : 1093 ∉ A := fun hm => ban398581 (follow 1093 398581 hm (by decide) (by norm_num) (by decide))
  have ban3737657091169 : 3737657091169 ∉ A := fun hm => ban181 (follow 3737657091169 181 hm (by decide) (by norm_num) (by decide))
  have ban3348577 : 3348577 ∉ A := fun hm => ban3737657091169 (follow 3348577 3737657091169 hm (by decide) cert_big (by decide))
  have ban3169 : 3169 ∉ A := fun hm => ban3348577 (follow 3169 3348577 hm (by decide) (by norm_num) (by decide))
  have ban97 : 97 ∉ A := fun hm => ban3169 (follow 97 3169 hm (by decide) (by norm_num) (by decide))
  have ban61 : 61 ∉ A := fun hm => ban97 (follow 61 97 hm (by decide) (by norm_num) (by decide))
  have ban13 : 13 ∉ A := fun hm => ban61 (follow 13 61 hm (by decide) (by norm_num) (by decide))
  intro d hdp hd
  by_contra! hl
  have hlist : ∀ i ∈ range 37, Nat.Prime i →
      i ∈ ({2,3,5,7,11,13,17,19,23,29,31} : Finset ℕ) := by decide
  have hm := hlist d (mem_range.mpr hl) hdp
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · exact ban13 (push_prime hn hc h3 (by norm_num) hd (by decide))
  · exact ban11 (push_prime hn hc h3 (by norm_num) hd (by decide))
  · exact ban1093 (push_prime hn hc h3 (by norm_num) hd (by decide))
  · exact ban23 (push_prime hn hc h3 (by norm_num) hd (by decide))
  · exact ban797161 (push_prime hn hc h3 (by norm_num) hd (by decide))
  · exact ban1871 (push_prime hn hc h3 (by norm_num) hd (by decide))
  · exact ban1597 (push_prime hn hc h3 (by norm_num) hd (by decide))
  · exact ban47 (push_prime hn hc h3 (by norm_num) hd (by decide))
  · exact ban59 (push_prime hn hc h3 (by norm_num) hd (by decide))
  · exact ban683 (push_prime hn hc h3 (by norm_num) hd (by decide))

/- The iteration grows until it stabilizes. After the first round a new prime is either 3
or one modulo 3. A simple prime of the latter kind uses a slot at 3. -/
theorem stage_bounds {F : Finset ℕ → Finset ℕ} {A B : Finset ℕ}
    (hB : B ⊆ A) (hg : ∀ T ⊆ A, T ⊆ F T ∧ F T ⊆ A)
    (i : ℕ) : B ⊆ F^[i] B ∧ F^[i] B ⊆ A := by
  induction i with
  | zero => exact ⟨Subset.rfl,hB⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.1.trans (hg _ ih.2).1,(hg _ ih.2).2⟩

theorem fixed_by {F : Finset ℕ → Finset ℕ} {A B : Finset ℕ}
    (hB : B ⊆ A) (hg : ∀ T ⊆ A, T ⊆ F T ∧ F T ⊆ A)
    {b : ℕ} (hu : (F (F^[b+1] B)).card ≤ (F B).card + b) :
    F (F^[b+1] B) = F^[b+1] B := by
  have hstep (i : ℕ) :
      F (F^[i+1] B) = F^[i+1] B ∨ (F B).card + (i+1) ≤ (F (F^[i+1] B)).card := by
    induction i with
    | zero =>
      by_cases h : F (F^[0+1] B) = F^[0+1] B
      · exact .inl h
      right
      have hss : F^[0+1] B ⊂ F (F^[0+1] B) :=
        ssubset_of_subset_of_ne (hg _ (stage_bounds hB hg 1).2).1 (Ne.symm h)
      simpa using Finset.card_lt_card hss
    | succ i ih =>
      rw [Function.iterate_succ_apply' F (i+1)]
      rcases ih with he|hi
      · exact .inl (by rw [he,he])
      by_cases h : F (F (F^[i+1] B)) = F (F^[i+1] B)
      · exact .inl h
      have hs := (hg _ (hg _ (stage_bounds hB hg (i+1)).2).2).1
      have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne hs (Ne.symm h))
      right
      omega
  exact (hstep b).resolve_right (by omega)

private theorem track_growth {F : Finset ℕ → Finset ℕ} {A B U : Finset ℕ}
    (hB : B ⊆ A) (hg : ∀ T ⊆ A, T ⊆ F T ∧ F T ⊆ A)
    (hu : ∀ T, B ⊆ T → T ⊆ A → F T ⊆ T ∪ F B ∪ U)
    (i : ℕ) : F^[i] B ⊆ F B ∪ U := by
  induction i with
  | zero => exact (hg _ hB).1.trans (subset_union_left)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hl,hr⟩ := stage_bounds hB hg i
    exact (hu _ hl hr).trans (union_subset (union_subset ih subset_union_left) subset_union_right)

theorem limited_iter {F : Finset ℕ → Finset ℕ} {A B U : Finset ℕ}
    (hB : B ⊆ A) (hg : ∀ T ⊆ A, T ⊆ F T ∧ F T ⊆ A)
    (hu : ∀ T, B ⊆ T → T ⊆ A → F T ⊆ T ∪ F B ∪ U)
    {b : ℕ} (hub : U.card ≤ b) :
    F (F^[b+1] B) = F^[b+1] B := by
  apply fixed_by hB hg
  rw [← Function.iterate_succ_apply' F (b+1) B]
  exact (card_le_card (track_growth hB hg hu _)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left hub _))

private theorem orbit {n : ℕ} (ht : IsTerm n)
    (hc : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (n^2) → r ∣ n^2)
    {B : Finset ℕ} (hB : B ⊆ n.primeFactors)
    (hheavy : ∀ p ∈ n.primeFactors, p ∉ B → n.factorization p = 1)
    {f : ℕ → ℕ} (hf : ∀ p ∈ n.primeFactors, f p = n.factorization p) :
    let G := fun p => ∑ i ∈ range (2*f p+1), p^i
    let F := fun T : Finset ℕ => T ∪ (∏ p ∈ T, G p).primeFactors
    let Z := F^[2*f 3+2+1] B
    B ⊆ Z ∧ Z ⊆ n.primeFactors ∧ F Z = Z := by
  intro G F Z
  have hn : n ≠ 0 := by obtain ⟨j,hj⟩ := ht.1; omega
  let A := n.primeFactors
  have he : sigma 1 (n^2) = ∏ p ∈ A, G p := by
    rw [component_prod hn]
    apply prod_congr rfl
    intro p hp
    simp only [G,hf p hp]
  have hs : ∀ T ⊆ A, (∏ p ∈ T, G p) ∣ sigma 1 (n^2) := by
    intro T hT
    rw [he]
    exact prod_dvd_prod_of_subset _ _ _ hT
  have hg : ∀ T ⊆ A, T ⊆ F T ∧ F T ⊆ A := by
    intro T hT
    refine ⟨subset_union_left,union_subset hT ?_⟩
    intro q hq
    obtain ⟨hqp,hqd,-⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hqp,hqp.dvd_of_dvd_pow (hc q hqp (hqd.trans (hs T hT))),hn⟩
  let C := A.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)
  let U := insert 3 C
  have hC : C ⊆ n.primeFactors := filter_subset _ _
  have hcap : C.card ≤ 2*n.factorization 3+1 := by
    apply count_obstruction hn Nat.prime_three ht.2.1 hC
    intro p hp
    obtain ⟨-,hm,hv⟩ := mem_filter.mp hp
    exact contribution Nat.prime_three hm (by rw [hv])
  have hU : U.card ≤ 2*f 3+2 := by
    have hl := card_insert_le 3 C
    by_cases h3 : 3 ∈ n.primeFactors
    · rw [hf 3 h3]
      exact hl.trans (by omega)
    have hz : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,hn⟩))
    exact hl.trans (by omega)
  have hu : ∀ T, B ⊆ T → T ⊆ A → F T ⊆ T ∪ F B ∪ U := by
    intro T hsub hT q hq
    rcases mem_union.mp hq with hqt|hqt
    · exact mem_union_left _ (mem_union_left _ hqt)
    obtain ⟨hqp,hqd,-⟩ := Nat.mem_primeFactors.mp hqt
    have hqa : q ∈ A := (hg T hT).2 (mem_union_right _ hqt)
    obtain ⟨p,hp,hd⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqd
    by_cases hb : p ∈ B
    · have hne := ne_zero_of_dvd_ne_zero (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne' (hs B hB)
      have hpb : q ∣ ∏ t ∈ B, G t := hd.trans (dvd_prod_of_mem _ hb)
      exact mem_union_left _ (mem_union_right _ (mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hqp,hpb,hne⟩)))
    by_cases hqb : q ∈ B
    · exact mem_union_left _ (mem_union_left _ (hsub hqb))
    have hd' : q ∣ ∑ i ∈ range 3, p^i := by
      simpa only [G,hf p (hT hp),hheavy p (hT hp) hb] using hd
    apply mem_union_right
    rcases three_output hqp hd' with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert_of_mem (mem_filter.mpr ⟨hqa,h,hheavy q hqa hqb⟩)
  obtain ⟨hl,hr⟩ := stage_bounds hB hg (2*f 3+2+1)
  exact ⟨hl,hr,limited_iter hB hg hu hU⟩

/- Every nonempty subset closed under its outputs contains the surplus prime. For surplus
3 there can be no proper such subset. -/
private theorem product_balance {n r : ℕ} (hn : n ≠ 0) (ho : Odd n) (hr : r.Prime)
    (hd : sigma 1 (n^2) ∣ r*n^2) {Z : Finset ℕ} (hZ : Z ⊆ n.primeFactors)
    (hz : Z.Nonempty) {f : ℕ → ℕ} (hf : ∀ p ∈ Z, f p = n.factorization p) :
    let G := fun p => ∑ i ∈ range (2*f p+1), p^i
    (∏ p ∈ Z, G p).primeFactors ⊆ Z →
    r ∈ Z ∧ (r = 3 → n.primeFactors ⊆ Z) ∧
      (∏ p ∈ Z, G p) ∣ r * ∏ p ∈ Z, p^(2*f p) := by
  intro G hcl
  let A := n.primeFactors
  let g := fun p : ℕ => ∑ i ∈ range (2*n.factorization p+1), p^i
  let c := fun p : ℕ => p^(2*n.factorization p)
  let m := ∏ p ∈ Z, c p
  let k := ∏ p ∈ A \ Z, c p
  let s := ∏ p ∈ Z, G p
  let t := ∏ p ∈ A \ Z, g p
  have hm : 0 < m := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hZ hp)).pos _
  have hs : m < s := by
    apply prod_lt_prod_of_nonempty (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hZ hp)).pos _) _ hz
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (hZ hp)
    have hpos := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (hZ hp))
    have ha := sigma_growth (one_lt_pow₀ hpp.one_lt hpos.ne')
    rw [← pow_mul, mul_comm _ 2, sigma_one_apply_prime_pow hpp] at ha
    simpa only [c,G,hf p hp] using ha
  have hsf : s*t = sigma 1 (n^2) := by
    have hsg : s = ∏ p ∈ Z, g p := by
      apply prod_congr rfl
      intro p hp
      simp only [G,g,hf p hp]
    rw [hsg,mul_comm,component_prod hn]
    exact prod_sdiff hZ
  have hmf : m*k = n^2 := by
    have hma : (∏ p ∈ A, c p) = n^2 := by
      calc
        _ = ∏ p ∈ A, (p^n.factorization p)^2 := by
          apply prod_congr rfl
          intro p hp
          simp only [c,← pow_mul,mul_comm (n.factorization p) 2]
        _ = n^2 := by
          rw [Finset.prod_pow]
          exact congrArg (fun x : ℕ => x^2) (Nat.prod_primeFactors_pow_factorization hn).symm
    rw [mul_comm]
    exact (prod_sdiff hZ).trans hma
  have hcop : s.Coprime k := by
    apply Nat.coprime_of_dvd
    intro q hq hqs hqk
    have hqZ := hcl (Nat.mem_primeFactors.mpr ⟨hq,hqs,(hm.trans hs).ne'⟩)
    obtain ⟨p,hp,hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqk
    obtain ⟨hpA,hpn⟩ := mem_sdiff.mp hp
    have heq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hpA)).mp
      (hq.dvd_of_dvd_pow hqp)
    exact hpn (heq ▸ hqZ)
  rw [← hsf,← hmf] at hd
  obtain ⟨b,hb,hbr,htk,hrs,-⟩ := cut_balance hm hs hr hd hcop
  have hmc : (∏ p ∈ Z, p^(2*f p)) = m := by
    apply prod_congr rfl
    intro p hp
    rw [hf p hp]
  rw [hmc]
  refine ⟨hcl (Nat.mem_primeFactors.mpr ⟨hr,hrs,(hm.trans hs).ne'⟩),?_,⟨b,hb.symm⟩⟩
  intro hr3 p hp
  by_contra hnZ
  have hmOdd : Odd m := ho.pow.of_dvd_nat (show m ∣ n^2 from ⟨k,hmf.symm⟩)
  have hodd : Odd b := ((show Odd r by rw [hr3]; decide).mul hmOdd).of_dvd_nat
    ⟨s,hb.symm.trans (mul_comm s b)⟩
  obtain ⟨j,hj⟩ := hodd
  rw [show b = 1 by omega,one_mul] at htk
  have hne : (A \ Z).Nonempty := ⟨p,mem_sdiff.mpr ⟨hp,hnZ⟩⟩
  have hpos (u) (hu : u ∈ A \ Z) : 0 < c u :=
    pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hu).1).pos _
  have hl : k < t := by
    apply prod_lt_prod_of_nonempty hpos _ hne
    intro u hu
    have hum := (mem_sdiff.mp hu).1
    have hup := Nat.prime_of_mem_primeFactors hum
    have ha := hup.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hum)
    have hsg := sigma_growth (one_lt_pow₀ hup.one_lt ha.ne')
    rw [← pow_mul, mul_comm _ 2, sigma_one_apply_prime_pow hup] at hsg
    exact hsg
  exact (not_le.mpr hl) (Nat.le_of_dvd (prod_pos hpos) htk)

/- Until r first appears, the orbit only needs to know the exponents on the remaining
nonsimple primes. -/
private theorem find_hit {F : Finset ℕ → Finset ℕ} {A B U : Finset ℕ} {r b : ℕ}
    (hf : ∀ T, T ⊆ F T) (hB : B ⊆ A) (hr : r ∉ B)
    (hu : U.card ≤ b)
    (hs : ∀ T, B ⊆ T → T ⊆ A → r ∉ T →
      T ⊂ F T ∧ F T ⊆ A ∧ F T ⊆ T ∪ F B ∪ U) :
    r ∈ F^[b+2] B := by
  have hstep (i : ℕ) :
      r ∈ F^[i+1] B ∨
        (B ⊆ F^[i+1] B ∧ F^[i+1] B ⊆ A ∧ F^[i+1] B ⊆ F B ∪ U ∧
          (F B).card + i ≤ (F^[i+1] B).card) := by
    induction i with
    | zero =>
      right
      simpa only [Nat.zero_add,Function.iterate_one,add_zero] using
        And.intro (hf B) (And.intro (hs B Subset.rfl hB hr).2.1
          (And.intro (show F B ⊆ F B ∪ U from subset_union_left) (le_refl (F B).card)))
    | succ i ih =>
      rw [Function.iterate_succ_apply' F (i+1)]
      by_cases h : r ∈ F^[i+1] B
      · exact .inl (hf _ h)
      obtain ⟨h1,h2,h3,h4⟩ := ih.resolve_left h
      obtain ⟨hlt,hsub,hbound⟩ := hs _ h1 h2 h
      refine .inr ⟨h1.trans (hf _),hsub,?_,?_⟩
      · exact hbound.trans (union_subset (union_subset h3 subset_union_left) subset_union_right)
      · have := Finset.card_lt_card hlt
        omega
  apply (hstep (b+1)).resolve_right
  rintro ⟨-, -, hsub, hsize⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

private theorem first_hit {n r w : ℕ} (ht : IsTerm n)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hr : r ∈ n.primeFactors) (hr3 : r ≠ 3)
    (hw : w.Prime) (hsur : r = w ∨ w = 3) (hd : sigma 1 (n^2) ∣ w*n^2)
    {B : Finset ℕ} (hz : B.Nonempty) (hB : B ⊆ n.primeFactors) (hrB : r ∉ B)
    (hheavy : ∀ p ∈ n.primeFactors, p ≠ r → p ∉ B → n.factorization p = 1)
    {f : ℕ → ℕ} (hf : ∀ p ∈ n.primeFactors, p ≠ r → f p = n.factorization p) :
    let G := fun p => ∑ i ∈ range (2*f p+1), p^i
    let F := fun T : Finset ℕ => T ∪ (∏ p ∈ T, G p).primeFactors
    r ∈ F^[2*f 3+3+2] B := by
  intro G F
  have hn : n ≠ 0 := by obtain ⟨j,hj⟩ := ht.1; omega
  let A := n.primeFactors
  have hs : ∀ T ⊆ A, r ∉ T → (∏ p ∈ T, G p) ∣ sigma 1 (n^2) := by
    intro T hT hrT
    rw [component_prod hn]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ _ hT)
    apply dvd_of_eq
    apply prod_congr rfl
    intro p hp
    have hne : p ≠ r := fun h => hrT (h ▸ hp)
    simp only [G,hf p (hT hp) hne]
  let C := A.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)
  let U := insert r (insert 3 C)
  have hC : C ⊆ n.primeFactors := filter_subset _ _
  have hcap : C.card ≤ 2*n.factorization 3+1 := by
    apply count_obstruction hn Nat.prime_three ht.2.1 hC
    intro p hp
    obtain ⟨-,hm,hv⟩ := mem_filter.mp hp
    exact contribution Nat.prime_three hm (by rw [hv])
  have hU : U.card ≤ 2*f 3+3 := by
    have hl := card_insert_le 3 C
    have hl' := card_insert_le r (insert 3 C)
    dsimp only [U]
    by_cases h3 : 3 ∈ n.primeFactors
    · rw [hf 3 h3 hr3.symm]
      omega
    have h0 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,hn⟩))
    omega
  apply find_hit (F := F) (fun _ => subset_union_left) hB hrB hU
  intro T hsub hT hrT
  have hfa : F T ⊆ A := by
    apply union_subset hT
    intro q hq
    obtain ⟨hqp,hqd,-⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hqp,hqp.dvd_of_dvd_pow (hc q hqp (hqd.trans (hs T hT hrT))),hn⟩
  refine ⟨⟨subset_union_left,?_⟩,hfa,?_⟩
  · intro hback
    have hfT : ∀ p ∈ T, f p = n.factorization p := fun p hp =>
      hf p (hT hp) (fun h => hrT (h ▸ hp))
    have hbal := product_balance hn ht.1 hw hd hT (hz.mono hsub) hfT
      (subset_union_right.trans hback)
    rcases hsur with h|h
    · exact hrT (h.symm ▸ hbal.1)
    exact hrT (hbal.2.1 h hr)
  intro q hq
  have hqa := hfa hq
  rcases mem_union.mp hq with hqt|hqt
  · exact mem_union_left _ (mem_union_left _ hqt)
  obtain ⟨hqp,hqd,-⟩ := Nat.mem_primeFactors.mp hqt
  obtain ⟨p,hp,hdiv⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hqd
  have hpr : p ≠ r := fun h => hrT (h ▸ hp)
  by_cases hb : p ∈ B
  · have hne := ne_zero_of_dvd_ne_zero (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne' (hs B hB hrB)
    have hpb : q ∣ ∏ t ∈ B, G t := hdiv.trans (dvd_prod_of_mem _ hb)
    exact mem_union_left _ (mem_union_right _ (mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hqp,hpb,hne⟩)))
  by_cases hqb : q ∈ B
  · exact mem_union_left _ (mem_union_left _ (hsub hqb))
  have hd' : q ∣ ∑ i ∈ range 3, p^i := by
    simpa only [G,hf p (hT hp) hpr,hheavy p (hT hp) hpr hb] using hdiv
  apply mem_union_right
  by_cases hqr : q = r
  · exact mem_insert.mpr (.inl hqr)
  apply mem_insert_of_mem
  rcases three_output hqp hd' with h|h
  · exact mem_insert.mpr (.inl h)
  exact mem_insert_of_mem (mem_filter.mpr ⟨hqa,h,hheavy q hqa hqr hqb⟩)

/- To bound the support independently of the exponent e at r, charge the exceptional
simple donors to prime divisors of the length at r. Twice their number is bounded by the
divisor count of that length. -/
theorem support_divisors {L : ℕ} (hL : L ≠ 0) :
    2*L.primeFactors.card ≤ L.divisors.card := by
  have he : L.divisors.card = ∏ p ∈ L.primeFactors, (L.factorization p + 1) := by
    have he' := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 0) hL
    simpa [sigma_zero_apply] using he'
  rw [he]
  have hpow (k : ℕ) : 2*k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      by_cases h : k = 0
      · subst k; decide
      omega
  apply (hpow _).trans
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod' (fun p hp => ?_)
  have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hL
    (Nat.dvd_of_mem_primeFactors hp)
  omega

theorem pure_index {p r e L : ℕ} (hp : p.Prime) (hr : r.Prime)
    (he : p^2+p+1 = r^e)
    (hd : p^2 ∣ ∑ i ∈ range L, r^i) : p ∣ L := by
  have ho : p^2 ∣ r^L-1 :=
    (hd.mul_right (r-1)).trans (dvd_of_eq (geom_sum_mul_of_one_le hr.one_lt.le L))
  have ho' := ho.trans (Nat.pow_sub_one_dvd_pow_sub_one r (dvd_mul_left L e))
  rw [pow_mul,← he] at ho'
  have hg := geom_sum_mul_of_one_le (show 1 ≤ p^2+p+1 by omega) L
  rw [← hg, Nat.add_sub_cancel,show p^2+p = (p+1)*p by ring,← mul_assoc,pow_two p] at ho'
  have hd' := (Nat.mul_dvd_mul_iff_right hp.pos).mp ho'
  have he' : ¬p ∣ p+1 := fun h => hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h)
  have hval := (hp.dvd_mul.mp hd').resolve_right he'
  have hmod : ((p+1)*p+1)%p = 1 := by simp [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
  exact ((prime_dvd_geometric_sum_iff hp).mp hval).resolve_right
    (fun h => h.1 hmod) |>.2

private theorem receives_square {n r p b w : ℕ} (hr : r ∈ n.primeFactors)
    (hp : p ∈ n.primeFactors) (hl : r < p)
    (hb : 0 < b) (hbr : b < r)
    (he : sigma 1 (n^2)*b = w*n^2)
    {B : Finset ℕ} (hB : B ⊆ n.primeFactors)
    (hv : ∀ u ∈ n.primeFactors, u ≠ r → u ∉ B → n.factorization u = 1)
    (h3 : 3 < p) (hc : p % 3 ≠ 1)
    (hP : p ∉ (∏ u ∈ B, ∑ i ∈ range (2*n.factorization u+1), u^i).primeFactors) :
    p^2 ∣ ∑ i ∈ range (2*n.factorization r+1), r^i := by
  obtain ⟨hpp,hpn,hn⟩ := Nat.mem_primeFactors.mp hp
  let G := fun u => ∑ i ∈ range (2*n.factorization u+1), u^i
  have hpow : p^2 ∣ sigma 1 (n^2) := by
    have hpb := hpp.coprime_iff_not_dvd.mpr
      (show ¬p ∣ b from fun h => (not_le.mpr (hbr.trans hl)) (Nat.le_of_dvd hb h))
    apply (hpb.pow_left 2).dvd_of_dvd_mul_right
    rw [he]
    exact (pow_dvd_pow_of_dvd hpn 2).trans (dvd_mul_left _ _)
  have h0 : (∏ u ∈ B, G u) ≠ 0 := by
    apply ne_zero_of_dvd_ne_zero (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne'
    rw [component_prod hn]
    exact prod_dvd_prod_of_subset _ _ _ hB
  have hco : p.Coprime (∏ u ∈ n.primeFactors.erase r, G u) := by
    apply hpp.coprime_iff_not_dvd.mpr
    intro hdiv
    obtain ⟨u,hu,hd⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hdiv
    obtain ⟨hne,hum⟩ := mem_erase.mp hu
    by_cases hub : u ∈ B
    · exact hP (Nat.mem_primeFactors.mpr ⟨hpp, hd.trans (dvd_prod_of_mem G hub),h0⟩)
    have hd' : p ∣ ∑ i ∈ range 3, u^i := by simpa only [G,hv u hum hne hub] using hd
    exact hc ((three_output hpp hd').resolve_left h3.ne')
  rw [component_prod hn, ← mul_prod_erase _ _ hr] at hpow
  exact (hco.pow_left 2).dvd_of_dvd_mul_right hpow

set_option maxHeartbeats 1300000 in
private theorem finite_support {n r b w : ℕ} (hr : r ∈ n.primeFactors) (hr3 : 3 < r)
    (hb : 0 < b) (hbr : b < r)
    (he : sigma 1 (n^2)*b = w*n^2)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hprime : (sigma 1 (n^2) / (sigma 1 (n^2)).gcd (n^2)).Prime)
    (hdc : (2*n.factorization r+1).divisors.card ≤ n.primeFactors.card)
    {B : Finset ℕ} (hB : B ⊆ n.primeFactors)
    (hv : ∀ u ∈ n.primeFactors, u ≠ r → u ∉ B → n.factorization u = 1) :
    let P := ∏ u ∈ B, ∑ i ∈ range (2*n.factorization u+1), u^i
    n.primeFactors.card ≤ 2*(r+1 + B.card + 5*(2*n.factorization 3+1) +
      (∑ u ∈ B, (2*n.factorization u+1)) + P.primeFactors.card) := by
  intro P
  let A := n.primeFactors
  let G := fun u => ∑ i ∈ range (2*n.factorization u+1), u^i
  let L := 2*n.factorization r+1
  let C := A.filter (fun q => q ≠ r ∧ q % 3 = 1 ∧ q ∉ B)
  let I := fun q => A.filter (fun p => q ∣ G p)
  let J := (B.biUnion I ∪ C.biUnion I) ∪ I 3
  obtain ⟨hrp,-,hn⟩ := Nat.mem_primeFactors.mp hr
  have hCs : C ⊆ n.primeFactors := filter_subset _ _
  have hC : C.card ≤ 2*n.factorization 3+1 := by
    apply count_obstruction hn Nat.prime_three hprime hCs
    intro p hp
    obtain ⟨hm,hne,hmo,hpB⟩ := mem_filter.mp hp
    exact contribution Nat.prime_three hmo (by rw [hv p hm hne hpB])
  have hI (q : ℕ) (hq : q.Prime) :
      (I q).card ≤ 2*n.factorization q+1 := by
    have hsub : I q ⊆ n.primeFactors := filter_subset _ _
    exact count_obstruction hn hq hprime hsub (fun p hp => (mem_filter.mp hp).2)
  have hIB : (B.biUnion I).card ≤ ∑ q ∈ B, (2*n.factorization q+1) := by
    apply card_biUnion_le.trans
    exact sum_le_sum fun q hq => hI q (Nat.prime_of_mem_primeFactors (hB hq))
  have hIC : (C.biUnion I).card ≤ 3*(2*n.factorization 3+1) := by
    calc
      _ ≤ ∑ q ∈ C, (I q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ C, (3:ℕ) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hm,hne,-,hnb⟩ := mem_filter.mp hq
        have hi := hI q (Nat.prime_of_mem_primeFactors hm)
        rw [hv q hm hne hnb] at hi
        exact hi
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; omega
  have hJ : J.card ≤ (∑ u ∈ B, (2*n.factorization u+1)) + 4*(2*n.factorization 3+1) := by
    have hi := hI 3 Nat.prime_three
    apply (card_union_le _ _).trans
    have := card_union_le (B.biUnion I) (C.biUnion I)
    omega
  have hsub : A ⊆ (((range (r+1) ∪ B) ∪ C) ∪ J) ∪ (P.primeFactors ∪ L.primeFactors) := by
    intro p hp
    by_contra hh
    simp only [mem_union,mem_range,not_or] at hh
    obtain ⟨⟨⟨⟨hpr,hpb⟩,hpc⟩,hpj⟩,hpP,hpL⟩ := hh
    have hl : r < p := by omega
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hmod : p % 3 ≠ 1 :=
      fun h => hpc (mem_filter.mpr ⟨hp,hl.ne',h,hpb⟩)
    have hsq := receives_square hr hp hl hb hbr he hB hv (by omega) hmod hpP
    have heq : G p = p^2+p+1 := by
      simp only [G,hv p hp hl.ne' hpb]
      norm_num [sum_range_succ]
      ring
    have h0 : G p ≠ 0 := by rw [heq]; omega
    have hpow : G p = r^(G p).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd h0
      intro q hq hqd
      by_contra hne
      have hpi : p ∈ I q := mem_filter.mpr ⟨hp,hqd⟩
      have hsig : q ∣ sigma 1 (n^2) := by
        rw [component_prod hn]
        exact hqd.trans (dvd_prod_of_mem G hp)
      have hqa := Nat.mem_primeFactors.mpr ⟨hq,hq.dvd_of_dvd_pow (hc q hq hsig),hn⟩
      apply hpj
      have hqd' : q ∣ ∑ i ∈ range 3, p^i := by
        simpa only [G,hv p hp hl.ne' hpb] using hqd
      rcases three_output hq hqd' with he3|he3
      · subst q
        exact mem_union_right _ hpi
      apply mem_union_left
      by_cases hqb : q ∈ B
      · exact mem_union_left _ (mem_biUnion.mpr ⟨q,hqb,hpi⟩)
      have hqc : q ∈ C := mem_filter.mpr ⟨hqa,hne,he3,hqb⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,hqc,hpi⟩)
    exact hpL (Nat.mem_primeFactors.mpr ⟨hpp,pure_index hpp hrp (heq.symm.trans hpow) hsq,
      show L ≠ 0 by unfold L; omega⟩)
  have hL : 2*L.primeFactors.card ≤ A.card :=
    (support_divisors (show L ≠ 0 by unfold L; omega)).trans hdc
  have ha := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_union_le (range (r+1)) B
  rw [card_range] at h1
  have h2 := card_union_le (range (r+1) ∪ B) C
  have h3 := card_union_le (range (r+1) ∪ B ∪ C) J
  have h4 := card_union_le P.primeFactors L.primeFactors
  change A.card ≤ _
  omega

/- Bound the height of the omitted power. A strict rational gap forces a small prime among
the remaining simple primes. Absorb it and repeat. Odd and even coefficients rule out
equality at every stage. -/
private theorem tail_product (T : Finset ℕ) (C : ℕ)
    (h : ∀ p ∈ T, C < p) (hk : T.card ≤ C) :
    (C-T.card)*(∏ p ∈ T, (p^2+p+1)) ≤ C*(∏ p ∈ T, p^2) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [card_insert_of_notMem hp] at hk
    have hl := h p (mem_insert_self p T)
    have hu := ih (fun q hq => h q (mem_insert_of_mem hq)) (by omega)
    have hj : (C-(T.card+1))*(p^2+p+1) ≤ (C-T.card)*p^2 := by
      have hq : C-T.card = (C-(T.card+1))+1 := by omega
      rw [hq]
      have hlt : (C-(T.card+1))+1 ≤ p := by omega
      nlinarith [Nat.mul_le_mul_right (p+1) hlt]
    rw [card_insert_of_notMem hp,prod_insert hp,prod_insert hp]
    calc
      _ = ((C-(T.card+1))*(p^2+p+1))*(∏ x ∈ T, (x^2+x+1)) := by ac_rfl
      _ ≤ ((C-T.card)*p^2)*(∏ x ∈ T, (x^2+x+1)) := Nat.mul_le_mul_right _ hj
      _ = ((C-T.card)*(∏ x ∈ T, (x^2+x+1)))*p^2 := by ac_rfl
      _ ≤ (C*(∏ x ∈ T, x^2))*p^2 := Nat.mul_le_mul_right _ hu
      _ = _ := by ac_rfl

private theorem first_small {T : Finset ℕ} {u v : ℕ} (hlt : u < v)
    (h : v*(∏ p ∈ T, p^2) < u*(∏ p ∈ T, (p^2+p+1))) :
    ∃ p ∈ T, p ≤ T.card * v := by
  have hn : 0 < T.card := by
    by_contra! h0
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    simp [he] at h
    omega
  by_contra! hbig
  have hk : T.card ≤ T.card*v := Nat.le_mul_of_pos_right _ (by omega)
  have hu : T.card*u ≤ T.card*v - T.card := by
    have hh := Nat.mul_le_mul_left T.card (show u+1 ≤ v from hlt)
    rw [Nat.mul_add,mul_one] at hh
    omega
  have hc := tail_product T (T.card*v) hbig hk
  have hl := (Nat.mul_le_mul_right (∏ p ∈ T, (p^2+p+1)) hu).trans hc
  rw [mul_assoc, mul_assoc T.card v] at hl
  exact (not_lt.mpr (Nat.le_of_mul_le_mul_left hl hn)) h

set_option maxHeartbeats 800000 in
private theorem height (T : Finset ℕ) (hp : ∀ p ∈ T, Odd p ∧ 2 ≤ p)
    (x : ℕ) (hx : 1 < x) :
    ∀ u v M : ℕ, Odd u → Even v → 2 ≤ M → u ≤ M → v ≤ M → T.card ≤ M →
      u*(∏ p ∈ T, (p^2+p+1))*(x-1) = v*(∏ p ∈ T, p^2)*x →
      x ≤ M^(7^T.card) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro u v M hu hv hM huM hvM hk he
    have hne : u ≠ v := by
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      omega
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hs := prod_pos (s := T) (f := fun p => p^2+p+1) (fun p _ => by omega)
      have hpos : 0 < u := by obtain ⟨a,ha⟩ := hu; omega
      have hgap : v*(∏ p ∈ T, p^2) < u*(∏ p ∈ T, (p^2+p+1)) := by
        apply lt_of_mul_lt_mul_right _ (Nat.zero_le x)
        rw [← he]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hpos hs)
      obtain ⟨p,hpT,hpl⟩ := first_small hlt hgap
      obtain ⟨hop,hp2⟩ := hp p hpT
      have hps : p ≤ M^2 := hpl.trans (by rw [pow_two]; exact Nat.mul_le_mul hk hvM)
      have hle : p^2+p+1 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp2]
      have h6 : p^2+p+1 ≤ M^6 := hle.trans (by simpa only [← pow_mul] using Nat.pow_le_pow_left hps 3)
      have h7 : M*M^6 = M^7 := (pow_succ' M 6).symm
      have hM' : M ≤ M^7 := Nat.le_self_pow (by decide) _
      have hodd : Odd (p^2+p+1) := by
        obtain ⟨a,ha⟩ := hop
        exact ⟨2*a^2+3*a+1,by rw [ha]; ring⟩
      rw [← mul_prod_erase T (fun t => t^2+t+1) hpT, ← mul_prod_erase T (fun t => t^2) hpT,
        ← mul_assoc u,← mul_assoc v] at he
      have hcard := card_erase_add_one hpT
      have hres := ih _ (erase_ssubset hpT) (fun t ht => hp t (mem_of_mem_erase ht))
        (u*(p^2+p+1)) (v*p^2) (M^7) (hu.mul hodd) (hv.mul_right _) (hM.trans hM')
        ((Nat.mul_le_mul huM h6).trans h7.le)
        ((Nat.mul_le_mul hvM (show p^2 ≤ M^6 by omega)).trans h7.le)
        (by omega) he
      rw [← pow_mul,← pow_succ', hcard] at hres
      exact hres
    · have hd : (∏ p ∈ T, p^2) ≤ (∏ p ∈ T, (p^2+p+1)) :=
        Finset.prod_le_prod' (fun p _ => by omega)
      have hd0 : 0 < ∏ p ∈ T, p^2 :=
        prod_pos (fun p h => pow_pos (by have := (hp p h).2; omega) _)
      have hle := Nat.mul_le_mul_right (x-1) (Nat.mul_le_mul_left u hd)
      rw [he] at hle
      have hxu : u*(x-1) ≤ v*x := by
        apply Nat.le_of_mul_le_mul_right _ hd0
        convert hle using 1 <;> ac_rfl
      rw [Nat.mul_sub,mul_one] at hxu
      have hvx := Nat.mul_le_mul_right x (show v+1 ≤ u from hgt)
      rw [add_mul,one_mul] at hvx
      exact (show x ≤ M by omega).trans (Nat.le_self_pow (by positivity) M)

private theorem block_odd {n : ℕ} (ho : Odd n) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    Odd (∏ p ∈ T, ∑ i ∈ range (2*n.factorization p+1), p^i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [insert_subset_iff] at hT
    rw [prod_insert hp]
    apply Odd.mul _ (ih hT.2)
    have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hT.1)
    rw [Finset.odd_sum_iff_odd_card_odd, filter_eq_self.mpr (fun i _ => hpo.pow),card_range]
    exact ⟨n.factorization p,rfl⟩

private theorem block_large {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p^(2*n.factorization p)) ≤
      ∏ p ∈ T, ∑ i ∈ range (2*n.factorization p+1), p^i := by
  apply prod_le_prod'
  intro p hp
  have hm := hT hp
  have hpp := Nat.prime_of_mem_primeFactors hm
  have hv := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hm)
  have hs := sigma_growth (one_lt_pow₀ hpp.one_lt hv.ne')
  rw [← pow_mul,mul_comm _ 2,sigma_one_apply_prime_pow hpp] at hs
  exact hs.le

set_option maxHeartbeats 1600000 in
private theorem height_removed {n r w b K : ℕ} (ho : Odd n) (hr : r ∈ n.primeFactors)
    (hwo : Odd w) (hwr : w ≤ r) (hbr : b < r)
    (he : sigma 1 (n^2)*b = w*n^2)
    {B : Finset ℕ} (hB : B ⊆ n.primeFactors) (hrB : r ∉ B)
    (hv : ∀ u ∈ n.primeFactors, u ≠ r → u ∉ B → n.factorization u = 1)
    (hk : n.primeFactors.card ≤ K) :
    let P := ∏ u ∈ B, ∑ i ∈ range (2*n.factorization u+1), u^i
    r^(2*n.factorization r+1) ≤ (K+2+r^2*P)^(7^K) := by
  intro P
  let A := n.primeFactors
  let T := A \ insert r B
  let G := fun p => ∑ i ∈ range (2*n.factorization p+1), p^i
  let D := fun p => p^(2*n.factorization p)
  let Q := ∏ p ∈ B, D p
  let L := 2*n.factorization r+1
  let x := r^L
  let M := K+2+r^2*P
  let u := b*r*P
  let v := w*(r-1)*Q
  obtain ⟨hrp,hrn,hn⟩ := Nat.mem_primeFactors.mp hr
  have hsub : insert r B ⊆ A := insert_subset_iff.mpr ⟨hr,hB⟩
  have hta : T ⊆ A := sdiff_subset
  have hflat (p : ℕ) (hp : p ∈ T) : n.factorization p = 1 := by
    obtain ⟨hm,hne⟩ := mem_sdiff.mp hp
    exact hv p hm (fun h => hne (mem_insert.mpr (.inl h))) (fun h => hne (mem_insert_of_mem h))
  have hG : sigma 1 (n^2) = (∏ p ∈ T, (p^2+p+1)) * (G r*P) := by
    rw [component_prod hn,← prod_sdiff hsub,prod_insert hrB]
    apply congrArg (· * (G r*P))
    apply prod_congr rfl
    intro p hp
    rw [hflat p hp]
    norm_num [sum_range_succ]
    ring
  have hD : n^2 = (∏ p ∈ T, p^2)*(D r*Q) := by
    have hfull : n^2 = ∏ p ∈ A, D p := by
      calc
        _ = (∏ p ∈ A, p^n.factorization p)^2 :=
          congrArg (fun x : ℕ => x^2) (Nat.prod_primeFactors_pow_factorization hn)
        _ = _ := by
          rw [← Finset.prod_pow]
          apply prod_congr rfl
          intro p hp
          simp only [D,← pow_mul,mul_comm (n.factorization p) 2]
    rw [hfull,← prod_sdiff hsub,prod_insert hrB]
    apply congrArg (· * (D r*Q))
    apply prod_congr rfl
    intro p hp
    simp only [D,hflat p hp,mul_one]
  have hx : 1 < x := one_lt_pow₀ hrp.one_lt (show L ≠ 0 by unfold L; omega)
  have heq : u*(∏ p ∈ T, (p^2+p+1))*(x-1) = v*(∏ p ∈ T, p^2)*x := by
    have hgr : x-1 = G r*(r-1) := (geom_sum_mul_of_one_le hrp.one_lt.le L).symm
    have hxr : x = D r*r := pow_succ r _
    rw [hgr,hxr]
    rw [hG,hD] at he
    dsimp only [u,v]
    calc
      _ = ((∏ p ∈ T, (p^2+p+1))*(G r*P)*b)*r*(r-1) := by ac_rfl
      _ = (w*((∏ p ∈ T, p^2)*(D r*Q)))*r*(r-1) := by rw [he]
      _ = _ := by ac_rfl
  have hro := ho.of_dvd_nat hrn
  have hbo := (hwo.mul (show Odd (n^2) from ho.pow)).of_dvd_nat
    (show b ∣ w*n^2 from ⟨_,he.symm.trans (mul_comm _ b)⟩)
  have hu : Odd u := (hbo.mul hro).mul (block_odd ho hB)
  have hve : Even v := ((Nat.Odd.sub_odd hro (by decide : Odd (1:ℕ))).mul_left w).mul_right Q
  have hQP : Q ≤ P := block_large hn hB
  have huM : u ≤ M := by
    have h : b*r ≤ r^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hbr.le
    exact (Nat.mul_le_mul_right P h).trans (Nat.le_add_left _ _)
  have hvM : v ≤ M := by
    have h : w*(r-1) ≤ r^2 := by rw [pow_two]; exact Nat.mul_le_mul hwr (Nat.sub_le _ _)
    exact (Nat.mul_le_mul h hQP).trans (Nat.le_add_left _ _)
  have htk : T.card ≤ K := (card_le_card hta).trans hk
  have hM : 2 ≤ M := by unfold M; omega
  have hres := height T (fun p hp => ⟨ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hta hp)),
    (Nat.prime_of_mem_primeFactors (hta hp)).two_le⟩) x hx u v M hu hve hM huM hvM
    (by unfold M; omega) heq
  exact hres.trans (Nat.pow_le_pow_right (by omega : 0 < M)
    (Nat.pow_le_pow_right (by decide : 0 < 7) htk))

/- Apply the two arithmetic tests to the data extracted from the original hypotheses. -/
private theorem forbid_excess {n w : ℕ} (hn : n ≠ 0)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hw : w.Prime) (hd : sigma 1 (n^2) ∣ w*n^2)
    {Z : Finset ℕ} (hz : Z ⊆ n.primeFactors)
    {g : ℕ → ℕ} (hg : ∀ p ∈ n.primeFactors, g p = n.factorization p)
    (hx : ∃ q : ℕ, q.Prime ∧ q^(2*g q + 1 + (if q = w then 1 else 0)) ∣
        ∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i) : False := by
  obtain ⟨q,hq,hpow⟩ := hx
  have hs : q^(2*g q + 1 + (if q = w then 1 else 0)) ∣ sigma 1 (n^2) := by
    apply hpow.trans
    rw [component_prod hn]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ _ hz)
    apply dvd_of_eq
    apply prod_congr rfl
    intro p hp
    rw [hg p (hz hp)]
  have hq' := hq.dvd_of_dvd_pow (hc _ hq ((dvd_pow_self q (by omega)).trans hs))
  have hqn := Nat.mem_primeFactors.mpr ⟨hq,hq',hn⟩
  have hl := (hq.pow_dvd_iff_le_factorization (mul_ne_zero hw.ne_zero
    (pow_ne_zero 2 hn))).mp (hs.trans hd)
  rw [Nat.factorization_mul hw.ne_zero (pow_ne_zero 2 hn), Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hw.factorization,Finsupp.single_apply,
    hg q hqn] at hl
  split_ifs at hl <;> omega

private theorem deal_single (h : H1) {n : ℕ}
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (h3 : 3 ∈ n.primeFactors) (hd : sigma 1 (n^2) ∣ 3*n^2)
    (hv : ∀ p ∈ n.primeFactors, p ≠ 3 → n.factorization p = 1) : False := by
  have hn := (Nat.mem_primeFactors.mp h3).2.2
  have ha := Nat.prime_three.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors h3)
  have htL := triple_lengths h3 hd hc hv
  let a := n.factorization 3
  let L := 2*a+1
  have hl : 1 < L := by unfold L a; omega
  have hlf := htL _ (Nat.minFac_prime hl.ne') (Nat.minFac_dvd L)
  let d := L.minFac
  have hdp := Nat.minFac_prime hl.ne'
  let A := n.primeFactors
  let G := fun p : ℕ => ∑ i ∈ range (if p = 3 then d else 3), p^i
  let F := fun T : Finset ℕ => T ∪ (∏ p ∈ T, G p).primeFactors
  have hs (T) (hT : T ⊆ A) : (∏ p ∈ T, G p) ∣ sigma 1 (n^2) := by
    rw [component_prod hn]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ _ hT)
    apply prod_dvd_prod_of_dvd
    intro p hp
    apply geom_dvd (Nat.prime_of_mem_primeFactors (hT hp))
    by_cases he : p = 3
    · subst p
      simpa only [if_true] using (Nat.minFac_dvd L)
    rw [if_neg he,hv p (hT hp) he]
  have hg : ∀ T ⊆ A, T ⊆ F T ∧ F T ⊆ A := by
    intro T hT
    refine ⟨subset_union_left,union_subset hT ?_⟩
    intro q hq
    obtain ⟨hqp,hqd,-⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hqp,hqp.dvd_of_dvd_pow (hc q hqp (hqd.trans (hs T hT))),hn⟩
  have hseed : ({3} : Finset ℕ) ⊆ A := singleton_subset_iff.mpr h3
  let Z := F^[A.card+1] {3}
  have hz : Z ⊆ A := (stage_bounds hseed hg _).2
  have hfix : F Z = Z := fixed_by hseed hg
    ((card_le_card (hg Z hz).2).trans (Nat.le_add_left _ _))
  obtain ⟨q,hq,hne,hpow⟩ := h d hdp hlf (A.card+1) hfix
  have hsq := hpow.trans (hs Z hz)
  have hqn := hq.dvd_of_dvd_pow (hc q hq ((dvd_pow_self q (by decide : 3 ≠ 0)).trans hsq))
  have hqA := Nat.mem_primeFactors.mpr ⟨hq,hqn,hn⟩
  have hle := (hq.pow_dvd_iff_le_factorization
    (show (3:ℕ)*n^2 ≠ 0 by positivity)).mp (hsq.trans hd)
  rw [Nat.factorization_mul (by decide : (3:ℕ) ≠ 0) (pow_ne_zero 2 hn), Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.prime_three.factorization,
    Finsupp.single_apply,hv q hqA hne] at hle
  simp [Ne.symm hne] at hle


set_option maxHeartbeats 1900000 in
private theorem deal_multiple (h : H2) {n r w b : ℕ}
    (ht : IsTerm n) (hr : r ∈ n.primeFactors) (hr3 : 3 < r)
    (hw : w ∈ n.primeFactors) (hb : 0 < b) (hbw : b < w)
    (he : sigma 1 (n^2)*b = w*n^2)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hdc : (2*n.factorization r+1).divisors.card ≤ n.primeFactors.card)
    {B : Finset ℕ} (hz : B.Nonempty)
    (hB : B ⊆ n.primeFactors) (hrB : r ∉ B)
    (hheavy : ∀ p ∈ B, 2 ≤ n.factorization p)
    (hv : ∀ u ∈ n.primeFactors, u ≠ r → u ∉ B → n.factorization u = 1)
    (hcase : w = r ∨ (w = 3 ∧ 2 ≤ n.factorization r ∧ ∀ p ∈ B, p < r)) : False := by
  obtain ⟨hrp,hrn,hn⟩ := Nat.mem_primeFactors.mp hr
  have hwp := Nat.prime_of_mem_primeFactors hw
  have hwo := ht.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors hw)
  have hwr : w ≤ r := by rcases hcase with h|⟨h,-,-⟩ <;> omega
  have hbr := hbw.trans_le hwr
  have hsur : r = w ∨ w = 3 := hcase.imp Eq.symm And.left
  have hd : sigma 1 (n^2) ∣ w*n^2 := ⟨b,he.symm⟩
  let f := fun p : ℕ => if p ∈ B then n.factorization p else 1
  have hf (p) (hp : p ∈ n.primeFactors) (hne : p ≠ r) : f p = n.factorization p := by
    by_cases hm : p ∈ B
    · exact if_pos hm
    exact (if_neg hm).trans (hv p hp hne hm).symm
  have hfB (p) (hp : p ∈ B) : f p = n.factorization p := if_pos hp
  have hf3 : n.factorization 3 ≤ f 3 := by
    by_cases h3 : 3 ∈ n.primeFactors
    · exact (hf 3 h3 hr3.ne).symm.le
    rw [Nat.factorization_eq_zero_of_not_dvd
      (show ¬3 ∣ n from fun h => h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,hn⟩))]
    omega
  let P := ∏ u ∈ B, ∑ i ∈ range (2*f u+1), u^i
  let K := 2*(r+1+B.card+5*(2*f 3+1)+(∑ u ∈ B, (2*f u+1))+P.primeFactors.card)
  have hP : (∏ u ∈ B, ∑ i ∈ range (2*n.factorization u+1), u^i) = P := by
    apply prod_congr rfl
    intro u hu
    rw [hfB u hu]
  have hK : n.primeFactors.card ≤ K := by
    have hbound := finite_support hr hr3 hb hbr he hc ht.2.1 hdc hB hv
    have hsum : (∑ u ∈ B, (2*n.factorization u+1)) = ∑ u ∈ B, (2*f u+1) := by
      apply sum_congr rfl
      intro u hu
      rw [hfB u hu]
    dsimp only at hbound
    rw [hP,hsum] at hbound
    dsimp only [K]
    omega
  have hheight := height_removed ht.1 hr hwo hwr hbr he hB hrB hv hK
  dsimp only at hheight
  rw [hP] at hheight
  have hhit := first_hit ht hc hr hr3.ne' hwp hsur hd hz hB hrB hv hf
  let g := fun p : ℕ => if p = r then n.factorization r else f p
  have hg (p) (hp : p ∈ n.primeFactors) : g p = n.factorization p := by
    by_cases hpr : p = r
    · subst p; simp only [g,if_true]
    exact (if_neg hpr).trans (hf p hp hpr)
  have hseed : insert r B ⊆ n.primeFactors := insert_subset_iff.mpr ⟨hr,hB⟩
  have hsimp (p) (hp : p ∈ n.primeFactors) (hne : p ∉ insert r B) : n.factorization p = 1 :=
    hv p hp (fun h => hne (mem_insert.mpr (.inl h))) (fun h => hne (mem_insert_of_mem h))
  have horbit := orbit ht hc hseed hsimp hg
  have he3 : g 3 = f 3 := if_neg hr3.ne
  dsimp only at horbit
  rw [he3] at horbit
  let G := fun p : ℕ => ∑ i ∈ range (2*g p+1), p^i
  let F := fun T : Finset ℕ => T ∪ (∏ p ∈ T, G p).primeFactors
  let Z := F^[2*f 3+3] (insert r B)
  have hzA : Z ⊆ n.primeFactors := horbit.2.1
  have hcl : (∏ p ∈ Z, G p).primeFactors ⊆ Z := subset_union_right.trans
    (show F Z ⊆ Z from horbit.2.2.subset)
  have hwZ := (product_balance hn ht.1 hwp hd hzA (hz.mono
    (show B ⊆ Z from (subset_insert _ _).trans horbit.1)) (fun p hp => hg p (hzA hp)) hcl).1
  have hwc : w = r ∨ (w = 3 ∧ 2 ≤ n.factorization r ∧ 3 ∈ Z ∧ ∀ p ∈ B, p < r) := by
    rcases hcase with h|⟨h,he',hl⟩
    · exact .inl h
    · exact .inr ⟨h,he',h ▸ hwZ,hl⟩
  have hinput : ∀ p ∈ B, Nat.Prime p ∧ Odd p ∧ 2 ≤ n.factorization p :=
    fun p hp => ⟨Nat.prime_of_mem_primeFactors (hB hp),
      ht.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hB hp)),hheavy p hp⟩
  have hxr := h B (fun p => n.factorization p) hz hinput r hhit hrB hrp hr3
    (n.factorization r) (hrp.factorization_pos_of_dvd hn hrn) (hdc.trans hK) hheight
    ((card_le_card hzA).trans hK) horbit.2.2 w hwc
  exact forbid_excess hn hc hwp hd hzA hg hxr

private theorem three_lt {n r : ℕ} (ho : Odd n) (hr : r ∈ n.primeFactors)
    (he : r ≠ 3) : 3 < r := by
  have h2 := (Nat.prime_of_mem_primeFactors hr).two_le
  obtain ⟨i,hi⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  omega

private theorem finish_other (h : H2) {n r w b : ℕ}
    (ht : IsTerm n) (hr : r ∈ n.primeFactors) (hr3 : 3 < r)
    (hw : w ∈ n.primeFactors) (hb : 0 < b) (hbw : b < w)
    (he : sigma 1 (n^2)*b = w*n^2)
    (hc : ∀ t : ℕ, t.Prime → t ∣ sigma 1 (n^2) → t ∣ n^2)
    (hk : 4 ≤ n.primeFactors.card)
    (hdc : (2*n.factorization r+1).divisors.card ≤ n.primeFactors.card)
    (hord : ∀ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors,
      orderOf (p : ZMod q) = 2*n.factorization p+1)
    (hcase : w = r ∨ (w = 3 ∧ 2 ≤ n.factorization r ∧
      ∀ p ∈ n.primeFactors, p ≠ r → 2 ≤ n.factorization p → p < r)) : False := by
  let B := n.primeFactors.filter (fun p => p ≠ r ∧ 2 ≤ n.factorization p)
  have hB : B ⊆ n.primeFactors := filter_subset _ _
  have hrB : r ∉ B := fun hm => (mem_filter.mp hm).2.1 rfl
  have hh (p) (hp : p ∈ B) : 2 ≤ n.factorization p := (mem_filter.mp hp).2.2
  have hn := (Nat.mem_primeFactors.mp hr).2.2
  have hv (p) (hp : p ∈ n.primeFactors) (hne : p ≠ r) (hnB : p ∉ B) :
      n.factorization p = 1 := by
    have hp' := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
    have hl : ¬ 2 ≤ n.factorization p := fun hx => hnB (mem_filter.mpr ⟨hp,hne,hx⟩)
    omega
  by_cases hz : B.Nonempty
  · apply deal_multiple h ht hr hr3 hw hb hbw he hc hdc hz hB hrB hh hv
    rcases hcase with hw'|⟨hw',he',hmax⟩
    · exact .inl hw'
    exact .inr ⟨hw',he',fun p hp => hmax p (hB hp) (mem_filter.mp hp).2.1 (hh p hp)⟩
  have hflat (p) (hp : p ∈ n.primeFactors) (hne : p ≠ r) : n.factorization p = 1 :=
    hv p hp hne (fun hm => hz ⟨p,hm⟩)
  rcases hcase with hw'|⟨hw',he',-⟩
  · subst w
    have hx := sole_surplus ht hr ⟨b,he.symm⟩ hk hord hc hflat
    exact hr3.ne' hx.1
  subst w
  obtain ⟨-,h3,hrc⟩ := one_exception ht hk hord hc hr he' hflat
  exact simple_three_false ht h3 ⟨b,he.symm⟩ hc (hrc.resolve_left hr3.ne').1 hflat

theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1.H2 := by
  intro h1 h2 n ht hk hdc hord
  by_contra! hc
  obtain ⟨w,hw,hd⟩ := over_prime ht hc
  obtain ⟨b,he⟩ := hd
  have hn := (Nat.mem_primeFactors.mp hw).2.2
  have hw' := (Nat.prime_of_mem_primeFactors hw).pos
  have hn' : 1 < n := (Nat.prime_of_mem_primeFactors hw).one_lt.trans_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_primeFactors hw))
  have hb : 0 < b := by
    have hp : 0 < w*n^2 := by positivity
    rw [he] at hp
    exact Nat.pos_of_mul_pos_left hp
  have hbw : b < w := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (sigma 1 (n^2)))
    rw [← he,mul_comm (sigma 1 _) w]
    exact Nat.mul_lt_mul_of_pos_left (sigma_growth hn') hw'
  by_cases he3 : w = 3
  · subst w
    let V := n.primeFactors.filter (fun p => p ≠ 3 ∧ 2 ≤ n.factorization p)
    by_cases hv : V.Nonempty
    · let r := V.max' hv
      obtain ⟨hr,hrne,hr2⟩ := mem_filter.mp (show r ∈ V from max'_mem _ _)
      apply finish_other h2 ht hr (three_lt ht.1 hr hrne) hw hb hbw he.symm hc hk
        (hdc r hr) hord
      refine .inr ⟨rfl,hr2,?_⟩
      intro p hp hne hge
      by_cases h3 : p = 3
      · exact h3.symm ▸ three_lt ht.1 hr hrne
      exact lt_of_le_of_ne (le_max' V p (mem_filter.mpr ⟨hp,h3,hge⟩)) hne
    apply deal_single h1 hc hw ⟨b,he⟩
    intro p hp hne
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
    have hsmall : ¬2 ≤ n.factorization p := fun hl => hv ⟨p,mem_filter.mpr ⟨hp,hne,hl⟩⟩
    omega
  exact finish_other h2 ht hw (three_lt ht.1 hw he3) hw hb hbw he.symm hc hk
    (hdc w hw) hord (.inl rfl)

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1
