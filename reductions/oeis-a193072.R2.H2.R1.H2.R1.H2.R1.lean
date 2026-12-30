import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H2.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1

open Finset


/-
The product formulation follows @MonMothma1ABY and the geometric sum
criterion of @ddanila. For a closed set Z with no excess, the whole
product divided by the product of the top powers must be w/b for an
odd b below w. Both w and the primes of b have to appear.

Fix only the size k and the surplus prime w. Each test below is finite.
A state carries the ratio u/v, the largest prime m selected so far,
the number h of primes still to select, and the set S of selected primes
awaiting their exponents. Initially the ratio is b/w. Selecting a prime
multiplies it by p/(p-1). Fixing its exponent multiplies it by
1 - 1/p^(2e+1), undoing the provisional factor in favor of the exact one.

Below one, a product estimate bounds the least unused prime. No smaller
prime of the reduced numerator may be missed unless already in S.
Above one, the same estimate bounds the least pending odd power.
Parity excludes equality while S is nonempty. Each move decreases
2h + card S by one. At one remaining move the exponent is forced.

The case w = 3 starts at eight primes by comparison with the seven
smallest odd primes. For larger w we also bound the cost of all
mandatory primes before starting. The two uniform exclusions remain
open. Small integer experiments found no exception for w = 3, k = 8
or for 3 < w < 80, 2 ≤ k ≤ 4. The proof uses no experimental results.
-/

/-- Start at 1/3, with the first prime forced to be 3. -/
def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k →
    let W : Finset ℕ := {3}
    let next := fun z : ℕ × ℕ × ℕ × ℕ × Finset ℕ =>
      let (u,v,m,h,S) := z
      if u < v then
        ((Ioc m (h*v/(v-u))).filter fun p =>
          p.Prime ∧ Odd p ∧ (∀ q ∈ W, m < q → p ≤ q) ∧
          ∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S).image fun p =>
          (u*p,v*(p-1),p,h-1,insert p S)
      else
        let D := S.card*u/(u-v)
        S.biUnion fun p =>
          ((Icc 1 (Nat.log p D / 2)).filter fun e => p^(2*e+1) ≤ D).image fun e =>
            ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p)
    ∀ u v m p : ℕ, (u,v,m,0,{p}) ∈
      (fun T : Finset (ℕ × ℕ × ℕ × ℕ × Finset ℕ) => T.biUnion next)^[2*k-1] {(1,3,1,k,∅)} →
        (∀ q ∈ W, q ≤ m) → v < u → let j := Nat.log p (u/(u-v))
          3 ≤ j → Odd j → (u-v)*p^j ≠ u

/-- For a larger surplus prime the numerator and denominator dictate
mandatory insertions. Every loop is bounded in terms of w and k. -/
def H2 : Prop :=
  ∀ w : ℕ, w.Prime → 3 < w → ∀ k : ℕ, 2 ≤ k → ∀ b ∈ Ico 1 w, Odd b →
    let W := (b*w).primeFactors
    W.card ≤ k → (k ≤ 7 → w*1658880 ≤ b*4849845) →
    b*(∏ p ∈ W, (p^2+p+1)) ≤ w*∏ p ∈ W, p^2 →
    let next := fun z : ℕ × ℕ × ℕ × ℕ × Finset ℕ =>
      let (u,v,m,h,S) := z
      if u < v then
        ((Ioc m (h*v/(v-u))).filter fun p =>
          p.Prime ∧ Odd p ∧ (∀ q ∈ W, m < q → p ≤ q) ∧
          ∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S).image fun p =>
          (u*p,v*(p-1),p,h-1,insert p S)
      else
        let D := S.card*u/(u-v)
        S.biUnion fun p =>
          ((Icc 1 (Nat.log p D / 2)).filter fun e => p^(2*e+1) ≤ D).image fun e =>
            ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p)
    ∀ u v m p : ℕ, (u,v,m,0,{p}) ∈
      (fun T : Finset (ℕ × ℕ × ℕ × ℕ × Finset ℕ) => T.biUnion next)^[2*k-1] {(b,w,1,k,∅)} →
        (∀ q ∈ W, q ≤ m) → v < u → let j := Nat.log p (u/(u-v))
          3 ≤ j → Odd j → (u-v)*p^j ≠ u


theorem geom_large {p a : ℕ} (hp : 0 < p) (ha : 0 < a) :
    p^(2*a) < ∑ i ∈ range (2*a+1), p^i := by
  rw [sum_range_succ]
  exact lt_add_of_pos_left _ (sum_pos (fun _ _ => pow_pos hp _)
    ⟨0,mem_range.mpr (by omega)⟩)


theorem odd_block {p : ℕ} (hp : Odd p) (a : ℕ) :
    Odd (∑ i ∈ range (2*a+1), p^i) := by
  rw [Finset.odd_sum_iff_odd_card_odd,filter_true_of_mem (fun i _ => hp.pow)]
  rw [card_range]
  exact ⟨a,rfl⟩

theorem odd_multiply (f : ℕ → ℕ) (Z : Finset ℕ) (h : ∀ p ∈ Z, Odd (f p)) :
    Odd (∏ p ∈ Z, f p) := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert p Z hp ih =>
    rw [prod_insert hp]
    exact (h p (mem_insert_self _ _)).mul
      (ih (fun q hq => h q (mem_insert_of_mem hq)))

theorem closed_dvd (Z : Finset ℕ) (w : ℕ) (g : ℕ → ℕ) {D : ℕ}
    (hs : ∀ q : ℕ, q.Prime → q ∣ D → q ∈ Z)
    (hn : ∀ q : ℕ, q.Prime → ¬ q^(2*g q+1+(if q = w then 1 else 0)) ∣ D) :
    D ∣ w * ∏ q ∈ Z, q^(2*g q) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k hq hd
  by_cases hk : k = 0
  · simp [hk]
  have hqZ := hs q hq ((dvd_pow_self q hk).trans hd)
  have hm : q^(2*g q) ∣ ∏ p ∈ Z, p^(2*g p) := dvd_prod_of_mem _ hqZ
  have hb : k < 2*g q+1+(if q = w then 1 else 0) :=
    lt_of_not_ge fun h => hn q hq ((pow_dvd_pow q h).trans hd)
  by_cases h : q = w
  · subst w
    rw [if_pos rfl] at hb
    apply dvd_trans (pow_dvd_pow q (show k ≤ 2*g q+1 by omega))
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left q hm
  · simp only [if_neg h] at hb
    exact (pow_dvd_pow q (by omega : k ≤ 2*g q)).trans (dvd_mul_of_dvd_right hm _)


/-- An integer form of the union bound for a product of survival fractions. -/
theorem deficit (T : Finset ℕ) (F : ℕ → ℕ) (m : ℕ)
    (hm : ∀ p ∈ T, m ≤ F p) :
    m * (∏ p ∈ T, F p) ≤ m * (∏ p ∈ T, (F p - 1)) + T.card * (∏ p ∈ T, F p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have h0 := hm p (mem_insert_self _ _)
    have ht : ∏ q ∈ T, (F q - 1) ≤ ∏ q ∈ T, F q :=
      prod_le_prod' (fun q _ => Nat.sub_le _ _)
    have hi := ih (fun q h => hm q (mem_insert_of_mem h))
    rw [prod_insert hp,prod_insert hp,card_insert_of_notMem hp]
    let a := ∏ q ∈ T, F q
    let b := ∏ q ∈ T, (F q - 1)
    change m * (F p * a) ≤ m * ((F p - 1) * b) + (T.card+1) * (F p * a)
    calc
      _ = F p * (m * a) := by ring
      _ ≤ F p * (m * b + T.card * a) := Nat.mul_le_mul_left _ hi
      _ ≤ (F p - 1 + 1) * (m * b) + F p * (T.card * a) := by
        rw [mul_add]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      _ = m * ((F p - 1) * b) + m*b + T.card*(F p*a) := by ring
      _ ≤ m * ((F p - 1) * b) + F p*a + T.card*(F p*a) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul h0 ht) _) _
      _ = _ := by ring

theorem small_key {T : Finset ℕ} {F : ℕ → ℕ} {u v : ℕ} (huv : u < v)
    (hpos : ∀ p ∈ T, 0 < F p)
    (hb : v * (∏ p ∈ T, (F p - 1)) ≤ u * (∏ p ∈ T, F p)) :
    ∃ p ∈ T, (∀ q ∈ T, F p ≤ F q) ∧ F p ≤ T.card*v/(v-u) := by
  have ht : T.Nonempty := by
    by_contra! he
    simp [he,huv.not_ge] at hb
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image T F ht
  refine ⟨p,hp,hmin,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  apply le_of_mul_le_mul_right _ (prod_pos hpos)
  rw [Nat.mul_sub, Nat.sub_mul, Nat.sub_le_iff_le_add]
  nlinarith only [Nat.mul_le_mul_left v (deficit T F (F p) hmin),
    Nat.mul_le_mul_left (F p) hb]


theorem block_id {p : ℕ} (hp : 1 ≤ p) (a : ℕ) :
    (∑ i ∈ range (2*a+1), p^i)*(p-1) = p^(2*a+1)-1 := by
  have hh := geom_sum_mul_add (p-1) (2*a+1)
  rw [Nat.sub_add_cancel hp] at hh
  omega

theorem product_id (g : ℕ → ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, ∑ i ∈ range (2*g p + 1), p^i) * (∏ p ∈ S, (p-1)) =
    ∏ p ∈ S, (p^(2*g p+1)-1) := by
  rw [← Finset.prod_mul_distrib]
  exact prod_congr rfl fun p h => block_id (hp p h) _

theorem pressures (g : ℕ → ℕ) {S R : Finset ℕ} (hs : ∀ p ∈ S, 1 < p)
    (hr : ∀ p ∈ R, 1 < p) (hg : ∀ p ∈ R, 0 < g p) {c d : ℕ}
    (hc : 0 < c) (_hd : 0 < d) :
    let G := fun p => ∑ i ∈ range (2*g p + 1), p^i
    let L := fun p => p^(2*g p)
    let u := c * ∏ p ∈ S, p
    let v := d * ∏ p ∈ S, (p-1)
    let X := fun p => p^(2*g p+1)
    c * (∏ p ∈ S, G p) * (∏ p ∈ R, G p) = d * (∏ p ∈ S, L p) * (∏ p ∈ R, L p) →
    (v * (∏ p ∈ R, (p - 1)) ≤ u * (∏ p ∈ R, p)) ∧
    (u * (∏ p ∈ S, (X p - 1)) ≤ v * (∏ p ∈ S, X p)) ∧
    (S = ∅ → R.Nonempty → u < v) ∧
    (R = ∅ → ∀ p, S = {p} → u * (X p - 1) = v * X p) := by
  intro G L u v X he
  have sp : ∀ p ∈ S, 0 < p := fun p h => by have := hs p h; omega
  have rp : ∀ p ∈ R, 0 < p := fun p h => by have := hr p h; omega
  have hsg : (∏ p ∈ S, G p) * (∏ p ∈ S, (p-1)) =
      ∏ p ∈ S, (X p-1) := product_id g S sp
  have hrg : (∏ p ∈ R, G p) * (∏ p ∈ R, (p-1)) =
      ∏ p ∈ R, (X p-1) := product_id g R rp
  have hls : (∏ p ∈ S, L p) * (∏ p ∈ S, p) = ∏ p ∈ S, X p := by
    simp only [← prod_mul_distrib,X,L,pow_succ]
  have hlr : (∏ p ∈ R, L p) * (∏ p ∈ R, p) = ∏ p ∈ R, X p := by
    simp only [← prod_mul_distrib,X,L,pow_succ]
  have gl : (∏ p ∈ R, L p) ≤ (∏ p ∈ R, G p) :=
    prod_le_prod' fun p h => (geom_large (rp p h) (hg p h)).le
  have eq : u * (∏ p ∈ S, (X p-1)) * (∏ p ∈ R, G p) =
      v * (∏ p ∈ S, X p) * (∏ p ∈ R, L p) := by
    rw [← hsg, ← hls]
    unfold u v
    linear_combination (∏ p ∈ S, p) * (∏ p ∈ S, (p-1)) * he
  refine ⟨?_,?_,?_,?_⟩
  · have xx : 0 < ∏ p ∈ S, X p := prod_pos fun p h => pow_pos (sp p h) _
    have ll : 0 < ∏ p ∈ R, L p := prod_pos fun p h => pow_pos (rp p h) _
    have sx : (∏ p ∈ S, (X p-1)) ≤ ∏ p ∈ S, X p :=
      prod_le_prod' fun p _ => Nat.sub_le _ _
    have rx := hrg.le.trans (show (∏ p ∈ R, (X p-1)) ≤ ∏ p ∈ R, X p from
      prod_le_prod' fun p _ => Nat.sub_le _ _)
    rw [← hlr] at rx
    apply le_of_mul_le_mul_right _ (Nat.mul_pos xx ll)
    calc
      _ = (u * (∏ p ∈ S, (X p-1)) * (∏ p ∈ R, G p)) * (∏ p ∈ R, (p-1)) :=
        by rw [eq]; ring
      _ = u * (∏ p ∈ S, (X p-1)) * ((∏ p ∈ R, G p) * (∏ p ∈ R, (p-1))) := by ring
      _ ≤ u * (∏ p ∈ S, X p) * ((∏ p ∈ R, L p) * (∏ p ∈ R, p)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ sx) rx
      _ = _ := by ring
  · exact le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ gl).trans_eq eq)
      (prod_pos fun p h => pow_pos (rp p h) _ : 0 < ∏ p ∈ R, L p)
  · intro se rn
    have ll : 0 < ∏ p ∈ R, L p := prod_pos fun p h => pow_pos (rp p h) _
    apply lt_of_mul_lt_mul_right _ ll.le
    simpa only [u,v,se,prod_empty,mul_one] using
      (Nat.mul_lt_mul_of_pos_left (prod_lt_prod_of_nonempty
        (fun p h => pow_pos (rp p h) _) (fun p h => geom_large (rp p h) (hg p h)) rn) hc).trans_eq
          (show c * (∏ p ∈ R,G p) = d * (∏ p ∈ R,L p) by simpa [se] using he)
  · intro re p se
    simpa only [re,se,prod_empty,prod_singleton,mul_one] using eq


theorem reach {α : Type} [DecidableEq α] (step : α → Finset α) {a b c : α} {t : ℕ}
    (hab : b ∈ step a)
    (hbc : c ∈ (fun S : Finset α => S.biUnion step)^[t] {b}) :
    c ∈ (fun S : Finset α => S.biUnion step)^[t+1] {a} := by
  let F := fun S : Finset α => S.biUnion step
  have mono : Monotone F := by
    intro S T h x hx
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨z,h hz,hm⟩
  have h : ({b} : Finset α) ⊆ F {a} :=
    singleton_subset_iff.mpr (mem_biUnion.mpr ⟨a,mem_singleton_self _,hab⟩)
  rw [Function.iterate_succ_apply]
  exact mono.iterate t h hbc

theorem odd_ne {S : Finset ℕ} {c d : ℕ} (hc : Odd c) (hs : ∀ p ∈ S, Odd p)
    (hne : S.Nonempty) : c * (∏ p ∈ S, p) ≠ d * (∏ p ∈ S, (p-1)) := by
  have ho := hc.mul (odd_multiply (fun p => p) S hs)
  obtain ⟨p,hp⟩ := hne
  have he : 2 ∣ p-1 := by obtain ⟨k,hk⟩ := hs p hp; exact ⟨k,by omega⟩
  have hh : 2 ∣ d * (∏ p ∈ S, (p-1)) :=
    dvd_mul_of_dvd_right (he.trans (dvd_prod_of_mem (fun i : ℕ => i - 1) hp)) _
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := hh
  omega


theorem balance {Z : Finset ℕ} (hz : Z.Nonempty)
    {w : ℕ} (hw : Odd w) (g : ℕ → ℕ)
    (ho : ∀ p ∈ Z, Odd p) (hg : ∀ p ∈ Z, 0 < g p) :
    let D := ∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i
    let R := ∏ p ∈ Z, p^(2*g p)
    (∀ q : ℕ, q.Prime → q ∣ D → q ∈ Z) →
    (∀ q : ℕ, q.Prime → ¬ q^(2*g q+1+(if q = w then 1 else 0)) ∣ D) →
    ∃ b : ℕ, Odd b ∧ b < w ∧ b*D = w*R := by
  intro D R hs hn
  have hp : ∀ p ∈ Z, 0 < p := fun p h => by obtain ⟨_,he⟩ := ho p h; omega
  have hwr : Odd (w*R) :=
    hw.mul (odd_multiply (fun p => p^(2*g p)) Z fun p h => (ho p h).pow)
  obtain ⟨b,hb⟩ := closed_dvd Z w g hs hn
  have hob : Odd b := hwr.of_dvd_nat ⟨D,hb.trans (mul_comm D b)⟩
  have he : b*D = w*R := (mul_comm b D).trans hb.symm
  have hr : R < D := prod_lt_prod_of_nonempty
    (fun p h => pow_pos (hp p h) _) (fun p h => geom_large (hp p h) (hg p h)) hz
  have hb0 : 0 < b := by obtain ⟨_,he⟩ := hob; omega
  have hlt : b*R < w*R := (Nat.mul_lt_mul_of_pos_left hr hb0).trans_eq he
  exact ⟨b,hob,lt_of_mul_lt_mul_right hlt (Nat.zero_le R),he⟩


theorem subset_closed {Z T : Finset ℕ} (ht : T.Nonempty) (htz : T ⊆ Z)
    {w : ℕ} (g : ℕ → ℕ)
    (ho : ∀ p ∈ Z, Odd p) (hg : ∀ p ∈ Z, 0 < g p) :
    let G := fun p => ∑ i ∈ range (2*g p+1), p^i
    (∀ q : ℕ, q.Prime → q ∣ ∏ p ∈ T, G p → q ∈ T) →
    (∀ q : ℕ, q.Prime → ¬ q^(2*g q+1+(if q = w then 1 else 0)) ∣ ∏ p ∈ Z, G p) →
    w ∈ T := by
  intro G hs hn
  by_contra hwT
  have hd := Finset.prod_dvd_prod_of_subset T Z G htz
  have hh : ∀ q : ℕ, q.Prime → ¬ q^(2*g q+1+(if q = 1 then 1 else 0)) ∣ ∏ p ∈ T, G p := by
    intro q hq he
    have htq := hs q hq ((dvd_pow_self q (by omega)).trans he)
    have hnq : q ≠ w := fun e => hwT (e ▸ htq)
    rw [if_neg hq.ne_one] at he
    apply hn q hq
    rw [if_neg hnq]
    exact he.trans hd
  obtain ⟨b,hb,hl,_⟩ := balance ht (show Odd (1:ℕ) by decide) g
    (fun p hp => ho p (htz hp)) (fun p hp => hg p (htz hp)) hs hh
  obtain ⟨_,he⟩ := hb
  omega


theorem min_block {p a : ℕ} (ha : 0 < a) :
    (p^2+p+1)*p^(2*a) ≤ (∑ i ∈ range (2*a+1), p^i)*p^2 := by
  obtain ⟨k,hk⟩ : ∃ k, 2*a = k+2 := ⟨2*a-2,by omega⟩
  rw [hk,sum_range_succ,sum_range_succ,sum_range_succ]
  calc
    _ = (0 + p^k + p^(k+1) + p^(k+2))*p^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem min_cost {Z W : Finset ℕ} (hs : W ⊆ Z) (g : ℕ → ℕ)
    (hp : ∀ p ∈ Z, 0 < p ∧ 0 < g p) {w b : ℕ}
    (he : b*(∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i) = w*∏ p ∈ Z, p^(2*g p)) :
    b*(∏ p ∈ W, (p^2+p+1)) ≤ w*∏ p ∈ W, p^2 := by
  let G := fun p => ∑ i ∈ range (2*g p+1), p^i
  let L := fun p => p^(2*g p)
  have le : (∏ p ∈ Z \ W, L p) ≤ ∏ p ∈ Z \ W, G p := by
    apply prod_le_prod'
    intro p h
    obtain ⟨h1,h2⟩ := hp p (mem_sdiff.mp h).1
    exact (geom_large h1 h2).le
  have pos : ∀ p ∈ Z, 0 < L p := fun p h => pow_pos (hp p h).1 _
  have heW : b*(∏ p ∈ W, G p) ≤ w*∏ p ∈ W, L p := by
    apply le_of_mul_le_mul_right _
      (prod_pos (s:=Z \ W) (fun p h => pos p (mem_sdiff.mp h).1))
    calc
      _ ≤ (b*(∏ p ∈ W,G p))*(∏ p ∈ Z \ W,G p) := Nat.mul_le_mul_left _ le
      _ = _ := by
        rw [mul_assoc,mul_assoc,mul_comm (∏ p ∈ W,G p),mul_comm (∏ p ∈ W,L p),
          prod_sdiff hs,prod_sdiff hs]
        exact he
  have small : (∏ p ∈ W, (p^2+p+1))*(∏ p ∈ W,L p) ≤
      (∏ p ∈ W, G p)*(∏ p ∈ W,p^2) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_le_prod' fun p h => min_block (hp p (hs h)).2
  apply le_of_mul_le_mul_right _ (prod_pos (s:=W) (fun p h => pos p (hs h)))
  calc
    _ = b*((∏ p ∈ W, (p^2+p+1))*(∏ p ∈ W,L p)) := by ring
    _ ≤ b*((∏ p ∈ W,G p)*(∏ p ∈ W,p^2)) := Nat.mul_le_mul_left _ small
    _ = (b*(∏ p ∈ W,G p))*(∏ p ∈ W,p^2) := by ring
    _ ≤ (w*(∏ p ∈ W,L p))*(∏ p ∈ W,p^2) := Nat.mul_le_mul_right _ heW
    _ = _ := by ring

theorem swap_bound (Z T : Finset ℕ) (hn : Z.card ≤ T.card)
    (ha : ∀ p ∈ Z, p ∉ T → ∀ q ∈ T, q ≤ p)
    (hp : ∀ q ∈ T, 1 ≤ q) :
    (∏ p ∈ Z, p)*(∏ p ∈ T, (p-1)) ≤ (∏ p ∈ Z, (p-1))*(∏ p ∈ T, p) := by
  induction Z using Finset.strongInductionOn generalizing T with
  | _ Z ih =>
    rcases Z.eq_empty_or_nonempty with h|hz
    · simp only [h,prod_empty,one_mul]
      exact prod_le_prod' fun i _ => Nat.sub_le _ _
    obtain ⟨p,hpz,q,hqt,hqp,he⟩ :
        ∃ p ∈ Z, ∃ q ∈ T, q ≤ p ∧ (q ∈ Z → q = p) := by
      by_cases h : ∃ p ∈ Z, p ∈ T
      · obtain ⟨p,h1,h2⟩ := h
        exact ⟨p,h1,p,h2,le_rfl,fun _ => rfl⟩
      · push Not at h
        obtain ⟨p,hp'⟩ := hz
        obtain ⟨q,hq'⟩ := card_pos.mp ((card_pos.mpr (show Z.Nonempty from ⟨p,hp'⟩)).trans_le hn)
        exact ⟨p,hp',q,hq',ha p hp' (h p hp') q hq',fun h' => (h q h' hq').elim⟩
    have h1 : (Z.erase p).card ≤ (T.erase q).card := by
      rw [card_erase_of_mem hpz,card_erase_of_mem hqt]
      omega
    have h2 : ∀ a ∈ Z.erase p, a ∉ T.erase q → ∀ b ∈ T.erase q, b ≤ a := by
      intro a h ma b hb
      obtain ⟨ne,az⟩ := mem_erase.mp h
      have aq : a ≠ q := by rintro rfl; exact ne (he az)
      exact ha a az (fun hh => ma (mem_erase.mpr ⟨aq,hh⟩)) b (mem_erase.mp hb).2
    have h3 := ih (Z.erase p) (erase_ssubset hpz) (T.erase q) h1 h2
      fun a h => hp a (mem_erase.mp h).2
    have h4 : p*(q-1) ≤ (p-1)*q := by
      have := hp q hqt
      rw [Nat.mul_sub,Nat.sub_mul,mul_one,one_mul]
      omega
    rw [← Z.mul_prod_erase (fun i => i) hpz,← Z.mul_prod_erase (fun i => i-1) hpz,
        ← T.mul_prod_erase (fun i => i) hqt,← T.mul_prod_erase (fun i => i-1) hqt]
    rw [mul_mul_mul_comm p, mul_mul_mul_comm (p-1)]
    exact Nat.mul_le_mul h4 h3

set_option maxHeartbeats 800000 in
theorem small_support {Z : Finset ℕ} (g : ℕ → ℕ)
    (hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
    {b w : ℕ} (hb : Odd b) (wp : 0 < w)
    (he : b*(∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i) = w*∏ p ∈ Z, p^(2*g p))
    (hs : Z.card ≤ 7) : w*1658880 ≤ b*4849845 := by
  let T : Finset ℕ := {3,5,7,11,13,17,19}
  have nt : T.card = 7 := by decide
  have ub : ∀ p ∈ Z, p ∉ T → ∀ q ∈ T, q ≤ p := by
    intro p h hnt q hq
    have h19 : q ≤ 19 := by simp [T] at hq;omega
    by_cases hlarge : 19 ≤ p
    · exact h19.trans hlarge
    obtain ⟨pr,ho,_⟩ := hp p h
    have hsmall : ∀ r ∈ range 19, Nat.Prime r → Odd r → r ∈ T := by decide
    exact (hnt (hsmall p (mem_range.mpr (by omega)) pr ho)).elim
  have hi := swap_bound Z T (hs.trans_eq nt.symm) ub (by decide)
  have hnum : (∏ p ∈ T, p) = 4849845 := by decide
  have hden : (∏ p ∈ T, (p-1)) = 1658880 := by decide
  rw [hnum,hden] at hi
  have bp : 0 < b := by obtain ⟨_,hi⟩ := hb;omega
  have hu : w*(∏ p ∈ Z, (p-1)) ≤ b*∏ p ∈ Z, p := by
    have hh := pressures g (S:=∅) (R:=Z) (by simp) (fun p h => (hp p h).1.one_lt)
      (fun p h => (hp p h).2.2) bp wp (by simpa using he)
    simpa using hh.1
  have pos : 0 < ∏ p ∈ Z, (p-1) := prod_pos fun p h => Nat.sub_pos_of_lt (hp p h).1.one_lt
  apply le_of_mul_le_mul_right _ pos
  nlinarith only [Nat.mul_le_mul_right 1658880 hu,Nat.mul_le_mul_left b hi]

theorem forced (Z : Finset ℕ) (g : ℕ → ℕ) (hp : ∀ p ∈ Z, p.Prime)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ ∏ p ∈ Z, p^(g p)) : q ∈ Z := by
  induction Z using Finset.induction_on with
  | empty => simp [hq.not_dvd_one] at hd
  | @insert p T hm ih =>
    rw [prod_insert hm] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · have hqp := hq.dvd_of_dvd_pow h
      exact mem_insert.mpr (.inl (((hp p (mem_insert_self _ _)).dvd_iff_eq hq.ne_one).mp hqp).symm)
    · exact mem_insert_of_mem (ih (fun t ht => hp t (mem_insert_of_mem ht)) h)

theorem mandatory {Z : Finset ℕ} {w b D : ℕ} (hw : w ∈ Z)
    (g : ℕ → ℕ) (hp : ∀ p ∈ Z, p.Prime) (he : b*D = w*∏ p ∈ Z, p^(2*g p)) :
    (b*w).primeFactors ⊆ Z := by
  intro q hq
  obtain ⟨pr,hq',_⟩ := Nat.mem_primeFactors.mp hq
  have hh : q ∣ w ∨ q ∣ ∏ p ∈ Z, p^(2*g p) := by
    rcases pr.dvd_mul.mp hq' with h|h
    · exact pr.dvd_mul.mp (he ▸ (dvd_mul_of_dvd_left h D))
    · exact .inl h
  rcases hh with h|h
  · exact (((hp _ hw).dvd_iff_eq pr.ne_one).mp h) ▸ hw
  · exact forced Z (fun p => 2*g p) hp pr h


theorem reduced_dvd {u v A : ℕ} (hu : 0 < u) (hd : u ∣ v*A) :
    u/(Nat.gcd u v) ∣ A := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact hd

/-- No prime of the reduced numerator can be skipped unless it is pending. -/
theorem no_skip {R S : Finset ℕ} {c d p : ℕ} (g : ℕ → ℕ)
    (hs : ∀ q ∈ S, q.Prime) (hr : ∀ q ∈ R, q.Prime)
    (hc : 0 < c) (hm : ∀ q ∈ R, p ≤ q) :
    let G := fun q => ∑ i ∈ range (2*g q+1), q^i
    let L := fun q => q^(2*g q)
    let u := c*∏ q ∈ S, q
    let v := d*∏ q ∈ S, (q-1)
    c*(∏ q ∈ S, G q)*(∏ q ∈ R,G q) = d*(∏ q ∈ S,L q)*(∏ q ∈ R,L q) →
    ∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S := by
  intro G L u v he q hq pr hd
  have up : 0 < u := Nat.mul_pos hc (prod_pos fun a h => (hs a h).pos)
  have h : u ∣ v*((∏ a ∈ S, a^(2*g a+1))*(∏ a ∈ R,L a)) := by
    refine ⟨(∏ a ∈ S,(a-1))*(∏ a ∈ S,G a)*(∏ a ∈ R,G a),?_⟩
    have e : (∏ a ∈ S, a^(2*g a+1)) = (∏ a ∈ S,L a)*(∏ a ∈ S,a) := by
      simp only [← prod_mul_distrib,L,pow_succ]
    rw [e]
    unfold u v
    linear_combination (∏ a ∈ S, a) * (∏ a ∈ S, (a-1)) * he.symm
  rcases pr.dvd_mul.mp (hd.trans (reduced_dvd up h)) with hh|hh
  · exact forced S (fun a => 2*g a+1) hs pr hh
  · exact ((mem_Ico.mp hq).2.not_ge (hm q
      (forced R (fun a => 2*g a) hr pr hh))).elim

theorem terminal (g : ℕ → ℕ) (W : Finset ℕ)
    (next : (ℕ × ℕ × ℕ × ℕ × Finset ℕ) → Finset (ℕ × ℕ × ℕ × ℕ × Finset ℕ))
    (grow : ∀ (u v m h : ℕ) (S : Finset ℕ) (p : ℕ), u < v → p.Prime → Odd p →
      m < p → p ≤ h*v/(v-u) → (∀ q ∈ W, m < q → p ≤ q) →
      (∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S) →
      (u*p,v*(p-1),p,h-1,insert p S) ∈ next (u,v,m,h,S))
    (shrink : ∀ (u v m h : ℕ) (S : Finset ℕ) (p e : ℕ), v < u → p ∈ S →
      0 < e → 1 < p → p^(2*e+1) ≤ S.card*u/(u-v) →
      ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p) ∈
        next (u,v,m,h,S))
    (l : ℕ) :
    let G := fun p => ∑ i ∈ range (2*g p+1), p^i
    let L := fun p => p^(2*g p)
    ∀ (c d m : ℕ) (R S : Finset ℕ), 2*R.card+S.card = l+1 →
      Odd c → 0 < d →
      (∀ p ∈ R, p.Prime ∧ Odd p ∧ 0 < g p ∧ m < p) →
      (∀ p ∈ S, p.Prime ∧ Odd p ∧ 0 < g p ∧ p ≤ m) →
      (∀ q ∈ W, m < q → q ∈ R) →
      c*(∏ p ∈ S, G p)*(∏ p ∈ R, G p) = d*(∏ p ∈ S, L p)*(∏ p ∈ R, L p) →
      ∃ u v M p : ℕ, (u,v,M,0,{p}) ∈
        (fun T : Finset (ℕ × ℕ × ℕ × ℕ × Finset ℕ) => T.biUnion next)^[l]
          {(c*(∏ p ∈ S, p),d*(∏ p ∈ S, (p-1)),m,R.card,S)} ∧
        (∀ q ∈ W, q ≤ M) ∧ v < u ∧ 1 < p ∧ ∃ e ∈ Icc 1 (u/(u-v)), (u-v)*p^(2*e+1) = u := by
  intro G L
  induction l with
  | zero =>
    intro c d m R S hn hc hd hr hs hw he
    have re : R = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨p,se⟩ := card_eq_one.mp (show S.card = 1 by omega)
    subst S
    subst R
    obtain ⟨hp,_,hg,_⟩ := hs p (mem_singleton_self _)
    have cp : 0 < c := by obtain ⟨_,e⟩ := hc;omega
    have h1 := pressures g (S:={p}) (R:=∅) (fun q h => (hs q h).1.one_lt)
      (by simp) (by simp) cp hd he
    let u := c*p
    let v := d*(p-1)
    let x := p^(2*g p+1)
    have eq : u*(x-1) = v*x := by simpa [u,v,x] using h1.2.2.2 rfl p rfl
    have up : 0 < u := Nat.mul_pos cp hp.pos
    have xp : 0 < x := pow_pos hp.pos _
    have heq : (u-v)*x = u := by
      rw [Nat.sub_mul,← eq,Nat.mul_sub,mul_one]
      have : u ≤ u*x := Nat.le_mul_of_pos_right _ xp
      omega
    have huv : v < u := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h,zero_mul] at heq
      omega
    refine ⟨u,v,m,p,?_,?_,huv,hp.one_lt,g p,mem_Icc.mpr ⟨hg,?_⟩,heq⟩
    · simp [u,v]
    · intro q hq
      exact le_of_not_gt fun h => notMem_empty q (hw q hq h)
    · have hlt : 2*g p+1 < x := Nat.lt_pow_self hp.one_lt
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (show g p ≤ x by omega)).trans_eq heq
  | succ l ih =>
    intro c d m R S hn hc hd hr hs hw he


    have cp : 0 < c := by obtain ⟨_,e⟩ := hc;omega
    have h1 := pressures g (S:=S) (R:=R) (fun p h => (hs p h).1.one_lt)
      (fun p h => (hr p h).1.one_lt) (fun p h => (hr p h).2.2.1) cp hd he
    let u := c*∏ p ∈ S, p
    let v := d*∏ p ∈ S, (p-1)
    have hne : u ≠ v := by
      rcases S.eq_empty_or_nonempty with h|h
      · exact (h1.2.2.1 h (card_pos.mp (by rw [h,card_empty] at hn;omega))).ne
      · exact odd_ne hc (fun p hp => (hs p hp).2.1) h
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · obtain ⟨p,hp,hmin,hle⟩ := small_key (F := fun p => p) hlt
        (fun q h => (hr q h).1.pos) h1.1
      obtain ⟨pr,po,pg,pm⟩ := hr p hp
      have ps : p ∉ S := fun h => pm.not_ge (hs p h).2.2.2
      have cnt : 2*(R.erase p).card+(insert p S).card = l+1 := by
        rw [card_erase_of_mem hp,card_insert_of_notMem ps]
        have := card_pos.mpr (show R.Nonempty from ⟨p,hp⟩)
        omega
      have r' (q : ℕ) (hq : q ∈ R.erase p) :
          q.Prime ∧ Odd q ∧ 0 < g q ∧ p < q := by
        obtain ⟨hne',hmem⟩ := mem_erase.mp hq
        obtain ⟨h2,h3,h4,_⟩ := hr q hmem
        exact ⟨h2,h3,h4,lt_of_le_of_ne (hmin q hmem) (Ne.symm hne')⟩
      have s' (q : ℕ) (hq : q ∈ insert p S) :
          q.Prime ∧ Odd q ∧ 0 < g q ∧ q ≤ p := by
        rcases mem_insert.mp hq with rfl|hh
        · exact ⟨pr,po,pg,le_rfl⟩
        obtain ⟨h2,h3,h4,h5⟩ := hs q hh
        exact ⟨h2,h3,h4,h5.trans pm.le⟩
      have eq : c*(∏ q ∈ insert p S, G q)*(∏ q ∈ R.erase p, G q) =
          d*(∏ q ∈ insert p S, L q)*(∏ q ∈ R.erase p, L q) := by
        rw [prod_insert ps,prod_insert ps]
        rw [← R.mul_prod_erase G hp,← R.mul_prod_erase L hp] at he
        linear_combination he
      obtain ⟨a,b,M,t,hm,hh⟩ := ih c d p (R.erase p) (insert p S) cnt hc hd r' s'
        (fun q hq hl => mem_erase.mpr ⟨hl.ne',hw q hq (pm.trans hl)⟩) eq
      have tr := grow u v m R.card S p hlt pr po pm hle
        (fun q hq h => hmin q (hw q hq h))
        (no_skip g (fun q h => (hs q h).1) (fun q h => (hr q h).1) cp hmin he)
      rw [prod_insert ps,prod_insert ps,card_erase_of_mem hp,
        mul_comm p (∏ q ∈ S, q),mul_comm (p-1) (∏ q ∈ S, (q-1)),
        ← mul_assoc c, ← mul_assoc d] at hm
      exact ⟨a,b,M,t,reach next tr hm,hh⟩

    · let X := fun p : ℕ => p^(2*g p+1)
      obtain ⟨p,hp,_,hle⟩ := small_key (F:=X) hgt
        (fun q h => pow_pos (hs q h).1.pos _) h1.2.1
      obtain ⟨pr,po,pg,pm⟩ := hs p hp
      have cnt : 2*R.card+(S.erase p).card = l+1 := by
        rw [card_erase_of_mem hp]
        have := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
        omega
      have eq : c*G p*(∏ q ∈ S.erase p, G q)*(∏ q ∈ R,G q) =
          d*L p*(∏ q ∈ S.erase p, L q)*(∏ q ∈ R,L q) := by
        rw [← S.mul_prod_erase G hp,← S.mul_prod_erase L hp] at he
        linear_combination he
      have co : Odd (c*G p) := hc.mul (odd_block po _)
      have dp : 0 < d*L p := Nat.mul_pos hd (pow_pos pr.pos _)
      obtain ⟨a,b,M,t,hm,hh⟩ := ih (c*G p) (d*L p) m R (S.erase p) cnt co dp hr
        (fun q h => hs q (mem_erase.mp h).2) hw eq
      have tr := shrink u v m R.card S p (g p) hgt hp pg pr.one_lt hle
      have hu : u/p * G p = c*G p*(∏ q ∈ S.erase p, q) := by
        have aux : u = p*(c*(∏ q ∈ S.erase p, q)) := by
          unfold u
          rw [← S.mul_prod_erase (fun p => p) hp]
          ring
        rw [aux,Nat.mul_div_cancel_left _ pr.pos]
        ring
      have hv : v/(p-1) * L p = d*L p*(∏ q ∈ S.erase p, (q-1)) := by
        have aux : v = (p-1)*(d*(∏ q ∈ S.erase p, (q-1))) := by
          unfold v
          rw [← S.mul_prod_erase (fun p => p-1) hp]
          ring
        rw [aux,Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt pr.one_lt)]
        ring
      rw [← hu,← hv] at hm
      exact ⟨a,b,M,t,reach next tr hm,hh⟩


theorem start_search {Z W : Finset ℕ} (hw : W ⊆ Z)
    (hz : Z.Nonempty) (g : ℕ → ℕ)
    (hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
    {b w : ℕ} (hb : Odd b) (wp : 0 < w)
    (he : b*(∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i) = w*∏ p ∈ Z, p^(2*g p)) :
    let k := Z.card
    let next := fun z : ℕ × ℕ × ℕ × ℕ × Finset ℕ =>
      let (u,v,m,h,S) := z
      if u < v then
        ((Ioc m (h*v/(v-u))).filter fun p =>
          p.Prime ∧ Odd p ∧ (∀ q ∈ W, m < q → p ≤ q) ∧
          ∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S).image fun p =>
          (u*p,v*(p-1),p,h-1,insert p S)
      else
        let D := S.card*u/(u-v)
        S.biUnion fun p =>
          ((Icc 1 (Nat.log p D / 2)).filter fun e => p^(2*e+1) ≤ D).image fun e =>
            ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p)
    ¬ (∀ u v m p : ℕ, (u,v,m,0,{p}) ∈
      (fun T : Finset (ℕ × ℕ × ℕ × ℕ × Finset ℕ) => T.biUnion next)^[2*k-1] {(b,w,1,k,∅)} →
        (∀ q ∈ W, q ≤ m) → v < u → let j := Nat.log p (u/(u-v))
          3 ≤ j → Odd j → (u-v)*p^j ≠ u) := by
  intro k next hn
  have hg : ∀ (u v m h : ℕ) (S : Finset ℕ) (p : ℕ), u < v → p.Prime → Odd p →
      m < p → p ≤ h*v/(v-u) → (∀ q ∈ W, m < q → p ≤ q) →
      (∀ q ∈ Ico 2 p, q.Prime → q ∣ u/(Nat.gcd u v) → q ∈ S) →
      (u*p,v*(p-1),p,h-1,insert p S) ∈ next (u,v,m,h,S) := by
    intro u v m h S p hlt hpr ho hm hc hh hq
    simp only [next,if_pos hlt]
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm,hc⟩,hpr,ho,hh,hq⟩,rfl⟩
  have hc : ∀ (u v m h : ℕ) (S : Finset ℕ) (p e : ℕ), v < u → p ∈ S →
      0 < e → 1 < p → p^(2*e+1) ≤ S.card*u/(u-v) →
      ((u/p)*(∑ i ∈ range (2*e+1), p^i),(v/(p-1))*p^(2*e),m,h,S.erase p) ∈
        next (u,v,m,h,S) := by
    intro u v m h S p e hgt hps he' hp' hx
    simp only [next,if_neg hgt.not_gt]
    have hlog := Nat.le_log_of_pow_le hp' hx
    exact mem_biUnion.mpr ⟨p,hps,mem_image.mpr
      ⟨e,mem_filter.mpr ⟨mem_Icc.mpr ⟨he',by omega⟩,hx⟩,rfl⟩⟩
  have hk : 0 < Z.card := card_pos.mpr hz
  obtain ⟨u,v,m,p,hs,hbound,hlt,ph,e,eh,hx⟩ := terminal g W next hg hc (2*k-1) b w 1 Z ∅
    (by simp only [card_empty,k]; omega) hb wp
    (fun p h => ⟨(hp p h).1,(hp p h).2.1,(hp p h).2.2,(hp p h).1.one_lt⟩)
    (by simp) (fun p h _ => hw h) (by simpa using he)
  have hh := hn u v m p (by simpa [k] using hs) hbound hlt
  have hdiv : u/(u-v) = p^(2*e+1) := Nat.div_eq_of_eq_mul_left
    (Nat.sub_pos_of_lt hlt) (hx.symm.trans (mul_comm _ _))
  have hlog : Nat.log p (u/(u-v)) = 2*e+1 := by rw [hdiv,Nat.log_pow ph]
  have he' := (mem_Icc.mp eh).1
  dsimp only at hh
  rw [hlog] at hh
  exact hh (by omega) ⟨e,rfl⟩ hx


theorem rule_out (one : H1) (many : H2) {Z : Finset ℕ}
    (hz2 : 2 ≤ Z.card) (g : ℕ → ℕ) (hp : ∀ p ∈ Z, p.Prime ∧ Odd p ∧ 0 < g p)
    {w : ℕ} (hw : w ∈ Z) :
    let D := ∏ p ∈ Z, ∑ i ∈ range (2*g p+1), p^i
    D.primeFactors ⊆ Z →
    ∃ q : ℕ, q.Prime ∧ q^(2*g q+1+(if q = w then 1 else 0)) ∣ D := by
  intro D hclosed
  have hz : Z.Nonempty := card_pos.mp (by omega)
  by_contra! hn
  have hD : Odd D := odd_multiply _ Z fun p h => odd_block (hp p h).2.1 _
  have h0 : D ≠ 0 := by obtain ⟨_,hh⟩ := hD; omega
  have hs : ∀ q : ℕ, q.Prime → q ∣ D → q ∈ Z :=
    fun q hq hd => hclosed (Nat.mem_primeFactors.mpr ⟨hq,hd,h0⟩)
  obtain ⟨prime,ho,_⟩ := hp w hw
  obtain ⟨b,hb,hl,he⟩ := balance hz ho g (fun p h => (hp p h).2.1)
    (fun p h => (hp p h).2.2) hs hn
  have wp := prime.pos
  have wb : 3 ≤ w := by
    have := prime.one_lt
    obtain ⟨_,hh⟩ := ho
    omega
  rcases eq_or_lt_of_le wb with hw3|hw3
  · subst w
    have hb1 : b = 1 := by obtain ⟨_,hh⟩ := hb;omega
    subst b
    have h8 : 8 ≤ Z.card := by
      by_contra! h
      have := small_support g hp hb wp he (by omega)
      omega
    exact start_search (W := {3}) (singleton_subset_iff.mpr hw) hz g hp hb wp he
      (one Z.card h8)
  · have hb1 : 1 ≤ b := by obtain ⟨_,hh⟩ := hb;omega
    have hm := mandatory hw g (fun p h => (hp p h).1) he
    have hmin := min_cost hm g (fun p h => ⟨(hp p h).1.pos,(hp p h).2.2⟩) he
    exact start_search hm hz g hp hb wp he
      (many w prime hw3 Z.card hz2 b (mem_Ico.mpr ⟨hb1,hl⟩) hb
        (card_le_card hm) (small_support g hp hb wp he) hmin)

theorem orbit (g : ℕ → ℕ) (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime ∧ Odd p) :
    let F := fun U : Finset ℕ => U ∪
      (∏ p ∈ U, ∑ i ∈ range (2*g p+1), p^i).primeFactors
    ∀ i : ℕ, T ⊆ F^[i] T ∧ ∀ p ∈ F^[i] T, p.Prime ∧ Odd p := by
  intro F i
  induction i with
  | zero => exact ⟨Subset.rfl,ht⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨fun _ h => mem_union.mpr (.inl (ih.1 h)),?_⟩
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact ih.2 p h
    · obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
      exact ⟨pr,(odd_multiply (fun q => ∑ j ∈ range (2*g q+1), q^j)
        (F^[i] T) fun q hq => odd_block (ih.2 q hq).2 _).of_dvd_nat hd⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1.H2 := by
  intro one many B a hb ha f G step P r _hr rB hr hr3 K e he _hc _hbnd g Z _hk hZ w hw
  have ht : ∀ p ∈ insert r B, Nat.Prime p ∧ Odd p := by
    intro p h
    rcases mem_insert.mp h with rfl|hp
    · exact ⟨hr,hr.odd_of_ne_two (by omega)⟩
    · exact ⟨(ha p hp).1,(ha p hp).2.1⟩
  have hs : insert r B ⊆ Z ∧ ∀ p ∈ Z, p.Prime ∧ Odd p :=
    orbit g (insert r B) ht (2*f 3+3)
  have hrZ := hs.1 (mem_insert_self _ _)
  have hwZ : w ∈ Z := by
    rcases hw with rfl|⟨rfl,_,h,_⟩
    · exact hrZ
    · exact h
  have hg (p : ℕ) : 0 < g p := by
    dsimp only [g,f]
    split
    · exact he
    split
    · next h => have := (ha p h).2.2;omega
    · exact Nat.zero_lt_one
  have hz2 : 2 ≤ Z.card := by
    have := card_le_card hs.1
    rw [card_insert_of_notMem rB] at this
    have := card_pos.mpr hb
    omega
  apply rule_out one many hz2 g
    (fun p h => ⟨(hs.2 p h).1,(hs.2 p h).2,hg p⟩) hwZ
  intro q hq
  have hh : q ∈ step g Z := mem_union.mpr (.inr hq)
  rwa [hZ] at hh

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1
