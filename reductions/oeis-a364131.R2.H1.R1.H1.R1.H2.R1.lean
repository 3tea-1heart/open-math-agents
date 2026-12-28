import OMAReductions.R_oeis_a364131_R2_H1_R1_H1_R1
import Mathlib

-- Reduction oeis-a364131.R2.H1.R1.H1.R1.H2.R1 of step oeis-a364131.R2.H1.R1.H1.R1.H2
-- Credit: @neurofoo

namespace OMA.R_oeis_a364131_R2_H1_R1_H1_R1_H2_R1

open Finset
open OMA.R_oeis_a364131_R2_H1_R1 (successor_bounds)

-- Source: https://oeis.org/A364131
/-!
Let Q = f M be the successor of the largest base prime M.
For each prime r > 3 occurring twice in the quadratic product, some
base p giving that prime must satisfy 5r ≤ 2p+1. In particular Q
occurs at most once. Conversely telescoping makes the quotient too
small to contain Q², so Q occurs exactly once.

Write the quotient as Qc. Every lower successor without such a large
base has to divide c. They are distinct primes, so their product
divides c, and the same telescoping argument yields m²c < Q.
-/

/-- When c = 1 every lower successor has a large witness. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (m M : ℕ) (f : ℕ → ℕ),
    f = (fun p => Nat.nth Nat.Prime (Nat.primeCounting' p + 1)) →
    m ∈ S → M ∈ S → 17 ≤ m → 4 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5) →
    m^2+m+1 ≤ f m * 4^(S.card-1) →
    (∃ a ∈ S, f M ∣ a^2+a+1) →
    m^2 < f M →
    (∀ v ∈ S, v ≠ M → ∃ p ∈ S, f v ∣ p^2+p+1 ∧ 5*f v ≤ 2*p+1) →
    (∏ p ∈ S, f p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * f M

/-- Otherwise the exceptional successors have a joint divisibility constraint. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (m M c : ℕ) (f : ℕ → ℕ),
    f = (fun p => Nat.nth Nat.Prime (Nat.primeCounting' p + 1)) →
    m ∈ S → M ∈ S → 17 ≤ m → 4 ≤ S.card →
    (∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p % 6 = 5) →
    m^2+m+1 ≤ f m * 4^(S.card-1) →
    (∃ a ∈ S, f M ∣ a^2+a+1) →
    m < c → m^2*c < f M →
    (∀ v ∈ S, v ≠ M → c < f v → ∃ p ∈ S, f v ∣ p^2+p+1 ∧ 5*f v ≤ 2*p+1) →
    (∀ T : Finset ℕ, T ⊆ S.erase M →
      (∀ v ∈ T, ∀ p ∈ S, f v ∣ p^2+p+1 → 2*p+1 < 5*f v) →
      (∏ v ∈ T, f v) ∣ c) →
    (∏ p ∈ S, f p ^ 2) ≠ (∏ p ∈ S, (p^2+p+1)) * (f M*c)

-- Credit: @yuka30240
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a350072.R1.lean#L307-L325 (via LTS Wiki)
lemma cubic_prime_residue {p q : ℕ} (hq : q.Prime) (h3 : 3 < q)
    (hd : q ∣ p ^ 2 + p + 1) : q % 6 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hz
  have hp1 : (p : ZMod q) ≠ 1 := by
    intro h
    rw [h] at hz
    have hz3 : ((3 : ℕ) : ZMod q) = 0 := by linear_combination hz
    exact Nat.not_dvd_of_pos_of_lt (by decide) h3 ((ZMod.natCast_eq_zero_iff _ _).mp hz3)
  have hp3 : (p : ZMod q) ^ 3 = 1 := by linear_combination ((p : ZMod q) - 1) * hz
  have hord : orderOf (p : ZMod q) = 3 := orderOf_eq_prime hp3 hp1
  have hd3 := ZMod.orderOf_dvd_card_sub_one hp0
  rw [hord] at hd3
  have hodd := hq.eq_two_or_odd.resolve_left (by omega)
  omega

-- Generalize the separation and erasure argument in our earlier A350072 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a350072.R1.H2.R1.lean#L73-L96 (via LTS Wiki)
lemma separated {a M q : ℕ} (hq : q.Prime) (ra : a%6=5) (rm : M%6=5)
    (rq : q%6=1) (lt : a < M)
    (ha : q ∣ a^2+a+1) (hm : q ∣ M^2+M+1) :
    5*q ≤ 2*M+1 := by
  have id : (M-a)*(M+a+1)+(a^2+a+1)=M^2+M+1 := by
    have h : M-a+a=M := by omega
    generalize M-a=d at h ⊢
    rw [← h]
    ring
  have diff : q ∣ (M-a)*(M+a+1) := by
    apply (Nat.dvd_add_iff_left ha).mpr
    rw [id]
    exact hm
  rcases hq.dvd_mul.mp diff with h|h
  · obtain ⟨k,hk⟩ := h
    have modk : k%6=0 := by
      have r := congrArg (fun n : ℕ => n%6) hk
      change (M-a)%6 = (q*k)%6 at r
      rw [Nat.mul_mod, rq, one_mul, Nat.mod_mod] at r
      omega
    have pos : k ≠ 0 := by
      intro e
      rw [e, mul_zero] at hk
      omega
    have lo := Nat.mul_le_mul_left q (by omega : 6 ≤ k)
    omega
  obtain ⟨k,hk⟩ := h
  have modk : k%6=5 := by
    have r := congrArg (fun n : ℕ => n%6) hk
    change (M+a+1)%6 = (q*k)%6 at r
    rw [Nat.mul_mod, rq, one_mul, Nat.mod_mod] at r
    omega
  have lo := Nat.mul_le_mul_left q (by omega : 5 ≤ k)
  omega

lemma single_large {a r : ℕ} (hr : 3 < r) (ra : a%6=5) (rr : r%6=1)
    (d : r^2 ∣ a^2+a+1) : 5*r ≤ 2*a+1 := by
  obtain ⟨b,h⟩ := d
  have r6 : (r^2)%6=1 := by rw [pow_two, Nat.mul_mod, rr] <;> decide
  have a6 : (a^2)%6=1 := by rw [pow_two, Nat.mul_mod, ra] <;> decide
  have b6 : b%6=1 := by
    have e := congrArg (fun n : ℕ => n%6) h
    change (a^2+a+1)%6 = (r^2*b)%6 at e
    rw [Nat.mul_mod (r^2) b 6, r6, one_mul, Nat.mod_mod] at e
    rw [Nat.add_mod (a^2+a) 1 6, Nat.add_mod (a^2) a 6, a6, ra] at e
    exact e.symm
  have nb : b ≠ 1 := by
    intro e
    rw [e, mul_one] at h
    rcases le_or_gt r a with le|gt
    · have := Nat.pow_le_pow_left le 2
      omega
    have s := Nat.pow_le_pow_left (show a+1 ≤ r by omega) 2
    have pos : 0 < a := by omega
    nlinarith only [s,h,pos]
  have low := Nat.mul_le_mul_left (r^2) (show 7 ≤ b by omega)
  by_contra! bad
  have high := Nat.pow_le_pow_left bad.le 2
  have pos := Nat.pow_le_pow_left hr.le 2
  nlinarith only [low,h,high,pos]

theorem big_parent (S : Finset ℕ) (r : ℕ) (pr : r.Prime) (hr : 3 < r)
    (base : ∀ p ∈ S, p%6=5) (d : r^2 ∣ ∏ p ∈ S, (p^2+p+1)) :
    ∃ p ∈ S, r ∣ p^2+p+1 ∧ 5*r ≤ 2*p+1 := by
  have dq := (dvd_pow_self r (by decide : (2 : ℕ) ≠ 0)).trans d
  obtain ⟨a,ha,da⟩ := (pr.prime.dvd_finsetProd_iff _).mp dq
  have rr := cubic_prime_residue pr hr da
  by_contra missing
  have rest : Nat.Coprime r (∏ p ∈ S.erase a, (p^2+p+1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro v hv
    obtain ⟨va,mem⟩ := mem_erase.mp hv
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    rcases lt_or_gt_of_ne va with lt|gt
    · exact missing ⟨a,ha,da,separated pr (base v mem) (base a ha) rr lt dv da⟩
    exact missing ⟨v,mem,dv,separated pr (base a ha) (base v mem) rr gt da dv⟩
  have both : r^2 ∣ a^2+a+1 := by
    apply (rest.pow_left 2).dvd_of_dvd_mul_right
    rw [Finset.mul_prod_erase _ (fun v : ℕ => v^2+v+1) ha]
    exact d
  exact missing ⟨a,ha,da,single_large hr (base a ha) rr both⟩

-- The chain argument adapts the product comparison from our PR 391171.
lemma chain_bound (f : ℕ → ℕ) (least : ∀ p : ℕ, p.Prime → ∀ t : ℕ, t.Prime → p < t → f p ≤ t) (k m : ℕ) (S : Finset ℕ) (u : ℕ)
    (size : S.card ≤ k) (base : m ≤ u)
    (bounds : ∀ p ∈ S, m ≤ p ∧ p.Prime ∧ f p ≤ u) :
    m * (∏ p ∈ S, f p) ≤ u * (∏ p ∈ S, p) := by
  induction k generalizing S u with
  | zero =>
    have e := Finset.card_eq_zero.mp (show S.card = 0 by omega)
    simpa [e] using base
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · simpa [e] using base
    let n := S.max' ne
    have hn : n ∈ S := max'_mem _ _
    obtain ⟨mn, pn, high⟩ := bounds n hn
    have sz : (S.erase n).card ≤ k := by
      rw [card_erase_of_mem hn]
      omega
    have bnd : ∀ p ∈ S.erase n, m ≤ p ∧ p.Prime ∧ f p ≤ n := by
      intro p hp
      obtain ⟨diff,mem⟩ := mem_erase.mp hp
      have lt := lt_of_le_of_ne (show p ≤ n from le_max' _ _ mem) diff
      exact ⟨(bounds p mem).1, (bounds p mem).2.1, least p (bounds p mem).2.1 n pn lt⟩
    have h := ih (S.erase n) n sz mn bnd
    rw [← Finset.mul_prod_erase _ f hn,
        ← Finset.mul_prod_erase _ (fun p : ℕ => p) hn]
    rw [mul_left_comm m (f n)]
    exact Nat.mul_le_mul high h

lemma square_product (S : Finset ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ S, f p)^2 = ∏ p ∈ S, f p ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih => rw [prod_insert h, prod_insert h, mul_pow, ih]

lemma compare_product (S : Finset ℕ) :
    (∏ p ∈ S, p^2) ≤ ∏ p ∈ S, (p^2+p+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    rw [prod_insert h, prod_insert h]
    exact Nat.mul_le_mul (by omega) ih

lemma cancel_tail {a b c : ℕ} (h : a*c < b*c) : a < b := by
  by_contra! bad
  exact (not_le_of_gt h) (Nat.mul_le_mul_right c bad)


lemma quotient_bound (f : ℕ → ℕ) (S : Finset ℕ) (m M D : ℕ)
    (hm : 0 < m) (hd : 0 < D) (hM : M ∈ S)
    (chain : m * (∏ p ∈ S, f p) ≤ f M * (∏ p ∈ S, p))
    (eq : (∏ p ∈ S, f p ^ 2) = (∏ p ∈ S, (p^2+p+1)) * D) :
    m^2*D < (f M)^2 := by
  let B := ∏ p ∈ S, p
  let C := ∏ p ∈ S, (p^2+p+1)
  have strict : B^2 < C := by
    dsimp only [B,C]
    rw [square_product S (fun p => p),
        ← Finset.mul_prod_erase _ (fun p : ℕ => p^2) hM,
        ← Finset.mul_prod_erase _ (fun p : ℕ => p^2+p+1) hM]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (compare_product (S.erase M)))
      (Nat.mul_lt_mul_of_pos_right (by omega : M^2 < M^2+M+1)
        (Finset.prod_pos (fun p _ => Nat.succ_pos _)))
  apply cancel_tail (c := B^2)
  calc
    m^2*D*B^2 < m^2*D*C :=
      Nat.mul_lt_mul_of_pos_left strict (Nat.mul_pos (pow_pos hm _) hd)
    _ = m^2*(C*D) := by ring
    _ = (m * (∏ p ∈ S, f p))^2 := by
      dsimp only [C]
      rw [← eq, mul_pow, square_product S f]
    _ ≤ (f M * B)^2 := Nat.pow_le_pow_left chain 2
    _ = (f M)^2 * B^2 := mul_pow _ _ _

lemma gather (f : ℕ → ℕ) (T : Finset ℕ) (c : ℕ)
    (pr : ∀ v ∈ T, (f v).Prime)
    (inj : ∀ v ∈ T, ∀ w ∈ T, f v = f w → v = w)
    (divs : ∀ v ∈ T, f v ∣ c) : (∏ v ∈ T, f v) ∣ c := by
  induction T using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a T ha ih =>
    obtain ⟨k,hk⟩ := divs a (mem_insert_self _ _)
    have sub : ∀ v ∈ T, v ∈ insert a T := fun _ hv => mem_insert.mpr (Or.inr hv)
    have dk : (∏ v ∈ T, f v) ∣ k := by
      apply ih k (fun v hv => pr v (sub v hv))
        (fun v hv w hw => inj v (sub v hv) w (sub w hw))
      intro v hv
      have clean : Nat.Coprime (f v) (f a) := by
        apply (pr v (sub v hv)).coprime_iff_not_dvd.mpr
        intro d
        have e := (Nat.prime_dvd_prime_iff_eq (pr v (sub v hv))
          (pr a (mem_insert_self _ _))).mp d
        have va := inj v (sub v hv) a (mem_insert_self _ _) e
        exact ha (va ▸ hv)
      apply clean.dvd_of_dvd_mul_left
      rw [← hk]
      exact divs v (sub v hv)
    rw [prod_insert ha, hk]
    exact mul_dvd_mul (dvd_refl _) dk

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a364131_R2_H1_R1_H1_R1.H2 := by
  intro unit extra S _ card data wit divides
  obtain ⟨m,hm,least,bound⟩ := wit
  let f : ℕ → ℕ := fun p => Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
  have spec (p : ℕ) (hp : p.Prime) :
      (f p).Prime ∧ p < f p ∧ f p ≤ 2*p ∧ (∀ t : ℕ, t.Prime → p < t → f p ≤ t) :=
    successor_bounds hp
  have lower := (data m hm).2.1
  have large (p : ℕ) (hp : p ∈ S) : m < f p :=
    lt_of_le_of_lt (least p hp) (spec p (data p hp).1).2.1
  have shifted (p : ℕ) (hp : p ∈ S) := (spec p (data p hp).1).1
  have before (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (ab : a < b) : f a ≤ b :=
    (spec a (data a ha).1).2.2.2 b (data b hb).1 ab
  have base (p : ℕ) (hp : p ∈ S) : p%6=5 := by
    obtain ⟨pr,lo,res⟩ := data p hp
    have odd := pr.eq_two_or_odd.resolve_left (by omega)
    have no3 : ¬ 3 ∣ p := by
      intro d
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d
      omega
    have h0 : p % 3 ≠ 0 := fun h => no3 (Nat.dvd_of_mod_eq_zero h)
    have hm2 := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
    have hm3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
    have hb := Nat.mod_lt p (by decide : 0 < 6)
    generalize hres : p % 6 = v at hm2 hm3 hb ⊢
    interval_cases v <;> norm_num at hm2 hm3 ⊢ <;> first | exact res hm3.symm | omega
  have ne : S.Nonempty := ⟨m,hm⟩
  let M := S.max' ne
  have hM : M ∈ S := max'_mem _ _
  have maxb : ∀ p ∈ S, p ≤ M := fun p hp => le_max' S p hp
  have facts : ∀ p ∈ S, m ≤ p ∧ p ≤ M ∧ p.Prime ∧ p%6=5 :=
    fun p hp => ⟨least p hp, maxb p hp, (data p hp).1, base p hp⟩
  have mq : M < f M := (spec M (data M hM).1).2.1
  have pq := shifted M hM
  have lq := large M hM
  have less (p : ℕ) (hp : p ∈ S) (diff : p ≠ M) : f p < f M :=
    lt_of_le_of_lt (before p hp M hM (lt_of_le_of_ne (maxb p hp) diff)) mq
  have chain : m * (∏ p ∈ S, f p) ≤ f M * (∏ p ∈ S, p) := by
    apply chain_bound f (fun p h => (spec p h).2.2.2) S.card m S (f M) le_rfl lq.le
    intro p hp
    refine ⟨least p hp,(data p hp).1,?_⟩
    by_cases e : p = M
    · exact le_of_eq (congrArg f e)
    exact (less p hp e).le
  obtain ⟨D,eq⟩ := divides
  change (∏ p ∈ S, f p ^ 2) = (∏ p ∈ S, (p^2+p+1)) * D at eq
  have pd : 0 < D := by
    have pos : 0 < ∏ p ∈ S, f p ^ 2 := Finset.prod_pos fun p hp => pow_pos (shifted p hp).pos _
    rw [eq] at pos
    by_contra! bad
    rw [show D = 0 by omega, mul_zero] at pos
    exact (lt_irrefl 0) pos
  have ub := quotient_bound f S m M D (by omega) pd hM chain eq
  have squares (v : ℕ) (hv : v ∈ S) :
      (f v)^2 ∣ (∏ p ∈ S, (p^2+p+1)) * D := by
    rw [← eq]
    exact dvd_prod_of_mem (fun p => f p ^ 2) hv
  have incidence : ∃ a ∈ S, f M ∣ a^2+a+1 := by
    by_contra miss
    have clean : Nat.Coprime (f M) (∏ p ∈ S, (p^2+p+1)) :=
      pq.coprime_iff_not_dvd.mpr fun d => miss ((pq.prime.dvd_finsetProd_iff _).mp d)
    have dd := (clean.pow_left 2).dvd_of_dvd_mul_left (squares M hM)
    have lo := Nat.le_of_dvd pd dd
    have hi := Nat.mul_le_mul_right D (show 1 ≤ m^2 from pow_pos (by omega : 0 < m) 2)
    omega
  have top : f M ∣ D := by
    by_contra bad
    have both := ((pq.coprime_iff_not_dvd.mpr bad).pow_left 2).dvd_of_dvd_mul_right
      (squares M hM)
    obtain ⟨p,hp,_,high⟩ := big_parent S (f M) pq (by omega) base both
    have := maxb p hp
    omega
  obtain ⟨c,hc⟩ := top
  rw [hc] at eq pd ub
  have small : m^2*c < f M := by
    apply cancel_tail (c := f M)
    calc
      m^2*c*f M = m^2*(f M*c) := by ring
      _ < (f M)^2 := ub
      _ = f M*f M := pow_two _
  have pc : 0 < c := by
    by_contra! bad
    rw [show c = 0 by omega, mul_zero] at pd
    exact (lt_irrefl 0) pd
  have needed (v : ℕ) (hv : v ∈ S) (diff : v ≠ M) (free : ¬ f v ∣ c) :
      ∃ p ∈ S, f v ∣ p^2+p+1 ∧ 5*f v ≤ 2*p+1 := by
    have pv := shifted v hv
    have clean : Nat.Coprime (f v) (f M) := by
      apply pv.coprime_iff_not_dvd.mpr
      intro dv
      exact (less v hv diff).ne ((Nat.prime_dvd_prime_iff_eq pv pq).mp dv)
    have sq := squares v hv
    rw [hc] at sq
    have both := ((clean.mul_right (pv.coprime_iff_not_dvd.mpr free)).pow_left 2).dvd_of_dvd_mul_right sq
    have mv := large v hv
    exact big_parent S (f v) pv (by omega) base both
  have high (v : ℕ) (hv : v ∈ S) (diff : v ≠ M) (lt : c < f v) :
      ∃ p ∈ S, f v ∣ p^2+p+1 ∧ 5*f v ≤ 2*p+1 :=
    needed v hv diff (fun d => (not_le_of_gt lt) (Nat.le_of_dvd pc d))
  by_cases one : c = 1
  · have allHigh (v : ℕ) (hv : v ∈ S) (diff : v ≠ M) :
        ∃ p ∈ S, f v ∣ p^2+p+1 ∧ 5*f v ≤ 2*p+1 := by
      have mv := large v hv
      exact high v hv diff (by omega)
    rw [one, mul_one] at small eq
    exact unit S m M f rfl hm hM lower card facts bound incidence small allHigh eq
  have dc : c ∣ ∏ p ∈ S, f p ^ 2 := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have mc : m < c := by
    have cp := Nat.minFac_prime one
    have dk := Nat.minFac_dvd c
    obtain ⟨v,hv,dv⟩ := (cp.prime.dvd_finsetProd_iff _).mp (dk.trans dc)
    have e := (Nat.prime_dvd_prime_iff_eq cp (shifted v hv)).mp (cp.dvd_of_dvd_pow dv)
    rw [e] at dk
    exact lt_of_lt_of_le (large v hv) (Nat.le_of_dvd pc dk)
  refine extra S m M c f rfl hm hM lower card facts bound incidence mc small high ?_ eq
  intro T sub missing
  have mem (v : ℕ) (hv : v ∈ T) := (mem_erase.mp (sub hv)).2
  apply gather f T c (fun v hv => shifted v (mem v hv))
  · intro v hv w hw e
    have vS := mem v hv
    have wS := mem w hw
    rcases lt_trichotomy v w with lt|same|gt
    · have := before v vS w wS lt
      have l := (spec w (data w wS).1).2.1
      omega
    · exact same
    have := before w wS v vS gt
    have l := (spec v (data v vS).1).2.1
    omega
  intro v hv
  by_contra free
  obtain ⟨p,hp,d,big⟩ := needed v (mem v hv) (mem_erase.mp (sub hv)).1 free
  exact (not_lt_of_ge big) (missing v hv p hp d)

end OMA.R_oeis_a364131_R2_H1_R1_H1_R1_H2_R1
