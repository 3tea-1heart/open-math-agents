import OMAStatements.S_oeis_a118072
import Mathlib

-- Reduction oeis-a118072.R2 of OEIS A118072
-- Credit: @kumagi

/-!
# Two sifted Liouville estimates for OEIS A118072

For z > 1 take the starts n > z with 2n+1 ≤ z³. Sift all three forms
n, n+2, 2n+1 by primes through z. Every survivor is a prime or a product
of two primes in each coordinate. Thus the three Liouville signs X,Y,Z
are exact primality indicators with -1 denoting prime.

Write M for the sifted count, L for the sum of Y+Z and P for the sum
of X(Y+Z). H1 asks for 4L < -M on arbitrarily large scales, H2 for
8P ≥ -M eventually. Both estimates are open. In particular the
sifted support depends on all three forms. Unsifted two-point
cancellation would not establish the required bound.

Unconditionally, P-L = 4(T-E), where T counts prime triples and E
counts starts with only the first coordinate prime. Whenever the two
tests hold, evenness of L gives M+9 ≤ 32(T-E). The constant and rounding
gain are simultaneously sharp for abstract sign data. The lemma sharp
also gives the full feasible interval for T given all pair margins.
The window lemma identifies the triples with the actual OEIS terms in
(2z+1,z³]. No assumption about arbitrary subsets of twin primes is used.
-/
open ArithmeticFunction Finset

namespace OMA.R_oeis_a118072_R2

def H1 : Prop :=
  ∀ N : ℕ, ∃ z : ℕ, N < z ∧
    let S := (Ioc z (z^3)).filter (fun n =>
      2*n+1 ≤ z^3 ∧ z < n.minFac ∧ z < (n+2).minFac ∧ z < (2*n+1).minFac)
    4 * (∑ n ∈ S, (liouville (n+2) + liouville (2*n+1))) < -(S.card : ℤ)

def H2 : Prop :=
  ∃ N : ℕ, ∀ z : ℕ, N < z →
    let S := (Ioc z (z^3)).filter (fun n =>
      2*n+1 ≤ z^3 ∧ z < n.minFac ∧ z < (n+2).minFac ∧ z < (2*n+1).minFac)
    0 ≤ (S.card : ℤ) + 8 * (∑ n ∈ S, liouville n *
      (liouville (n+2) + liouville (2*n+1)))

/-- Semiprimes here include squares. -/
theorem rough_split {z n : ℕ} (hn : 1 < n) (hz : z < n.minFac) (h : n ≤ z^3) :
    n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ z < q ∧ n = p*q := by
  by_cases hp : n.Prime
  · exact .inl hp
  let p := n.minFac
  let q := n / p
  have he : p * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have hq : p ≤ q := Nat.minFac_le_div (by omega) hp
  have hq2 := pp.two_le.trans hq
  have zq : z < q := hz.trans_le hq
  refine .inr ⟨p, q, pp, ?_, hz, zq, he.symm⟩
  by_contra hc
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hc
  have hdiv : q ∣ n := ⟨p, by rw [mul_comm, he]⟩
  have hle : p ≤ q.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd q).trans hdiv)
  have hlt : z^3 < p^3 := Nat.pow_lt_pow_left hz (by decide)
  have hle' : p^3 ≤ n := calc
    p^3 = p * p^2 := by ring
    _ ≤ p * q := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hle 2).trans hsq)
    _ = n := he
  exact (not_lt_of_ge (hle'.trans h)) hlt

theorem sign_of_rough {z n : ℕ} (hn : 1 < n) (hz : z < n.minFac) (h : n ≤ z^3) :
    liouville n = if n.Prime then -1 else 1 := by
  by_cases hp : n.Prime
  · rw [if_pos hp, liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]
  rw [if_neg hp]
  obtain ⟨p, q, pp, pq, _, _, rfl⟩ := (rough_split hn hz h).resolve_left hp
  rw [liouville_apply_mul, liouville_apply pp.ne_zero, liouville_apply pq.ne_zero,
    cardFactors_apply_prime pp, cardFactors_apply_prime pq]
  norm_num

/-- The exact signed excess is visible from first moments and two pair
correlations. There is no term involving the product of all three signs. -/
theorem gap (z : ℕ) (S : Finset ℕ) (A B C : ℕ → ℕ)
    (hs : ∀ n ∈ S, ∀ k ∈ [A n, B n, C n], 1 < k ∧ z < k.minFac ∧ k ≤ z^3) :
    (∑ n ∈ S, liouville (A n) * (liouville (B n) + liouville (C n))) -
    (∑ n ∈ S, (liouville (B n) + liouville (C n))) =
    4 * (((S.filter fun n => (A n).Prime ∧ (B n).Prime ∧ (C n).Prime).card : ℤ) -
      ((S.filter fun n => (A n).Prime ∧ ¬ (B n).Prime ∧ ¬ (C n).Prime).card : ℤ)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_boole, ← Finset.sum_boole,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have f (k : ℕ) (hk : k ∈ [A n, B n, C n]) :
      liouville k = if k.Prime then -1 else 1 := by
    obtain ⟨a,b,c⟩ := hs n hn k hk
    exact sign_of_rough a b c
  rw [f (A n) (by simp), f (B n) (by simp), f (C n) (by simp)]
  by_cases a : (A n).Prime <;> by_cases b : (B n).Prime <;> by_cases c : (C n).Prime <;>
    norm_num [a, b, c]

/-- Sharpness for arbitrary integer tables of cell counts. A value t for
the all-true cell can occur with *all* two-way counts unchanged iff it lies
in this interval. The three lower contrasts are the three rotations of
the difference on the right side of gap. -/
theorem sharp (T : Bool → Bool → Bool → ℤ) (t : ℤ) :
    (∃ U : Bool → Bool → Bool → ℤ, (∀ i j k, 0 ≤ U i j k) ∧ U true true true = t ∧
      (∀ j k, U true j k + U false j k = T true j k + T false j k) ∧
      (∀ i k, U i true k + U i false k = T i true k + T i false k) ∧
      (∀ i j, U i j true + U i j false = T i j true + T i j false)) ↔
    0 ≤ t ∧
    T true true true - T true false false ≤ t ∧
    T true true true - T false true false ≤ t ∧
    T true true true - T false false true ≤ t ∧
    t ≤ T true true true + T true true false ∧
    t ≤ T true true true + T true false true ∧
    t ≤ T true true true + T false true true ∧
    t ≤ T true true true + T false false false := by
  constructor
  · rintro ⟨U, hu, ht, hi, hj, hk⟩
    refine ⟨ht ▸ hu true true true, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [ht, hu true false false, hj true true, hk true false]
    · linarith only [ht, hu false true false, hi true true, hk false true]
    · linarith only [ht, hu false false true, hj true true, hi false true]
    · linarith only [ht, hu true true false, hk true true]
    · linarith only [ht, hu true false true, hj true true]
    · linarith only [ht, hu false true true, hi true true]
    · linarith only [ht, hu false false false, hi true true, hj false true, hk false false]
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    let r := t - T true true true
    let U := fun i j k => T i j k + if Bool.xor i (Bool.xor j k) then r else -r
    refine ⟨U, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j k
      cases i <;> cases j <;> cases k <;> simp [U,r] <;> omega
    · simp [U,r]
    · intro j k
      cases j <;> cases k <;> simp [U] <;> ring
    · intro i k
      cases i <;> cases k <;> simp [U] <;> ring
    · intro i j
      cases i <;> cases j <;> simp [U] <;> ring

theorem many (z : ℕ) (hz : 1 < z) (S : Finset ℕ)
    (hs : S = (Ioc z (z^3)).filter (fun n =>
      2*n+1 ≤ z^3 ∧ z < n.minFac ∧ z < (n+2).minFac ∧ z < (2*n+1).minFac))
    (h1 : 4 * (∑ n ∈ S, (liouville (n+2) + liouville (2*n+1))) < -(S.card : ℤ))
    (h2 : 0 ≤ (S.card : ℤ) + 8 * (∑ n ∈ S, liouville n *
      (liouville (n+2) + liouville (2*n+1)))) :
    S.card + 9 + 32 * (S.filter fun n => n.Prime ∧ ¬ (n+2).Prime ∧ ¬ (2*n+1).Prime).card ≤
      32 * (S.filter fun n => n.Prime ∧ (n+2).Prime ∧ (2*n+1).Prime).card := by
  have g := gap z S (fun n => n) (fun n => n+2) (fun n => 2*n+1) (by
    intro n hn k hk
    rw [hs, mem_filter, mem_Ioc] at hn
    obtain ⟨⟨a,b⟩,c,d,e,f⟩ := hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨by omega,d,b⟩
    · exact ⟨by omega,e,by omega⟩
    · exact ⟨by omega,f,c⟩)
  obtain ⟨k,hk⟩ : (2 : ℤ) ∣ (∑ n ∈ S, (liouville (n+2) + liouville (2*n+1))) := by
    apply Finset.dvd_sum
    intro n hn
    rw [hs, mem_filter, mem_Ioc] at hn
    obtain ⟨⟨a,b⟩,c,d,e,f⟩ := hn
    rw [sign_of_rough (by omega) e (by omega), sign_of_rough (by omega) f c]
    split_ifs <;> norm_num
  omega

theorem window (z : ℕ) (S : Finset ℕ)
    (hs : S = (Ioc z (z^3)).filter (fun n =>
      2*n+1 ≤ z^3 ∧ z < n.minFac ∧ z < (n+2).minFac ∧ z < (2*n+1).minFac)) :
    ↑((S.filter fun n => n.Prime ∧ (n+2).Prime ∧ (2*n+1).Prime).image
      (fun n => 2*n+1)) =
    OMA.S_oeis_a118072.a118072Set ∩
      Set.Ioc (2*z+1) (z^3) := by
  unfold OMA.S_oeis_a118072.a118072Set
  ext q
  simp only [Finset.mem_coe, mem_image, mem_filter, hs, mem_Ioc, Set.mem_inter_iff,
    Set.mem_ofPred_eq, Set.mem_Ioc]
  constructor
  · rintro ⟨n, ⟨⟨⟨hz, _⟩, hu, _⟩, a,b,c⟩, rfl⟩
    exact ⟨⟨c,n,a,b,by omega⟩,by omega,hu⟩
  · rintro ⟨⟨c,n,a,b,he⟩,hl,hu⟩
    have hq : 2*n+1 = q := by omega
    rw [← hq] at c
    refine ⟨n, ⟨⟨⟨by omega,by omega⟩,by omega,?_⟩, a,b,c⟩, hq⟩
    rw [a.minFac_eq, b.minFac_eq, c.minFac_eq]
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 600000 in
theorem example_window :
    let z : ℕ := 10
    let S := (Ioc z (z^3)).filter (fun n =>
      2*n+1 ≤ z^3 ∧ z < n.minFac ∧ z < (n+2).minFac ∧ z < (2*n+1).minFac)
    S.card = 20 ∧ (S.filter fun n => n.Prime ∧ (n+2).Prime ∧ (2*n+1).Prime).card = 9 ∧
    (S.filter fun n => n.Prime ∧ ¬ (n+2).Prime ∧ ¬ (2*n+1).Prime).card = 3 ∧
    (∑ n ∈ S, (liouville (n+2) + liouville (2*n+1))) = -16 ∧
    (∑ n ∈ S, liouville n * (liouville (n+2) + liouville (2*n+1))) = 8 := by
  decide +kernel

/-- Joint optimality of the factor 32 and additive gain 9 in the two tests viewed as constraints on
sign data. At size 32k+23 one can have exactly k+1 all-negative triples.
This construction is a multiset of sign observations, with no claim about
which tables can arise from the arithmetic sieve. -/
theorem sharp_constant (k : ℕ) :
    ∃ T : Bool → Bool → Bool → ℤ, (∀ i j l, 0 ≤ T i j l) ∧
      T true true true = k+1 ∧
      let s := fun i : Bool => if i then (-1 : ℤ) else 1
      let M := ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, T i j l
      let L := ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, T i j l * (s j + s l)
      let P := ∑ i : Bool, ∑ j : Bool, ∑ l : Bool, T i j l * s i * (s j + s l)
      M = 32*k+23 ∧ 4*L < -M ∧ 0 ≤ M + 8*P := by
  let T := fun i j l : Bool =>
    if i then (if j && l then (k : ℤ)+1 else 0)
    else if j then (if l then 3*(k : ℤ)+2 else 28*(k : ℤ)+20) else 0
  refine ⟨T, ?_, rfl, ?_⟩
  · intro i j l
    cases i <;> cases j <;> cases l <;> simp [T] <;> omega
  · simp [T]
    omega

theorem quantitative (z : ℕ) (hz : 1 < z) (S : Finset ℕ)
    (hs : S = (Ioc z (z^3)).filter (fun n =>
      2*n+1 ≤ z^3 ∧ z < n.minFac ∧ z < (n+2).minFac ∧ z < (2*n+1).minFac))
    (h1 : 4 * (∑ n ∈ S, (liouville (n+2) + liouville (2*n+1))) < -(S.card : ℤ))
    (h2 : 0 ≤ (S.card : ℤ) + 8 * (∑ n ∈ S, liouville n *
      (liouville (n+2) + liouville (2*n+1)))) :
    S.card + 9 ≤ 32 * (OMA.S_oeis_a118072.a118072Set ∩
      Set.Ioc (2*z+1) (z^3)).ncard := by
  have inj : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro i j h
    dsimp only at h
    omega
  rw [← window z S hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ inj]
  have h := many z hz S hs h1 h2
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118072.main := by
  rintro h1 ⟨M, h2⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨z, hz, a⟩ := h1 (N + M + 1)
  let S := (Ioc z (z^3)).filter (fun n =>
    2*n+1 ≤ z^3 ∧ z < n.minFac ∧ z < (n+2).minFac ∧ z < (2*n+1).minFac)
  have h := quantitative z (by omega) S rfl a (h2 z (by omega))
  obtain ⟨q, hq, hl, _⟩ := Set.nonempty_of_ncard_ne_zero
    (Nat.ne_of_gt (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega) h)))
  exact ⟨q,hq,by omega⟩

end OMA.R_oeis_a118072_R2
