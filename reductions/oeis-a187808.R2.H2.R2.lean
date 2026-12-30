import OMAReductions.R_oeis_a187808_R2
import Mathlib

-- Reduction oeis-a187808.R2.H2.R2 of step oeis-a187808.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a187808_R2_H2_R2

open OMA.S_oeis_a187808

/-
A187808 above 500. A sieve for four linear forms

Write A = n(n-k)-1 and B = n(n+k)-1. We count indices k with two short
prime values 2k-3 and 2k+3, then control composite values of A and B.

The first sieve is unconditional. For each small prime p, at least
max(1,p-4) residues survive. Independent choices give disjoint classes
by the Chinese remainder theorem. When their period is too long, five
fixed choices suffice through 31. At the square root of 2n+3, survival
forces the short forms to be prime.

H1 compares two counts of survivors. The fourth power reflects at most
four forbidden residues per prime. H2 compares the middle set M, where
the short pair is prime, to the more restricted set S. In a numerical
check of eligible n through 18000, the largest size ratio M to S was 27
at n = 1809. This motivates the factor 32. Both estimates remain open.

H3 and H4 ask for upper bounds on two sets of prime indices, L and U.
Once both least factors exceed the square root of B/2, each composite
survivor is pq with p ≤ q < 2p.
The congruence pq = -1 modulo n and q-p < n recover q from p, hence also k
on a given side. For A, such a factorization requires 3k < n.
The two lists may overcount, but the sum of their sizes bounds the loss.

The exceptions to the two list estimates are handled by direct witnesses.
The three exceptional values in the original strong clause above 500
receive separate witnesses for the weak clause.
-/

/-- Four-form sieve between the logarithmic cutoff y and the square-root
cutoff z. The binary logarithms round down at y and up at z+1. -/
def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ∉ ({641, 711, 979} : Finset ℕ) →
    let y := max 31 (Nat.log 4 (n-5))
    let z := Nat.sqrt (2*n+3)
    let R := (fun t : ℕ =>
      (Finset.Ico 4 (n-1)).filter fun (k : ℕ) =>
        ∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
          (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0)
    37 ≤ z → (Nat.log 2 y)^4 * (R y).card ≤ (Nat.log 2 z + 1)^4 * (R z).card

/-- After fixing the short pair, compare the two sieves on the long forms. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n → n ∉ ({641, 711, 979} : Finset ℕ) →
    let M := ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      Nat.sqrt (2*n+3) < (n*(n-k)-1).minFac ∧ Nat.sqrt (2*n+3) < (n*(n+k)-1).minFac)
    let S := ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2)
    M.card ≤ 32*S.card

/-- A nonempty lower index list occupies less than half the survivor count. -/
def H3 : Prop :=
  ∀ n : ℕ, 500 < n → n ∉ ({641, 711, 979} : Finset ℕ) →
    n ∉ ({507, 519, 573, 861, 879, 1809, 2129, 2391} : Finset ℕ) →
    let S := ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2)
    let L := ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := n - (p*q+1)/n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ 3*k < n ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n+k)-1).minFac)
    L.Nonempty → 2*L.card < S.card

/-- The upper index list has size at most half the survivor count. -/
def H4 : Prop :=
  ∀ n : ℕ, 500 < n → n ∉ ({641, 711, 979} : Finset ℕ) →
    n ∉ ({1329, 2241} : Finset ℕ) →
    let S := ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2)
    let U := ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := (p*q+1)/n - n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ k < n-1 ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n-k)-1).minFac)
    2*U.card ≤ S.card

/- The counting statement and its three remaining exceptional inputs -/

lemma positive_at {n k : ℕ} (hk : k < n) (hp : Nat.Prime (2*k+3))
    (hm : Nat.Prime (n*(n-k)-1)) (hu : Nat.Prime (n*(n+k)-1)) : 0 < a n := by
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hp, hm, hu⟩⟩

set_option maxHeartbeats 1200000 in
lemma exceptions {n : ℕ} (h : 500 < n)
    (he : n ∈ ({9, 191, 329, 641, 711, 979} : Finset ℕ)) : 0 < a n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · apply positive_at (k := 259) <;> norm_num
  · apply positive_at (k := 73) <;> norm_num
  · apply positive_at (k := 73) <;> norm_num

lemma weak_from_strong
    (h : ∀ n : ℕ, 500 < n → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1)) :
    ∀ n : ℕ, 500 < n → 0 < a n := by
  intro n hn
  by_cases he : n ∈ ({9, 191, 329, 641, 711, 979} : Finset ℕ)
  · exact exceptions hn he
  obtain ⟨k, _, hk, _, hp, hm, hu⟩ := h n hn he
  exact positive_at hk hp hm hu

lemma bounds {n k : ℕ} (hn : 500 < n) (hk : k ∈ Finset.Ico 1 (n-1)) :
    2 ≤ n*(n-k)-1 ∧ n*(n-k)-1 ≤ n*(n+k)-1 ∧ n*n ≤ n*(n+k)-1 := by
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
  have ha := Nat.mul_le_mul_left n (show 1 ≤ n-k by omega)
  have hb := Nat.mul_le_mul_left n (show n-k ≤ n+k by omega)
  have hu := Nat.mul_le_mul_left n (show n+1 ≤ n+k by omega)
  rw [Nat.mul_one] at ha
  rw [Nat.mul_add, Nat.mul_one] at hu
  omega

/- Local choices and a finite covering through 31 -/

lemma local_choice (p : ℕ) (hp : Nat.Prime p) (n : ZMod p) :
    ∃ k : ℕ, k ≤ 2 ∧
      (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
        (n * (n - k) - 1) * (n * (n + k) - 1) ≠ 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases h3 : p = 3
  · subst p
    refine ⟨1, by decide, ?_⟩
    revert n
    decide
  by_cases h5 : p = 5
  · subst p
    refine ⟨2, by decide, ?_⟩
    revert n
    decide
  have hthree : (3 : ZMod p) ≠ 0 := by
    have h := mt (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp h
  have hf : (5 : ZMod p) ≠ 0 := by
    have h := mt (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
    simpa using mt (ZMod.natCast_eq_zero_iff 5 p).mp h
  by_cases e : n*n = 1
  · have hn : n ≠ 0 := by
      intro hn
      simp [hn] at e
    refine ⟨1, by decide, ?_⟩
    rw [Nat.cast_one, show (2 : ZMod p) * 1 - 3 = -1 by ring,
      show (2 : ZMod p) * 1 + 3 = 5 by ring, mul_sub n n 1, mul_add n n 1, e]
    simp [hf, hn]
  · refine ⟨0, by decide, ?_⟩
    simp [hthree, sub_ne_zero.mpr e]

lemma sift_one {p : ℕ} [NeZero p] [Fact p.Prime] (f g : ZMod p → ZMod p)
    (hg : ∀ a b, g a = 0 → g b = 0 → a = b) :
    (Finset.univ.filter fun x => f x ≠ 0).card ≤
      (Finset.univ.filter fun x => f x * g x ≠ 0).card + 1 := by
  let T := Finset.univ.filter fun x => f x ≠ 0
  have hl : (T.filter fun x => ¬ g x ≠ 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact hg a b (not_not.mp (Finset.mem_filter.mp ha).2)
      (not_not.mp (Finset.mem_filter.mp hb).2)
  have he := T.card_filter_add_card_filter_not (fun x => g x ≠ 0)
  have ht : T.card ≤ (T.filter fun x => g x ≠ 0).card + 1 := by omega
  simpa only [T,Finset.filter_filter,mul_ne_zero_iff] using ht

lemma local_number {p : ℕ} [NeZero p] (hp : p.Prime) (n : ZMod p) :
    max 1 (p-4) ≤ (Finset.univ.filter fun k : ZMod p =>
      (2*k-3)*(2*k+3)*(n*(n-k)-1)*(n*(n+k)-1) ≠ 0).card := by
  have : Fact p.Prime := ⟨hp⟩
  apply max_le
  · obtain ⟨k,_,hk⟩ := local_choice p hp n
    exact Finset.card_pos.mpr ⟨(k : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  by_cases hsmall : p ≤ 4
  · omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have ht : ¬p ∣ 2 := fun h => hsmall ((Nat.le_of_dvd (by decide) h).trans (by decide))
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp ht
  let a := fun k : ZMod p => 2*k-3
  let b := fun k : ZMod p => 2*k+3
  let c := fun k : ZMod p => n*(n-k)-1
  let d := fun k : ZMod p => n*(n+k)-1
  have ha := sift_one (fun _ => 1) a (by
    intro i j hi hj
    unfold a at hi hj
    apply mul_left_cancel₀ h2
    linear_combination hi - hj)
  have hb := sift_one a b (by
    intro i j hi hj
    unfold b at hi hj
    apply mul_left_cancel₀ h2
    linear_combination hi - hj)
  have hc := sift_one (fun k => a k*b k) c (by
    intro i j hi hj
    unfold c at hi hj
    have hn : n ≠ 0 := by
      intro h
      simp [h] at hi
    apply mul_left_cancel₀ hn
    linear_combination hj - hi)
  have hd := sift_one (fun k => a k*b k*c k) d (by
    intro i j hi hj
    unfold d at hi hj
    have hn : n ≠ 0 := by
      intro h
      simp [h] at hi
    apply mul_left_cancel₀ hn
    linear_combination hi - hj)
  have hh : (Finset.univ.filter fun _ : ZMod p => (1 : ZMod p) ≠ 0) = Finset.univ := by
    ext
    simp
  rw [hh, Finset.card_univ, ZMod.card] at ha
  simp only [one_mul] at ha
  change p-4 ≤ (Finset.univ.filter fun k => a k*b k*c k*d k ≠ 0).card
  omega

set_option maxHeartbeats 3600000 in
/-- If a seed fails at p, the particular other seeds indicated here
survive at p. All of these implications are finite local calculations. -/
lemma seed_table {p : ℕ} (hp : p.Prime) (hb : p ≤ 31) (z : ZMod p) :
    let ok := fun (k : ℕ) =>
      (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
        (z * (z-k) - 1) * (z * (z+k) - 1) ≠ 0
    (¬ok 157 → p = 31) ∧
    (¬ok 487 → p = 13) ∧
    (¬ok 223 → p = 17 ∨ (p = 31 ∧ ok 157)) ∧
    (¬ok 283 → p = 29 ∨ (p = 13 ∧ ok 487) ∨ (p = 31 ∧ ok 157)) ∧
    (¬ok 127 → (p = 13 ∧ ok 487) ∨ (p = 17 ∧ ok 223) ∨ (p = 29 ∧ ok 283)) := by
  have h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨
      p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
    revert hp
    interval_cases p <;> decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert z <;> decide

lemma seed_cover {n : ℕ} (hn : 500 < n) :
    let R := (fun t : ℕ =>
      (Finset.Ico 4 (n-1)).filter fun (k : ℕ) =>
        ∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
          (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0)
    (R 31).Nonempty := by
  intro R
  let ok := fun (p k : ℕ) =>
      (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
        (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0
  by_contra h
  have bad (k : ℕ) (hk : 4 ≤ k) (hb : k ≤ 487) :
      ∃ p ∈ Nat.primesLE 31, ¬ok p k := by
    by_contra! h'
    exact h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk,by omega⟩,h'⟩⟩
  have table (p : ℕ) (hp : p ∈ Nat.primesLE 31) :=
    seed_table (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1 (n : ZMod p)
  obtain ⟨a,ha,h157⟩ := bad 157 (by decide) (by decide)
  have ea := (table a ha).1 h157
  subst a
  obtain ⟨b,hb,h487⟩ := bad 487 (by decide) (by decide)
  have eb := (table b hb).2.1 h487
  subst b
  obtain ⟨c,hc,h223⟩ := bad 223 (by decide) (by decide)
  rcases (table c hc).2.2.1 h223 with rfl | ⟨rfl, good⟩
  · obtain ⟨d,hd,h283⟩ := bad 283 (by decide) (by decide)
    rcases (table d hd).2.2.2.1 h283 with rfl | ⟨rfl, good⟩ | ⟨rfl, good⟩
    · obtain ⟨e,he,h127⟩ := bad 127 (by decide) (by decide)
      rcases (table e he).2.2.2.2 h127 with ⟨rfl, good⟩ | ⟨rfl, good⟩ | ⟨rfl, good⟩
      · exact h487 good
      · exact h223 good
      · exact h283 good
    · exact h487 good
    · exact h157 good
  · exact h157 good

/-- Lift a CRT representative into the allowed interval, even for tiny moduli. -/
lemma interval_lift {n P : ℕ} (hp : 0 < P) (h : P ≤ n-5) (x : ℕ) :
    ∃ k ∈ Finset.Ico 4 (n-1), k ≡ x [MOD P] := by
  have ht := Nat.mod_lt (x+4*(P-1)) hp
  refine ⟨4 + (x + 4*(P-1)) % P, Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  change (4 + (x + 4*(P-1)) % P) % P = x % P
  rw [Nat.add_mod_mod, show 4+(x+4*(P-1)) = x+4*P by omega,
    Nat.add_mul_mod_self_right]

/- Counting complete residue periods -/

/-- Each full block of length P contributes a different representative. -/
lemma interval_many {n P : ℕ} (hp : 0 < P) (x : ℕ) :
    ∃ T : Finset ℕ, T.card = (n-5)/P ∧
      ∀ k ∈ T, k ∈ Finset.Ico 4 (n-1) ∧ k ≡ x [MOD P] := by
  obtain ⟨a, ha, he⟩ := interval_lift (n := P+5) hp (by omega) x
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_Ico.mp ha
  let f : ℕ → ℕ := fun i => a + i*P
  have hf : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)
  refine ⟨(Finset.range ((n-5)/P)).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_range]
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  have h : (i+1)*P ≤ n-5 :=
    (Nat.mul_le_mul_right P (Finset.mem_range.mp hi)).trans (Nat.div_mul_le_self _ _)
  rw [Nat.add_mul, one_mul] at h
  constructor
  · unfold f
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · change (a+i*P)%P = x%P
    rw [Nat.add_mul_mod_self_right]
    exact he

lemma short_primorial {n y : ℕ} (hn : 500 < n) (hy : y = Nat.log 4 (n-5)) :
    primorial y ≤ n-5 := by
  rw [hy]
  exact (primorial_le_four_pow _).trans
    (Nat.pow_log_le_self 4 (by omega : n-5 ≠ 0))

/-- Chinese remaindering of an arbitrary tuple of allowed residues. -/
lemma combine_classes {y : ℕ}
    (v : ∀ i : ↥y.primesLE, ZMod i.val) :
    ∃ x : ℕ, ∀ i : ↥y.primesLE, (x : ZMod i.val) = v i := by
  let I := ↥y.primesLE
  have prime (i : I) : Nat.Prime i.val := Nat.prime_of_mem_primesLE i.property
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset
    (fun i : I => (v i).val) (fun i => i.val) Finset.univ
    (fun i _ => (prime i).ne_zero)
    (fun i _ j _ h => (Nat.coprime_primes (prime i) (prime j)).mpr
      (fun e => h (Subtype.ext e)))
  refine ⟨x, fun i => ?_⟩
  have : NeZero i.val := ⟨(prime i).ne_zero⟩
  rw [(ZMod.natCast_eq_natCast_iff x (v i).val i.val).mpr (hx i (Finset.mem_univ _))]
  exact ZMod.natCast_zmod_val _

lemma residue_blocks {y n : ℕ} (v : ∀ i : ↥y.primesLE, ZMod i.val) :
    ∃ T : Finset ℕ, T.card = (n-5)/primorial y ∧
      ∀ k ∈ T, k ∈ Finset.Ico 4 (n-1) ∧
        ∀ i : ↥y.primesLE, (k : ZMod i.val) = v i := by
  obtain ⟨x,hx⟩ := combine_classes v
  obtain ⟨T,he,ht⟩ := interval_many (n := n) (primorial_pos y) x
  refine ⟨T,he,fun k hk => ⟨(ht k hk).1, fun i => ?_⟩⟩
  have hd : i.val ∣ primorial y := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.dvd_prod_of_mem id i.property
  exact ((ZMod.natCast_eq_natCast_iff k x i.val).mpr
    ((ht k hk).2.of_dvd hd)).trans (hx i)

/-- The good local choices can be multiplied, since distinct residue
tuples give disjoint representatives in each complete block. -/
lemma sieve_blocks (n y : ℕ) :
    let R := (fun t : ℕ =>
      (Finset.Ico 4 (n-1)).filter fun (k : ℕ) =>
        ∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
          (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0)
    (∏ p ∈ y.primesLE, max 1 (p-4)) * ((n-5)/primorial y) ≤ (R y).card := by
  classical
  intro R
  let I := ↥y.primesLE
  have prime (i : I) : Nat.Prime i.val := Nat.prime_of_mem_primesLE i.property
  have : ∀ i : I, NeZero i.val := fun i => ⟨(prime i).ne_zero⟩
  let A := fun i : I => Finset.univ.filter fun k : ZMod i.val =>
    (2*k-3)*(2*k+3)*((n : ZMod i.val)*(n-k)-1)*(n*(n+k)-1) ≠ 0
  let X := ∀ i : I, ↥(A i)
  have hcard : (∏ p ∈ y.primesLE, max 1 (p-4)) ≤ Fintype.card X := by
    unfold X
    rw [← Finset.prod_coe_sort, Fintype.card_pi]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    rw [Fintype.card_coe]
    exact local_number (prime i) (n : ZMod i.val)
  have rep (v : X) :=
    residue_blocks (n := n) (y := y) (fun i => (v i).val)
  choose T he ht using rep
  have hd : (↑(Finset.univ : Finset X) : Set X).PairwiseDisjoint T := by
    intro u _ v _ hne
    apply Finset.disjoint_left.mpr
    intro k hu hv
    apply hne
    funext i
    exact Subtype.ext (((ht u k hu).2 i).symm.trans ((ht v k hv).2 i))
  have hsub : Finset.univ.biUnion T ⊆ R y := by
    intro k hk
    obtain ⟨v,_,hvk⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨hi,hv⟩ := ht v k hvk
    refine Finset.mem_filter.mpr ⟨hi,fun p hp => ?_⟩
    let i : I := ⟨p,hp⟩
    have heq : (k : ZMod p) = (v i).val := hv i
    rw [heq]
    exact (Finset.mem_filter.mp (v i).property).2
  apply le_trans _ (Finset.card_le_card hsub)
  rw [Finset.card_biUnion hd]
  simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hcard

/-- Unconditional count with a five-candidate fallback when the first
primorial block does not fit. -/
lemma initial_sieve {n : ℕ} (hn : 500 < n) :
    let y := max 31 (Nat.log 4 (n-5))
    let R := (fun t : ℕ =>
      (Finset.Ico 4 (n-1)).filter fun (k : ℕ) =>
        ∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
          (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0)
    max 1 ((∏ p ∈ y.primesLE, max 1 (p-4)) * ((n-5)/primorial y)) ≤ (R y).card := by
  intro y R
  refine max_le ?_ (sieve_blocks n y)
  by_cases h : primorial y ≤ n-5
  · have hp : 0 < ∏ p ∈ y.primesLE, max 1 (p-4) :=
      Finset.prod_pos (fun _ _ => by omega)
    exact (Nat.mul_pos hp (Nat.div_pos h (primorial_pos y))).trans_le (sieve_blocks n y)
  have hsmall : Nat.log 4 (n-5) ≤ 31 := by
    by_contra! hlarge
    exact h (short_primorial hn (max_eq_right hlarge.le))
  have hy : y = 31 := max_eq_left hsmall
  rw [hy]
  exact Finset.card_pos.mpr (seed_cover hn)

/- The small primes and the intermediate sieve -/

lemma rough_divisor {D m z : ℕ} (hr : ∀ p ∈ z.primesLE, (D : ZMod p) ≠ 0)
    (hm : 2 ≤ m) (hd : m ∣ D) : z < m.minFac := by
  by_contra! hb
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  exact hr m.minFac (Nat.mem_primesLE.mpr ⟨hb, hp⟩)
    ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (Nat.minFac_dvd _) hd))

lemma prime_at_cutoff {m X : ℕ} (hm : 2 ≤ m) (hX : m ≤ X)
    (hr : Nat.sqrt X < m.minFac) : m.Prime := by
  by_contra hc
  have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  rw [pow_two] at hs
  exact (not_le.mpr hr) (Nat.le_sqrt.mpr (hs.trans hX))

/-- At z = floor(sqrt(2n+3)), both short forms are forced to be prime.
The two long ones have no small prime factor at this scale. -/
lemma middle_inclusion {n : ℕ} (hn : 500 < n) :
    let R := (fun t : ℕ =>
      (Finset.Ico 4 (n-1)).filter fun (k : ℕ) =>
        ∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
          (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0)
    R (Nat.sqrt (2*n+3)) ⊆ ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      Nat.sqrt (2*n+3) < (n*(n-k)-1).minFac ∧ Nat.sqrt (2*n+3) < (n*(n+k)-1).minFac) := by
  intro R k hk
  obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk4,hkn⟩ := Finset.mem_Ico.mp hi
  have hk1 : k ∈ Finset.Ico 1 (n-1) := Finset.mem_Ico.mpr ⟨by omega,hkn⟩
  obtain ⟨hm,hmu,_⟩ := bounds hn hk1
  have hb := hm.trans hmu
  let D := (2*k-3)*(2*k+3)*(n*(n-k)-1)*(n*(n+k)-1)
  have hc : ∀ p ∈ (Nat.sqrt (2*n+3)).primesLE, (D : ZMod p) ≠ 0 := by
    intro p hp
    unfold D
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (show 3 ≤ 2*k by omega),
      Nat.cast_sub (show 1 ≤ n*(n-k) by omega),
      Nat.cast_sub (show 1 ≤ n*(n+k) by omega),
      Nat.cast_mul n (n-k), Nat.cast_sub (show k ≤ n by omega)]
    push_cast
    exact hr p hp
  refine Finset.mem_filter.mpr ⟨hk1, ?_, ?_, ?_, ?_⟩
  · have ha : 2 ≤ 2*k-3 := by omega
    apply prime_at_cutoff ha (show 2*k-3 ≤ 2*n+3 by omega)
    exact rough_divisor hc ha
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  · have ha : 2 ≤ 2*k+3 := by omega
    apply prime_at_cutoff ha (show 2*k+3 ≤ 2*n+3 by omega)
    exact rough_divisor hc ha
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  · exact rough_divisor hc hm (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  · exact rough_divisor hc hb (dvd_mul_left _ _)

lemma keep_positive {a b u v : ℕ} (ha : 0 < a) (hu : 0 < u)
    (h : a*u ≤ b*v) : 0 < v := by
  have hh := lt_of_lt_of_le (Nat.mul_pos ha hu) h
  by_contra! he
  have hz : v = 0 := by omega
  rw [hz, mul_zero] at hh
  omega

lemma no_new_primes {n z : ℕ} (hn : 500 < n) (hz : z < 37) :
    let R := (fun t : ℕ =>
      (Finset.Ico 4 (n-1)).filter fun (k : ℕ) =>
        ∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
          (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0)
    0 < (R z).card := by
  intro R
  obtain ⟨k,hk⟩ := seed_cover hn
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hk
  apply Finset.card_pos.mpr
  refine ⟨k, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
  intro p h
  apply hp
  obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp h
  refine Nat.mem_primesLE.mpr ⟨?_, hprime⟩
  by_contra! hb
  have hu : p ≤ 36 := by omega
  interval_cases p <;> revert hprime <;> decide

/-- The first estimate gives a lower bound for short prime pairs that
also survive the initial sifting of both long forms. -/
lemma middle_count (h1 : H1) {n : ℕ} (hn : 500 < n)
    (he : n ∉ ({641, 711, 979} : Finset ℕ)) (hz : 37 ≤ Nat.sqrt (2*n+3)) :
    let y := max 31 (Nat.log 4 (n-5))
    let z := Nat.sqrt (2*n+3)
    let M := ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      Nat.sqrt (2*n+3) < (n*(n-k)-1).minFac ∧ Nat.sqrt (2*n+3) < (n*(n+k)-1).minFac)
    (Nat.log 2 y)^4 * max 1 ((∏ p ∈ y.primesLE, max 1 (p-4)) * ((n-5)/primorial y)) ≤
      (Nat.log 2 z + 1)^4 * M.card := by
  intro y z M
  exact ((Nat.mul_le_mul_left _ (initial_sieve hn)).trans (h1 n hn he hz)).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (middle_inclusion hn)))

lemma middle_pos (h1 : H1) {n : ℕ} (hn : 500 < n)
    (he : n ∉ ({641, 711, 979} : Finset ℕ)) :
    0 < ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      Nat.sqrt (2*n+3) < (n*(n-k)-1).minFac ∧ Nat.sqrt (2*n+3) < (n*(n+k)-1).minFac).card := by
  by_cases hz : Nat.sqrt (2*n+3) < 37
  · exact (no_new_primes hn hz).trans_le (Finset.card_le_card (middle_inclusion hn))
  have hy : 0 < Nat.log 2 (max 31 (Nat.log 4 (n-5))) :=
    Nat.log_pos (by decide) (by omega)
  exact keep_positive (pow_pos hy 4) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    (middle_count h1 hn he (by omega))

lemma count_budget {S W L U : Finset ℕ} {c : ℕ}
    (hw : 0 < W.card) (hs : W.card ≤ c*S.card)
    (hl : L.Nonempty → 2*L.card < S.card)
    (hu : 2*U.card ≤ S.card) : L.card + U.card < S.card := by
  have hpos : 0 < S.card := by
    by_contra! he
    have hz : S.card = 0 := by omega
    rw [hz, mul_zero] at hs
    omega
  by_cases he : 0 < L.card
  · have := hl (Finset.card_pos.mp he)
    omega
  · omega

/- Composite survivors and reconstruction from the smaller factor -/

/-- Below twice the square of its least factor, a composite is a product
of two primes in the same interval [p,2p). -/
lemma balanced_factors {m : ℕ} (hm : 2 ≤ m) (h : m < 2*m.minFac^2)
    (hc : ¬ m.Prime) :
    Nat.Prime m.minFac ∧ ∃ q : ℕ, q.Prime ∧ m = m.minFac*q ∧
      m.minFac ≤ q ∧ q < 2*m.minFac := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd m
  have h2 : 2 ≤ q := by
    by_contra! hq'
    interval_cases q
    · simp at hq
      omega
    · rw [mul_one] at hq
      exact hc (Nat.prime_def_minFac.mpr ⟨hm, hq.symm⟩)
  have hd : m.minFac ≤ q.minFac := by
    exact (Nat.le_minFac'.mp (Or.inr (le_refl m.minFac))) _
      (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
      (dvd_trans (Nat.minFac_dvd q) ⟨m.minFac, hq.trans (mul_comm _ _)⟩)
  have hl : m.minFac ≤ q :=
    hd.trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd q))
  have hu : q < 2 * m.minFac := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le m.minFac)
    calc
      m.minFac*q = m := hq.symm
      _ < 2*m.minFac^2 := h
      _ = m.minFac*(2*m.minFac) := by ring
  refine ⟨hp, q, ?_, hq, hl, hu⟩
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  have ht := hp.two_le
  nlinarith

/-- The smaller prime alone recovers the other factor. -/
lemma recover_factor {n j p q : ℕ} (he : p*q + 1 = n*j)
    (hl : p ≤ q) (hd : q - p < n) :
    p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val = q := by
  have hmod : (p : ZMod n) * (q : ZMod n) + 1 = 0 := by
    have hcast := congrArg (fun z : ℕ => (z : ZMod n)) he
    simpa [ZMod.natCast_self] using hcast
  have hu : (p : ZMod n) * -(q : ZMod n) = 1 := by
    rw [mul_neg, eq_neg_of_add_eq_zero_left hmod, neg_neg]
  have hv := ZMod.mul_inv_of_unit (p : ZMod n) (IsUnit.of_mul_eq_one _ hu)
  have hinv : (p : ZMod n)⁻¹ = -(q : ZMod n) := by
    calc
      (p : ZMod n)⁻¹ = (p : ZMod n)⁻¹ * ((p : ZMod n) * -(q : ZMod n)) := by
        rw [hu, mul_one]
      _ = -(q : ZMod n) := by rw [← mul_assoc, mul_comm _ (p : ZMod n), hv, one_mul]
  rw [hinv, neg_neg, ← Nat.cast_sub hl, ZMod.val_natCast_of_lt hd]
  omega

lemma factor_window {n j p q : ℕ} (hn : 0 < n) (hj : j < 2*n)
    (he : p*q + 1 = n*j) (hl : p ≤ q) (hu : q < 2*p) :
    p < 2*n ∧ q - p < n := by
  have hb : p*q < n*(2*n) := by
    have := Nat.mul_lt_mul_of_pos_left hj hn
    omega
  constructor
  · by_contra! h
    have := Nat.mul_le_mul (show n ≤ p by omega) (show 2*n ≤ q by omega)
    omega
  · by_cases h : p ≤ n
    · omega
    by_contra! hq
    have := Nat.mul_le_mul (show n ≤ p by omega) (show 2*n ≤ q by omega)
    omega

/-- Any composite survivor n*j-1 can be charged to one prime index.
Both the cofactor and the progression index j are determined by that prime. -/
lemma charge {n j : ℕ} (hn : 0 < n) (hj : j < 2*n)
    (hm : 2 ≤ n*j-1) (ht : n*j-1 < 2*(n*j-1).minFac^2)
    (hc : ¬ Nat.Prime (n*j-1)) :
    let p := (n*j-1).minFac
    let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
    p < 2*n ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < 2*p ∧
      p*q+1 = n*j ∧ (p*q+1)/n = j := by
  let p := (n*j-1).minFac
  obtain ⟨hp,q,hq,he,hl,hu⟩ := balanced_factors hm ht hc
  have he' : p*q+1 = n*j := he.symm ▸ (Nat.sub_add_cancel (show 1 ≤ n*j by omega))
  obtain ⟨hpn,hd⟩ := factor_window hn hj he' hl hu
  have hr := recover_factor he' hl hd
  dsimp only
  rw [show (n*j-1).minFac + (-((n*j-1).minFac : ZMod n)⁻¹ -
    ((n*j-1).minFac : ZMod n)).val = q from hr]
  refine ⟨hpn,hp,hq,hl,hu,he',?_⟩
  change (p*q+1)/n = j
  rw [he', Nat.mul_div_cancel_left _ hn]

lemma one_third {n k : ℕ} (hn : 500 < n) (hk : k ∈ Finset.Ico 1 (n-1))
    (ht : n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2)
    (hc : ¬ Nat.Prime (n*(n-k)-1)) : 3*k < n := by
  have h2 := (bounds hn hk).1
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n*(n-k)-1) hc
  have h : n*(n+k)-1 < 2*(n*(n-k)-1) := by omega
  have hle := Nat.mul_le_mul_left n (show k ≤ n from by
    have := Finset.mem_Ico.mp hk
    omega)
  rw [Nat.mul_sub n n k, Nat.mul_add n n k] at h
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le n)
  rw [mul_left_comm n 3 k]
  omega

lemma half_bound {n m b : ℕ} (hb : n*n ≤ b) (h : b < 2*m^2) :
    n < 2*m := by
  by_contra! hc
  have := Nat.mul_self_le_mul_self hc
  nlinarith

/- Counting the two images -/

/-- Bound the total loss by two images. A prime index can account
for at most one candidate on its side since the maps recover k. -/
lemma two_charges {S L U : Finset ℕ} (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (f g : ℕ → ℕ)
    (hL : ∀ k ∈ S, ¬ P k → ∃ p ∈ L, f p = k)
    (hU : ∀ k ∈ S, ¬ Q k → ∃ p ∈ U, g p = k) :
    S.card ≤ L.card + U.card + (S.filter fun k => P k ∧ Q k).card := by
  let G := S.filter fun k => P k ∧ Q k
  have hsub : S ⊆ (L.image f ∪ U.image g) ∪ G := by
    intro k hk
    apply Finset.mem_union.mpr
    by_cases hp : P k
    · by_cases hq : Q k
      · exact Or.inr (Finset.mem_filter.mpr ⟨hk,hp,hq⟩)
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr (hU k hk hq)))
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr (hL k hk hp)))
  calc
    S.card ≤ ((L.image f ∪ U.image g) ∪ G).card := Finset.card_le_card hsub
    _ ≤ (L.image f ∪ U.image g).card + G.card := Finset.card_union_le _ _
    _ ≤ L.card + U.card + G.card :=
      Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _

lemma lower_image {n : ℕ} (hn : 500 < n) :
    ∀ k ∈ ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2),
    ¬ Nat.Prime (n*(n-k)-1) →
    ∃ p : ℕ, p ∈ ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := n - (p*q+1)/n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ 3*k < n ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n+k)-1).minFac) ∧
    (fun p : ℕ =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      n - (p*q+1)/n) p = k := by
  intro k h hc
  obtain ⟨hk,ha,hb,hl,hu⟩ := Finset.mem_filter.mp h
  obtain ⟨hk1,hk2⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hm,hmu,hn2⟩ := bounds hn hk
  let p := (n*(n-k)-1).minFac
  let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
  obtain ⟨hr,hp,hq,_,hw,he,hd⟩ :=
    charge (by omega : 0 < n) (by omega : n-k < 2*n) hm (hmu.trans_lt hl) hc
  have hrec : n - (p*q+1)/n = k := by
    rw [hd]
    omega
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, ?_⟩, hrec⟩
  change p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ _
  refine ⟨hp,hq,hw,⟨n-k, he⟩,?_⟩
  rw [hrec]
  exact ⟨hk1, one_third hn hk hl hc, ha, hb, half_bound hn2 hu⟩

lemma upper_image {n : ℕ} (hn : 500 < n) :
    ∀ k ∈ ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2),
    ¬ Nat.Prime (n*(n+k)-1) →
    ∃ p : ℕ, p ∈ ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := (p*q+1)/n - n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ k < n-1 ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n-k)-1).minFac) ∧
    (fun p : ℕ =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      (p*q+1)/n - n) p = k := by
  intro k h hc
  obtain ⟨hk,ha,hb,hl,hu⟩ := Finset.mem_filter.mp h
  obtain ⟨hk1,hk2⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hm,hmu,hn2⟩ := bounds hn hk
  let p := (n*(n+k)-1).minFac
  let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
  obtain ⟨hr,hp,hq,_,hw,he,hd⟩ :=
    charge (by omega : 0 < n) (by omega : n+k < 2*n) (hm.trans hmu) hu hc
  have hrec : (p*q+1)/n - n = k := by
    rw [hd]
    omega
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, ?_⟩, hrec⟩
  change p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ _
  refine ⟨hp,hq,hw,⟨n+k, he⟩,?_⟩
  rw [hrec]
  exact ⟨hk1, hk2, ha, hb, half_bound hn2 hl⟩

lemma sieve_step {n : ℕ} (hn : 500 < n) :
    let S := ((Finset.Ico 1 (n-1)).filter fun k =>
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧
      n*(n+k)-1 < 2*(n*(n-k)-1).minFac^2 ∧
      n*(n+k)-1 < 2*(n*(n+k)-1).minFac^2)
    let L := ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := n - (p*q+1)/n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ 3*k < n ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n+k)-1).minFac)
    let U := ((Finset.range (2*n)).filter fun (p : ℕ) =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      let k := (p*q+1)/n - n
      p.Prime ∧ q.Prime ∧ q < 2*p ∧ n ∣ p*q+1 ∧ 0 < k ∧ k < n-1 ∧
      Nat.Prime (2*k-3) ∧ Nat.Prime (2*k+3) ∧ n < 2*(n*(n-k)-1).minFac)
    L.card + U.card < S.card →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  intro S L U h
  have hc := two_charges (S := S) (L := L) (U := U)
    (fun k => Nat.Prime (n*(n-k)-1)) (fun k => Nat.Prime (n*(n+k)-1))
    (fun p : ℕ =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      n - (p*q+1)/n)
    (fun p : ℕ =>
      let q := p + (-(p : ZMod n)⁻¹ - (p : ZMod n)).val
      (p*q+1)/n - n)
    (lower_image hn) (upper_image hn)
  have hpos : 0 < (S.filter fun k =>
      Nat.Prime (n*(n-k)-1) ∧ Nat.Prime (n*(n+k)-1)).card := by omega
  obtain ⟨k, hk'⟩ := Finset.card_pos.mp hpos
  obtain ⟨hk, hL, hU⟩ := Finset.mem_filter.mp hk'
  obtain ⟨hw, ha, hb, _, _⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk1,hk2⟩ := Finset.mem_Ico.mp hw
  exact ⟨k, hk1, by omega, ha, hb, hL, hU⟩

/- Direct witnesses outside the two estimates -/

set_option maxHeartbeats 11200000 in
lemma direct_lower {n : ℕ} (he : n ∈ ({507, 519, 573, 861, 879, 1809, 2129, 2391} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨175, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨113, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨533, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1427, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1427, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨563, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num

set_option maxHeartbeats 2800000 in
lemma direct_upper {n : ℕ} (he : n ∈ ({1329, 2241} : Finset ℕ)) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · refine ⟨13, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num

/- Combining the bounds -/

lemma strong (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ n : ℕ, 500 < n → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  intro n hn he
  have hex : n ∉ ({641, 711, 979} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    tauto
  by_cases hl : n ∈ ({507, 519, 573, 861, 879, 1809, 2129, 2391} : Finset ℕ)
  · exact direct_lower hl
  by_cases hu : n ∈ ({1329, 2241} : Finset ℕ)
  · exact direct_upper hu
  exact sieve_step hn
    (count_budget (middle_pos h1 hn hex) (h2 n hn hex)
      (h3 n hn hex hl) (h4 n hn hex hu))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a187808_R2.H2 := by
  intro h1 h2 h3 h4
  have h := strong h1 h2 h3 h4
  exact ⟨weak_from_strong h, h⟩

end OMA.R_oeis_a187808_R2_H2_R2
