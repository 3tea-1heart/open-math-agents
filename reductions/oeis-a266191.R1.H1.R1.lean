import OMAReductions.R_oeis_a266191_R1

-- Reduction oeis-a266191.R1.H1.R1 of step oeis-a266191.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a266191_R1_H1_R1

open OMA.S_oeis_a266191
open Classical

/- Strip powers of two from each consecutive product and call the result P.
When P and an odd multiplier u agree modulo 4, u * P ends in 01.
Extend that block one byte at a time.

Each index that passes the current test passes at least 34 of the 256
tests obtained by varying the next byte of the multiplier. The second
estimate compares their combined count with that for u. Since 340 = 34 * 10,
the resulting bound loses a factor of 10 per byte. The first estimate makes
the final number of compatible pairs unbounded even after these losses. -/

/-- In each odd residue class, count the small products in the first
16^d pairs. The proposed estimate makes this count divided by 10^d
unbounded. -/
def H1 : Prop :=
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  ∀ r : ℕ, r = 1 ∨ r = 3 → ∀ K : ℕ, ∃ d : ℕ,
    K * 10^d < ((Finset.range (16^d)).filter
      (fun i => P i < 256^d ∧ P i % 4 = r)).card

/-- At one modulus, bound the aggregate count over all next-byte choices
by a multiple of the count at u. The constant C may depend on u.
The factor 8^(d-j) falls to one when j reaches d. -/
def H2 : Prop :=
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ C : ℕ, ∀ d j : ℕ, 4 * 256^j < u * 256^d →
    let S := (Finset.range (16^d)).filter
      (fun i => P i < 256^d ∧ P i % 4 = u % 4)
    let q := 4 * 256^j
    let f := fun v : ℕ => (S.filter
      (fun i => IsFibbinary (v * P i % (q*256)))).card
    (∑ t ∈ Finset.range 256, f (u+q*t)) ≤ 340 * f u + C * 8^(d-j)

/- Why allow C to depend on u? Taking u = 4 * 256^d - 1 makes
u * P modulo 4 * 256^d equal to 4 * 256^d - P for every P in the set.
For positive P below 256^d the top two bits of this residue are both one.
A universal C would then bound the initial count by C * 10^d for residue
three at every d, by the estimate proved below. -/

lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i, (x.testBit i && x.testBit (i+1)) = false := by
  constructor
  · intro hf i
    have h := congrArg (fun v : ℕ => v.testBit i) hf
    change (x &&& (x >>> 1)).testBit i = (0 : ℕ).testBit i at h
    rwa [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, Nat.add_comm 1 i]
    exact h i

lemma fib_join {x y r : ℕ} (hx : IsFibbinary x) (hy : IsFibbinary y)
    (hg : 2*x < 2^r) : IsFibbinary (x + 2^r*y) := by
  have hlt : x < 2 ^ r := by omega
  have low (i : ℕ) (hi : i < r) : (x + 2^r*y).testBit i = x.testBit i := by
    have h := Nat.testBit_mod_two_pow (x + 2^r*y) r i
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at h
    simpa only [hi, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : (x + 2^r*y).testBit (i+r) = y.testBit i := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt, zero_add]
  apply (fib_bits _).mpr
  intro i
  rcases lt_trichotomy (i+1) r with h | h | h
  · rw [low _ (by omega), low _ h]
    exact (fib_bits _).mp hx i
  · rw [← h, pow_succ] at hg
    rw [low _ (by omega), Nat.testBit_lt_two_pow (show x < 2^i by omega)]
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show r ≤ i by omega)
    rw [high, show j+r+1 = j+1+r by omega, high]
    exact (fib_bits _).mp hy j

/-- Odd multiplication permutes the possible next bytes, even with a carry. -/
lemma permute_byte {p : ℕ} (ho : Odd p) (c y : ℕ) (hy : y < 256) :
    ∃ t ∈ Finset.range 256, (c+t*p)%256 = y := by
  let f : Fin 256 → Fin 256 := fun t =>
    ⟨(c+t.val*p)%256, Nat.mod_lt _ (by decide)⟩
  have hi : Function.Injective f := by
    intro t t' h
    have he : c+t.val*p ≡ c+t'.val*p [MOD 256] := congrArg Fin.val h
    have hc : Nat.Coprime 256 p :=
      show Nat.Coprime (2^8) p from (Nat.coprime_two_left.mpr ho).pow_left 8
    have eq := Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_left_cancel' c he)
    exact Fin.ext (eq.eq_of_lt_of_lt t.isLt t'.isLt)
  obtain ⟨t,ht⟩ := (Finite.surjective_of_injective hi) ⟨y,hy⟩
  exact ⟨t.val, Finset.mem_range.mpr t.isLt, congrArg Fin.val ht⟩

lemma split_byte (u p q t : ℕ) (hq : 0 < q) :
    (u+q*t)*p % (q*256) =
      (u*p)%q + q*((u*p/q+t*p)%256) := by
  let a := u*p % q
  let b := u*p / q + t*p
  have ha : a < q := Nat.mod_lt _ hq
  have h : (u+q*t)*p = a + q*(b%256) + (q*256)*(b/256) := by
    calc
      _ = u*p + q*(t*p) := by ring
      _ = a + q*(u*p/q) + q*(t*p) := by rw [show a+q*(u*p/q) = u*p from Nat.mod_add_div _ _]
      _ = a+q*b := by unfold b; ring
      _ = a+q*(b%256+256*(b/256)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hl : a + q*(b%256) < q*256 := by
    have h' := Nat.mul_le_mul_left q (show b%256 ≤ 255 by omega)
    omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]

/-- The 34 valid seven-bit words give 34 choices for the upper seven bits
of a new byte whose lowest bit is zero. That zero separates the blocks. -/
lemma byte_count :
    ((Finset.range 128).filter (fun y : ℕ => (y &&& (y >>> 1)) = 0)).card = 34 := by
  decide +kernel

lemma lift_count {u p r : ℕ} (ho : Odd p) (hf : IsFibbinary (u*p % 2^r)) :
    34 ≤ ((Finset.range 256).filter (fun t =>
      IsFibbinary ((u+2^r*t)*p % (2^r*256)))).card := by
  let Y := (Finset.range 128).filter (fun y : ℕ => (y &&& (y >>> 1)) = 0)
  let T := (Finset.range 256).filter (fun t =>
    IsFibbinary ((u+2^r*t)*p % (2^r*256)))
  let f := fun t : ℕ => (u*p/2^r + t*p)%256
  have incl : Y.image (2*·) ⊆ T.image f := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hy,hfb⟩ := Finset.mem_filter.mp hy
    have hy' := Finset.mem_range.mp hy
    obtain ⟨t,ht,he⟩ := permute_byte ho (u*p/2^r) (2*y) (by omega)
    apply Finset.mem_image.mpr
    refine ⟨t,Finset.mem_filter.mpr ⟨ht,?_⟩,he⟩
    rw [split_byte _ _ _ _ (by positivity), he, ← mul_assoc, ← pow_succ]
    apply fib_join hf hfb
    rw [pow_succ]
    have := Nat.mod_lt (u*p) (show 0 < 2^r by positivity)
    omega
  calc
    34 = Y.card := byte_count.symm
    _ = (Y.image (2*·)).card := (Finset.card_image_of_injective _ (by
      intro a b h
      dsimp at h
      omega)).symm
    _ ≤ _ := (Finset.card_le_card incl).trans Finset.card_image_le

/-- Count pairs of indices and multiplier choices in both orders. -/
lemma lift_sum (S : Finset ℕ) (P : ℕ → ℕ) (ho : ∀ i ∈ S, Odd (P i)) (u j : ℕ) :
    let q := 4*256^j
    34 * (S.filter (fun i => IsFibbinary (u*P i % q))).card ≤
      ∑ t ∈ Finset.range 256,
        (S.filter (fun i => IsFibbinary ((u+q*t)*P i % (q*256)))).card := by
  let q := 4*256^j
  have hq : q = 2^(2+8*j) := by
    rw [pow_add,pow_mul]
    rfl
  dsimp only
  simp_rw [Finset.card_filter]
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : IsFibbinary (u*P i % (4*256^j))
  · rw [if_pos h, mul_one]
    change IsFibbinary (u*P i % q) at h
    rw [hq] at h
    have hl := lift_count (ho i hi) h
    rw [← hq, Finset.card_filter] at hl
    exact hl
  · simp only [if_neg h, mul_zero, Nat.zero_le]

/-- Adding a decreasing allowance turns the estimates with an additive
error into purely multiplicative inequalities. -/
lemma mass_bound {C d : ℕ} {f : ℕ → ℕ}
    (h : ∀ j, 34 * f j ≤ 340 * f (j+1) + C * 8^(d-j)) (m : ℕ) (hm : d ≤ m) :
    f 0 + C ≤ 10^m * (f m + C) := by
  let g (j : ℕ) := f j + C*8^(d-j)
  have step (j : ℕ) : g j ≤ 10 * g (j+1) := by
    have hpow : C * 8^(d-j) ≤ 8 * (C * 8^(d-(j+1))) := by
      rw [mul_left_comm 8, ← pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    unfold g
    have := h j
    omega
  have bound (j : ℕ) : g 0 ≤ 10^j * g j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc]
      exact ih.trans (Nat.mul_le_mul_left _ (step j))
  have h₀ : f 0 + C ≤ g 0 := by
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
  have he : g m = f m + C := by simp [g, Nat.sub_eq_zero_of_le hm]
  rw [← he]
  exact h₀.trans (bound m)

lemma iterate_lifts (S : Finset ℕ) (P : ℕ → ℕ) (u C B d : ℕ)
    (hu : 0 < u) (ho : ∀ i ∈ S, Odd (P i)) (hb : ∀ i ∈ S, P i < B)
    (h : ∀ j : ℕ, 4 * 256^j < u * B →
      let q := 4 * 256^j
      let f := fun v : ℕ => (S.filter
        (fun i => IsFibbinary (v * P i % (q*256)))).card
      (∑ t ∈ Finset.range 256, f (u+q*t)) ≤ 340 * f u + C * 8^(d-j)) (m : ℕ) (hm : d ≤ m) :
    (S.filter (fun i => IsFibbinary (u*P i % (4*256^0)))).card + C ≤
    10^m * ((S.filter (fun i => IsFibbinary (u*P i % (4*256^m)))).card + C) := by
  let g := fun j : ℕ => (S.filter (fun i => IsFibbinary (u*P i % (4*256^j)))).card
  refine mass_bound (f := g) (d := d) ?_ m hm
  intro j
  by_cases hj : 4 * 256^j < u * B
  · unfold g
    rw [pow_succ, ← mul_assoc 4]
    exact (lift_sum S P ho u j).trans (h j hj)
  have he : g j ≤ g (j+1) := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hi
    have hl : u*P i < 4*256^j :=
      (Nat.mul_lt_mul_of_pos_left (hb i hi) hu).trans_le (le_of_not_gt hj)
    have hl' : u*P i < 4*256^(j+1) := by rw [pow_succ, ← mul_assoc]; omega
    rw [Nat.mod_eq_of_lt hl] at hf
    exact Finset.mem_filter.mpr ⟨hi, by rwa [Nat.mod_eq_of_lt hl']⟩
  omega

lemma fib_double (x : ℕ) : IsFibbinary (2*x) ↔ IsFibbinary x := by
  have h : (2*x) &&& ((2*x) >>> 1) = 2 * (x &&& (x >>> 1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_shiftRight, Nat.testBit_succ, Nat.add_succ,
        Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.testBit_and, Nat.testBit_shiftRight]
  unfold IsFibbinary
  rw [h]
  simp

lemma fib_scale (x r : ℕ) : IsFibbinary (x * 2 ^ r) ↔ IsFibbinary x := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← mul_assoc, mul_comm _ 2, fib_double, ih]

lemma start_bits {u p : ℕ} (hu : Odd u) (h : p % 4 = u % 4) :
    IsFibbinary (u*p % (4 * 256^0)) := by
  have hu' := Nat.odd_iff.mp hu
  have e : u*p % 4 = 1 := by
    rw [Nat.mul_mod, h]
    rcases (show u%4 = 1 ∨ u%4 = 3 by omega) with h' | h' <;> rw [h']
  rw [pow_zero, mul_one, e]
  unfold IsFibbinary
  decide

lemma full_bits {u d p L : ℕ} (hu : u < 256^L) (hp : p < 256^d) :
    u*p % (4*256^(d+L)) = u*p := by
  apply Nat.mod_eq_of_lt
  have h : u*p < 256^(d+L) := by
    rw [pow_add, mul_comm u]
    exact (Nat.mul_le_mul_right _ hp.le).trans_lt (Nat.mul_lt_mul_of_pos_left hu (by positivity))
  exact h.trans_le (Nat.le_mul_of_pos_left _ (by decide))

lemma restore_twos (x u : ℕ) (h : IsFibbinary (u * x.divMaxPow 2)) :
    IsFibbinary (u * x) := by
  have he := (fib_scale _ (padicValNat 2 x)).mpr h
  rwa [mul_assoc, mul_comm (x.divMaxPow 2), Nat.pow_padicValNat_mul_divMaxPow] at he

/-- After d plus the number of bytes of u, the modulus exceeds every
product in the selected set. Each remaining index gives a full match. -/
lemma many (hg : H1) (hs : H2) {u : ℕ} (hu : Odd u) (K : ℕ) :
    ∃ N : ℕ, K < ((Finset.range N).filter (fun i =>
      IsFibbinary (u * (a (i+2) * a (i+3))))).card := by
  let P := fun i : ℕ => (a (i+2) * a (i+3)).divMaxPow 2
  have hu' := Nat.odd_iff.mp hu
  obtain ⟨C, hC⟩ := hs u hu
  let L := Nat.log 256 u + 1
  have hL : u < 256^L := Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨d,hd⟩ := hg (u%4) (by omega) ((K+C)*10^L)
  let S := (Finset.range (16^d)).filter
    (fun i => P i < 256^d ∧ P i % 4 = u % 4)
  have hr (i : ℕ) (hi : i ∈ S) : P i % 4 = u % 4 := (Finset.mem_filter.mp hi).2.2
  have ho (i : ℕ) (hi : i ∈ S) : Odd (P i) := Nat.odd_iff.mpr (by have := hr i hi; omega)
  have hp (i : ℕ) (hi : i ∈ S) : P i < 256^d := (Finset.mem_filter.mp hi).2.1
  have hbound := iterate_lifts S P u C (256^d) d (by omega) ho hp (hC d) (d+L) (by omega)
  rw [Finset.filter_true_of_mem (fun i hi => start_bits hu (hr i hi))] at hbound
  let T := S.filter (fun i => IsFibbinary (u * P i % (4*256^(d+L))))
  have ht : K < T.card := by
    by_contra! hle
    have e : S.card + C ≤ (K+C)*10^L*10^d := by
      refine hbound.trans ?_
      change 10^(d+L)*(T.card+C) ≤ _
      rw [pow_add, mul_comm (10^d), mul_comm _ (T.card+C), ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    exact hd.not_ge ((Nat.le_add_right _ C).trans e)
  refine ⟨16^d, ht.trans_le (Finset.card_le_card ?_)⟩
  intro i hi
  obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hi
  obtain ⟨hi,hp,_⟩ := Finset.mem_filter.mp hi
  rw [full_bits hL hp] at hf
  exact Finset.mem_filter.mpr ⟨hi, restore_twos _ _ hf⟩

lemma last_append (L : List ℕ) (x : ℕ) :
    (L ++ [x]).getLastD 0 = x ∧ (L ++ [x]).dropLast = L := by
  constructor
  · cases L <;> simp [List.getLastD]
  · simp

lemma stable {n m : ℕ} (hle : n ≤ m) : terms n <+: terms m := by
  induction m, hle using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [terms]
    exact ih.trans (List.prefix_append _ _)

lemma len (n : ℕ) : (terms n).length = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma at_index {n i : ℕ} (hi : i < (terms n).length) :
    a (i+1) = (terms n)[i] := by
  simp only [a, Nat.add_sub_cancel]
  have hi' : i < (terms i).length := by rw [len]; omega
  rw [List.getD_eq_getElem _ _ hi']
  rcases le_total n i with h | h
  · exact ((stable h).getElem hi).symm
  · exact (stable h).getElem hi'

lemma occurs {x n : ℕ} (h : x ∈ terms n) : ∃ i : ℕ, 1 ≤ i ∧ a i = x := by
  obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp h
  exact ⟨i+1, by omega, (at_index hi).trans hx⟩

lemma a_next (n : ℕ) : a (n+4) = next (terms n) := by
  have hi : n+3 < (terms (n+1)).length := by rw [len]; omega
  have h := at_index hi
  refine h.trans ?_
  simp [terms, len]

lemma tail_values (n : ℕ) :
    (terms n).getLastD 0 = a (n+3) ∧ (terms n).dropLast.getLastD 0 = a (n+2) := by
  induction n with
  | zero =>
    have h2 : a 2 = 2 := at_index (n := 0) (i := 1) (by decide +kernel)
    have h3 : a 3 = 3 := at_index (n := 0) (i := 2) (by decide +kernel)
    rw [h2,h3]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [terms, (last_append _ _).1, (last_append _ _).2, ih.1]
    exact ⟨(a_next n).symm, rfl⟩

lemma mem_index {i n : ℕ} (h : i < n+3) : a (i+1) ∈ terms n := by
  have hi : i < (terms n).length := by rwa [len]
  rw [at_index hi]
  exact List.getElem_mem hi

lemma winner {i k : ℕ} (hk : 0 < k) (hm : k ∉ terms i)
    (hf : IsFibbinary (k * (a (i+2) * a (i+3)))) :
    a (i+4) ∉ terms i ∧ a (i+4) ≤ k := by
  let S := {v : ℕ | 0 < v ∧ v ∉ terms i ∧
    IsFibbinary (v * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}
  have hv : k ∈ S := by
    refine ⟨hk,hm,?_⟩
    rwa [(tail_values i).1, (tail_values i).2, mul_assoc, mul_comm (a (i+3))]
  rw [a_next]
  exact ⟨(Nat.sInf_mem (show S.Nonempty from ⟨k,hv⟩)).2.1, Nat.sInf_le hv⟩

/-- While k is absent, the greedy rule chooses a distinct smaller value
at each compatible index. More than k such indices force k to occur. -/
lemma force_hit {N k : ℕ} (hk : 0 < k)
    (h : k < ((Finset.range N).filter (fun i =>
      IsFibbinary (k * (a (i+2) * a (i+3))))).card) : k ∈ terms N := by
  by_contra hmiss
  let S := (Finset.range N).filter (fun i =>
    IsFibbinary (k * (a (i+2) * a (i+3))))
  have small (i : ℕ) (hi : i ∈ S) : a (i+4) ∉ terms i ∧ a (i+4) < k := by
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hi
    have ht := Finset.mem_range.mp hi
    obtain ⟨h₁,h₂⟩ := winner hk (fun hm => hmiss ((stable ht.le).subset hm)) hf
    exact ⟨h₁, lt_of_le_of_ne h₂ (fun e => hmiss (e ▸ mem_index (i := i+3) (by omega)))⟩
  have hb : S.card ≤ (Finset.range k).card := by
    apply Finset.card_le_card_of_injOn (fun i => a (i+4))
    · intro i hi
      exact Finset.mem_range.mpr (small i hi).2
    · intro i hi j hj he
      change a (i+4) = a (j+4) at he
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact (small j hj).1 (he ▸ mem_index (i := i+3) (by omega))
      · exact (small i hi).1 (he.symm ▸ mem_index (i := j+3) (by omega))
  rw [Finset.card_range] at hb
  exact h.not_ge hb

lemma every_positive (hg : H1) (hs : H2) (k : ℕ) (hk : 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  obtain ⟨r,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  obtain ⟨N,hN⟩ := many hg hs hu k
  apply occurs (n := N)
  apply force_hit hk
  refine hN.trans_le (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  rw [he, mul_assoc, mul_comm (2^r), fib_scale]
  exact hf

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1.H1 := by
  intro hg hs k hk _
  exact every_positive hg hs k hk

end OMA.R_oeis_a266191_R1_H1_R1
