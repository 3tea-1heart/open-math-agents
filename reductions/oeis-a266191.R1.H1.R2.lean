import OMAReductions.R_oeis_a266191_R1
import Mathlib

/-!
# A266191. Two recurrent seeds and propagation over distance at most eight

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Source: https://oeis.org/A266191 . This is a reduction of R1.H1
(@JensFred, #138224). Both hypotheses remain open. They are also necessary.

Join odd x and y of the same residue modulo four if some positive t
makes both xt and yt fibbinary and their distance is at most eight.
Each residue class is connected and eight is the least possible radius.
In fact for odd m the pair m, m+4 has a common multiplier except
precisely at m = 9, 11. The two missing links are bypassed by
5 to 13 and 7 to 15.

The carry argument of @IvanTrendafilov and @drdedge for A269363
(#324556, #373742) gives a direct common multiplier when m > 200
and m+4 is not 5 mod 6. To handle the exceptional case m=6k+1 we
delete 2k+1 from the carry interval and redirect 2k-1 to k+1.
The inverse digit operation appends 010 and 001. An explicit table
handles small m. Adapted portions are under the upstream Apache 2.0
license. All PR numbers refer to lefttosolve2/open-math-agents.
-/

namespace OMA.R_oeis_a266191_R1_H1_R2
open OMA.S_oeis_a266191
open Classical

/-- One odd part per class has all its positive even levels present. -/
def H1 : Prop :=
  ∀ r : ℕ, r = 1 ∨ r = 3 → ∃ x : ℕ, x%4 = r ∧
    ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2^(e+1)*x

/-- Across a short common-multiplier edge, full even levels on one ray
force arbitrarily late compatible stages for the other. The last pair
is the actual pair from the sequence. No winner at those stages is
specified. -/
def H2 : Prop :=
  ∀ x y : ℕ, Odd x → Odd y → x ≠ y → x%4 = y%4 → x ≤ y+8 → y ≤ x+8 →
    (∃ t : ℕ, 0 < t ∧ IsFibbinary (x*t) ∧ IsFibbinary (y*t)) →
    (∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2^(e+1)*x) →
    ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧ IsFibbinary (y * (a (m+2) * a (m+3)))

-- Bit criteria, list and force-hit helpers adapted from @MonMothma1ABY (#392646).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/158a3a9c2451f65f8ef15490a5022bb83ce1958d/reductions/oeis-a266191.R1.H1.R1.lean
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

-- Modified carry permutation, extending the argument of PR #373742.
private lemma mulFour {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4*a) :=
  (fib_scale a 2).mpr ha |> fun h => by rwa [show a*2^2 = 4*a by ring] at h

private lemma mulFourAdd {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4*a+1) := by
  rw [add_comm]
  exact fib_join (r := 2) (x := 1) (by unfold IsFibbinary;decide) ha (by decide)

private def P (n m : ℕ) (c : ℤ) : Prop :=
  ∃ a b : ℕ, IsFibbinary a ∧ IsFibbinary b ∧ (n : ℤ)*a+c=(m : ℤ)*b

variable {n m : ℕ} {c : ℤ}

private lemma twice (h : P n m c) : P n m (2*c) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨2*a,2*b,(fib_double _).mpr ha,(fib_double _).mpr hb,?_⟩
  push_cast
  linear_combination 2*e

private lemma leftOne (h : P n m c) : P n m (4*c-n) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨4*a+1,4*b,mulFourAdd ha,mulFour hb,?_⟩
  push_cast
  linear_combination 4*e

private lemma rightOne (h : P n m c) : P n m (4*c+m) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨4*a,4*b+1,mulFour ha,mulFourAdd hb,?_⟩
  push_cast
  linear_combination 4*e

private lemma bothOne (eq : n=m+4) (h : P n m (c+1)) : P n m (4*c) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨4*a+1,4*b+1,mulFourAdd ha,mulFourAdd hb,?_⟩
  subst n
  push_cast at e ⊢
  linear_combination 4*e

private def turn (n m : ℕ) (z : ℤ) : ℤ :=
  if 3*z+8 = n then ((n:ℤ)+1)/6
  else if z % 2 = 0 then z/2
  else if (z-m) % 4 = 0 then (z-m)/4 else (z+n)/4

private def Inside (n m : ℕ) (z : ℤ) : Prop := -(m : ℤ) ≤ 3*z ∧ 3*z ≤ n ∧ 3*z+2 ≠ n

private lemma turn_back (eq : n=m+4) (odd : m%2=1)
    (h : P n m (turn n m c)) : P n m c := by
  unfold turn at h
  split_ifs at h
  · obtain ⟨a,b,ha,hb,e⟩ := h
    refine ⟨2*(4*a+1),4*(2*b)+1,(fib_double _).mpr (mulFourAdd ha),
      mulFourAdd ((fib_double _).mpr hb),?_⟩
    have he : 2*(n:ℤ) + c = 8*(((n:ℤ)+1)/6) + m := by omega
    push_cast
    linear_combination 8*e + he
  · have := twice h
    rwa [show 2*(c/2)=c by omega] at this
  · have := rightOne h
    rwa [show 4*((c-m)/4)+m=c by omega] at this
  · have := leftOne h
    rwa [show 4*((c+n)/4)-n=c by omega] at this

private lemma turn_in (eq : n=m+4) (odd : m%2=1)
    (hi : Inside n m c) : Inside n m (turn n m c) := by
  unfold turn Inside at *
  split_ifs <;> omega

private lemma turn_inj (eq : n=m+4) (odd : m%2=1)
    {x y : ℤ} (hx : Inside n m x) (hy : Inside n m y)
    (h : turn n m x = turn n m y) : x = y := by
  unfold Inside at hx hy
  unfold turn at h
  split_ifs at h <;> omega

/-- Failure is invariant under the carry map. Injectivity makes its
restriction to the finite set of failures onto. -/
private lemma turn_fwd (eq : n=m+4) (odd : m%2=1)
    (hi : Inside n m c) (hp : P n m c) : P n m (turn n m c) := by
  let bad := {z : ℤ | Inside n m z ∧ ¬ P n m z}
  have finite : bad.Finite := by
    refine (Set.finite_Icc (-(m : ℤ)) (n : ℤ)).subset ?_
    intro z hz
    have h : Inside n m z := hz.1
    unfold Inside at h
    exact ⟨by omega,by omega⟩
  have maps : Set.MapsTo (turn n m) bad bad := fun _ hz =>
    ⟨turn_in eq odd hz.1,fun h => hz.2 (turn_back eq odd h)⟩
  have inj : Set.InjOn (turn n m) bad :=
    fun _ hx _ hy h => turn_inj eq odd hx.1 hy.1 h
  have onto := ((finite.injOn_iff_bijOn_of_mapsTo maps).mp inj).surjOn
  by_contra badc
  obtain ⟨z,hz,h⟩ := onto (show turn n m c ∈ bad from ⟨turn_in eq odd hi,badc⟩)
  exact hz.2 ((turn_inj eq odd hz.1 hi h).symm ▸ hp)

private lemma decrement (eq : n=m+4) (odd : m%2=1)
    (lo : -(m : ℤ) ≤ 12*c) (hi : 12*c ≤ n) (h : P n m (c+1)) : P n m c := by
  have h₂ := turn_fwd eq odd (by unfold Inside; omega) (bothOne eq h)
  rw [show turn n m (4*c)=2*c by unfold turn; split_ifs <;> omega] at h₂
  have h₁ := turn_fwd eq odd (by unfold Inside; omega) h₂
  rwa [show turn n m (2*c)=c by unfold turn; split_ifs <;> omega] at h₁

private lemma retreat (eq : n=m+4) (odd : m%2=1)
    (h : P n m c) (hi : 12*c ≤ n) (k : ℕ) (lo : -(m : ℤ) ≤ 12*(c-k)) :
    P n m (c-k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply decrement eq odd lo (by omega)
    rw [show c-(k.succ : ℤ)+1=c-(k : ℤ) by omega]
    exact ih (by omega)

private lemma carry_one (eq : n=m+4) (hm : 200 < m) (odd : m%2=1) :
    P n m 1 := by
  have h₀ : P n m 0 := by
    have z : IsFibbinary 0 := by unfold IsFibbinary; decide
    exact ⟨0,0,z,z,by simp⟩
  have h := retreat eq odd h₀ (by omega) (m/16) (by omega)
  have t := rightOne (twice (twice h))
  rw [show 4*(2*(2*(0-((m/16:ℕ):ℤ))))+(m:ℤ)=((m%16:ℕ):ℤ) by omega] at t
  have ht := retreat eq odd t (by omega) (m%16-1) (by omega)
  rwa [show ((m%16:ℕ):ℤ)-((m%16-1:ℕ):ℤ)=1 by omega] at ht

/-- Two sufficiently large odd integers four apart have a common
fibbinary-product neighbour, including the former exceptional residue. -/
theorem shared {n m : ℕ} (eq : n = m + 4) (hm : 200 < m)
    (odd : m % 2 = 1) :
    ∃ v : ℕ, 0 < v ∧ IsFibbinary (m*v) ∧ IsFibbinary (n*v) := by
  obtain ⟨a,b,ha,hb,e⟩ := carry_one eq hm odd
  have rel : n*a+1=m*b := by exact_mod_cast e
  have lt : a < b := by
    by_contra! ge
    have hle := Nat.mul_le_mul (show m ≤ n by omega) ge
    omega
  have l : m*(b-a)=4*a+1 := by
    rw [Nat.mul_sub,← rel,eq,add_mul]
    omega
  have r : n*(b-a)=4*b+1 := by
    rw [eq,add_mul,l,Nat.mul_sub]
    omega
  exact ⟨b-a,by omega,l.symm ▸ mulFourAdd ha,r.symm ▸ mulFourAdd hb⟩


private def small : List ℕ := [
  1,3,1,3,0,0,5,71,1,7,
  13,3,41,11,5,75,1,119,1,15,
  13,3151,53,187,97,1491,45,159,9,4767,
  9,279,1,131,1,495,57,111,57,7,
  1,51,13,3,29,1823,5749,11,2801,343,
  13,51,25,79,313,187,145,147,45,355,
  2237,43,21,1323,1,323,1,19,249,303,
  121,231,1,7,141,451,861,15,53,1675,
  1,227,1,51,1753,15,949,59,1681,1479,
  3645,23843,809,1599,361,27,97,3,3037,47]

set_option maxHeartbeats 800000 in
private lemma table : ∀ i : Fin 100,
    let m := 2*i.val + 1
    let z := small.getD i.val 0
    m ≠ 9 → m ≠ 11 →
    0 < z ∧ (m*z &&& ((m*z) >>> 1)) = 0 ∧
      ((m+4)*z &&& (((m+4)*z) >>> 1)) = 0 := by
  decide +kernel

theorem neighbors (m : ℕ) (ho : Odd m) (h9 : m ≠ 9) (h11 : m ≠ 11) :
    ∃ z : ℕ, 0 < z ∧ IsFibbinary (m*z) ∧ IsFibbinary ((m+4)*z) := by
  have h := Nat.odd_iff.mp ho
  by_cases hb : 200 < m
  · exact shared rfl hb h
  let i : Fin 100 := ⟨m/2, by omega⟩
  have he : 2*i.val+1 = m := by unfold i;dsimp;omega
  have ht := table i
  dsimp only at ht
  rw [he] at ht
  exact ⟨_,ht h9 h11⟩

-- The envelope and ratio gap follow @er3s56 (#163224), here proved
-- with the bit convention of A266191.
private lemma drop_bit {n : ℕ} (hf : IsFibbinary n) :
    IsFibbinary (n/2) ∧ (n/2%2 = 1 → n%2 = 0) := by
  have h := (fib_bits n).mp hf
  constructor
  · apply (fib_bits _).mpr
    intro i
    have hh := h (i+1)
    rw [Nat.testBit_add n i 1,Nat.testBit_add n (i+1) 1,pow_one] at hh
    exact hh
  · intro he
    have hh := h 0
    rw [Nat.testBit_add n 0 1,pow_one,Nat.testBit_zero,Nat.testBit_zero] at hh
    by_contra hn
    simp [he,show n%2=1 by omega] at hh

lemma leading (k x : ℕ) (hx : x < 2^k) (hf : IsFibbinary x) : 3*x < 2*2^k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    match k with
    | 0 => simp at hx; omega
    | 1 => norm_num at hx ⊢; omega
    | k+2 =>
      rw [pow_succ,pow_succ] at hx ⊢
      obtain ⟨hh,hbit⟩ := drop_bit hf
      rcases Nat.mod_two_eq_zero_or_one x with he|ho
      · have h := ih (k+1) (by omega) (x/2) (by rw [pow_succ]; omega) hh
        rw [pow_succ] at h
        omega
      · have h := ih k (by omega) (x/2/2) (by omega) (drop_bit hh).1
        omega

lemma gap (u v z : ℕ) (hu : 0 < u) (hz : 0 < z)
    (lo : 4*u ≤ 3*v) (hi : 2*v ≤ 3*u) :
    ¬ (IsFibbinary (u*z) ∧ IsFibbinary (v*z)) := by
  rintro ⟨hf,hg⟩
  let k := Nat.log 2 (u*z)
  have hb : 2^k ≤ u*z := Nat.pow_log_le_self _ (Nat.mul_pos hu hz).ne'
  have ha := leading (k+1) (u*z) (Nat.lt_pow_succ_log_self (by decide) _) hf
  have hhi : 2*(v*z) ≤ 3*(u*z) := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right z hi
  have hlo : 4*(u*z) ≤ 3*(v*z) := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right z lo
  have hv : v*z < 2^(k+1) := by omega
  have hh := leading (k+1) (v*z) hv hg
  rw [pow_succ] at hh
  omega

theorem four_iff (m : ℕ) (hm : Odd m) :
    (∃ t : ℕ, 0 < t ∧ IsFibbinary (m*t) ∧ IsFibbinary ((m+4)*t)) ↔
      m ≠ 9 ∧ m ≠ 11 := by
  constructor
  · rintro ⟨t,ht,hf,hg⟩
    constructor <;> intro h <;> subst m <;>
      exact gap _ _ t (by omega) ht (by omega) (by omega) ⟨hf,hg⟩
  · exact fun h => neighbors m hm h.1 h.2

private def Edge (D x y : ℕ) : Prop := Odd x ∧ Odd y ∧ x%4=y%4 ∧
  x ≤ y+D ∧ y ≤ x+D ∧ ∃ t : ℕ, 0 < t ∧ IsFibbinary (x*t) ∧ IsFibbinary (y*t)

private lemma reverse {D x y : ℕ} (h : Edge D x y) : Edge D y x := by
  obtain ⟨hx,hy,he,hl,hr,t,ht,hf,hg⟩ := h
  exact ⟨hy,hx,he.symm,hr,hl,t,ht,hg,hf⟩

private lemma descent {y : ℕ} (hy : Odd y) (h : 3 < y) :
    ∃ x, x < y ∧ Edge 8 x y := by
  by_cases h13 : y = 13
  · subst y
    exact ⟨5,by decide,by decide,by decide,rfl,by decide,by decide,13,by decide,
      by unfold IsFibbinary;decide,by unfold IsFibbinary;decide⟩
  by_cases h15 : y = 15
  · subst y
    exact ⟨7,by decide,by decide,by decide,rfl,by decide,by decide,39,by decide,
      by unfold IsFibbinary;decide,by unfold IsFibbinary;decide⟩
  have ho : Odd (y-4) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hy;omega)
  refine ⟨y-4,by omega,ho,hy,by omega,by omega,by omega,?_⟩
  have ht := neighbors (y-4) ho (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 4 ≤ y)] at ht

lemma connected (x y : ℕ) (hx : Odd x) (hy : Odd y) (h : x%4=y%4) :
    Relation.ReflTransGen (Edge 8) x y := by
  have reach (u : ℕ) (hu : Odd u) : Relation.ReflTransGen (Edge 8) (u%4) u := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      by_cases hl : 3 < u
      · obtain ⟨v,hv,he⟩ := descent hu hl
        rw [← he.2.2.1]
        exact (ih v hv he.1).tail he
      rw [Nat.mod_eq_of_lt (by omega : u < 4)]
  have rev {a b} (h : Relation.ReflTransGen (Edge 8) a b) :
      Relation.ReflTransGen (Edge 8) b a := by
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact ih.head (reverse he)
  have hr := reach x hx
  rw [h] at hr
  exact (rev hr).trans (reach y hy)

/-- Even the two adjacent vertices at each exceptional gap are
disconnected when the radius is lowered to seven. -/
lemma sharp (b : ℕ) (hb : b = 9 ∨ b = 11) :
    ¬ Relation.ReflTransGen (Edge 7) b (b+4) := by
  have cut {v : ℕ} (h : Relation.ReflTransGen (Edge 7) b v) :
      v%4=b%4 ∧ v ≤ b := by
    induction h with
    | refl => exact ⟨rfl,le_rfl⟩
    | @tail x y _ he ih =>
      obtain ⟨hx,_,hxy,_,hle,hj⟩ := he
      refine ⟨by omega,?_⟩
      by_contra! hh
      have heq : x = b ∧ y = b+4 := by omega
      obtain ⟨rfl,rfl⟩ := heq
      have := (four_iff x hx).mp hj
      omega
  intro h
  have := cut h
  omega

private def High (x : ℕ) : Prop := ∀ e : ℕ, ∃ i : ℕ, 1 ≤ i ∧ a i = 2^(e+1)*x
private def Late (x : ℕ) : Prop := ∀ B : ℕ, ∃ m : ℕ, B ≤ m ∧
  IsFibbinary (x*(a (m+2)*a (m+3)))

private lemma activate {x : ℕ} (hx : Odd x) (h : Late x) : High x := by
  intro e
  let w := 2^(e+1)*x
  have hp : 0 < w := by have := hx.pos;unfold w;positivity
  let ok := fun i : ℕ => IsFibbinary (w*(a (i+2)*a (i+3)))
  have many (k : ℕ) : ∃ N : ℕ, k ≤ ((Finset.range N).filter ok).card := by
    induction k with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨i,hi,hf⟩ := h N
      have hv : ok i := by
        unfold ok w
        rw [mul_assoc,mul_comm (2^_),fib_scale]
        exact hf
      have hsub : insert i ((Finset.range N).filter ok) ⊆ (Finset.range (i+1)).filter ok := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hv⟩
        obtain ⟨hj,hg⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          ((Finset.mem_range.mp hj).trans_le (by omega)),hg⟩
      have hh := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by
        intro hm
        have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        omega)] at hh
      exact ⟨i+1,by omega⟩
  obtain ⟨N,hN⟩ := many (w+1)
  exact occurs (force_hit hp (N := N) hN)

lemma transfer (h : H2) {x y : ℕ} (he : Edge 8 x y) (hx : High x) : High y := by
  by_cases eq : x = y
  · exact eq ▸ hx
  obtain ⟨ho,hy,hr,hl,hu,ht⟩ := he
  exact activate hy (h x y ho hy eq hr hl hu ht hx)

private lemma cofinal {x : ℕ} (hx : Odd x) (h : High x) : Late x := by
  intro B
  let e := (terms B).sum+1
  obtain ⟨i,hi,he⟩ := h e
  have hb : (terms B).sum < a i := by
    rw [he]
    exact lt_of_lt_of_le ((show (terms B).sum < e+1 by unfold e;omega).trans Nat.lt_two_pow_self)
      (Nat.le_mul_of_pos_right _ hx.pos)
  have hlarge : B+3 < i := by
    by_contra! hle
    have hm : a i ∈ terms B := by
      have hm := mem_index (n:=B) (i:=i-1) (by omega)
      rwa [Nat.sub_add_cancel hi] at hm
    exact hb.not_ge (List.le_sum_of_mem hm)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
  refine ⟨m,by omega,?_⟩
  let S := {v : ℕ | 0 < v ∧ v ∉ terms m ∧
      IsFibbinary (v * (terms m).getLastD 0 * (terms m).dropLast.getLastD 0)}
  have hs : S.Nonempty := by
    by_contra hem
    rw [a_next] at hb
    change (terms B).sum < sInf S at hb
    rw [Set.not_nonempty_iff_eq_empty.mp hem,Nat.sInf_empty] at hb
    omega
  have hm : a (m+4) ∈ S := by rw [a_next]; exact Nat.sInf_mem hs
  have hf := hm.2.2
  rw [(tail_values m).1,(tail_values m).2,he,show 2^(e+1)*x*a (m+3)*a (m+2) =
    x*(a (m+2)*a (m+3))*2^(e+1) by ring,fib_scale] at hf
  exact hf

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1.H1 := by
  intro h₁ h₂ w hw he
  obtain ⟨k,u,hu,hwu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : w ≠ 0)
  have hodd := Nat.odd_iff.mp hu
  obtain ⟨v,hv,hs⟩ := h₁ (u%4) (by omega)
  have hvo : Odd v := Nat.odd_iff.mpr (by omega)
  have hprop {b : ℕ} (h : Relation.ReflTransGen (Edge 8) v b) : High b := by
    induction h with
    | refl => exact hs
    | tail _ hh ih => exact transfer h₂ hh ih
  have ht := hprop (connected v u hvo hu hv)
  have hk : k ≠ 0 := by
    intro hk
    rw [hk,pow_zero,one_mul] at hwu
    have := Nat.even_iff.mp he
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [hwu]
  exact ht j

theorem necessary (h : OMA.R_oeis_a266191_R1.H1) : H1 ∧ H2 := by
  have full (x : ℕ) (hx : Odd x) : High x := by
    intro e
    have hp := hx.pos
    exact h _ (show 0 < 2^(e+1)*x by positivity)
      ((even_two.pow_of_ne_zero (by omega)).mul_right x)
  constructor
  · intro r hr
    exact ⟨r,by omega,full r (Nat.odd_iff.mpr (by omega))⟩
  · intro _ y _ hy _ _ _ _ _ _
    exact cofinal hy (full y hy)

end OMA.R_oeis_a266191_R1_H1_R2
