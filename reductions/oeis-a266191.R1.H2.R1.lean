import OMAReductions.R_oeis_a266191_R1
import Mathlib

/-!
# A266191: odd coverage from shifts and saturation

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Source: https://oeis.org/A266191 . Target: @JensFred's R1.H2 (#138224).
Both hypotheses are open. They are also necessary. This is a statement
about the SET of observed odd values. It assumes no recurrent ray.

H1 requires arbitrarily long shifted copies of each already observed
odd value. H2 says that for a fixed positive multiplier, if the observed
odd compatible values are unbounded then every odd compatible value is
observed. Thus from a single observed compatible value we can propagate
across any shared multiplier, since the long shifts do not overlap.

The propagation theorem uses the common-multiplier method of @drdedge
and @IvanTrendafilov for A269363 (#373742), adapted to the bit convention
of A266191. A simultaneous induction at n and 3n avoids a separate
connectivity input. The small base uses explicit common neighbors for
both residue classes. All references below are in lefttosolve2/open-math-agents.
Adapted portions are under that repository's Apache 2.0 license.
-/

namespace OMA.R_oeis_a266191_R1_H2_R1
open OMA.S_oeis_a266191

/-- Expansion by shifted copies of observed values only. -/
def H1 : Prop :=
  ∀ x : ℕ, Odd x → (∃ i : ℕ, 1 ≤ i ∧ a i = x) →
    ∀ B : ℕ, ∃ k i : ℕ, B ≤ k ∧ 1 ≤ i ∧ a i = (2^k+1)*x

/-- No fixed multiplier has an unbounded but incomplete intersection
with the set of observed odd values. -/
def H2 : Prop :=
  ∀ t : ℕ, 0 < t →
    (∀ B : ℕ, ∃ i : ℕ, 1 ≤ i ∧ Odd (a i) ∧ B < a i ∧ IsFibbinary (a i*t)) →
    ∀ y : ℕ, Odd y → IsFibbinary (y*t) → ∃ i : ℕ, 1 ≤ i ∧ a i = y

-- Bit and concatenation lemmas from @MonMothma1ABY, PR #392646.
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

-- Carry transitions adapted from @drdedge and @IvanTrendafilov, #373742.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58488610d189373b2ea10f99860b86b07f22493d/proofs/oeis-a269363.R2.H1.lean
namespace Carry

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
  if z % 2 = 0 then z/2
  else if (z-m) % 4 = 0 then (z-m)/4 else (z+n)/4

private def Inside (n m : ℕ) (z : ℤ) : Prop := -(m : ℤ) ≤ 3*z ∧ 3*z ≤ n

private lemma turn_back (eq : n=m+4) (odd : m%2=1)
    (h : P n m (turn n m c)) : P n m c := by
  unfold turn at h
  split_ifs at h
  · have := twice h
    rwa [show 2*(c/2)=c by omega] at this
  · have := rightOne h
    rwa [show 4*((c-m)/4)+m=c by omega] at this
  · have := leftOne h
    rwa [show 4*((c+n)/4)-n=c by omega] at this

private lemma turn_in (eq : n=m+4) (odd : m%2=1)
    (hi : Inside n m c) : Inside n m (turn n m c) := by
  unfold turn Inside at *
  split_ifs <;> constructor <;> omega

private lemma turn_inj (eq : n=m+4) (odd : m%2=1) (good : n%6≠5)
    {x y : ℤ} (hx : Inside n m x) (hy : Inside n m y)
    (h : turn n m x = turn n m y) : x = y := by
  unfold Inside at hx hy
  unfold turn at h
  split_ifs at h <;> omega

/-- Failure is invariant under the carry map. Injectivity makes its
restriction to the finite set of failures onto. -/
private lemma turn_fwd (eq : n=m+4) (odd : m%2=1) (good : n%6≠5)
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
    fun _ hx _ hy h => turn_inj eq odd good hx.1 hy.1 h
  have onto := ((finite.injOn_iff_bijOn_of_mapsTo maps).mp inj).surjOn
  by_contra badc
  obtain ⟨z,hz,h⟩ := onto (show turn n m c ∈ bad from ⟨turn_in eq odd hi,badc⟩)
  exact hz.2 ((turn_inj eq odd good hz.1 hi h).symm ▸ hp)

private lemma decrement (eq : n=m+4) (odd : m%2=1) (good : n%6≠5)
    (lo : -(m : ℤ) ≤ 12*c) (hi : 12*c ≤ n) (h : P n m (c+1)) : P n m c := by
  have h₂ := turn_fwd eq odd good (by unfold Inside; omega) (bothOne eq h)
  rw [show turn n m (4*c)=2*c by unfold turn; split_ifs <;> omega] at h₂
  have h₁ := turn_fwd eq odd good (by unfold Inside; omega) h₂
  rwa [show turn n m (2*c)=c by unfold turn; split_ifs <;> omega] at h₁

private lemma retreat (eq : n=m+4) (odd : m%2=1) (good : n%6≠5)
    (h : P n m c) (hi : 12*c ≤ n) (k : ℕ) (lo : -(m : ℤ) ≤ 12*(c-k)) :
    P n m (c-k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply decrement eq odd good lo (by omega)
    rw [show c-(k.succ : ℤ)+1=c-(k : ℤ) by omega]
    exact ih (by omega)

private lemma carry_one (eq : n=m+4) (hm : 200 < m) (odd : m%2=1) (good : n%6≠5) :
    P n m 1 := by
  have h₀ : P n m 0 := by
    have z : IsFibbinary 0 := by unfold IsFibbinary; decide
    exact ⟨0,0,z,z,by simp⟩
  have h := retreat eq odd good h₀ (by omega) (m/16) (by omega)
  have t := rightOne (twice (twice h))
  rw [show 4*(2*(2*(0-((m/16:ℕ):ℤ))))+(m:ℤ)=((m%16:ℕ):ℤ) by omega] at t
  have ht := retreat eq odd good t (by omega) (m%16-1) (by omega)
  rwa [show ((m%16:ℕ):ℤ)-((m%16-1:ℕ):ℤ)=1 by omega] at ht

/-- Two sufficiently large odd integers four apart have a common
fibbinary-product neighbour away from the exceptional residue. -/
theorem shared {n m : ℕ} (eq : n = m + 4) (hm : 200 < m)
    (odd : m % 2 = 1) (good : n % 6 ≠ 5) :
    ∃ v : ℕ, 0 < v ∧ IsFibbinary (m*v) ∧ IsFibbinary (n*v) := by
  obtain ⟨a,b,ha,hb,e⟩ := carry_one eq hm odd good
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

end Carry

private def Joint (x y : ℕ) := ∃ t : ℕ, 0 < t ∧ IsFibbinary (x*t) ∧ IsFibbinary (y*t)

-- Separated repetition adapted from FibbinaryScale.multiple of #373742.
private def copies (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2^(k+1) * copies k j + 1

private lemma repeat_ok {x k : ℕ} (hf : IsFibbinary x) (hx : x < 2^k) (j : ℕ) :
    IsFibbinary (x * copies k j) := by
  induction j with
  | zero => rw [copies,mul_zero];unfold IsFibbinary;decide
  | succ j ih =>
    rw [copies,mul_add,mul_one,mul_left_comm,add_comm]
    exact fib_join hf ih (by rw [pow_succ'];omega)

private lemma scale {x y t : ℕ} (ht : Odd t) (h : Joint x y) : Joint (t*x) (t*y) := by
  obtain ⟨z,hz,hx,hy⟩ := h
  let k := t.totient * (x*z+y*z+2) - 1
  have hφ := Nat.totient_pos.mpr ht.pos
  have big : x*z+y*z+2 ≤ t.totient * (x*z+y*z+2) := Nat.le_mul_of_pos_left _ hφ
  have hk : k+1 = t.totient * (x*z+y*z+2) := by unfold k;omega
  have bound := Nat.lt_two_pow_self (n := k)
  have hm : 2^(k+1) ≡ 1 [MOD t] := by
    rw [hk,pow_mul]
    have co : Nat.Coprime 2 t := Nat.coprime_two_left.mpr ht
    simpa using (Nat.ModEq.pow_totient co).pow (x*z+y*z+2)
  have key (j : ℕ) : copies k j ≡ j [MOD t] := by
    induction j with
    | zero => exact Nat.ModEq.refl _
    | succ j ih =>
      rw [copies]
      simpa only [one_mul] using (hm.mul ih).add (Nat.ModEq.refl 1)
  obtain ⟨w,hw⟩ : t ∣ copies k t := Nat.dvd_of_mod_eq_zero ((key t).trans
    (show t ≡ 0 [MOD t] from (Nat.mod_self t).trans (Nat.zero_mod t).symm))
  have hpos : 0 < copies k t := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ht.pos.ne'
    rw [hj,copies]
    omega
  rw [hw] at hpos
  refine ⟨z*w,Nat.mul_pos hz (Nat.pos_of_mul_pos_left hpos),?_,?_⟩
  · rw [show t*x*(z*w) = x*z*(t*w) by ring,← hw]
    exact repeat_ok hx (by omega) _
  · rw [show t*y*(z*w) = y*z*(t*w) by ring,← hw]
    exact repeat_ok hy (by omega) _

private def cert : List (ℕ × ℕ) := [
  (1,1),(3,3),(1,1),(3,3),(1,5),(3,11),(1,1),(3,7),(1,1),(3,3),
  (5,13),(3,3),(1,5),(3,11),(1,1),(7,39),(1,1),(3,7),(1,1),(3,3),
  (5,13),(3,7),(1,21),(3,23),(1,5),(3,3),(1,9),(3,11),(1,9),(3,43),
  (1,1),(39,35),(1,1),(11,15),(1,1),(11,31),(9,57),(3,7),(1,1),(3,7),
  (1,1),(3,3),(5,13),(3,3),(13,25),(3,11),(21,49),(3,3),(5,13),(3,23),
  (5,13),(3,3),(1,5),(3,43),(1,21),(7,19),(1,5),(39,35),(1,9),(3,11),
  (1,21),(3,43),(1,1),(35,67),(1,1),(7,19),(1,1),(11,15),(9,121),(11,31),
  (1,1),(3,7),(1,1),(3,7),(1,17),(11,15),(5,53),(11,15),(1,1),(35,67),
  (1,1),(3,7),(1,1),(3,3),(13,101),(11,15),(13,25),(3,23),(5,29),(3,3),
  (13,25),(3,11),(9,57),(3,23),(1,85),(3,3),(5,13),(3,3),(25,93),(7,47)]

set_option maxHeartbeats 800000 in
private theorem small_check :
    ∀ i : Fin 100,
      let n := 2*i.val+5
      let p := cert.getD i.val (0,0)
      p.1 < n ∧ 0 < p.2 ∧ p.1%2=1 ∧
      (p.1*p.2 &&& ((p.1*p.2) >>> 1)) = 0 ∧
      (n*p.2 &&& ((n*p.2) >>> 1)) = 0 := by
  decide +kernel

private lemma small_table (i : Fin 100) :
    ∃ m t : ℕ, m < 2*i.val+5 ∧ 0 < t ∧ m%2=1 ∧
      IsFibbinary (m*t) ∧ IsFibbinary ((2*i.val+5)*t) := by
  let p := cert.getD i.val (0,0)
  exact ⟨p.1,p.2,small_check i⟩

private lemma base_step {n : ℕ} (hn : Odd n) (h5 : 5 ≤ n) (hmax : n ≤ 204) :
    ∃ m, m < n ∧ Odd m ∧ Joint m n := by
  have hno := Nat.odd_iff.mp hn
  let i : Fin 100 := ⟨(n-5)/2,by omega⟩
  have hi : 2 * i.val + 5 = n := by unfold i;dsimp;omega
  obtain ⟨m,t,hm,ht,ho,hx,hy⟩ := small_table i
  rw [hi] at hm hy
  exact ⟨m,hm,Nat.odd_iff.mpr ho,t,ht,hx,hy⟩

/-- A simultaneous transfer rule for every property stable across
common multipliers, starting only at 1 and 3. -/
lemma propagate (P : ℕ → Prop) (h1 : P 1) (h3 : P 3)
    (step : ∀ x y : ℕ, Odd x → Odd y → P x →
      (∃ t : ℕ, 0 < t ∧ IsFibbinary (x*t) ∧ IsFibbinary (y*t)) → P y)
    (n : ℕ) (hn : Odd n) : P n := by
  let Q := fun m : ℕ => P m ∧ P (3*m)
  have times9 (m : ℕ) (ho : Odd m) (h : P m) : P (9*m) := by
    have hj : Joint 1 9 := ⟨1,by decide,by unfold IsFibbinary;decide,by unfold IsFibbinary;decide⟩
    have hh := scale ho hj
    rw [mul_one,mul_comm m 9] at hh
    exact step _ _ ho ((show Odd 9 by decide).mul ho) h hh
  have carry (x y : ℕ) (hx : Odd x) (hy : Odd y) (h : Q x) (hj : Joint x y) : Q y :=
    ⟨step x y hx hy h.1 hj,step (3*x) (3*y) ((show Odd 3 by decide).mul hx)
      ((show Odd 3 by decide).mul hy) h.2 (scale (by decide) hj)⟩
  have all (v : ℕ) (hv : Odd v) : Q v := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      have ho := Nat.odd_iff.mp hv
      by_cases hsmall : v ≤ 204
      · by_cases h5 : 5 ≤ v
        · obtain ⟨m,hm,hmo,hj⟩ := base_step hv h5 hsmall
          exact carry _ _ hmo hv (ih m hm hmo) hj
        rcases (show v=1 ∨ v=3 by omega) with rfl|rfl
        · exact ⟨h1,h3⟩
        · exact ⟨h3,by simpa using times9 1 (by decide) h1⟩
      by_cases he : v%6 = 5
      · let q := (v+4)/3
        have hq : 3*q = v+4 := by unfold q;omega
        have oq : Odd q := Nat.odd_iff.mpr (by omega)
        have hpre := ih q (by omega) oq
        have hqq : Q (3*q) := ⟨hpre.2,by rw [← mul_assoc]; exact times9 q oq hpre.1⟩
        rw [hq] at hqq
        obtain ⟨z,hz,ha,hb⟩ := Carry.shared (n:=v+4) (m:=v) rfl (by omega) ho (by omega)
        exact carry _ _ (Nat.odd_iff.mpr (by omega)) hv hqq ⟨z,hz,hb,ha⟩
      · have hl : Joint (v-4) v := Carry.shared (by omega) (by omega) (by omega) he
        have ox : Odd (v-4) := Nat.odd_iff.mpr (by omega)
        exact carry _ _ ox hv (ih (v-4) (by omega) ox) hl
  exact (all n hn).1

lemma either_odd_seed : a 1 = 1 ∧ a 3 = 3 := by
  have get (n i : ℕ) (hi : i < n+3) :
      (terms (n+1)).getD i 0 = (terms n).getD i 0 := by
    have len (m : ℕ) : (terms m).length = m+3 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [terms,ih]
    have hl : i < (terms n).length := by rwa [len]
    rw [terms,List.getD_eq_getElem _ _ (by simp;omega),List.getElem_append_left hl,
      List.getD_eq_getElem _ _ hl]
  refine ⟨rfl,?_⟩
  change (terms 2).getD 2 0 = 3
  rw [get 1 2 (by decide),get 0 2 (by decide)]
  rfl

lemma separated_copy (x k : ℕ) (h : IsFibbinary x) (hsize : 2*x < 2^k) :
    IsFibbinary ((2^k+1)*x) := by
  rw [add_mul,one_mul,add_comm]
  exact fib_join h h hsize

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1.H2 := by
  intro h₁ h₂ n _ hn
  let P := fun x : ℕ => ∃ i : ℕ, 1 ≤ i ∧ a i = x
  apply propagate P ⟨1,by decide,either_odd_seed.1⟩ ⟨3,by decide,either_odd_seed.2⟩ _ n hn
  rintro x y hx hy hs ⟨t,ht,hxt,hyt⟩
  refine h₂ t ht ?_ y hy hyt
  intro B
  obtain ⟨k,i,hk,hi,he⟩ := h₁ x hx hs (B+2*(x*t)+1)
  have hbig := Nat.lt_two_pow_self (n:=k)
  have heven : Even (2^k) := even_two.pow_of_ne_zero (by omega)
  refine ⟨i,hi,?_,?_,?_⟩
  · rw [he]
    exact (heven.add_odd (by decide : Odd 1)).mul hx
  · rw [he]
    exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hx.pos)
  · rw [he,mul_assoc]
    exact separated_copy _ _ hxt (by omega)

theorem necessary (h : OMA.R_oeis_a266191_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro x hx _ B
    have hk : Even (2^(B+1)) := even_two.pow_of_ne_zero (by omega)
    have ho := (hk.add_odd (by decide : Odd 1)).mul hx
    obtain ⟨i,hi,he⟩ := h _ ho.pos ho
    exact ⟨B+1,i,by omega,hi,he⟩
  · intro _ _ _ y hy _
    exact h _ hy.pos hy

end OMA.R_oeis_a266191_R1_H2_R1
