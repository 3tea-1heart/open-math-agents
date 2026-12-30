import OMAStatements.S_oeis_a266191
import Mathlib

/-!
# A266191. Cover all positive integers from a sparse family of odd parts

Liuning Peng (@Magicalliuning), with OpenAI Codex (GPT-6).
Source https://oeis.org/A266191. Both hypotheses remain open.

For fixed odd u, consider shifted copies v=(2^(n+1)+1)u with n >= u.
Across ALL u, only L^2 such labels can be below 2^L.
Let B=2^(n+1), T=2^(r+1), P the odd part of the adjacent product,
and z=uP. Count a shift n once whenever a winner on the ray of v
is observed with z <= T B^2. H1 asks for unboundedly many distinct
shifts at some fixed r. H2 compares that count to the number of
shifts with a good window of just r+4 bits (n to n+r+3) in z.

Key step: F((B+1)z) is automatic from the greedy rule. It certifies
the low block of z. Above that block a carry of at most T is the
only uncertainty. Two extra bits detect propagation across the carry.
Thus the fixed window suffices for F(z). Greed forces every 2^j u
with j <= n+1 into the prefix preceding this winner.

The bit criterion, scaling and list lemmas are from @MonMothma1ABY,
PR #392646, via https://github.com/lefttosolve2/open-math-agents .
The existence proof shifts the departing term as in our PR #400372.
See also @JensFred (#138224) and the ray approach of #344571.
-/

namespace OMA.R_oeis_a266191_R3
open OMA.S_oeis_a266191
open Classical

/-- Growth of the number of distinct shifts observed at bounded
normalized product size. Both searches use a finite prefix. -/
def H1 : Prop :=
  let z := fun u m : ℕ => u * (a (m+2) * a (m+3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ r : ℕ, ∀ K : ℕ, ∃ N : ℕ,
    K < ((Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N,
      (a (m+4)).divMaxPow 2 = (2^(n+1)+1)*u ∧
      z u m ≤ 2^(r+1) * (2^(n+1))^2)).card

/-- Fixed-width local digit test. At arbitrarily large fixed choices of
r the overall count is bounded by a constant times the square of one
plus the count passing this test. The constant may depend on u and r. -/
def H2 : Prop :=
  let z := fun u m : ℕ => u * (a (m+2) * a (m+3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∀ R : ℕ, ∃ r C : ℕ, R ≤ r ∧ ∀ N : ℕ,
    let hit := fun n m : ℕ => (a (m+4)).divMaxPow 2 = (2^(n+1)+1)*u ∧
      z u m ≤ 2^(r+1) * (2^(n+1))^2
    let S := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m)
    let G := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
      IsFibbinary ((z u m / 2^n) % (8 * 2^(r+1))))
    S.card ≤ C * (G.card + 1)^2

/-- A global sparsity bound for the odd labels. -/
lemma few_labels (L : ℕ) :
    ((Finset.range (2^L)).filter (fun v => ∃ n u : ℕ,
      Odd u ∧ u ≤ n ∧ v = (2^(n+1)+1)*u)).card ≤ L^2 := by
  let A := Finset.range L ×ˢ Finset.range L
  let f := fun p : ℕ × ℕ => (2^(p.1+1)+1)*p.2
  have hcard : (A.image f).card ≤ L^2 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Finset.card_range,sq]
  apply le_trans _ hcard
  apply Finset.card_le_card
  intro v hv
  obtain ⟨hl,n,u,hu,hun,rfl⟩ := Finset.mem_filter.mp hv
  have ht := Finset.mem_range.mp hl
  have hn : n < L := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) (show L ≤ n+1 by omega)
    exact ht.not_ge (hh.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hu.pos)))
  exact Finset.mem_image.mpr ⟨(n,u),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hn,Finset.mem_range.mpr (hun.trans_lt hn)⟩,rfl⟩

-- Bit criterion adapted from @MonMothma1ABY, lefttosolve2/open-math-agents #392646.
lemma fib_bits (x : ℕ) : IsFibbinary x ↔
    ∀ i : ℕ, (x.testBit i && x.testBit (i+1)) = false := by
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

/-- Exact boundary condition on the two blocks. -/
lemma blocks {n b : ℕ} (q : ℕ) (hb : b < 2^(n+1)) :
    IsFibbinary (b + 2^(n+1)*q) ↔
    IsFibbinary b ∧ IsFibbinary q ∧ (b < 2^n ∨ q%2 = 0) := by
  let z := b + 2^(n+1)*q
  have low (i : ℕ) (hi : i ≤ n) : z.testBit i = b.testBit i := by
    have h := Nat.testBit_mod_two_pow z (n+1) i
    have hmod : z % 2^(n+1) = b := by
      unfold z; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
    rw [hmod] at h
    simpa only [show i < n+1 by omega, decide_true, Bool.true_and] using h.symm
  have high (i : ℕ) : z.testBit (i+(n+1)) = q.testBit i := by
    unfold z
    rw [Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hb,zero_add]
  have seam : (z.testBit n && z.testBit (n+1)) = false ↔ b < 2^n ∨ q%2 = 0 := by
    rw [low n le_rfl,show z.testBit (n+1) = q.testBit 0 by simpa using high 0,
      Nat.testBit_zero, Nat.testBit_eq_decide_div_mod_eq]
    by_cases he : b < 2^n
    · simp [Nat.div_eq_of_lt he,he]
    · have hd : b / 2^n = 1 := Nat.div_eq_of_lt_le (by omega)
        (by rw [pow_succ] at hb; omega)
      simp [hd,he]
  rw [fib_bits, fib_bits, fib_bits]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_, seam.mp (h n)⟩
    · by_cases hi : i+1 ≤ n
      · rw [← low i (by omega), ← low _ hi]
        exact h i
      · have hlt : b < 2^(i+1) := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt,Bool.and_false]
    · rw [← high,← high,show i+1+(n+1) = i+(n+1)+1 by omega]
      exact h _
  · rintro ⟨hl,hh,hs⟩ i
    change (z.testBit i && z.testBit (i+1)) = false
    rcases lt_trichotomy i n with h|h|h
    · rw [low i h.le,low _ h]; exact hl i
    · subst i; exact seam.mpr hs
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show n+1 ≤ i by omega)
      rw [high,show j+(n+1)+1 = j+1+(n+1) by omega,high]
      exact hh j

lemma split_at (x k : ℕ) :
    IsFibbinary x ↔ IsFibbinary (x % 2^(k+1)) ∧ IsFibbinary (x / 2^(k+1)) ∧
      (x % 2^(k+1) < 2^k ∨ x / 2^(k+1) % 2 = 0) := by
  have h := blocks (x/2^(k+1)) (Nat.mod_lt x (show 0 < 2^(k+1) by positivity))
  rwa [Nat.mod_add_div] at h

lemma truncate (x k : ℕ) (hf : IsFibbinary x) : IsFibbinary (x % 2^k) := by
  cases k with
  | zero => rw [pow_zero,Nat.mod_one]; unfold IsFibbinary; decide
  | succ k => exact ((split_at x k).mp hf).1

lemma no_three {x : ℕ} (hf : IsFibbinary x) : x%4 ≠ 3 := by
  intro h
  have hb : IsFibbinary (x%4) := truncate x 2 hf
  rw [h] at hb
  exact (by unfold IsFibbinary at hb; revert hb; decide)

lemma small_four {x : ℕ} (hx : x < 4) (h : x ≠ 3) : IsFibbinary x := by
  interval_cases x <;> first | (unfold IsFibbinary; decide) | omega

lemma predecessor {q : ℕ} (h : IsFibbinary (q+1)) (hne : q%4 ≠ 3) :
    IsFibbinary q := by
  have hg := (split_at (q+1) 1).mp h
  rw [split_at q 1]
  norm_num at hg ⊢
  refine ⟨small_four (by omega) hne,?_,?_⟩
  · rw [show q/4 = (q+1)/4 by omega]
    exact hg.2.1
  · omega

lemma add_quiet {s c r : ℕ} (hc : c ≤ 2^(r+1)) (hf : IsFibbinary (s+c)) :
    IsFibbinary s ↔ IsFibbinary (s % (4 * 2^(r+1))) := by
  let T := 2^(r+1)
  let q := s / T
  let b := s % T
  have ht : 0 < T := by unfold T; positivity
  have hb : b < T := Nat.mod_lt _ ht
  have hs : s = b + T*q := (Nat.mod_add_div _ _).symm
  have hmod : s % (4*T) = b + T * (q%4) := by
    have he : s = b + T * (q%4) + (4*T)*(q/4) := by
      calc
        s = b + T*q := hs
        _ = b + T*(q%4+4*(q/4)) := by rw [Nat.mod_add_div q 4]
        _ = _ := by ring
    have hlt : b + T*(q%4) < 4*T := by
      have := Nat.mul_le_mul_left T (show q%4 ≤ 3 by omega)
      omega
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
  constructor
  · intro h
    rw [show 4 * 2^(r+1) = 2^(2+(r+1)) by rw [pow_add 2 2 (r+1)]; rfl]
    exact truncate _ _ h
  intro h
  change IsFibbinary (s % (4*T)) at h
  rw [hmod] at h
  obtain ⟨hl,hq,hsafe⟩ := (blocks (q%4) hb).mp h
  have hne : q%4 ≠ 3 := by have := no_three hq;omega
  have hq' : IsFibbinary q := by
    change c ≤ T at hc
    rw [show s+c = b+c+T*q by rw [hs];ring] at hf
    by_cases he : b+c < T
    · exact ((blocks q he).mp hf).2.1
    have he' : b+c-T < T := by omega
    rw [show b+c+T*q = (b+c-T)+T*(q+1) by rw [mul_add,mul_one];omega] at hf
    exact predecessor ((blocks (q+1) he').mp hf).2.1 hne
  rw [hs]
  exact (blocks _ hb).mpr ⟨hl,hq',by omega⟩

lemma low_bit (s d : ℕ) (hd : d < 2) :
    IsFibbinary (d + 2*s) ↔ IsFibbinary s ∧ (d = 0 ∨ s%2 = 0) := by
  have hh : IsFibbinary d := small_four (by omega) (by omega)
  rw [show d + 2*s = d + 2^(0+1)*s by rfl,blocks s (by simpa using hd)]
  simp [hh]

/-- For B = 2^(n+1) and T = 2^(r+1), the only bits to inspect
are those in positions n through n+r+3 of z. -/
theorem window {n r z : ℕ} (hsize : z ≤ 2^(r+1) * (2^(n+1))^2)
    (hf : IsFibbinary ((2^(n+1)+1)*z)) :
    IsFibbinary z ↔ IsFibbinary ((z / 2^n) % (8 * 2^(r+1))) := by
  let D := 2^n
  let B := 2^(n+1)
  let T := 2^(r+1)
  let b := z % B
  let s := z / B
  have hd : 0 < D := by unfold D;positivity
  have hb' : B = D*2 := pow_succ 2 n
  have hb : b < B := Nat.mod_lt _ (by unfold B; positivity)
  have he : z = b+B*s := (Nat.mod_add_div _ _).symm
  change IsFibbinary ((B+1)*z) at hf
  rw [show (B+1)*z = b+B*(b+s+B*s) by rw [he];ring] at hf
  obtain ⟨hf1,hf2,_⟩ := (blocks _ hb).mp hf
  let carry := (b+s)/B
  have hp : 0 < B := by omega
  have hcar : carry ≤ T := by
    have hs : s ≤ T*B := by
      apply Nat.le_of_mul_le_mul_left _ hp
      have hsq : T*B^2 = B*(T*B) := by ring
      change z ≤ T*B^2 at hsize
      rw [hsq] at hsize
      exact (Nat.mul_div_le _ _).trans hsize
    have hdiv : b+s < (T+1)*B := by rw [add_mul,one_mul];omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hdiv)
  have hh : IsFibbinary (s+carry) := by
    have h := ((split_at (b+s+B*s) n).mp hf2).2.1
    change IsFibbinary ((b+s+B*s)/B) at h
    rw [Nat.add_mul_div_left _ _ hp,add_comm] at h
    exact h
  have hs := add_quiet (r := r) hcar hh
  let d := b / D
  have hdl : d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  have hdz : d = 0 ↔ b < D := Nat.div_eq_zero_iff_lt hd
  have hlo : z/D = d + 2*s := by
    rw [he,hb',mul_assoc,Nat.add_mul_div_left _ _ hd]
  have hmod : (d+2*s)%(8*T) = d+2*(s%(4*T)) := by
    have heq : d+2*s = d+2*(s%(4*T)) + 8*T*(s/(4*T)) := by
      calc
        _ = d+2*(s%(4*T)+4*T*(s/(4*T))) := by rw [Nat.mod_add_div]
        _ = _ := by ring
    have hl := Nat.mod_lt s (show 0 < 4*T by unfold T; positivity)
    rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  change IsFibbinary z ↔ IsFibbinary ((z/D)%(8*T))
  rw [hlo,hmod,low_bit _ _ hdl,he,blocks _ hb]
  have hpar : s%(4*T)%2 = s%2 := Nat.mod_mod_of_dvd _ (by exact ⟨2*T,by ring⟩)
  rw [hpar,hdz,hs]
  exact and_iff_right hf1

-- Scaling and list lemmas from @MonMothma1ABY (#392646).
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

-- From our PR #400372.
lemma two : a 2 = 2 := at_index (n := 0) (i := 1) (by decide +kernel)
lemma three : a 3 = 3 := at_index (n := 0) (i := 2) (by decide +kernel)

/-- At the first step use 6 as a witness. Thereafter shift the
departing term until it exceeds the sum of the entire list. -/
lemma choice_spec (i : ℕ) : 0 < a (i+4) ∧ a (i+4) ∉ terms i ∧
    IsFibbinary (a (i+4) * a (i+3) * a (i+2)) := by
  have exists_base : ∃ b : ℕ, 0 < b ∧ IsFibbinary (b * a (i+3) * a (i+2)) := by
    cases i with
    | zero =>
      rw [two,three]
      exact ⟨6,by decide,by unfold IsFibbinary; decide⟩
    | succ j =>
      exact ⟨a (j+2),by
        cases j with
        | zero => rw [two]; decide
        | succ j =>
          cases j with
          | zero => rw [three]; decide
          | succ j => exact (choice_spec j).1,
        by
          have h := (choice_spec j).2.2
          rwa [show a (j+2) * a (j+1+3) * a (j+1+2) =
            a (j+4) * a (j+3) * a (j+2) by ring]⟩
  obtain ⟨b,hb,hf⟩ := exists_base
  let e := (terms i).sum+1
  have hbig : (terms i).sum < b*2^e := by
    have hp : e < 2^e := Nat.lt_two_pow_self
    exact lt_of_lt_of_le ((Nat.lt_succ_self _).trans hp) (Nat.le_mul_of_pos_left (2^e) hb)
  have le_sum (l : List ℕ) (m : ℕ) (h : m ∈ l) : m ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with he | hm
      · omega
      · exact (ih hm).trans (Nat.le_add_left _ _)
  have hfree : b*2^e ∉ terms i := fun hm => hbig.not_ge (le_sum _ _ hm)
  rw [a_next,← (tail_values i).1,← (tail_values i).2]
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ terms i ∧
    IsFibbinary (m * (terms i).getLastD 0 * (terms i).dropLast.getLastD 0)}) ?_
  refine ⟨b*2^e,by positivity,hfree,?_⟩
  rw [(tail_values i).1,(tail_values i).2,
    show b*2^e*a (i+3)*a (i+2) = b*a (i+3)*a (i+2)*2^e by ring,fib_scale]
  exact hf
termination_by i
decreasing_by all_goals omega

lemma one : a 1 = 1 := rfl

lemma order_ne {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : a i ≠ a j := by
  by_cases hj : 4 ≤ j
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hj
    intro he
    have hh : a i ∈ terms k := by
      have hm := mem_index (i := i-1) (n := k) (by omega)
      rwa [Nat.sub_add_cancel hi] at hm
    exact (choice_spec k).2.1 (he ▸ hh)
  · rcases (show (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [one,two,three]

lemma force_from_window {u n m r : ℕ} (hu : Odd u)
    (he : (a (m+4)).divMaxPow 2 = (2^(n+1)+1)*u)
    (hb : u * (a (m+2)*a (m+3)).divMaxPow 2 ≤ 2^(r+1)*(2^(n+1))^2)
    (hf : IsFibbinary ((u * (a (m+2)*a (m+3)).divMaxPow 2 / 2^n) % (8 * 2^(r+1))))
    (j : ℕ) (hj : j ≤ n+1) : 2^j * u ∈ terms m := by
  let p := a (m+2) * a (m+3)
  let z := u * p.divMaxPow 2
  let e := padicValNat 2 (a (m+4))
  have hwin : a (m+4) = 2^e * ((2^(n+1)+1)*u) := by
    rw [← he]; exact (Nat.pow_padicValNat_mul_divMaxPow _ _).symm
  have hraw : IsFibbinary ((2^(n+1)+1)*z) := by
    apply (fib_scale _ (e + padicValNat 2 p)).mp
    have heq : ((2^(n+1)+1)*z) * 2^(e + padicValNat 2 p) = a (m+4)*a (m+3)*a (m+2) := by
      rw [hwin,pow_add]
      change ((2^(n+1)+1)*(u * p.divMaxPow 2)) * _ = _
      calc
        _ = 2^e * ((2^(n+1)+1)*u) * (2^padicValNat 2 p * p.divMaxPow 2) := by ring
        _ = _ := by rw [Nat.pow_padicValNat_mul_divMaxPow]; unfold p; ring
    rw [heq]
    exact (choice_spec m).2.2
  have hz : IsFibbinary z := (window hb hraw).mpr hf
  have ht : IsFibbinary (2^j*u*(a (m+2)*a (m+3))) := by
    have hmul := (fib_scale _ (j+padicValNat 2 p)).mpr hz
    rw [pow_add] at hmul
    change IsFibbinary (2^j*u*p)
    rwa [show 2^j*u*p = z * (2^j * 2^padicValNat 2 p) by
      unfold z
      calc
        _ = 2^j*u*(2^padicValNat 2 p * p.divMaxPow 2) := by rw [Nat.pow_padicValNat_mul_divMaxPow]
        _ = _ := by ring]
  have hp := hu.pos
  have hlt : 2^j*u < a (m+4) := by
    rw [hwin]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le (Nat.pow_le_pow_right
      (show 0 < 2 by decide) hj)) hp).trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  by_contra hmiss
  exact hlt.not_ge (winner (by positivity) hmiss ht).2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266191.main := by
  intro h₁ h₂
  constructor
  · intro i j hi hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (order_ne hi h he).elim
    · exact h
    · exact (order_ne hj h he.symm).elim
  intro x hx
  obtain ⟨j,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x ≠ 0)
  obtain ⟨R,hR⟩ := h₁ u hu
  obtain ⟨r,C,hr,hC⟩ := h₂ u hu R
  obtain ⟨N,hN⟩ := hR (C * (j+1)^2)
  let z := fun m : ℕ => u * (a (m+2)*a (m+3)).divMaxPow 2
  let hit := fun t n m : ℕ => (a (m+4)).divMaxPow 2 = (2^(n+1)+1)*u ∧
      z m ≤ 2^(t+1) * (2^(n+1))^2
  let S := fun t : ℕ => (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit t n m)
  let G := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit r n m ∧
      IsFibbinary ((z m / 2^n) % (8 * 2^(r+1))))
  have hsub : S R ⊆ S r := by
    intro i hi
    obtain ⟨hi,hu',m,hm,he,hb⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,hu',m,hm,he,hb.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩
  have hlarge : ¬ G ⊆ Finset.range j := by
    intro h
    have he := Finset.card_le_card h
    rw [Finset.card_range] at he
    have hsmall : (S r).card ≤ C * (G.card+1)^2 := hC N
    exact hN.not_ge ((Finset.card_le_card hsub).trans
      (hsmall.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) 2))))
  obtain ⟨n,hn,hj⟩ := Finset.not_subset.mp hlarge
  obtain ⟨_,_,m,_,⟨he,hb⟩,hf⟩ := Finset.mem_filter.mp hn
  rw [Finset.mem_range] at hj
  exact occurs (force_from_window hu he hb hf j (by omega))

end OMA.R_oeis_a266191_R3
