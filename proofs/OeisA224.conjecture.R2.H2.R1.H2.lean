import OMAReductions.R_OeisA224_conjecture_R2_H2_R1
import Mathlib

/-!
Ordowski's congruence when one of the two adjacent factors is a prime power.
Credit: @mjkang-estrella. Thomas Ordowski, https://oeis.org/A000224
https://lefttosolve.com/p/OeisA224.conjecture.R2.H2.R1.H2
This proves a common criterion for the two prime-power cases of R2,
split by @walterreade. The proof uses the coprime product formula from
@HudZah and the prime-power counts in the following reductions:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA224.conjecture.R1.H2.R1.H2.R3.lean

Let D be the prime power, E the adjacent factor. Then jD = 2(n±1)
for some j, so E divides j²±4j. Above the cubic threshold a(n)³ ≥ 16n²
this forces the excluded equality k=4. Below the threshold, multiplicativity
bounds the size of each prime-power factor by 863. An exhaustive check
of products, stopping when the cubic ratio is already too large, finishes.
-/

namespace OrdowskiPrimePower
open Finset OeisA224
theorem count_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    a (m*n) = a m * a n := by
  let sqs (R : Type) [Monoid R] [Fintype R] [DecidableEq R] : Finset R :=
    Finset.univ.image fun t : R => t^2

  have mem_sqs {R : Type} [Monoid R] [Fintype R] [DecidableEq R] (x : R) :
      x ∈ sqs R ↔ ∃ r : R, r^2 = x := by simp [sqs]

  have count_mod (n : ℕ) [NeZero n] : a n = (sqs (ZMod n)).card := by
    have eq : (Finset.range n).image (fun k : ℕ => k^2 % n) =
        (sqs (ZMod n)).image ZMod.val := by
      ext x
      constructor
      · rintro hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨(k : ZMod n)^2, (mem_sqs _).mpr ⟨k, rfl⟩,
          by rw [← Nat.cast_pow, ZMod.val_natCast]⟩
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w, rfl⟩ := (mem_sqs _).mp hv
        exact Finset.mem_image.mpr ⟨w.val, Finset.mem_range.mpr (ZMod.val_lt _),
          by rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩
    rw [a, if_neg (NeZero.ne n), eq, Finset.card_image_of_injective _ (ZMod.val_injective _)]

  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let e := ZMod.chineseRemainder h
  have eq : (sqs (ZMod (m*n))).image e = sqs (ZMod m) ×ˢ sqs (ZMod n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, rfl⟩ := (mem_sqs _).mp hy
      rw [map_pow]
      exact Finset.mem_product.mpr ⟨(mem_sqs _).mpr ⟨(e w).1, rfl⟩, (mem_sqs _).mpr ⟨(e w).2, rfl⟩⟩
    · intro hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      obtain ⟨b, hb⟩ := (mem_sqs _).mp h1
      obtain ⟨c, hc⟩ := (mem_sqs _).mp h2
      let w := e.symm (b,c)
      refine Finset.mem_image.mpr ⟨w^2, (mem_sqs _).mpr ⟨w, rfl⟩, ?_⟩
      rw [map_pow, show e w = (b,c) from e.apply_symm_apply _]
      exact Prod.ext hb hc
  rw [count_mod, count_mod m, count_mod n, ← Finset.card_product, ← eq,
    Finset.card_image_of_injective _ e.injective]

theorem count_step (p e : ℕ) (hp : p.Prime) (hne : p ≠ 2) :
    a (p^(e+2)) = a (p^e) + (p^(e+1)*(p-1))/2 := by
  classical
  let residues (n : ℕ) : Finset ℕ :=
    (Finset.range n).image (fun k => k^2 % n)

  have mem_res {n r : ℕ} (hn : 0 < n) :
      r ∈ residues n ↔ ∃ k : ℕ, k^2 % n = r := by
    constructor
    · intro hr
      obtain ⟨k, _, h⟩ := Finset.mem_image.mp hr
      exact ⟨k, h⟩
    · rintro ⟨k, rfl⟩
      exact Finset.mem_image.mpr ⟨k % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), (Nat.pow_mod ..).symm⟩

  let unitSq (n : ℕ) [NeZero n] : Finset ℕ := by
    classical
    exact Finset.univ.image (fun u : (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range =>
      (u.val.val).val)

  have mem_unitSq {n x : ℕ} [NeZero n] :
      x ∈ unitSq n ↔ ∃ u : (ZMod n)ˣ, ((u : ZMod n)^2).val = x := by
    classical
    constructor
    · intro hx
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv⟩ := u.property
      exact ⟨v, by simpa [← hv] using hu⟩
    · rintro ⟨u, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨u ^ 2, u, rfl⟩, Finset.mem_univ _, rfl⟩

  have unitSq_card (n : ℕ) [NeZero n] [IsCyclic (ZMod n)ˣ] (hn : 2 < n) :
      (unitSq n).card = n.totient / 2 := by
    classical
    unfold unitSq
    have hi : Function.Injective (fun u : (powMonoidHom 2 : (ZMod n)ˣ →* (ZMod n)ˣ).range =>
        u.val.val.val) := fun _ _ h => Subtype.ext (Units.ext (ZMod.val_injective n h))
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.gcd_eq_right (even_iff_two_dvd.mp (Nat.totient_even hn))]

  let N := p^(e+2)
  have hp0 := hp.pos
  have hn0 : 0 < N := pow_pos hp0 _
  have : NeZero N := ⟨hn0.ne'⟩
  have : IsCyclic (ZMod N)ˣ := ZMod.isCyclic_units_of_prime_pow p hp hne (e+2)
  have fact (u : ℕ) : (p*u)^2 % N = p^2 * (u^2 % p^e) := by
    rw [show N = p^2*p^e by dsimp [N]; ring, mul_pow, Nat.mul_mod_mul_left]
  let M := (residues (p^e)).image (fun t => p^2*t)
  have split : residues N = M ∪ unitSq N := by
    ext r
    constructor
    · intro hr
      obtain ⟨k, rfl⟩ := (mem_res hn0).mp hr
      by_cases hpk : p ∣ k
      · obtain ⟨u, rfl⟩ := hpk
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨u^2 % p^e, (mem_res (pow_pos hp0 _)).mpr ⟨u, rfl⟩, (fact u).symm⟩)
      · have hu : IsUnit (k : ZMod N) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr hpk
        apply Finset.mem_union_right
        apply mem_unitSq.mpr
        exact ⟨hu.unit, by rw [IsUnit.unit_spec, ← Nat.cast_pow, ZMod.val_natCast]⟩
    · intro hr
      rcases Finset.mem_union.mp hr with hr | hr
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨u, rfl⟩ := (mem_res (pow_pos hp0 _)).mp ht
        exact (mem_res hn0).mpr ⟨p*u, fact u⟩
      · obtain ⟨u, rfl⟩ := mem_unitSq.mp hr
        exact (mem_res hn0).mpr ⟨u.val.val, by rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]⟩
  have disj : Disjoint M (unitSq N) := by
    apply Finset.disjoint_left.mpr
    rintro r hr hunit
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨u, hu⟩ := mem_unitSq.mp hunit
    have hU : IsUnit (((p^2*t : ℕ) : ZMod N)) := by
      rw [← hu, ZMod.natCast_zmod_val]
      exact u.isUnit.pow 2
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (show 0 < e+2 by omega)).mp hU
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))
  have high : 2 < N := lt_of_lt_of_le (lt_of_le_of_ne hp.two_le (Ne.symm hne))
    (Nat.le_pow (by omega : 0 < e+2))
  have hcnt : (unitSq N).card = _ := unitSq_card N high
  have hcard : (residues (p^e)).card = a (p^e) := by rw [a, if_neg (pow_ne_zero _ hp.ne_zero)]
  change a N = _
  rw [a, if_neg hn0.ne']
  change (residues N).card = _
  rw [split, Finset.card_union_of_disjoint disj, hcnt]
  dsimp only [M]
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp0 2) h), hcard]
  dsimp only [N]
  rw [Nat.totient_prime_pow_succ hp]

private theorem prime_count {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : a p = p / 2 + 1 := by
  rw [OMA.R_OeisA224_conjecture_R2.card_squares_prime p hp hodd]
  have := Nat.odd_iff.mp (hp.odd_of_ne_two hodd)
  omega

private theorem count_formula (p : ℕ) (hp : p.Prime) (po : Odd p) (e : ℕ) :
    2*(p+1)*(a (p^e)-1) + (if Even e then p else 1) = p^(e+1) := by
  have hne : p ≠ 2 := by rintro rfl; norm_num at po
  induction e using Nat.twoStepInduction with
  | zero => simp [a_1]
  | one =>
    simp only [pow_one, prime_count hp hne, Nat.add_sub_cancel]
    obtain ⟨k, hk⟩ := po
    have hhalf : p/2 = k := by omega
    rw [hhalf, hk]
    simp
    ring
  | more e ih _ =>
    let x := p^(e+1)
    let q := x*(p-1)/2
    have hdouble : 2*q = x*(p-1) := by
      apply Nat.mul_div_cancel'
      apply dvd_mul_of_dvd_right
      have hh := Nat.odd_iff.mp po
      omega
    have ha : 1 ≤ a (p^e) := by
      rw [a, if_neg (pow_ne_zero _ hp.ne_zero), Finset.one_le_card]
      exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pow_pos hp.pos e), by simp⟩⟩
    have hadd : a (p^(e+2)) - 1 = (a (p^e) - 1) + q := by
      rw [count_step p e hp hne]
      change a (p^e) + q - 1 = _
      omega
    have ev : Even (e+2) ↔ Even e := by simp only [Nat.even_iff]; omega
    rw [hadd, if_congr ev rfl rfl]
    calc
      _ = (2*(p+1)*(a (p^e)-1) + (if Even e then p else 1)) + (p+1)*(2*q) := by ring
      _ = x + (p+1)*(x*(p-1)) := by rw [ih, hdouble]
      _ = p^((e+2)+1) := by
        rw [show e+2+1 = (e+1)+2 by omega, pow_add]
        change x + (p+1)*(x*(p-1)) = x*p^2
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
        rw [hj]
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        ring

private theorem cleared (p e : ℕ) (hp : p.Prime) (hpo : Odd p) :
    2*(p+1)*a (p^e) = p*p^e + (if Even e then p+2 else 2*p+1) := by
  have h := count_formula p hp hpo e
  have ha : 1 ≤ a (p^e) := by
    rw [a, if_neg (pow_ne_zero _ hp.ne_zero), Finset.one_le_card]
    exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (pow_pos hp.pos e), by simp⟩⟩
  have restore := congrArg (fun x => 2*(p+1)*x) (Nat.sub_add_cancel ha)
  by_cases hEven : Even e <;> simp only [hEven, if_true, if_false, pow_succ] at * <;> nlinarith only [h, restore]

private theorem prod_counts (n : ℕ) (hz : n ≠ 0) :
    a n = ∏ p ∈ n.primeFactors, a (p^(n.factorization p)) := by
  apply Nat.multiplicative_factorization a _ OeisA224.a_1 hz
  intro x y hc
  by_cases hx : x = 0
  · subst x
    have hy : y = 1 := by simpa using hc
    simp [hy,OeisA224.a_1]
  by_cases hy : y = 0
  · subst y
    have hx1 : x = 1 := by simpa using hc
    simp [hx1,OeisA224.a_1]
  exact count_coprime (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hc

private lemma side {n D : ℕ} (ho : Odd n) (hpD : IsPrimePow D)
    (hd : D ∣ (n-1)*(n+1)) : D ∣ 2*(n-1) ∨ D ∣ 2*(n+1) := by
  obtain ⟨p,e,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hpD
  obtain ⟨m,rfl⟩ := ho
  rw [Nat.add_sub_cancel,show 2*m+1+1 = 2*(m+1) by ring] at hd ⊢
  by_cases h : p ∣ m
  · have hh : ¬ p ∣ m+1 := fun h' => hp.not_dvd_one ((Nat.dvd_add_right h).mp h')
    left
    apply ((hp.coprime_iff_not_dvd.mpr hh).pow_left e).dvd_of_dvd_mul_right
    convert hd using 1
    ring
  · right
    apply ((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_right
    convert hd using 1
    ring

private lemma ratio_small {n D E b j : ℕ} (hn : 300 < n)
    (hl : 16*n^2 ≤ b^3) (hb : b ≤ n)
    (hD : b ≤ D+1) (hE : b ≤ E+1) (hD' : D ≤ b)
    (hj : j*D ≤ 2*n+2) : j^2+4*j < E := by
  have hb' : 16 ≤ b := by
    by_contra! h
    have := Nat.pow_le_pow_left (show b ≤ 15 by omega) 3
    nlinarith
  have hd := Nat.pow_le_pow_left (show 15*b ≤ 16*D by omega) 2
  have h := Nat.mul_le_mul hd (show 15*b ≤ 16*E by omega)
  have hlow : 13*n^2 < E*D^2 := by nlinarith only [h, hl,show 0 < n^2 by positivity]
  have hu := Nat.mul_le_mul hj (hD'.trans hb)
  have hv := Nat.pow_le_pow_left hj 2
  have HH : (j^2+4*j)*D^2 < 13*n^2 := by nlinarith
  exact lt_of_not_ge (fun hh => (HH.trans hlow).not_ge (Nat.mul_le_mul_right _ hh))

private lemma large {n b k : ℕ} (hn : 300 < n) (ho : Odd n)
    (hk : 4 < k) (hp : IsPrimePow b ∨ IsPrimePow (b-1))
    (he : n^2 = b*(b-1)*k+1) : b^3 < 16*n^2 := by
  by_contra! hl
  have hb : b ≤ n := by
    by_contra! hh
    have hlow : n ≤ b-1 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul hh.le hlow) (show 1 ≤ k by omega)
    nlinarith
  have hbp : 1 < b := by
    by_contra! h
    rw [show b-1 = 0 by omega] at he
    nlinarith
  obtain ⟨D,E,hpp,hD,hD',hE,hpar⟩ : ∃ D E : ℕ, IsPrimePow D ∧ b ≤ D+1 ∧
      D ≤ b ∧ b ≤ E+1 ∧ ((D = b ∧ E = b-1) ∨ (D = b-1 ∧ E = b)) := by
    rcases hp with h|h
    · exact ⟨b,b-1,h,by omega,le_rfl,by omega,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b-1,b,h,by omega,by omega,by omega,Or.inr ⟨rfl,rfl⟩⟩
  have h0 : (n-1)*(n+1) = D*E*k := by
    rcases hpar with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> zify [show 1 ≤ n by omega] at he ⊢ <;>
      nlinarith only [he]
  have hd : D ∣ (n-1)*(n+1) := ⟨E*k,by rw [h0,mul_assoc]⟩
  obtain ⟨j,hj⟩ : ∃ j : ℕ, j*D = 2*(n-1) ∨ j*D = 2*(n+1) := by
    rcases side ho hpp hd with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨j,Or.inl (by rw [mul_comm,hj])⟩
    · exact ⟨j,Or.inr (by rw [mul_comm,hj])⟩
  have ht := ratio_small hn hl hb hD hE hD' (j:=j) (by omega)
  have hh : 4*E*k = j^2*D + 4*j ∨ 4*E*k + 4*j = j^2*D := by
    rcases hj with hj|hj
    · left
      apply Nat.eq_of_mul_eq_mul_left (show 0 < D by omega)
      zify [show 1 ≤ n by omega] at hj h0 ⊢
      nlinarith only [h0,hj,congrArg (· ^ 2) hj]
    · right
      apply Nat.eq_of_mul_eq_mul_left (show 0 < D by omega)
      zify [show 1 ≤ n by omega] at hj h0 ⊢
      nlinarith only [h0,hj,congrArg (· ^ 2) hj]
  have hdif : D+1=E ∨ E+1=D := by omega
  have ht' : j^2=4*k := by
    rcases lt_trichotomy (j^2) (4*k) with h|h|h
    · have hw := Nat.mul_le_mul_right E h
      rcases hdif with h'|h' <;> rcases hh with he'|he' <;>
        nlinarith only [hw,congrArg (· * j^2) h',ht,he',Nat.zero_le (4*j),Nat.zero_le (j^2)]
    · exact h
    · have hw := Nat.mul_le_mul_right E h
      rcases hdif with h'|h' <;> rcases hh with he'|he' <;>
        nlinarith only [hw,congrArg (· * j^2) h',ht,he',Nat.zero_le (4*j),Nat.zero_le (j^2)]
  have hj' : 4 < j := by nlinarith
  rcases hdif with h'|h' <;> rcases hh with he'|he' <;>
    nlinarith only [congrArg (· * j^2) h',congrArg (· * E) ht',he',
      Nat.mul_lt_mul_of_pos_right hj' (show 0 < j by omega),Nat.zero_le j]
-- Prime-power factors with large base or exponent force the cubic bound.
private def count (p e : ℕ) :=
  (p*p^e + (if Even e then p+2 else 2*p+1)) / (2*(p+1))

private lemma exact_count {p e : ℕ} (hp : p.Prime) (ho : Odd p) :
    count p e = a (p^e) := by
  unfold count
  rw [← cleared p e hp ho, Nat.mul_div_cancel_left _ (by positivity)]

private lemma third {p e : ℕ} (hp : p.Prime) (ho : Odd p) :
    p^e ≤ 3*a (p^e) := by
  have h3 := hp.two_le
  have h := cleared p e hp ho
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  nlinarith only [h, Nat.zero_le (if Even e then p+2 else 2*p+1),
    Nat.mul_le_mul_right (a (p^e)) h3]

private def weight (p : ℕ) := if p = 3 then 2 else 1

private lemma atomic {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 0 < e) :
    (p^e)^2 ≤ weight p * a (p^e)^3 := by
  have h3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  by_cases h : 27 ≤ p^e
  · have h' := Nat.pow_le_pow_left (third (e:=e) hp ho) 3
    have h'' := Nat.mul_le_mul_right ((p^e)^2) h
    have hw : 1 ≤ weight p := by unfold weight; split <;> omega
    exact le_trans (show (p^e)^2 ≤ a (p^e)^3 by nlinarith only [h',h''])
      (Nat.le_mul_of_pos_left _ hw)
  have h0 : p < 27 := lt_of_le_of_lt (Nat.le_pow he) (by omega)
  have he' : e < 3 := by
    by_contra! hh
    have hh' := (Nat.pow_le_pow_left h3 3).trans (Nat.pow_le_pow_right hp.pos hh)
    omega
  rw [← exact_count hp ho]
  have odd := Nat.odd_iff.mp ho
  revert odd
  interval_cases e <;> interval_cases p <;> decide

private def prodN (n : ℕ) (s : Finset ℕ) := ∏ p ∈ s, p^(n.factorization p)
private def prodA (n : ℕ) (s : Finset ℕ) := ∏ p ∈ s, a (p^(n.factorization p))

private lemma atom {n p : ℕ} (hn : n ≠ 0) (ho : Odd n) (hp : p ∈ n.primeFactors) :
    p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  exact ⟨pp,pp.odd_of_ne_two (by rintro rfl; exact ho.not_two_dvd_nat pd),
    pp.factorization_pos_of_dvd hn pd⟩

private lemma product_lower {n : ℕ} {s : Finset ℕ} (hn : n ≠ 0) (ho : Odd n)
    (hs : s ⊆ n.primeFactors) :
    prodN n s ^ 2 ≤ 2 * prodA n s ^ 3 := by
  have hw : (∏ p ∈ s, weight p) ≤ 2 := by
    by_cases h : 3 ∈ s
    · rw [← Finset.mul_prod_erase _ weight h]
      have ht : (∏ p ∈ s.erase 3, weight p) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        simp [weight,(Finset.mem_erase.mp hp).1]
      rw [ht]; simp [weight]
    · have ht : (∏ p ∈ s, weight p) = 1 := by
        apply Finset.prod_eq_one
        intro p hp
        simp [weight,show p ≠ 3 by rintro rfl; contradiction]
      omega
  unfold prodN prodA
  calc
    _ ≤ (∏ p ∈ s, weight p) * (∏ p ∈ s, a (p^n.factorization p))^3 := by
      rw [← Finset.prod_pow,← Finset.prod_pow,← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod' (s:=s)
      intro p hp
      obtain ⟨hpr,hpo,hpe⟩ := atom hn ho (hs hp)
      exact atomic hpr hpo hpe
    _ ≤ _ := Nat.mul_le_mul_right _ hw

private lemma combine {x y u v : ℕ}
    (hx : 32*x^2 ≤ y^3) (hu : u^2 ≤ 2*v^3) :
    16*(x*u)^2 ≤ (y*v)^3 := by
  have h := Nat.mul_le_mul_left (16*x^2) hu
  have h' := Nat.mul_le_mul_right (v^3) hx
  nlinarith only [h,h']

private lemma limited {n : ℕ} (hn : n ≠ 0) (ho : Odd n)
    (hl : a n ^ 3 < 16*n^2) (p : ℕ) (hp : p ∈ n.primeFactors) :
    p^(n.factorization p) < 864 ∧ n.factorization p < 7 := by
  obtain ⟨pp,po,pe⟩ := atom hn ho hp
  have hh : p^(n.factorization p) < 864 := by
    by_contra! hh
    have h : 32*(p^(n.factorization p))^2 ≤ a (p^(n.factorization p))^3 := by
      have h' := Nat.pow_le_pow_left (third (e:=n.factorization p) pp po) 3
      have h'' := Nat.mul_le_mul_right ((p^(n.factorization p))^2) hh
      nlinarith only [h',h'']
    have hc := combine h (product_lower hn ho (Finset.erase_subset p n.primeFactors))
    unfold prodN prodA at hc
    rw [Finset.mul_prod_erase n.primeFactors (fun p => p^n.factorization p) hp,
      Finset.mul_prod_erase n.primeFactors (fun p => a (p^n.factorization p)) hp,
      ← Nat.prod_primeFactors_pow_factorization hn,← prod_counts n hn] at hc
    omega
  refine ⟨hh,?_⟩
  by_contra! h
  have h3 : 3 ≤ p := by have := pp.two_le; have := Nat.odd_iff.mp po; omega
  have := (Nat.pow_le_pow_left h3 7).trans (Nat.pow_le_pow_right pp.pos h)
  omega
private def allowed : List ℕ :=
  ((List.range 864).filter (fun p => decide (3 ≤ p ∧ p % 2 = 1))).reverse

private def sieve (x y : ℕ) : List ℕ → Bool
  | [] => x ≤ 300 || (x^2-1) % (y*(y-1)) != 0
  | p::l =>
      32*x^2 ≤ y^3 ||
      (sieve x y l &&
        (List.range' 1 6).all (fun e =>
          p^e ≥ 864 || sieve (x*p^e) (y*count p e) l))

private lemma sieve_sound {n : ℕ} (hn : 300 < n) (ho : Odd n)
    (hl : a n ^ 3 < 16*n^2) (hd : a n*(a n-1) ∣ n^2-1)
    {x y : ℕ} {l : List ℕ} {s : Finset ℕ}
    (h : sieve x y l = true) (hs : s ⊆ n.primeFactors)
    (hc : ∀ p ∈ s, p ∈ l) (hx : n = x * prodN n s) (hy : a n = y * prodA n s) :
    False := by
  have hn0 : n ≠ 0 := by omega
  induction l generalizing x y s with
  | nil =>
    have he : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      exact fun p hp => List.not_mem_nil (hc p hp)
    subst s
    simp [prodN] at hx
    simp [prodA] at hy
    subst x y
    simp [sieve,not_le.mpr hn,Nat.mod_eq_zero_of_dvd hd] at h
  | cons p l ih =>
    have hw : y^3 < 32*x^2 := by
      by_contra! h'
      have hh := combine h' (product_lower hn0 ho hs)
      rw [← hx,← hy] at hh
      omega
    rw [sieve,Bool.or_eq_true,decide_eq_true_eq] at h
    have ht := h.resolve_left hw.not_ge
    rw [Bool.and_eq_true] at ht
    by_cases hp : p ∈ s
    · obtain ⟨hp',ho',_⟩ := atom hn0 ho (hs hp)
      obtain ⟨hb,he⟩ := limited hn0 ho hl p (hs hp)
      have he' := hp'.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (hs hp))
      have hh := List.all_eq_true.mp ht.2 (n.factorization p)
        (List.mem_range'_1.mpr (by omega))
      rw [Bool.or_eq_true,decide_eq_true_eq,exact_count hp' ho'] at hh
      apply ih (hh.resolve_left (not_le.mpr hb)) ((Finset.erase_subset p s).trans hs)
      · intro q hq
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
        exact (List.mem_cons.mp (hc q hmem)).resolve_left hne
      · rw [mul_assoc]
        unfold prodN at hx ⊢
        rw [Finset.mul_prod_erase s (fun t => t^n.factorization t) hp]
        exact hx
      · rw [mul_assoc]
        unfold prodA at hy ⊢
        rw [Finset.mul_prod_erase s (fun t => a (t^n.factorization t)) hp]
        exact hy
    · exact ih ht.1 hs (fun q hq =>
        (List.mem_cons.mp (hc q hq)).resolve_left (by rintro rfl; contradiction)) hx hy

private lemma finish {n k : ℕ} (hn : 300 < n) (ho : Odd n) (hk : 4 < k)
    (hp : IsPrimePow (a n) ∨ IsPrimePow (a n-1))
    (h : sieve 1 1 allowed = true) : n^2 ≠ a n*(a n-1)*k+1 := by
  intro he
  have hn0 : n ≠ 0 := by omega
  have hl := large hn ho hk hp he
  have hd : a n*(a n-1) ∣ n^2-1 := ⟨k,by rw [he,Nat.add_sub_cancel]⟩
  apply sieve_sound hn ho hl hd h (Finset.Subset.refl n.primeFactors)
  · intro p hp
    obtain ⟨hp',ho',he⟩ := atom hn0 ho hp
    have hb := (Nat.le_pow he).trans_lt (limited hn0 ho hl p hp).1
    have h3 : 3 ≤ p := by have := hp'.two_le; have := Nat.odd_iff.mp ho'; omega
    simp [allowed,hb,h3,Nat.odd_iff.mp ho']
  · rw [prodN,← Nat.prod_primeFactors_pow_factorization hn0,one_mul]
  · rw [prodA,← prod_counts n hn0,one_mul]

end OrdowskiPrimePower
open OrdowskiPrimePower

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_OeisA224_conjecture_R2_H2_R1.H2 := by
  intro n k hn _ ho _ hp hk _ _
  exact finish hn ho hk (Or.inr hp) (by decide +kernel)
