import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1

/-!
Fang, Theorem 1.1. Nine distinct primes, exact exponent 6 at 3, divisible by 7, no factor 5.

Order the nine prime powers and bound the third prime.
Propagate central subset-sum intervals across the prime powers.
An odd weird number in this region would have one of a short list of small
excesses. For each of them test prefix deficiency, the size bound,
the geometric upper bound for the remaining abundancy and exact
cofactor congruences. All finite tables are checked in the kernel.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below adapt the cited method to the possible third primes.
open Nat renaming Prime → pN, not_le → nL
open Bool renaming and_eq_true → aT, false_or → fO
open List renaming all_eq_true → lT, mem_cons → iC
open Nat renaming
  mul_le_mul → mB,
  mul_le_mul_left → mL,
  mul_le_mul_right → mR,
  pow_le_pow_left → pL,
  pow_le_pow_right → pR,
  le_of_succ_le → lS,
  le_self_pow → lP,
  mul_lt_mul_of_pos_right → ltR,
  mul_lt_mul_of_pos_left → ltL,
  mem_properDivisors → mP,
  lt_of_mul_lt_mul_right → ltM

namespace WeirdNineAtThree6
-- σ is the divisor sum and ψ computes it on prime powers.
-- IV certifies a family of intervals of attainable sums. K lists the
-- possible third primes. PC is the list of prime and exponent pairs.
-- b11, b13, b17 and b19 check the four blocks of the finite search.
open Nat renaming dvd_of_mem_primeFactors → dP
open Finset renaming sum_insert → sI, sdiff_subset → dS

open Bool renaming or_self → orB
open List renaming not_mem_nil → nnL, forall_mem_cons → fC
open Nat renaming gcd → gN, mul_mod → mM, sub_add_cancel → sC, le_of_dvd → leD, mul_pos → mulP, le_mul_of_pos_right → lM, mul_div_cancel_left → divCancel, dvd_of_mod_eq_zero → dvdMod

alias leLt := lt_of_le_of_lt
alias ltLe := lt_of_lt_of_le
alias mulA := mul_assoc
alias orF := or_false
alias leT := le_trans

abbrev σ (n : ℕ) := ∑ d ∈ n.divisors, d

def ψ (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => ψ p e + p ^ (e + 1)

lemma ψp (p e : ℕ) : 0 < ψ p e := by
  induction e with
  | zero => simp [ψ]
  | succ e ih => exact Nat.add_pos_left ih _

lemma ψlb (p e : ℕ) : p ^ e ≤ ψ p e := by
  cases e <;> simp [ψ]

lemma ψs (p e : ℕ) :
    ψ p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e <;> simp [ψ, Finset.sum_range_succ, *]

lemma sdP {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ (p ^ e) = ψ p e := by
  rw [σ, Nat.sum_divisors_prime_pow hp, ψs]

lemma ψn (p e : ℕ) :
    ψ p (e + 1) = 1 + p * ψ p e := by
  induction e with
  | zero => simp [ψ]
  | succ e ih =>
    conv_lhs => rw [ψ, ih]
    rw [ψ, Nat.mul_add, ← pow_succ', Nat.add_assoc]

lemma sdM {a b : ℕ} (h : Nat.Coprime a b) :
    σ (a * b) = σ a * σ b := by
  simpa [σ, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

lemma sdS {n : ℕ} (hn : 0 < n) :
    σ n = (∑ d ∈ n.properDivisors, d) + n := by
  rw [σ, ← Nat.insert_self_properDivisors hn.ne', sI Nat.self_notMem_properDivisors]
  omega

lemma ppC {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < σ n)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = σ n - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sdS hn
  refine ⟨hn, n.properDivisors \ T, dS, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := λ d : ℕ => d) hT
  omega

def IV (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

def ip (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

lemma vip {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : IV S acc) :
    IV S (ip iv acc) := by
  cases acc with
  | nil => simpa [ip, IV] using hiv
  | cons p tl =>
    rcases p with ⟨a,b⟩
    simp only [IV, fC] at hacc
    rw [ip]
    split <;> simp only [IV, fC]
    · refine ⟨?_, hacc.2⟩
      intro t h₁ h₂
      by_cases h : t ≤ b
      · exact hacc.1 t h₁ h
      · exact hiv t (by omega) (by omega)
    · exact ⟨hiv, hacc⟩

def imr : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => imr fuel xs [] (ip x acc)
  | fuel + 1, [], y :: ys, acc => imr fuel [] ys (ip y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then imr fuel xs (y :: ys) (ip x acc)
    else imr fuel (x :: xs) ys (ip y acc)

lemma vimr {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      IV S xs → IV S ys → IV S acc →
      IV S (imr fuel xs ys acc) := by
  intro fuel
  induction fuel with
  | zero =>
    simp only [imr, IV, List.forall_mem_append]
    exact λ _ _ _ h k r ↦ ⟨⟨h,k⟩,r⟩
  | succ n ih =>
    intro xs ys a hx hy ha
    cases xs <;> cases ys <;> simp only [imr]
    · exact ha
    all_goals try split
    all_goals
      apply ih <;> first | assumption | refine vip ?_ ha | skip
    all_goals
      simp only [IV, fC] at hx hy
      first | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2

def im (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (imr (xs.length + ys.length + 1) xs ys []).reverse

lemma vim {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : IV S xs) (hys : IV S ys) :
    IV S (im xs ys) :=
  λ j hj ↦ vimr _ xs ys [] hxs hys (λ _ h ↦ nomatch h) j (List.mem_reverse.mp hj)

def stI (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  im ivs (ivs.map λ iv ↦ (iv.1 + x, iv.2 + x))

lemma vsub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : IV A ivs) :
    IV B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

lemma vst {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : IV S ivs) :
    IV (insert x S) (stI ivs x) := by
  refine vim (vsub (Finset.subset_insert x S) h) ?_
  intro j hj t ht1 ht2
  obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
  obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
  refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
  rw [sI (λ u ↦ hx (hT u)), hs]; omega

def ssI : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stI (ssI xs) x

lemma vss : ∀ (l : List ℕ), l.Nodup → IV l.toFinset (ssI l)
  | [], _ => by
    intro j hj t h u
    obtain rfl := List.mem_singleton.mp hj
    exact ⟨∅, Finset.empty_subset _, by simp; omega⟩
  | x :: xs, h => by
    rw [ssI, List.toFinset_cons]
    exact vst (by simpa using (List.nodup_cons.mp h).1)
      (vss xs (List.nodup_cons.mp h).2)

def ctB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (λ iv ↦ ivs.any (λ iv0 ↦ decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

lemma vct {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : IV S ivs)
    (hc : ctB ivs' ivs = true) : IV S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (lT.mp hc iv hiv)
  simp only [aT, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

lemma cmb {A q B : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (λ v ↦ q * v), ?_, ?_⟩
  · intro x hx
    rw [mP]
    rcases Finset.mem_union.mp hx with hx | hx
    · have dx := (Nat.mem_divisors.mp (hU hx)).1.trans hAB
      exact ⟨dx.trans (dvd_mul_left B q),
        (leD hB dx).trans_lt (by simpa using ltR hq.one_lt hB)⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have h := mP.mp (hV hv)
      exact ⟨Nat.mul_dvd_mul_left q h.1, ltL h.2 hq.pos⟩
  · have hd : Disjoint U (V.image (λ v ↦ q * v)) := by
      rw [Finset.disjoint_left]
      intro x hx hv
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
      exact hqA ((dvd_mul_right q v).trans (Nat.mem_divisors.mp (hU hx)).1)
    rw [Finset.sum_union hd, Finset.sum_image
      (λ _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

lemma sMP {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    σ (A * q ^ j) = σ A * ψ q j := by
  rw [sdM
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sdP hq]

/- ### Subset sums grow along a coprime prime power (threshold 87) -/

def PP (A : ℕ) : Prop :=
  ∀ t, 87 ≤ t → t + 87 + A ≤ σ A → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

-- Geometric bounds restrict the third prime to this list.
def K : List ℕ := [11,13,17,19,23,29,31,37,41]

def O : ℕ → List ℕ
  | 11 => [2,5,6,26]
  | 13 => [2,5,6,15,18]
  | 17 => [2,5,6,14,15,23]
  | 19 => [2,5,6,14,15,18,42,45]
  | 23 => [2,5,6,14,15,18]
  | 29 => [2,5,6,14,15,18,23,26]
  | 31 => [2,5,6,14,15,18,23,26,45,54]
  | 37 => [2,5,6,14,15,18,23,26,42]
  | _ => [2,5,6,14,15,18,23,26,86]

def bad (w b : ℕ) : Bool := (O w).contains b

def shf (b : ℕ) : ℕ := if b = 6 ∨ b = 15 then 2 else 1

def shL (w : ℕ) : List ℕ := [1,3,7,9,21,27,63,81,w,3*w,7*w]

def sok (w : ℕ) : Bool :=
  decide (shL w).Nodup &&
    (shL w).all (λ d ↦ decide (5103*w % d = 0 ∧ d < 56133)) &&
    (List.range 87).all (λ b ↦ if bad w b then
      decide (bad w (b-shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2)
    else ctB [(b,b)] (ssI (shL w)))

set_option maxHeartbeats 4000000 in
lemma sTab : K.all sok = true := by decide +kernel

lemma sr {w : ℕ} (hw : w ∈ K) :
    ((shL w).Nodup ∧ ∀ d ∈ shL w, 5103*w % d = 0 ∧ d < 56133) ∧
    ∀ b < 87, (if bad w b then
      decide (bad w (b-shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2)
    else ctB [(b,b)] (ssI (shL w))) = true := by
  have hx := lT.mp sTab w hw
  simpa only [sok,aT,decide_eq_true_eq,lT,
    List.mem_range] using hx

lemma shOk {w : ℕ} (hw : w ∈ K) (b : ℕ) (hb : b < 87) (hh : bad w b = true) :
    bad w (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by
  simpa only [hh, if_true, decide_eq_true_eq] using (sr hw).2 b hb

lemma srep {w B b : ℕ} (hw : w ∈ K) (hP0 : 5103*w ∣ B) (hB : 56133 ≤ B)
    (hb : b < 87) (hbad : bad w b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨⟨hnd,hd⟩,ht⟩ := sr hw
  have hsub : (shL w).toFinset ⊆ B.properDivisors := by
    intro x hx
    obtain ⟨h0,h1⟩ := hd x (List.mem_toFinset.mp hx)
    exact mP.mpr ⟨dvd_trans (dvdMod h0) hP0, by omega⟩
  have h0 : ctB [(b,b)] (ssI (shL w)) = true := by
    simpa [hbad] using ht b hb
  exact vct (vsub hsub (vss _ hnd))
    h0 _ (List.mem_singleton_self _) b le_rfl le_rfl

lemma halfC {w A q B : ℕ} (hw : w ∈ K) (hA : 56133 ≤ A) (hP0 : 5103*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 173 + A ≤ σ A)
    (h2 : σ A + 174 * q + q * A ≤ q * σ A)
    (hmono : σ A + B ≤ σ B + A)
    (t : ℕ) (ht : 87 ≤ t)
    (ht2 : 2 * t + q * B ≤ σ A + q * σ B) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 87) q
  have hml := Nat.mod_lt (t - 87) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 87 ≤ a ∧ a ≤ 3 * q + 86 ∧
      (b < 87 → bad w b = false) ∧ q * b + 87 ≤ t := by
    by_cases hbad : (t - 87) / q < 87 ∧ bad w ((t - 87) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shOk hw _ hbad.1 hbad.2
      have hqs : q * shf ((t - 87) / q) ≤ q * 2 := mL q hb3
      have hqb : q * shf ((t - 87) / q) ≤ q * ((t - 87) / q) := mL q hb2
      have hsub : q * ((t - 87) / q - shf ((t - 87) / q)) =
          q * ((t - 87) / q) - q * shf ((t - 87) / q) := Nat.mul_sub _ _ _
      exact ⟨87 + (t - 87) % q + q * shf ((t - 87) / q), (t - 87) / q - shf ((t - 87) / q),
        by omega, by omega, by omega, λ _ ↦ hb1, by omega⟩
    · refine ⟨87 + (t - 87) % q, (t - 87) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad w ((t - 87) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 87 with hb | hb
    · exact srep hw (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * σ B < q * (b + 87 + B) :=
        ltL (by omega) hq.pos
      have e2 : q * (σ A + B) ≤ q * (σ B + A) :=
        mL q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := cmb hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

lemma step {w A q : ℕ} (hw : w ∈ K) (hA : 56133 ≤ A) (hP0 : 5103*w ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 173 + A ≤ σ A)
    (h2 : σ A + 174 * q + q * A ≤ q * σ A) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := ψlb q j
    have hBpos : 0 < A * q ^ j := mulP (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := lM A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sMP hq hqA j
    have hσN : σ (A * q ^ (j + 1)) =
        σ A + q * σ (A * q ^ j) := by
      rw [sMP hq hqA (j + 1), ψn, hσB]; ring
    have hsA := sdS (show 0 < A by omega)
    have hAσ : A ≤ σ A := by omega
    have hmono : σ A + A * q ^ j ≤ (σ (A * q ^ j)) + A := by
      rw [hσB]
      have k1 : σ A * q ^ j ≤ σ A * ψ q j :=
        mL _ hXY
      have k2 : (σ A - A) * 1 ≤ (σ A - A) * q ^ j :=
        mL _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ σ A * q ^ j := mR _ hAσ
      omega
    have hsN := sdS (show 0 < A * q ^ (j + 1) by rw [hN]; exact mulP hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        σ A + q * σ (A * q ^ j)
    · exact halfC hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := halfC hw hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        (σ A + q * (σ (A * q ^ j)) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, dS, ?_⟩
      have := Finset.sum_sdiff (f := λ d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1730/1000 -/

lemma grow' {w A q : ℕ} (hw : w ∈ K) (hA : 56133 ≤ A) (hP0 : 5103*w ∣ A) (hP : PP A)
    (hr : 1730 * A ≤ 1000 * σ A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 173 + A ≤ σ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1730 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) := by
  have h2 : σ A + 174 * q + q * A ≤ q * σ A := by
    have k1 : q * (1730 * A) ≤ q * (1000 * σ A) := mL q hr
    have k2 : 13 * σ A ≤ q * σ A := mR _ hlo
    have k3 : q * 56133 ≤ q * A := mL q hA
    have e1 : q * (1730 * A) = 1730 * (q * A) := by ring
    have e2 : q * (1000 * σ A) = 1000 * (q * σ A) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hw hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sMP hq hqA e]
  calc 1730 * (A * q ^ e) = (1730 * A) * q ^ e := by ring
    _ ≤ (1000 * σ A) * q ^ e := mR _ hr
    _ ≤ (1000 * σ A) * ψ q e := mL _ (ψlb q e)
    _ = 1000 * (σ A * ψ q e) := by ring

lemma grow {w A q : ℕ} (hw : w ∈ K) (hA : 56133 ≤ A) (hP0 : 5103*w ∣ A) (hP : PP A)
    (hr : 1730 * A ≤ 1000 * σ A)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 5 * q + 300 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1730 * (A * q ^ e) ≤ 1000 * σ (A * q ^ e) :=
  grow' hw hA hP0 hP hr hq hqA hlo (by omega) e

def db : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && db (y :: ys)
  | _ => true

lemma dbLt : ∀ {x : ℕ} {l : List ℕ}, db (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [db, aT, Nat.blt_eq] at h
    rcases iC.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (dbLt h.2 z hz) h.1

lemma dbN : ∀ {l : List ℕ}, db l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨λ hx ↦ lt_irrefl x (dbLt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [db, aT] at h
      exact dbN h.2

def md : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (λ y ↦ Nat.blt x y) ++ x :: md xs (ys.dropWhile (λ y ↦ Nat.blt x y))

def pd (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => md (L.map (λ d ↦ d * p ^ (a + 1))) (pd p L a)

def ds (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (λ pe acc ↦ pd pe.1 acc pe.2) [1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/239d1aef4f58100cd864b100c7289cb969a4fa30/proofs/Erdos470.erdos_470.variants.odd_weird_prime_div.R2.H2.R1.H2.R1.H1.lean#L859-L870 (via LTS Wiki)
lemma ssi {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [sI (λ h ↦ hv (ht h)), hs]
    omega

-- The sorted tail of small divisors supplies an initial interval.
-- A larger divisor may extend it whenever the translated interval touches it.
def bi : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, high =>
    if x ≤ 189 then ctB [(87,high)] (ssI (x::xs))
    else decide (87+x ≤ high-x+1) && bi xs (high-x)

lemma biOk {xs : List ℕ} {high : ℕ} (hd : xs.Nodup)
    (hc : bi xs high = true) :
    ∀ t, 87 ≤ t → t ≤ high → ∃ U ⊆ xs.toFinset, ∑ d ∈ U, d = t := by
  induction xs generalizing high with
  | nil => simp [bi] at hc
  | cons x xs ih =>
    rw [bi] at hc
    split at hc
    · exact vct (vss _ hd) hc _ (List.mem_singleton_self _)
    · rw [aT] at hc
      obtain ⟨htouch,htail⟩ := hc
      obtain ⟨hx,hnd⟩ := List.nodup_cons.mp hd
      intro t ht ht'
      rw [List.toFinset_cons]
      exact ssi (by simpa using hx : x ∉ xs.toFinset)
        (ih hnd htail) (of_decide_eq_true htouch) t ht (by omega)

def bOk (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  db (ds fs) &&
  ((ds fs).filter (λ d ↦ decide (d < P))).all (λ d ↦ decide (P % d = 0)) &&
  (decide (S < P + 174) ||
    bi ((ds fs).filter (λ d ↦ decide (d < P))) (S - P - 87)) &&
  decide (1730 * P ≤ 1000 * S)

lemma ppB {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : σ P = S)
    (hok : bOk P S fs = true) : PP P ∧ 1730 * P ≤ 1000 * σ P := by
  unfold bOk at hok
  simp only [aT, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ((ds fs).filter (λ d ↦ decide (d < P))).toFinset ⊆ P.properDivisors := by
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (lT.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact mP.mpr ⟨dvdMod h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · obtain ⟨U,hu,hs⟩ := biOk ((dbN hnd).filter _) hc t ht (by omega)
    exact ⟨U,hu.trans hv,hs⟩

lemma ndM {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  λ h ↦ ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

lemma ndP {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  λ h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
structure CV (w A S : ℕ) : Prop where
  lower : 56133 ≤ A
  member : w ∈ K
  factor : 5103*w ∣ A
  total : σ A = S
  interval : PP A
  ratio : 1730 * A ≤ 1000 * σ A

lemma extC {w A S p : ℕ} (h : CV w A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (e : ℕ) (hlo : 13 ≤ p := by omega) (hsize : 5*p+300 ≤ A := by omega) :
    CV w (A * p^e) (S * ψ p e) := by
  have hs := grow h.member h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (lM _ (pow_pos hp.pos _)), h.member, h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sMP hp hnd e, h.total]

lemma sg {w n : ℕ} (hc : w ∈ K) (hn : 56133 ≤ n) (hd : 5103*w ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ O w, σ n = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sdS (show 0 < n by omega)
  let e := σ n - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 87 with h | h
    · apply srep hc hd hn h
      by_contra he
      have hb : e ∈ O w := List.contains_iff_mem.mp (show bad w e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact ppC (by omega) (by omega) hU hsum

def whl : ℕ := 2 * 3 * 5 * 7 * 11

def wd : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 71 * 73 * 79 * 83 * 89 * 97 * 101 * 103 * 107 * 109 * 113 * 127

-- Euclidean coefficient, checked by the congruence in residueTest.
def cf (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else cf m k y (x % y) v (u + m - (x / y * v) % m)

lemma whOk {q : ℕ} (hq : q.Prime) (hl : 13 ≤ q) : whl.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold whl
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 13 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (leD h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

set_option maxHeartbeats 750000 in
lemma wdOk {q : ℕ} (hq : q.Prime) (hl : 128 ≤ q) : wd.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wd
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 128 → ¬ q ∣ i :=
    λ _ h k d ↦ Nat.not_le_of_lt k (Nat.le_trans hl (leD h d))
  simp (disch := decide) only [nd, or_self, not_false_eq_true]

def sc (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && sc f n

lemma scOk {f : ℕ → Bool} {n : ℕ} (h : sc f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sc, aT] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

-- If U is the final prime power and V is its divisor sum then
-- V-1 is the prime times V-U. This gives an exact divisibility test.
def rejP (r R T e : ℕ) : Bool :=
  let U := R/r^e
  let V := T/ψ r e
  R % r^e != 0 || T % ψ r e != 0 || decide (V ≤ U) || (V-1) % (V-U) != 0

-- The smaller of the final two primes lies between R/(T-R) and 2*T/(T-R).
def ex2 (lo R T : ℕ) : Bool :=
  let cap := 2*T/(T-R)
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  lo != 0 && decide (R < T) && decide (cap < 16000) &&
    ((decide (128 ≤ lo) && gN wd R != 1) ||
      sc (λ j ↦
        let r := l+2*j
        R % r != 0 || sc (λ d ↦ rejP r R T (d+1)) 7) ((cap+2-l)/2))

-- A Bézout coefficient w with 2*A*w = g modulo S, for g = gcd(2*A,S),
-- forces g*R = -t*w modulo S. Check the coefficient before using it.
def rej (lo A S t g x : ℕ) : Bool :=
  let R := x / g
  decide (g * (10^21 / A) < x) || x % g != 0 || (2*A*R+t) % S != 0 ||
    gN whl R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0) || ex2 lo R ((2*A*R+t)/S)

def rtB (lo A S t : ℕ) : Bool :=
  let g := gN (2*A) S
  let w := cf S 90 (2*A) S 1 0
  let m := (t*w) % S
  let n := (g * (10^21 / A) + S) / S
  t % g != 0 || (decide (n ≤ if lo = 0 then 128 else 512) && (2*A*w % S == g % S) &&
    sc (λ j ↦ rej lo A S t g (S*(j+1)-m)) n)

def Cl (R T : ℕ) : Prop :=
  whl.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

lemma clM {R T U V : ℕ} (h : Cl R T) (k : Cl U V) :
    Cl (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [mM, h1, h2]
    · right; rw [mM, h2, mul_zero, Nat.zero_mod]
  · right; rw [mM, h1, zero_mul, Nat.zero_mod]

lemma clP {p : ℕ} (hp : p.Prime) (i : ℕ) (h : 13 ≤ p := by omega) :
    Cl (p^i) (ψ p i) := by
  refine ⟨(whOk hp h).pow_right i, ?_⟩
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with he | he <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · left; rw [Nat.pow_mod, hp4, one_pow]; decide
  · have aux : (p^i % 4 = 1 ∧ ψ p i % 4 = 1) ∨
        (p^i % 4 = 3 ∧ ψ p i % 4 = 0) := by
      induction i with
      | zero => simp [ψ]
      | succ i ih =>
        rw [pow_succ, ψn]
        rcases ih with ⟨hi, hs⟩ | ⟨hi, hs⟩
        · right
          rw [mM, hi, hp4, Nat.add_mod, mM p, hp4, hs]
          decide
        · left
          rw [mM, hi, hp4, Nat.add_mod, mM p, hp4, hs]
          decide
    exact aux.imp And.left And.right

lemma rtF {lo A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Cl R T)
    (h : S*T = 2*A*R+t) (hxtra : ex2 lo R T = false) : rtB lo A S t = false := by
  let g := gN (2*A) S
  let w := cf S 90 (2*A) S 1 0
  let m := t*w % S
  have hg : gN (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg ht
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : rej lo A S t g (g * R) = false := by
    have hcop : gN whl R = 1 := hw.1
    have H := Nat.not_lt.mpr (mL g hcap)
    simp only [rej, divCancel _ hg0, hcop, bne_self_eq_false,
      Nat.mod_eq_zero_of_dvd (dvd_mul_right g R), Nat.mod_eq_zero_of_dvd (dvd_mul_right S T),
      decide_eq_false H, fO, ← h, divCancel _ hs, hxtra, Bool.or_false]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : rtB lo A S t = true := by simpa using he
  simp only [rtB, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, fO,
    aT, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨-, hco⟩, hscan⟩ := hx
  have hco' : 2*A*w ≡ g [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ g * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  have hm0 := mulP hg0 hr
  have hlim := mL g hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    simp only [this, mul_zero] at hk
    omega
  have hk1 : k ≤ (g * (10^21 / A) + S) / S := by
    rw [Nat.le_div_iff_mul_le hs, mul_comm k]
    omega
  have hj := scOk hscan (i := k-1) (show k-1 < (g * (10^21 / A) + S) / S by omega)
  change rej lo A S t g (S*(k-1+1)-m) = true at hj
  rw [sC hk0, ← hk, Nat.add_sub_cancel, hre] at hj
  contradiction

def first (i w j k b : ℕ) := 729 * 7^i * w^j * k^b
def fS (i w j k b : ℕ) :=
  1093 * ψ 7 i * ψ w j * ψ k b

def sd (i w j : ℕ) := 729 * 7^i * w^j
def sS (i w j : ℕ) := 1093 * ψ 7 i * ψ w j

def trL (i w j : ℕ) := bOk (sd i w j) (sS i w j) [(3,6),(7,i),(w,j)]

lemma seS {w : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (i j : ℕ) :
    σ (sd i w j) = sS i w j := by
  have h7 : pN 7 := by decide
  have hnw : ¬ w ∣ 729 * 7^i := by
    rw [show (729 : ℕ) = 3^6 by decide]
    exact ndM hw (ndP hw (by decide : pN 3) (by omega))
      (ndP hw h7 (by omega))
  have hpow : σ (729 : ℕ) = 1093 := by
    rw [show (729 : ℕ) = 3^6 by decide, sdP (by decide : pN 3)]
    decide
  rw [sd, sS, sMP hw hnw j, sMP (A := 729) h7 (by decide) i, hpow]

lemma sdF {w p : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (hp : p.Prime)
    (hl : w < p) (i j : ℕ) : ¬ p ∣ sd i w j := by
  unfold sd
  rw [show (729 : ℕ) = 3^6 by decide]
  exact ndM hp (ndM hp (ndP hp (by decide : pN 3) (by omega))
    (ndP hp (by decide : pN 7) (by omega)))
    (ndP hp hw (by omega))

lemma firS {w k : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w)
    (hk : k.Prime) (hk0 : w < k) (i j b : ℕ) :
    σ (first i w j k b) = fS i w j k b := by
  change σ (sd i w j * k^b) = sS i w j * ψ k b
  rw [sMP hk (sdF hw hw0 hk hk0 i j) b, seS hw hw0]

lemma scV {i w j : ℕ} (hw : w.Prime) (hw0 : 11 ≤ w) (hmem : w ∈ K)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (ht : trL i w j = true) :
    CV w (sd i w j) (sS i w j) := by
  have hs := seS hw hw0 i j
  have hp := ppB hs ht
  have hd : 5103*w ∣ sd i w j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 729) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self w (by omega : j ≠ 0))
  have hpos : 0 < sd i w j := by unfold sd; positivity
  exact ⟨(mL 5103 hw0).trans (leD hpos hd),hmem,hd,hs,hp.1,hp.2⟩

def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || rtB (if m = 2 then p else 0) A S t

def bl (A S m v : ℕ) : Bool := decide (S*v^m ≤ 2*A*(v-1)^m)

def outB (A S m n : ℕ) : Bool :=
  decide (10^21 ≤ A * n^m) || bl A S m n

-- The final upper bound is always checked in expand.
def sk (A S m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | fuel+1, l, u =>
    let mid := (l+u)/2
    if outB A S m mid then sk A S m fuel l mid else sk A S m fuel mid u

def low (A S lo : ℕ) : ℕ := max lo (S / (2*A-S) + 1)

def xp (A S m lo : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  let cap := max 2 (sk A S m 11 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  outB A S m cap && sc (λ j ↦
    let p := l+2*j
    gN whl p != 1 || (decide (128 ≤ p) && gN wd p != 1) ||
      outB A S m p ||
      sc (λ d ↦ f p (A * p^(d+1)) (S * ψ p (d+1)))
        (if 10^21 ≤ A * p^(m+1) then 1 else 8)) ((cap+1-l)/2)

-- Partition the most expensive rows by the fourth, fifth and sixth
-- primes. The proof selects the remainders of the actual primes, so
-- the split does not require a primality assumption on a computed list.
def pts (w i : ℕ) : ℕ :=
  if i = 1 ∧ (w = 11 ∨ w = 19) then 8 else 1

def cks (w i : ℕ) : ℕ :=
  if i = 1 ∧ (w = 11 ∨ w = 19) then 4 else 1

def aQ (w i y t q A S : ℕ) : Bool :=
  q/2 % cks w i != y || cut A S t 3 (q+2) ||
    xp A S 3 (q+2) (λ r X Y ↦ bl X Y 2 (r+2) || cut X Y t 2 (r+2))

def aP (w i z y k t p A S : ℕ) : Bool :=
  let l := max 19 (p+2)
  (k+p/2) % pts w i != z || cut A S t 4 l || xp A S 4 l (aQ w i y t)

def row (w i z y k A S : ℕ) : Bool :=
  let l := max 17 (k+2)
  (O w).all (λ t ↦ cut A S t 5 l || xp A S 5 l (aP w i z y k t))

def rS (i w j z y : ℕ) : Bool :=
  let A := sd i w j
  let S := sS i w j
  decide (10^21 ≤ A * (13*17*19*23*29*31)) ||
    (bl A S 6 256 && xp A S 6 (max 13 (w+2)) (row w i z y))

def rC (w i z y : ℕ) : Bool :=
  sc (λ j ↦ rS i w (j+1) z y) 8

def rG (w i z : ℕ) : Bool :=
  sc (rC w i z) (cks w i)

def rF (w i : ℕ) : Bool :=
  sc (rG w i) (pts w i)

def sF (w i : ℕ) : Bool :=
  sc (λ j ↦ decide (10^21 ≤ sd i w (j+1) * (13*17*19*23*29*31)) || trL i w (j+1)) 8

def sB (w : ℕ) : Bool :=
  sc (λ i ↦ sF w (i+1)) 10

def sbK (w : ℕ) : Bool :=
  sc (λ i ↦ rF w (i+1)) 10

lemma scI {f : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → f i = true) :
    sc f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sc, aT]
    exact ⟨h n (by omega), ih (λ i hi ↦ h i (by omega))⟩

-- Separate kernel declarations keep the interval computations independent.

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma sbo {w : ℕ} (hm : w ∈ K) : sB w = true := by
  simp only [K, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold sB
    apply scI
    intro i hi
    change i < 10 at hi
    interval_cases i <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma r11 : rF 11 1 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 8 at hr
  interval_cases r
  all_goals
    unfold rG
    apply scI
    intro y hy
    change y < 4 at hy
    interval_cases y <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma b11 : sbK 11 = true := by
  unfold sbK
  apply scI
  intro i hi
  change i < 10 at hi
  interval_cases i
  · exact r11
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma b13 : sbK 13 = true := by
  unfold sbK
  apply scI
  intro i hi
  change i < 10 at hi
  interval_cases i <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma b17 : sbK 17 = true := by
  unfold sbK
  apply scI
  intro i hi
  change i < 10 at hi
  interval_cases i <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma r19 : rF 19 1 = true := by
  unfold rF
  apply scI
  intro r hr
  change r < 8 at hr
  interval_cases r
  all_goals
    unfold rG
    apply scI
    intro y hy
    change y < 4 at hy
    interval_cases y <;> decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma b19 : sbK 19 = true := by
  unfold sbK
  apply scI
  intro i hi
  change i < 10 at hi
  interval_cases i
  · exact r19
  all_goals decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 44000000 in
lemma sOk {w : ℕ} (hm : w ∈ K) : sbK w = true := by
  simp only [K, iC, nnL, orF] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b11
  · exact b13
  · exact b17
  · exact b19
  all_goals decide +kernel

lemma dfp {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : σ A = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (mP.mpr ⟨dvd_mul_right _ _, by simpa using ltL hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sdS hp
  omega

lemma ctF {w A S t R T m p : ℕ}
    (hA : CV w A S) (ht : 0 < t) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Cl R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient)
    (hxtra : ex2 (if m = 2 then p else 0) R T = false)
    (hbase : 1 < p := by omega) (hm : m ≠ 0 := by decide) : cut A S t m p = false := by
  have hR := ltLe (one_lt_pow₀ hbase hm) hpow
  have hp : 0 < A := ltLe (by decide : 0 < 56133) hA.lower
  have hdef := dfp hp hR hA.total hd
  have hsplit := sdS hp
  rw [hA.total] at hsplit
  have hn := rtF hp (by omega : 0 < S) ht (by omega) hc hw h hxtra
  have hsm := leLt (mL A hpow) hc
  simp only [cut, decide_eq_false (nL.mpr hsm), decide_eq_false (nL.mpr hdef), hn,
    orB]

lemma gB {u p : ℕ} (hu : 2 ≤ u) (hp : u ≤ p) (e : ℕ) :
    (u-1) * ψ p e + 1 ≤ u * p^e := by
  induction e with
  | zero => simp only [ψ, pow_zero, mul_one]; omega
  | succ e ih =>
    rw [ψn, pow_succ]
    have he : u - 1 + 1 = u := by omega
    calc
      _ = (u-1+1) + ((u-1) * ψ p e) * p := by ring
      _ ≤ p + ((u-1) * ψ p e) * p := Nat.add_le_add_right (by omega) _
      _ = ((u-1) * ψ p e + 1) * p := by ring
      _ ≤ _ := by rw [← mulA]; exact mR p ih

def RC (v n N T : ℕ) : Prop :=
  2 ≤ v ∧ (v-1)^n * T ≤ v^n * N

lemma cL (p e : ℕ) {v : ℕ} (hv : 2 ≤ v) (hp : v ≤ p) :
    RC v 1 (p^e) (ψ p e) :=
  ⟨hv, by simpa only [pow_one] using lS (gB hv hp e)⟩

lemma cM (p e : ℕ) {v n N T : ℕ} (hp : v ≤ p) (b : RC v n N T) :
    RC v (n+1) (p^e * N) (ψ p e * T) := by
  refine ⟨b.1, ?_⟩
  convert mB (lS (gB b.1 hp e)) b.2 using 1 <;> ring

lemma cLt {A S v n N T : ℕ} (b : RC v n N T) (h : 2*A*N < S*T) :
    bl A S n v = false := by
  have hv := b.1
  have bound : (2*A*(v-1)^n)*N < (S*v^n)*N := by
    calc
      _ = 2*A*N * (v-1)^n := by ring
      _ < S*T * (v-1)^n := ltR h (pow_pos (by omega) _)
      _ ≤ _ := by convert mL S b.2 using 1 <;> ring
  exact decide_eq_false (Nat.not_le.mpr (ltM bound))

lemma cA {A S v n N T t : ℕ} (b : RC v n N T) (ht : 0 < t)
    (h : S*T = 2*A*N + t) : bl A S n v = false :=
  cLt b (by omega)

lemma rPF {r s f g : ℕ} (hr : r.Prime) (hg : 0 < g) :
    rejP r (r^f * s^g) (ψ r f * ψ s g) f = false := by
  have hv : s^g < ψ s g ∧ (ψ s g - 1) % (ψ s g - s^g) = 0 := by
    cases g with
    | zero => omega
    | succ g =>
      have h1 : ψ s (g+1) = ψ s g + s^(g+1) := by rw [ψ]
      have h2 := ψn s g
      have h3 := ψp s g
      refine ⟨by omega, ?_⟩
      rw [show ψ s (g+1) - 1 = s * ψ s g by omega,
        show ψ s (g+1) - s^(g+1) = ψ s g by omega]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  simp only [rejP, divCancel _ (pow_pos hr.pos f),
    divCancel _ (ψp r f), Nat.mod_eq_zero_of_dvd (dvd_mul_right (r^f) (s^g)),
    Nat.mod_eq_zero_of_dvd (dvd_mul_right (ψ r f) (ψ s g)), hv.2,
    decide_eq_false (nL.mpr hv.1), bne_self_eq_false, orB]

set_option maxHeartbeats 800000 in
lemma e2F {lo r s f g : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hlo : 23 ≤ lo) (hr0 : lo ≤ r) (hrs : r ≤ s) (hf : 0 < f) (hf' : f ≤ 7) (hg : 0 < g) :
    ex2 lo (r^f * s^g) (ψ r f * ψ s g) = false := by
  let R := r^f * s^g
  let T := ψ r f * ψ s g
  have hr2 := hr.two_le
  have hprod := mB (lS (gB hr2 le_rfl f))
    (lS (gB hr2 hrs g))
  have hmul : (r-1)^2*T ≤ r^2*R := by
    unfold T R
    convert hprod using 1 <;> ring
  have heq : (r-1)^2 + 2*r = r^2+1 := by
    have h1 : r-1+1 = r := by omega
    nlinarith
  have hsub : r*T ≤ r*R + 2*T := by
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    calc
      r*(r*T) = r^2*T := by ring
      _ ≤ ((r-1)^2 + 2*r)*T := mR T (by omega)
      _ ≤ r*(r*R + 2*T) := by
        rw [add_mul]
        convert Nat.add_le_add_right hmul (2*r*T) using 1
        ring
  by_contra h
  have hh : ex2 lo R T = true := by simpa using h
  simp only [ex2, aT, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨-,ht⟩,-⟩,hsn⟩ := hh
  have hcap : r ≤ 2*T/(T-R) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_sub]; omega)
  have hdiv : r ∣ R := (dvd_pow_self r (by omega : f ≠ 0)).mul_right _
  have hw' : (decide (128 ≤ lo) && gN wd R != 1) = false := by
    by_cases h : 128 ≤ lo
    · have hcop : gN wd R = 1 := ((wdOk hr (by omega)).pow_right f).mul_right
        ((wdOk hs (by omega)).pow_right g)
      simp [hcop]
    · simp [h]
  rw [hw', fO] at hsn
  have hsmall : (r+1)*r^f ≤ r*ψ r f := by
    cases f with
    | zero => omega
    | succ e =>
      rw [ψ, mul_add r, add_mul, one_mul, add_comm (r * r^(e+1)), pow_succ' r e]
      exact Nat.add_le_add_right (mL r (ψlb r e)) _
  have hbound : (r+1)*R ≤ r*T := by
    unfold R T
    rw [← mulA, ← mulA]
    exact mB hsmall (ψlb s g)
  have hlower : R / (T-R) ≤ r := by
    rw [add_mul, one_mul] at hbound
    apply Nat.div_le_of_le_mul
    rw [mul_comm, Nat.mul_sub]
    omega
  let l := 2 * (max lo (R/(T-R)) / 2) + 1
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hl : l ≤ r := by unfold l; omega
  have hx := scOk hsn (i := (r-l)/2) (show (r-l)/2 < (2*T/(T-R)+2-l)/2 by omega)
  have he : 2 * (max lo (R/(T-R)) / 2) + 1 + 2*((r-l)/2) = r := by unfold l; omega
  simp only [he, Nat.mod_eq_zero_of_dvd hdiv, bne_self_eq_false, fO] at hx
  have hd := scOk hx (i := f-1) (by omega)
  rw [sC hf] at hd
  exact Bool.false_ne_true ((rPF (f := f) hr hg).symm.trans hd)

lemma loO {A S p e : ℕ} (he : 1 ≤ e)
    (h : S * ψ p e < 2 * (A * p^e)) : S / (2*A-S) + 1 ≤ p := by
  have hs : S < 2*A := ltM
    (leLt (mL S (ψlb p e)) (by rwa [mulA]))
  cases e with
  | zero => omega
  | succ e =>
    have h1 : (p+1) * p^e ≤ ψ p (e+1) := by
      rw [ψ, add_mul, one_mul, mul_comm p, ← pow_succ, add_comm]
      exact Nat.add_le_add_right (ψlb p e) _
    have hmul : S*(p+1) * p^e < 2*A*p * p^e := by
      rw [mulA S, mulA (2*A), ← pow_succ', mulA]
      exact leLt (mL S h1) h
    have h2 : S*(p+1) < 2*A*p := ltM hmul
    change S / (2*A-S) < p
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub, mul_comm p (2*A), mul_comm p S]
    rw [mul_add, mul_one] at h2
    omega

lemma xpO {A S m lo p e : ℕ} {f : ℕ → ℕ → ℕ → Bool}
    (ht : xp A S m lo f = true) (hp : p.Prime) (hl : 13 ≤ p)
    (hlo : lo ≤ p) (hs : A * p^m < 10^21) (hm : 0 < m)
    (hgeo : ∀ v, 2 ≤ v → v ≤ p → bl A S m v = false)
    (he : 1 ≤ e) (he' : e ≤ 8)
    (hnext : S * ψ p e < 2 * (A * p^e))
    (hsize : A * p^e * p^(m-1) < 10^21) :
    f p (A * p^e) (S * ψ p e) = true := by
  let cap := max 2 (sk A S m 11 2 32768)
  let l := 2 * (low A S lo / 2) + 1
  have hcap2 : 2 ≤ cap := le_max_left _ _
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hlow : low A S lo ≤ p := max_le hlo (loO he hnext)
  have hl' : l ≤ p := by unfold l; omega
  simp only [xp, aT] at ht
  have hout : ∀ v, 2 ≤ v → v ≤ p → outB A S m v = false := by
    intro v hv hvp
    have hsm := leLt (mL A (pL hvp m)) hs
    simp only [outB, decide_eq_false (nL.mpr hsm), hgeo v hv hvp, orB]
  have hcap : p < cap := by
    by_contra! h
    have hx := hout cap hcap2 h
    exact Bool.false_ne_true (hx.symm.trans ht.1)
  have hx := scOk ht.2 (i := (p-l)/2) (show (p-l)/2 < (cap+1-l)/2 by omega)
  have hw : gN whl p = 1 := whOk hp hl
  have hw' : (decide (128 ≤ p) && gN wd p != 1) = false := by
    by_cases h : 128 ≤ p
    · have hh : gN wd p = 1 := wdOk hp h
      simp [hh]
    · simp [h]
  have heq : 2*(low A S lo / 2)+1 + 2*((p-l)/2) = p := by unfold l; omega
  simp only [heq, hout p (by omega) le_rfl, hw, hw', bne_self_eq_false, fO] at hx
  have hcount : e ≤ if 10^21 ≤ A * p^(m+1) then 1 else 8 := by
    split
    · rename_i h
      by_contra! hh
      have hb := mL A
        (pR hp.pos (show m+1 ≤ e + (m-1) by omega))
      rw [pow_add p e (m-1), ← mulA] at hb
      exact (Nat.not_lt.mpr (h.trans hb)) hsize
    · exact he'
  have hd := scOk hx (i := e-1) (by omega)
  rwa [sC he] at hd

-- At 43 or above the geometric bounds for seven consecutive
-- possible primes already give a total ratio strictly less than 2.
set_option maxHeartbeats 1800000 in
lemma fcL {i w j k b p q r s u d e f g h : ℕ}
    (hw : w.Prime) (hw0 : 11 ≤ w) (hk : k.Prime)
    (hp : p.Prime) (hq : q.Prime) (_hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hkw : w+2 ≤ k) (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q)
    (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hbig : 2 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) <
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h) :
    w ∈ K := by
  have hwLimit : w < 43 := by
    by_contra! hz
    have hk47 : 47 ≤ k := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 47 → 45 ≤ n → ¬ pN n) k hl (by omega) hk
    have hp53 : 53 ≤ p := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 53 → 49 ≤ n → ¬ pN n) p hl (by omega) hp
    have hq59 : 59 ≤ q := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 59 → 55 ≤ n → ¬ pN n) q hl (by omega) hq
    have hr61 : 61 ≤ r := by omega
    have hs67 : 67 ≤ s := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 67 → 63 ≤ n → ¬ pN n) s hl (by omega) hs
    have hu71 : 71 ≤ u := by
      by_contra! hl
      exact (by decide +kernel : ∀ n, n < 71 → 69 ≤ n → ¬ pN n) u hl (by omega) hu
    have t7 := lS (gB (by decide : 2 ≤ 7) (by omega : 7 ≤ 7) i)
    have tw := lS (gB (by decide : 2 ≤ 43) (by omega : 43 ≤ w) j)
    have tk := lS (gB (by decide : 2 ≤ 47) (by omega : 47 ≤ k) b)
    have tp := lS (gB (by decide : 2 ≤ 53) (by omega : 53 ≤ p) d)
    have tq := lS (gB (by decide : 2 ≤ 59) (by omega : 59 ≤ q) e)
    have tr := lS (gB (by decide : 2 ≤ 61) (by omega : 61 ≤ r) f)
    have ts := lS (gB (by decide : 2 ≤ 67) (by omega : 67 ≤ s) g)
    have tu := lS (gB (by decide : 2 ≤ 71) (by omega : 71 ≤ u) h)
    have hprod := (mB (mB (mB (mB (mB (mB (mB t7 tw) tk) tp) tq) tr) ts) tu)
    have hupper : 7064972307993600 * (fS i w j k b * ψ p d * ψ q e *
        ψ r f * ψ s g * ψ u h) ≤
        14030572206612409 * (first i w j k b * p^d * q^e * r^f * s^g * u^h) := by
      unfold fS first
      convert mL (729*1093) hprod using 1 <;> ring
    omega
  exact (by decide +kernel : ∀ n, n < 43 → 11 ≤ n → n.Prime → n ∈ K) w hwLimit hw0 hw

lemma oP {w t : ℕ} (hw : w ∈ K) (ht : t ∈ O w) : 0 < t := by
  have h : K.all (λ x ↦ (O x).all (λ d ↦ decide (0 < d))) = true := by decide +kernel
  exact of_decide_eq_true (lT.mp (lT.mp h w hw) t ht)

lemma cho (p q : ℕ) {i w j k b : ℕ}
    (hm : w ∈ K) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k) (hk : k.Prime) (hks : 13 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : sd i w j * k^6 < 10^21)
    (hp : first i w j k b * (17*19*23*29*31) < 10^21)
    (hnext : fS i w j k b < 2 * first i w j k b)
    (hsize : first i w j k b * k^5 < 10^21)
    (geo : ∀ v, 2 ≤ v → v ≤ k → bl (sd i w j) (sS i w j) 6 v = false) :
    trL i w j = true ∧ k < 256 ∧ row w i ((k+p/2) % pts w i) (q/2 % cks w i) k (first i w j k b) (fS i w j k b) = true := by
  have hlim : sd i w j * (13*17*19*23*29*31) < 10^21 := by
    rw [show 13*17*19*23*29*31 = 13*(17*19*23*29*31) by decide, ← mulA]
    exact leLt (mR _ (mL (sd i w j)
      (hks.trans (lP (by omega : b ≠ 0) k)))) hp
  have h7 := lP (by omega : i ≠ 0) 7
  have h11 := hw0.trans (lP (by omega : j ≠ 0) w)
  have hi' : i ≤ 10 := by
    by_contra! h
    have hlow := mB (mL 729
      (pR (by decide : 0 < 7) h)) h11
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hj' : j ≤ 8 := by
    by_contra! h
    have hlow := mB (mL 729 h7)
      ((pL hw0 9).trans (pR (by omega : 0 < w) h))
    exact absurd (leLt (mR _ hlow) hlim) (by decide)
  have hb' : b ≤ 8 := by
    by_contra! h
    have ha := mB (mL 729 h7) h11
    have h13 := (pL hks 9).trans (pR hk.pos h)
    have hm := mR (17*19*23*29*31) (mB ha h13)
    exact absurd (leLt hm hp) (by decide)
  have hs := scOk (scOk (sbo hm) (i := i-1) (by omega)) (i := j-1) (by omega)
  simp only [sC hi, sC hj, decide_eq_false (nL.mpr hlim),
    fO] at hs
  have hs0 := scOk (sOk hm) (i := i-1) (by omega)
  rw [sC hi] at hs0
  have hp0 : 0 < pts w i := by unfold pts; split <;> decide
  have hq0 : 0 < cks w i := by unfold cks; split <;> decide
  have hs1 := scOk hs0 (i := (k+p/2) % pts w i) (Nat.mod_lt _ hp0)
  have hs2 := scOk hs1 (i := q/2 % cks w i) (Nat.mod_lt _ hq0)
  have hh := scOk hs2 (i := j-1) (by omega)
  rw [sC hj] at hh
  simp only [rS, decide_eq_false (nL.mpr hlim), fO, aT] at hh
  have hmax : k < 256 := by
    by_contra! h
    exact Bool.false_ne_true ((geo 256 (by decide) h).symm.trans hh.1)
  exact ⟨hs,hmax,xpO hh.2 hk hks (max_le hks hkw) hcap (by decide) geo hb hb' hnext hsize⟩

lemma nxt {A S p e t m v : ℕ} (hv : p ≤ v)
    (h : cut (A*p^e) (S*ψ p e) t m v = false) :
    S * ψ p e < 2 * (A * p^e) ∧ A * p^e * p^m < 10^21 := by
  simp only [cut, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact ⟨h.1.2,leLt (mL _ (pL hv m)) h.1.1⟩

set_option maxHeartbeats 1400000 in
lemma noR {i w j k b p q r d e f t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp0 : max 17 (k+2) ≤ p) (hq0 : max 19 (p+2) ≤ q) (hr0 : q+2 ≤ r)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hd' : d ≤ 7) (he' : e ≤ 7) (hf' : f ≤ 7)
    (hrow : row w i ((k+p/2) % pts w i) (q/2 % cks w i) k (first i w j k b) (fS i w j k b) = true) (ht : t ∈ O w)
    (h5 : first i w j k b * p^5 < 10^21)
    (h4 : first i w j k b * p^d * q^4 < 10^21)
    (h3 : first i w j k b * p^d * q^e * r^3 < 10^21)
    (g5 : ∀ v, 2 ≤ v → v ≤ p → bl (first i w j k b) (fS i w j k b) 5 v = false)
    (g4 : ∀ v, 2 ≤ v → v ≤ q → bl (first i w j k b * p^d)
      (fS i w j k b * ψ p d) 4 v = false)
    (g3 : ∀ v, 2 ≤ v → v ≤ r → bl (first i w j k b * p^d * q^e)
      (fS i w j k b * ψ p d * ψ q e) 3 v = false)
    (g2 : bl (first i w j k b * p^d * q^e * r^f)
      (fS i w j k b * ψ p d * ψ q e * ψ r f) 2 (r+2) = false)
    (h0 : cut (first i w j k b) (fS i w j k b) t 5 (max 17 (k+2)) = false)
    (h1 : cut (first i w j k b * p^d) (fS i w j k b * ψ p d) t 4 (max 19 (p+2)) = false)
    (h2 : cut (first i w j k b * p^d * q^e)
      (fS i w j k b * ψ p d * ψ q e) t 3 (q+2) = false)
    (h3' : cut (first i w j k b * p^d * q^e * r^f)
      (fS i w j k b * ψ p d * ψ q e * ψ r f) t 2 (r+2) = false) :
    False := by
  have hbr := lT.mp hrow t ht
  simp only [h0, fO] at hbr
  have hp' := nxt (p := p) (by omega) h1
  have hq' := nxt (p := q) (by omega) h2
  have hr' := nxt (p := r) (by omega) h3'
  have hpc := xpO hbr hp (by omega) hp0 h5 (by decide) g5 hd (by omega) hp'.1 hp'.2
  simp only [aP, bne_self_eq_false, h1, fO] at hpc
  have hqc := xpO hpc hq (by omega) hq0 h4 (by decide) g4 he (by omega) hq'.1 hq'.2
  simp only [aQ, bne_self_eq_false, h2, fO] at hqc
  have hrc := xpO hqc hr (by omega) hr0 h3 (by decide) g3 hf (by omega) hr'.1 hr'.2
  simp only [g2, h3', fO, Bool.false_eq_true] at hrc

lemma more {a b x y n : ℕ} (u : a ≤ x) (v : b^n ≤ y)
    (h : a ≤ b := by omega) : a^(n+1) ≤ x*y := by
  rw [pow_succ']
  exact mB u ((pL h n).trans v)

lemma bound {a X p n : ℕ} (m : ℕ) (h : a ≤ X) (c : X * p^n < 10^21)
    (z : 10^21 ≤ a*m^n := by decide) : p < m := by
  by_contra! u
  exact (not_lt.mpr z) (leLt (mB h (pL u n)) c)

set_option maxHeartbeats 5500000 in
lemma rOut {i w j k b p q r s u d e f g h : ℕ}
    (hw' : w.Prime) (hw0 : 11 ≤ w) (hkw : w+2 ≤ k)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : k.Prime) (hks : 13 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hkp : k+2 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hlt : first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ x ∈ (first i w j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, x.Deficient) : False := by
  let A := first i w j k b
  obtain ⟨freep, freeq, freer, frees, freeu⟩ :
      (¬ p ∣ A) ∧
      (¬ q ∣ A * p^d) ∧
      (¬ r ∣ A * p^d * q^e) ∧
      (¬ s ∣ A * p^d * q^e * r^f) ∧
      (¬ u ∣ A * p^d * q^e * r^f * s^g) := by
    unfold A first
    and_intros
    all_goals
      repeat' first
        | exact sdF hw' hw0 (by assumption) (by omega) i j
        | exact ndP (by assumption) (by assumption) (by omega)
        | refine ndM (by assumption) ?_ ?_
  have B₀ : 729729 ≤ A := mB (mB (mL 729
    (lP (by omega : i ≠ 0) 7)) (hw0.trans (lP (by omega : j ≠ 0) w)))
    (hks.trans (lP (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := lP (by omega) _
  have hqe : q ≤ q^e := lP (by omega) _
  have hrf : r ≤ r^f := lP (by omega) _
  have hsg : s ≤ s^g := lP (by omega) _
  have huh : u ≤ u^h := lP (by omega) _
  have hp17 : 17 ≤ p := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 17 → 15 ≤ n → ¬ pN n) p h (by omega) hp
  have hq19 : 19 ≤ q := by omega
  have hr23 : 23 ≤ r := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 23 → 21 ≤ n → ¬ pN n) r h (by omega) hr
  have hs29 : 29 ≤ s := by
    by_contra! h
    exact (by decide +kernel : ∀ n, n < 29 → 25 ≤ n → ¬ pN n) s h (by omega) hs
  have hu31 : 31 ≤ u := by omega
  have wp := hp17.trans hpd
  have wq := hq19.trans hqe
  have wr := hr23.trans hrf
  have ws := (show 29 ≤ s by omega).trans hsg
  have wu := hu31.trans huh
  have hp0 := max_le hp17 hkp
  have hq1 := max_le hq19 hq0
  have L₁ : u^1 ≤ u^h := by simpa using huh
  have L₂ := more hsg L₁
  have L₃ := more hrf L₂
  have L₄ := more hqe L₃
  have L₅ := more hpd L₄
  have hmin : (max 17 (k+2))^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) :=
    (pL hp0 5).trans L₅
  have hbound := leLt (mL (first i w j k b) hmin) hlt
  have hcap6 : sd i w j * k^6 < 10^21 := by
    rw [show sd i w j * k^6 = sd i w j * k * k^5 by ring]
    exact leLt (mB (mL _ (lP
      (by omega : b ≠ 0) k)) (pL (show k ≤ max 17 (k+2) by omega) 5)) hbound
  have htot : σ (A * p^d * q^e * r^f * s^g * u^h) =
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h := by
    rw [sMP hu freeu,
      sMP hs frees,
      sMP hr freer,
      sMP hq freeq,
      sMP hp freep, show A = sd i w j * k^b from rfl,
      sMP hk (sdF hw' hw0 hk (by omega) i j), seS hw' hw0]
    rfl
  have hbig : 2 * (A * p^d * q^e * r^f * s^g * u^h) <
      fS i w j k b * ψ p d * ψ q e * ψ r f * ψ s g * ψ u h := by
    have hz : (A * p^d * q^e * r^f * s^g * u^h).Weird := by
      simpa only [A,mulA] using hw
    have hsum := sdS (show 0 < A * p^d * q^e * r^f * s^g * u^h by
      have := hp.pos; have := hq.pos; have := hr.pos; have := hs.pos; have := hu.pos
      have ha : 0 < A := by omega
      positivity)
    have ha : A * p^d * q^e * r^f * s^g * u^h <
        ∑ y ∈ (A * p^d * q^e * r^f * s^g * u^h).properDivisors, y := hz.1
    omega
  have hmem := fcL hw' hw0 hk hp hq hr hs hu hkw hkp hq0 hr0 hs0 hu0 hbig
  have hgeo6 : ∀ v, 2 ≤ v → v ≤ k → bl (sd i w j) (sS i w j) 6 v = false := by
    intro v hv hvk
    refine cLt (cM k b hvk (cM p d (by omega) (cM q e (by omega) (cM r f (by omega) (cM s g (by omega) (cL u h hv (by omega))))))) ?_
    simpa only [A,sd,sS,first,fS,mulA] using hbig
  have hminProd : first i w j k b * (17*19*23*29*31) < 10^21 := by
    rw [show (17*19*23*29*31 : ℕ) = 17*(19*(23*(29*31))) by decide]
    exact leLt (mL _ (mB wp
      (mB wq (mB wr (mB ws wu))))) hlt
  have hsum1 := dfp (show 0 < A by omega)
    (show 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) by
      exact ltLe (by decide : 1 < 17^5)
        ((pL hp17 5).trans L₅))
    (firS hw' hw0 hk (by omega) i j b) hdef
  have hsize1 := leLt (mL (first i w j k b)
    (pL (show k ≤ max 17 (k+2) by omega) 5)) hbound
  obtain ⟨hor,hk256,hrow⟩ := cho p q hmem hw0 hkw hk hks hi hj hb hcap6 hminProd hsum1 hsize1 hgeo6
  have hseed := scV hw' hw0 hmem (by omega : 1 ≤ i) hj hor
  have h0 : CV w A (fS i w j k b) := extC hseed hk (sdF hw' hw0 hk (by omega) i j) b
    (by omega) (leT (show 5*k+300 ≤ 56133 by omega) hseed.lower)
  have hdMax : d ≤ 7 := by
    by_contra! hc
    have hz : 17^8 ≤ p^d := (pL (by omega : 17 ≤ p) 8).trans
      (pR hp.pos hc)
    have hn := leLt (mB B₀ (mB hz (mB wq (mB wr (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hc5 : A * p^5 < 10^21 :=
    leLt (mL _ L₅) (by simpa only [A,mulA] using hlt)
  have Mp := bound 2100 B₀ hc5
  have h1 := extC h0 hp freep d
  have B₁ : 12405393 ≤ A * p^d := mB B₀ wp
  have heMax : e ≤ 7 := by
    by_contra! hc
    have hz : 19^8 ≤ q^e := (pL (by omega : 19 ≤ q) 8).trans
      (pR hq.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB hz (mB wr (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hc4 : A * p^d * q^4 < 10^21 :=
    leLt (mL _ L₄) (by simpa only [A,mulA] using hlt)
  have Mq := bound 6000 B₁ hc4
  have h2 := extC h1 hq freeq e
  have B₂ : 235702467 ≤ A * p^d * q^e := mB B₁ wq
  have hfMax : f ≤ 7 := by
    by_contra! hc
    have hz : 23^8 ≤ r^f := (pL (by omega : 23 ≤ r) 8).trans
      (pR hr.pos hc)
    have hn := leLt (mB B₀ (mB wp (mB wq (mB hz (mB ws wu))))) hlt
    exact absurd hn (by decide)
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    leLt (mL _ L₃) (by simpa only [A,mulA] using hlt)
  have Mr := bound 30000 B₂ hc3
  have h3 := extC h2 hr freer f
  have B₃ : 5421156741 ≤ A * p^d * q^e * r^f := mB B₂ wr
  have hgMax : g ≤ 6 := by
    by_contra! hc
    have hz8 : 29^7 ≤ s^g := (pL hs29 7).trans
      (pR hs.pos hc)
    have hn := leLt (mB B₀ (mB wp
      (mB wq (mB wr (mB hz8 wu))))) hlt
    exact absurd hn (by decide)
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    leLt (mL _ L₂) (by simpa only [A,mulA] using hlt)
  have Ms := bound 800000 B₃ hc2
  have h4 := extC h3 hs frees g
  have B₄ : 157213545489 ≤ A * p^d * q^e * r^f * s^g := mB B₃ ws
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    leLt (mL _ L₁) (by simpa only [A,mulA] using hlt)
  have Mu := bound 16000000000 B₄ hc1
  have h5 := extC h4 hu freeu h

  obtain ⟨t,ht,hex⟩ := sg h5.member h5.lower h5.factor
    (by simpa only [A,mulA] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have ht0 : 0 < t := oP hmem ht
  have wsu := clM (clP hs g) (clP hu h)
  have wrsu := clM (clP hr f) wsu
  have wqrsu := clM (clP hq e) wrsu
  have wpqrsu := clM (clP hp d) wqrsu
  refine noR hp hq hr hp0 hq1 hr0 hd he hf hdMax heMax hfMax hrow ht
    hc5 hc4 hc3
    (λ v hv hvp ↦ cA (cM p d hvp (cM q e (by omega) (cM r f (by omega) (cM s g (by omega) (cL u h hv (by omega)))))) ht0 ?_)
    (λ v hv hvq ↦ cA (cM q e hvq (cM r f (by omega) (cM s g (by omega) (cL u h hv (by omega))))) ht0 ?_)
    (λ v hv hvr ↦ cA (cM r f hvr (cM s g (by omega) (cL u h hv (by omega)))) ht0 ?_)
    (cA (cM s g hs0 (cL u h (by omega) (by omega))) ht0 ?_)
    (ctF h0 ht0 hmin ?_ wpqrsu ?_ ?_ (by simp [ex2]))
    (ctF h1 ht0 ((pL hq1 4).trans L₄) ?_ wqrsu ?_ ?_ (by simp [ex2]))
    (ctF h2 ht0 ((pL hr0 3).trans L₃) ?_ wrsu ?_ ?_ (by simp [ex2]))
    (ctF h3 ht0 ((pL hs0 2).trans L₂) ?_ wsu ?_ ?_
      (e2F (lo := r+2) hs hu (by omega) hs0 (by omega : s ≤ u) hg (by omega) hh))
  all_goals simp only [A,mulA] at heq ⊢ <;> assumption

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
def PC (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (λ p ↦ (p, n.factorization p))

lemma mPC {n p a : ℕ} :
    (p, a) ∈ PC n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [PC, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

lemma pcP (n : ℕ) :
    (PC n).Pairwise (λ x y ↦ x.1 < y.1) := by
  simpa only [PC, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

lemma pcL (n : ℕ) :
    (PC n).length = n.primeFactors.card := by
  simp [PC, Finset.length_sort]

lemma pcPr {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ PC n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mPC.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

lemma pcO {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ PC n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (dP (mPC.mp hx).1)

lemma pcM (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((PC n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [PC, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

lemma pcD {n : ℕ} (hn : n ≠ 0) :
    ((PC n).map (λ x ↦ x.1 ^ x.2)).prod = n := by
  rw [pcM]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

lemma nxP {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hp : (x::y::l).Pairwise (λ u v ↦ u.1 < v.1)) (hx : Odd x.1) (hy : Odd y.1) :
    x.1 + 2 ≤ y.1 ∧ (y::l).Pairwise (λ u v ↦ u.1 < v.1) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
  have hl := h1 y (by simp)
  have := Nat.odd_iff.mp hx
  have := Nat.odd_iff.mp hy
  exact ⟨by omega,h2⟩

lemma foP {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : (x::l).Pairwise (λ u v ↦ u.1 < v.1)) (hm : y ∈ x::l) (hy : y.1 ≤ x.1) :
    x = y := by
  rcases iC.mp hm with rfl | ht
  · rfl
  · exact False.elim (Nat.not_lt.mpr hy ((List.pairwise_cons.mp h).1 y ht))

lemma doM {n : ℕ} (ho : Odd n) (h5 : ¬ 5 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ PC n) :
    x.1.Prime ∧ Odd x.1 ∧ x.1 ≠ 5 ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := pcPr hx
  refine ⟨hp,pcO ho hx,?_,he⟩
  obtain ⟨p,e⟩ := x
  have h := dP (mPC.mp hx).1
  exact λ heq ↦ h5 (heq ▸ h)

end WeirdNineAtThree6

open WeirdNineAtThree6

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro n hlt ho ha hdef h3 hc h5 h7 hv
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,6) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, hv.symm⟩
  have h7m : (7,n.factorization 7) ∈ PC n :=
    mPC.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h7,hn0⟩, rfl⟩
  have hlen := (pcL n).trans hc
  have htotal := pcD hn0
  have hdata := doM ho h5
  have hpw := pcP n
  generalize hhxs : PC n = xs at hdata hlen htotal hpw h3m h7m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨l,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hl,ol,nl,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩,⟨hu,ou,nu,hh⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := foP hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := nxP hpw oz oy
  have h7y : 7 ≤ y := by
    have hy0 : 3+2 ≤ y := hpw1.1
    have := Nat.odd_iff.mp oy
    omega
  have h7m' := (iC.mp h7m).resolve_left (by simp)
  have hm7 := foP hpw1.2 h7m' h7y
  have hy7 : y = 7 := (Prod.mk.inj hm7).1
  subst y
  have hpw2 := nxP hpw1.2 oy ol
  have hl0 : 7+2 ≤ l := hpw2.1
  have hpw3 := nxP hpw2.2 ol ok
  have hk0 : l+2 ≤ k := hpw3.1
  have hpw4 := nxP hpw3.2 ok op
  have hp0 : k+2 ≤ p := hpw4.1
  have hpw5 := nxP hpw4.2 op oq
  have hq0 : p+2 ≤ q := hpw5.1
  have hpw6 := nxP hpw5.2 oq or
  have hr0 : q+2 ≤ r := hpw6.1
  have hpw7 := nxP hpw6.2 or os
  have hs0 : r+2 ≤ s := hpw7.1
  have hpw8 := nxP hpw7.2 os ou
  have hu0 : s+2 ≤ u := hpw8.1
  have hl11 : 11 ≤ l := by
    by_contra! h
    exact (by decide +kernel : ∀ z, z < 11 → 9 ≤ z → ¬ z.Prime) l h hl0 hl
  have hfinish : first i l j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) = n := by
    refine Eq.trans ?_ htotal
    simp only [first,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    rw [show (3 : ℕ)^6 = 729 by decide]
    ring
  rw [← hfinish] at hlt hw hdef
  exact rOut hl hl11 hk0 hi hj hb hk (by omega) hp hq hr hs hu hp0 hq0 hr0 hs0 hu0
    hd he hf hg hh hlt hw hdef
