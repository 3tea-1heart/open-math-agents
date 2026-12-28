import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality

-- Step OeisA233864.conjecture_1.R2.H1.R1.H3.R1.H1: hypothesis H1 of reduction OeisA233864.conjecture_1.R2.H1.R1.H3.R1
-- Credit: @benfavre

namespace OMA.S_OeisA233864_R2_H1_R1_H3_R1_H1

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel ((a * a) % m) (e / 2) m
      if e % 2 = 1 then (h * a) % m else h

private lemma powModFuel_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel → powModFuel fuel a e m = a ^ e % m
  | 0, _, e, _, hf => by
    have he : e = 0 := by omega
    simp [powModFuel, he]
  | fuel + 1, a, e, m, hf => by
    simp only [powModFuel]
    split_ifs with he hodd
    · simp [he]
    · have hf' : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hf
        omega
      rw [powModFuel_eq fuel ((a * a) % m) (e / 2) m hf']
      have heq : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod (a * a) (e / 2) m, ← Nat.mul_mod]
    · have hf' : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hf
        omega
      rw [powModFuel_eq fuel ((a * a) % m) (e / 2) m hf']
      have heq : e = 2 * (e / 2) := by omega
      conv_rhs => rw [heq, pow_mul, pow_two]
      rw [Nat.pow_mod (a * a) (e / 2) m]

private def powMod (a e m : ℕ) : ℕ := powModFuel 64 a e m

private lemma powMod_eq (a e m : ℕ) (he : e < 18446744073709551616) : powMod a e m = a ^ e % m :=
  powModFuel_eq 64 a e m he

private def noDivFuel : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, p, d =>
    if p < d * d then true
    else if p % d == 0 then false
    else noDivFuel fuel p (d + 1)

private lemma noDivFuel_spec :
    ∀ (fuel p d : ℕ), 2 ≤ d → noDivFuel fuel p d = true →
      ∀ k : ℕ, d ≤ k → k * k ≤ p → ¬ k ∣ p
  | 0, _, _, _, hnd => by simp [noDivFuel] at hnd
  | fuel + 1, p, d, hd, hnd => by
    simp only [noDivFuel] at hnd
    split_ifs at hnd with h1 h2
    · intro k hdk hkk
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hkk hdiv
      rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
      · exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv))
      · exact noDivFuel_spec fuel p (d + 1) (by omega) hnd k (by omega) hkk hdiv

private def noDiv (p : ℕ) : Bool := noDivFuel 105 p 2

private lemma prime_of_noDiv (p : ℕ) (hp2 : 2 ≤ p) (hnd : noDiv p = true) : p.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hp2, fun k hk2 hkp hdiv => ?_⟩
  rcases le_or_gt (k * k) p with hle | hgt
  · exact noDivFuel_spec 105 p 2 (by decide) hnd k hk2 hle hdiv
  · obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by
      by_contra h
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> nlinarith
    have hqq : q * q ≤ p := by nlinarith
    exact noDivFuel_spec 105 p 2 (by decide) hnd q hq2 hqq ⟨k, by linarith⟩

private inductive Pratt : Type
  | small (p : ℕ)
  | lucas (p a : ℕ) (facs : List (Pratt × ℕ))

private def Pratt.val : Pratt → ℕ
  | .small p => p
  | .lucas p _ _ => p

private def prodPow : List (Pratt × ℕ) → ℕ
  | [] => 1
  | (c, e) :: rest => c.val ^ e * prodPow rest

private def checkPratt : Pratt → Bool
  | .small p => decide (2 ≤ p) && noDiv p
  | .lucas p a facs =>
    decide (2 < p ∧ p < 18446744073709551616) &&
    (powMod a (p - 1) p == 1) &&
    (prodPow facs == p - 1) &&
    checkFacs p a facs
where
  checkFacs (p a : ℕ) : List (Pratt × ℕ) → Bool
    | [] => true
    | (c, e) :: rest =>
      decide (1 ≤ e ∧ c.val < p) &&
      (powMod a ((p - 1) / c.val) p != 1) &&
      checkPratt c &&
      checkFacs p a rest

private lemma mem_of_dvd_prodPow {r : ℕ} (hr : r.Prime) :
    ∀ (facs : List (Pratt × ℕ)),
      (∀ x ∈ facs, x.1.val.Prime) →
      r ∣ prodPow facs →
      ∃ x ∈ facs, r = x.1.val
  | [], _, hdvd => by
    simp [prodPow] at hdvd
    exact absurd hdvd hr.ne_one
  | (c, e) :: rest, hpr, hdvd => by
    simp only [prodPow] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hrc : r ∣ c.val := hr.dvd_of_dvd_pow h1
      have hcpr : c.val.Prime := hpr (c, e) (List.mem_cons_self ..)
      rcases hcpr.eq_one_or_self_of_dvd r hrc with h | h
      · exact absurd h hr.ne_one
      · exact ⟨(c, e), List.mem_cons_self .., h⟩
    · obtain ⟨x, hx, hrx⟩ := mem_of_dvd_prodPow hr rest (fun y hy => hpr y (List.mem_cons_of_mem _ hy)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

private lemma checkFacs_spec (p a : ℕ) :
    ∀ (facs : List (Pratt × ℕ)), checkPratt.checkFacs p a facs = true →
      ∀ x ∈ facs, x.1.val < p ∧ checkPratt x.1 = true ∧ powMod a ((p - 1) / x.1.val) p ≠ 1
  | [], _ => fun _ hx => by simp at hx
  | (c, e) :: rest, h => by
    simp only [checkPratt.checkFacs, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact ⟨h.1.1.1.2, h.1.2, h.1.1.2⟩
    · exact checkFacs_spec p a rest h.2 x hxtl

private lemma prime_of_checkPratt : ∀ (n : ℕ) (c : Pratt), c.val = n → checkPratt c = true → n.Prime := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hcn h
    cases c with
    | small p =>
      simp only [Pratt.val] at hcn
      subst hcn
      simp only [checkPratt, Bool.and_eq_true, decide_eq_true_eq] at h
      exact prime_of_noDiv p h.1 h.2
    | lucas p a facs =>
      simp only [Pratt.val] at hcn
      subst hcn
      simp only [checkPratt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨hp2, hplt⟩, hpow1⟩, hprod⟩, hfacs⟩
      have hfs := checkFacs_spec p a facs hfacs
      have hpr_all : ∀ x ∈ facs, x.1.val.Prime := fun x hx =>
        ih x.1.val (hfs x hx).1 x.1 rfl (hfs x hx).2.1
      have hpow_zmod : (a : ZMod p) ^ (p - 1) = 1 := by
        have hm : a ^ (p - 1) % p = 1 % p := by
          rw [← powMod_eq a (p - 1) p (by omega), hpow1, Nat.mod_eq_of_lt (by omega)]
        have hcast := (ZMod.natCast_eq_natCast_iff' (a ^ (p - 1)) 1 p).mpr hm
        simpa using hcast
      refine lucas_primality p (a : ZMod p) hpow_zmod ?_
      intro q hq hdvd hbad
      rw [← hprod] at hdvd
      obtain ⟨x, hx, rfl⟩ := mem_of_dvd_prodPow hq facs hpr_all hdvd
      have hne := (hfs x hx).2.2
      have hcast : ((a ^ ((p - 1) / x.1.val) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        simpa using hbad
      have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / x.1.val)) 1 p).mp hcast
      have hdiv_lt : (p - 1) / x.1.val < 18446744073709551616 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      rw [← powMod_eq a ((p - 1) / x.1.val) p hdiv_lt, Nat.mod_eq_of_lt (by omega)] at hmod
      exact hne hmod

private def q0 : ℕ := 3999999999999992657
private def q1 : ℕ := 3999999999999992113

private def certQ0 : Pratt := Pratt.lucas 3999999999999992657 3 [(Pratt.small 2, 4), (Pratt.small 47, 1), (Pratt.small 8209, 1), (Pratt.lucas 647965517867 2 [(Pratt.small 2, 1), (Pratt.small 17, 1), (Pratt.small 911, 1), (Pratt.small 2069, 1), (Pratt.lucas 10111 12 [(Pratt.small 2, 1), (Pratt.small 3, 1), (Pratt.small 5, 1), (Pratt.small 337, 1)], 1)], 1)]
private def certQ1 : Pratt := Pratt.lucas 3999999999999992113 5 [(Pratt.small 2, 4), (Pratt.small 3, 3), (Pratt.small 8807, 1), (Pratt.lucas 142421 2 [(Pratt.small 2, 2), (Pratt.small 5, 1), (Pratt.small 7121, 1)], 1), (Pratt.lucas 7382003 2 [(Pratt.small 2, 1), (Pratt.small 127, 1), (Pratt.lucas 29063 10 [(Pratt.small 2, 1), (Pratt.small 11, 1), (Pratt.small 1321, 1)], 1)], 1)]

set_option maxRecDepth 10000 in
private lemma hq0_prime : q0.Prime :=
  prime_of_checkPratt q0 certQ0 rfl (by decide)

set_option maxRecDepth 10000 in
private lemma hq1_prime : q1.Prime :=
  prime_of_checkPratt q1 certQ1 rfl (by decide)

private inductive Entry : Type
  | comp (d : ℕ)
  | gb (p : ℕ) (useQ1 : Bool)

private def checkEntry (m : ℕ) : Entry → Bool
  | .comp d => decide (1 < d ∧ d < m) && (m % d == 0)
  | .gb p useQ1 =>
    let q := if useQ1 then q1 else q0
    decide (2 ≤ p ∧ p < m) && (p + q == 2 * m) && noDiv p

private def checkEntries : ℕ → List Entry → Bool
  | _, [] => true
  | m, e :: rest => checkEntry m e && checkEntries (m + 2) rest

private lemma checkEntries_spec :
    ∀ (L : List Entry) (m k : ℕ),
      checkEntries m L = true → k < L.length →
      let mk := m + 2 * k
      (∃ d : ℕ, 1 < d ∧ d < mk ∧ d ∣ mk) ∨
      (∃ p : ℕ, 2 ≤ p ∧ p < mk ∧ p.Prime ∧ (2 * mk - p).Prime)
  | [], _, _, _, hk => by simp at hk
  | e :: rest, m, 0, h, _ => by
    simp only [checkEntries, Bool.and_eq_true] at h
    cases e with
    | comp d =>
      simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      left
      exact ⟨d, h.1.1.1, by simpa using h.1.1.2, Nat.dvd_of_mod_eq_zero (by simpa using h.1.2)⟩
    | gb p useQ1 =>
      simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      right
      refine ⟨p, h.1.1.1.1, by simpa using h.1.1.1.2, prime_of_noDiv p h.1.1.1.1 h.1.2, ?_⟩
      cases useQ1
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hsub : 2 * (m + 2 * 0) - p = q0 := by omega
        rw [hsub]
        exact hq0_prime
      · simp only [↓reduceIte] at h
        have hsub : 2 * (m + 2 * 0) - p = q1 := by omega
        rw [hsub]
        exact hq1_prime
  | _ :: rest, m, k + 1, h, hk => by
    simp only [checkEntries, Bool.and_eq_true] at h
    have hk' : k < rest.length := by simpa using hk
    have hrec := checkEntries_spec rest (m + 2) k h.2 hk'
    have hshift : m + 2 + 2 * k = m + 2 * (k + 1) := by omega
    simpa [hshift] using hrec

private def block0 : List Entry := [
  Entry.comp 3, Entry.comp 107, Entry.comp 5, Entry.comp 3, Entry.comp 11,
  Entry.comp 13, Entry.comp 3, Entry.comp 5, Entry.comp 19, Entry.comp 3,
  Entry.comp 17, Entry.comp 143844989, Entry.comp 3, Entry.comp 197, Entry.comp 347129,
  Entry.comp 3, Entry.comp 7, Entry.comp 5, Entry.comp 3, Entry.comp 67,
  Entry.comp 47, Entry.comp 3, Entry.comp 5, Entry.comp 7, Entry.comp 3,
  Entry.comp 23, Entry.comp 11, Entry.comp 3, Entry.gb 7457 false, Entry.comp 1220489,
  Entry.comp 3, Entry.comp 13, Entry.comp 5, Entry.comp 3, Entry.comp 811,
  Entry.comp 523, Entry.comp 3, Entry.comp 5, Entry.comp 29, Entry.comp 3,
  Entry.comp 3527057, Entry.comp 3428590133, Entry.comp 3, Entry.comp 163, Entry.comp 7,
  Entry.comp 3, Entry.comp 19, Entry.comp 5, Entry.comp 3, Entry.comp 129198869
]

private lemma block0_ok : checkEntries 2000000000000000001 block0 = true := by decide

private lemma block0_len : block0.length = 50 := rfl

private def block1 : List Entry := [
  Entry.comp 61, Entry.comp 3, Entry.comp 5, Entry.comp 79, Entry.comp 3,
  Entry.comp 127, Entry.comp 97, Entry.comp 3, Entry.comp 7, Entry.comp 11,
  Entry.comp 3, Entry.comp 17, Entry.comp 5, Entry.comp 3, Entry.comp 643,
  Entry.comp 7, Entry.comp 3, Entry.comp 5, Entry.gb 8161 true, Entry.comp 3,
  Entry.comp 11, Entry.comp 23, Entry.comp 3, Entry.comp 26358803, Entry.comp 2237,
  Entry.comp 3, Entry.gb 7649 false, Entry.comp 5, Entry.comp 3, Entry.comp 7,
  Entry.gb 8209 true, Entry.comp 3, Entry.comp 5, Entry.comp 13, Entry.comp 3,
  Entry.comp 83761, Entry.comp 7, Entry.comp 3, Entry.comp 110609, Entry.comp 1069,
  Entry.comp 3, Entry.comp 37, Entry.comp 5, Entry.comp 3, Entry.comp 23,
  Entry.comp 17, Entry.comp 3, Entry.comp 5, Entry.comp 12011, Entry.comp 3
]

private lemma block1_ok : checkEntries 2000000000000000101 block1 = true := by decide

private lemma block1_len : block1.length = 50 := rfl

private def block2 : List Entry := [
  Entry.comp 7, Entry.comp 311, Entry.comp 3, Entry.comp 11, Entry.comp 421,
  Entry.comp 3, Entry.comp 7573, Entry.comp 5, Entry.comp 3, Entry.comp 13,
  Entry.gb 8329 true, Entry.comp 3, Entry.comp 5, Entry.comp 15784451, Entry.comp 3,
  Entry.comp 285711871, Entry.comp 151, Entry.comp 3, Entry.comp 8009, Entry.comp 102454787,
  Entry.comp 3, Entry.comp 7, Entry.comp 5, Entry.comp 3, Entry.comp 200616679,
  Entry.comp 11, Entry.comp 3, Entry.comp 5, Entry.comp 7, Entry.comp 3,
  Entry.comp 4043111, Entry.comp 31, Entry.comp 3, Entry.comp 2206764029, Entry.comp 532055627,
  Entry.comp 3, Entry.comp 11, Entry.comp 5, Entry.comp 3, Entry.comp 179,
  Entry.comp 23, Entry.comp 3, Entry.comp 5, Entry.comp 53, Entry.comp 3,
  Entry.comp 373, Entry.comp 17, Entry.comp 3, Entry.comp 13, Entry.comp 7
]

private lemma block2_ok : checkEntries 2000000000000000201 block2 = true := by decide

private lemma block2_len : block2.length = 50 := rfl

private def block3 : List Entry := [
  Entry.comp 3, Entry.gb 7949 false, Entry.comp 5, Entry.comp 3, Entry.comp 29,
  Entry.comp 73, Entry.comp 3, Entry.comp 5, Entry.comp 11, Entry.comp 3,
  Entry.comp 19, Entry.comp 13, Entry.comp 3, Entry.comp 7, Entry.comp 103,
  Entry.comp 3, Entry.comp 2803, Entry.comp 5, Entry.comp 3, Entry.comp 11,
  Entry.comp 7, Entry.comp 3, Entry.comp 5, Entry.comp 326158153, Entry.comp 3,
  Entry.comp 1620629, Entry.comp 6017093, Entry.comp 3, Entry.comp 83, Entry.comp 19,
  Entry.comp 3, Entry.gb 8069 false, Entry.comp 5, Entry.comp 3, Entry.comp 7,
  Entry.comp 59, Entry.comp 3, Entry.comp 5, Entry.comp 5039, Entry.comp 3,
  Entry.comp 263, Entry.comp 7, Entry.comp 3, Entry.comp 31, Entry.comp 239880673,
  Entry.comp 3, Entry.comp 53, Entry.comp 5, Entry.comp 3, Entry.comp 3877
]

private lemma block3_ok : checkEntries 2000000000000000301 block3 = true := by decide

private lemma block3_len : block3.length = 50 := rfl

private def block4 : List Entry := [
  Entry.comp 13, Entry.comp 3, Entry.comp 5, Entry.comp 14243, Entry.comp 3,
  Entry.comp 7, Entry.comp 163, Entry.comp 3, Entry.comp 47, Entry.comp 23,
  Entry.comp 3, Entry.comp 79, Entry.comp 5, Entry.comp 3, Entry.comp 17,
  Entry.comp 107, Entry.comp 3, Entry.comp 5, Entry.gb 8761 true, Entry.comp 3,
  Entry.comp 67, Entry.comp 26029, Entry.comp 3, Entry.gb 8237 false, Entry.comp 11,
  Entry.comp 3, Entry.comp 7, Entry.comp 5, Entry.comp 3, Entry.comp 151253,
  Entry.comp 991, Entry.comp 3, Entry.comp 5, Entry.comp 7, Entry.comp 3,
  Entry.comp 11, Entry.comp 19, Entry.comp 3, Entry.comp 12983, Entry.comp 13,
  Entry.comp 3, Entry.comp 29, Entry.comp 5, Entry.comp 3, Entry.comp 59,
  Entry.comp 71600497, Entry.comp 3, Entry.comp 5, Entry.comp 17, Entry.comp 3
]

private lemma block4_ok : checkEntries 2000000000000000401 block4 = true := by decide

private lemma block4_len : block4.length = 50 := rfl

private def block5 : List Entry := [
  Entry.comp 41, Entry.gb 8893 true, Entry.comp 3, Entry.comp 101, Entry.comp 7,
  Entry.comp 3, Entry.comp 28793371, Entry.comp 5, Entry.comp 3, Entry.comp 3083,
  Entry.comp 763123, Entry.comp 3, Entry.comp 5, Entry.gb 8941 true, Entry.comp 3,
  Entry.comp 13, Entry.comp 89303, Entry.comp 3, Entry.comp 7, Entry.comp 613,
  Entry.comp 3, Entry.gb 8429 false, Entry.comp 5, Entry.comp 3, Entry.comp 19,
  Entry.comp 7, Entry.comp 3, Entry.comp 5, Entry.comp 13, Entry.comp 3,
  Entry.comp 31721, Entry.comp 122327, Entry.comp 3, Entry.comp 5843, Entry.comp 157,
  Entry.comp 3, Entry.comp 31, Entry.comp 5, Entry.comp 3, Entry.comp 7,
  Entry.comp 11, Entry.comp 3, Entry.comp 5, Entry.comp 19, Entry.comp 3,
  Entry.comp 38113, Entry.comp 7, Entry.comp 3, Entry.comp 18163393, Entry.comp 17
]

private lemma block5_ok : checkEntries 2000000000000000501 block5 = true := by decide

private lemma block5_len : block5.length = 50 := rfl

private lemma all_spec (k : ℕ) (hk : k < 300) :
    let mk := 2000000000000000001 + 2 * k
    (∃ d : ℕ, 1 < d ∧ d < mk ∧ d ∣ mk) ∨
    (∃ p : ℕ, 2 ≤ p ∧ p < mk ∧ p.Prime ∧ (2 * mk - p).Prime) := by
  by_cases h0 : k < 50
  · exact checkEntries_spec block0 2000000000000000001 k block0_ok (by rw [block0_len]; omega)
  by_cases h1 : k < 100
  · have h := checkEntries_spec block1 2000000000000000101 (k - 50) block1_ok (by rw [block1_len]; omega)
    have heq : 2000000000000000101 + 2 * (k - 50) = 2000000000000000001 + 2 * k := by omega
    simpa [heq] using h
  by_cases h2 : k < 150
  · have h := checkEntries_spec block2 2000000000000000201 (k - 100) block2_ok (by rw [block2_len]; omega)
    have heq : 2000000000000000201 + 2 * (k - 100) = 2000000000000000001 + 2 * k := by omega
    simpa [heq] using h
  by_cases h3 : k < 200
  · have h := checkEntries_spec block3 2000000000000000301 (k - 150) block3_ok (by rw [block3_len]; omega)
    have heq : 2000000000000000301 + 2 * (k - 150) = 2000000000000000001 + 2 * k := by omega
    simpa [heq] using h
  by_cases h4 : k < 250
  · have h := checkEntries_spec block4 2000000000000000401 (k - 200) block4_ok (by rw [block4_len]; omega)
    have heq : 2000000000000000401 + 2 * (k - 200) = 2000000000000000001 + 2 * k := by omega
    simpa [heq] using h
  · have h := checkEntries_spec block5 2000000000000000501 (k - 250) block5_ok (by rw [block5_len]; omega)
    have heq : 2000000000000000501 + 2 * (k - 250) = 2000000000000000001 + 2 * k := by omega
    simpa [heq] using h

end OMA.S_OeisA233864_R2_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1.H1 := by
  intro n hgt hle hm
  let k := n - 1000000000000000001
  have hk : k < 300 := by
    dsimp [k]
    omega
  have hmk : 2000000000000000001 + 2 * k = 2 * n - 1 := by
    dsimp [k]
    omega
  have hres := OMA.S_OeisA233864_R2_H1_R1_H3_R1_H1.all_spec k hk
  rw [hmk] at hres
  rcases hres with ⟨d, hd1, hdm, hdvd⟩ | ⟨p, hp2, hpm, hp, hq⟩
  · rcases hm.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
  · have hmem_p : p ∈ (Finset.Icc 2 (2 * n - 1)).filter
        (fun x => x.Prime ∧ (2 * (2 * n - 1) - x).Prime) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp2, hpm.le⟩, hp, hq⟩
    have hmem_m : 2 * n - 1 ∈ (Finset.Icc 2 (2 * n - 1)).filter
        (fun x => x.Prime ∧ (2 * (2 * n - 1) - x).Prime) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hm.two_le, le_rfl⟩, hm, ?_⟩
      have hsub : 2 * (2 * n - 1) - (2 * n - 1) = 2 * n - 1 := by omega
      rw [hsub]
      exact hm
    have hsub : ({p, 2 * n - 1} : Finset ℕ) ⊆ (Finset.Icc 2 (2 * n - 1)).filter
        (fun x => x.Prime ∧ (2 * (2 * n - 1) - x).Prime) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmem_p
      · exact hmem_m
    have hcard : ({p, 2 * n - 1} : Finset ℕ).card = 2 :=
      Finset.card_pair (ne_of_lt hpm)
    calc 2 = ({p, 2 * n - 1} : Finset ℕ).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
