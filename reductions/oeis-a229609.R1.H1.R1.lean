import OMAReductions.R_oeis_a229609_R1

-- Reduction oeis-a229609.R1.H1.R1 of step oeis-a229609.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a229609_R1_H1_R1

open OMA.S_oeis_a229609

/- Two one-sided estimates on prescribed points, independent of the entries
of the array. On paper both follow from Broadbent, Kadiri, Lumley, Ng,
Wilk, arXiv:2002.11068, Theorem 1, Tables 14 and 15. For u = log x,
use the relative error 2.7930e-12 between 70 and 1000, 1.9476e-12
between 1000 and 2270, and 1.0376e-5 / u^2 from 2270 onward (row 70,
column 2). All are below 1 / (24500 * (u+2200)^2), by checking the
right endpoints of the first two ranges and the left endpoint of the
last, since (u+2200)/u decreases. The analytic estimates remain open
in Lean. The use of Lucas certificates was suggested by the earlier
k = 56 approach reported by billylubanski on this step. -/

def H1 : Prop := ∀ i : Fin 4, ∀ k : ℕ, 64 ≤ k →
  let y := (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i *
    (1 + 1/(14000*((k:ℝ)+2000))) * 3^(k+2)
  70 ≤ Real.log y → y * (1 - 1/(24500*(Real.log y + 2200)^2)) ≤ Chebyshev.theta y

def H2 : Prop := ∀ i : Fin 4, ∀ k : ℕ, 64 ≤ k →
  let x := (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i *
    (1 + 1/(14000*((k:ℝ)+2001))) * 3^(k+2)
  70 ≤ Real.log x → Chebyshev.theta x ≤ x * (1 + 1/(24500*(Real.log x + 2200)^2))

/- The first three columns suffice to identify the four starting primes.
All later entries of these rows exceed 17. -/
lemma link {r k s p : ℕ} (h : s ≤ T r k) (hp : Nat.Prime p)
    (hlt : p < 3*s) : p ≤ T r (k+1) := by
  have hr : T r (k+1) = step (T r k) := Function.iterate_succ_apply' step k (start r)
  rw [hr]
  exact Nat.le_findGreatest (by omega) hp

lemma fromThree {s : ℕ} (hs : 2 ≤ s) (k : ℕ) : 19 ≤ step^[k+3] s := by
  induction k with
  | zero =>
    have h₁ : 5 ≤ step s := Nat.le_findGreatest (by omega) (by decide)
    have h₂ : 13 ≤ step (step s) := Nat.le_findGreatest (by omega) (by decide)
    change 19 ≤ step (step (step s))
    exact Nat.le_findGreatest (by omega) (by decide)
  | succ k ih =>
    rw [show k.succ + 3 = (k + 3).succ from rfl, Function.iterate_succ_apply']
    exact Nat.le_findGreatest (by omega) (by decide)

lemma missing {p s : ℕ} (hs : 2 ≤ s) (hp : p < 19)
    (h : p ≠ s ∧ p ≠ step s ∧ p ≠ step (step s)) (k : ℕ) : p ≠ step^[k] s := by
  match k with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2
  | j + 3 => exact (hp.trans_le (fromThree hs j)).ne

lemma leastMissing (L : List ℕ) (p : ℕ) (hp : Nat.Prime p)
    (ha : ∀ s ∈ L, ∀ k : ℕ, p ≠ step^[k] s)
    (hu : ∀ q : ℕ, Nat.Prime q → q < p → ∃ s ∈ L, ∃ k : ℕ, q = step^[k] s) :
    sInf {q : ℕ | Nat.Prime q ∧ ∀ s ∈ L, ∀ k : ℕ, q ≠ step^[k] s} = p := by
  let S := {q : ℕ | Nat.Prime q ∧ ∀ s ∈ L, ∀ k : ℕ, q ≠ step^[k] s}
  have h : p ∈ S := ⟨hp, ha⟩
  refine le_antisymm (Nat.sInf_le h) (le_of_not_gt ?_)
  intro ht
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨p,h⟩
  obtain ⟨s,hs,k,hk⟩ := hu _ hm.1 ht
  exact hm.2 s hs k hk

lemma seeds :
    start 0 = 2 ∧ start 1 = 3 ∧ start 2 = 11 ∧ start 3 = 17 := by
  have small (p : ℕ) (hp : p.Prime) (ht : p < 17) :
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) hp).elim
  have a : starts 1 = [2] := by
    rw [starts, starts, leastMissing [] 2 (by decide) (by simp)
      (by intro p hp h; exact (hp.two_le.not_gt h).elim)]
    rfl
  have b : starts 2 = [2,3] := by
    have h : ∀ s ∈ ([2] : List ℕ), ∀ k : ℕ, 3 ≠ step^[k] s := by
      simp only [List.mem_singleton]
      rintro _ rfl
      exact missing (by decide) (by decide) (by decide)
    rw [starts, a, leastMissing [2] 3 (by decide) h]
    · rfl
    intro p hp hlt
    exact ⟨2, by simp, 0, show p = 2 by have := hp.two_le; omega⟩
  have c : starts 3 = [2,3,11] := by
    have h : ∀ s ∈ ([2,3] : List ℕ), ∀ k : ℕ, 11 ≠ step^[k] s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro s (rfl | rfl) <;> exact missing (by decide) (by decide) (by decide)
    rw [starts, b, leastMissing [2,3] 11 (by decide) h]
    · rfl
    intro p hp hlt
    rcases small p hp (by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨2, by simp, 0, rfl⟩
    · exact ⟨3, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 1, by decide⟩
    · exact ⟨3, by simp, 1, by decide⟩
    · omega
    · omega
  have d : starts 4 = [2,3,11,17] := by
    have h : ∀ s ∈ ([2,3,11] : List ℕ), ∀ k : ℕ, 17 ≠ step^[k] s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro s (rfl | rfl | rfl) <;> exact missing (by decide) (by decide) (by decide +kernel)
    rw [starts, c, leastMissing [2,3,11] 17 (by decide) h]
    · rfl
    intro p hp hlt
    rcases small p hp hlt with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨2, by simp, 0, rfl⟩
    · exact ⟨3, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 1, by decide⟩
    · exact ⟨3, by simp, 1, by decide⟩
    · exact ⟨11, by simp, 0, rfl⟩
    · exact ⟨2, by simp, 2, by decide⟩
  unfold start
  rw [a,b,c,d]
  exact ⟨rfl,rfl,rfl,rfl⟩

/- A Lucas certificate checks only distinct factors. It suffices that some
power of their product is divisible by p-1. The depth d bounds the
number of binary digits needed for any of the exponents. -/
lemma factorMem {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (h : ∀ u ∈ L, Nat.Prime u) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r L ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h1 | h2
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (h r (by simp))).mp h1))
    · exact List.mem_cons.mpr (.inr (ih (fun x hx => h x (List.mem_cons.mpr (.inr hx))) h2))

lemma primesCons {r : ℕ} {L : List ℕ} (hr : r.Prime)
    (h : ∀ u ∈ L, Nat.Prime u) : ∀ u ∈ r :: L, Nat.Prime u := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hl
  · exact hr
  · exact h u hl

lemma primesNil : ∀ u ∈ ([] : List ℕ), Nat.Prime u := by simp

lemma certify (p a d m : ℕ) (L : List ℕ) (hp : 1 < p) (hd : p-1 < 2^d)
    (hL : ∀ u ∈ L, Nat.Prime u) (hdv : L.prod ^ m % (p-1) = 0)
    (hcheck :
      let f := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ prev e => let t := prev (e/2)
                         (t*t*(if e%2 = 1 then a else 1)) % p) d
      (f (p-1) == 1 && L.all (fun u => f ((p-1)/u) != 1)) = true) :
    Nat.Prime p := by
  let f := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e => let t := prev (e/2)
                     (t*t*(if e%2 = 1 then a else 1)) % p)
  have hf (j e : ℕ) (he : e < 2^j) :
      f j e < p ∧ (f j e : ZMod p) = (a : ZMod p)^e := by
    induction j generalizing e with
    | zero =>
      have : e = 0 := by simpa using he
      subst e
      exact ⟨hp, by change ((1 : ℕ) : ZMod p) = _; simp⟩
    | succ j ih =>
      have ee := (ih (e/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr
        (by rwa [pow_succ] at he))).2
      change f (j+1) e < p ∧
        (((f j (e/2) * f j (e/2) * (if e%2 = 1 then a else 1)) % p : ℕ) : ZMod p) = _
      refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ee, ← pow_add]
      have hv := Nat.mod_add_div e 2
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · rw [if_neg (show e%2 ≠ 1 by omega), Nat.cast_one, mul_one]
        congr 1
        omega
      · rw [if_pos h, ← pow_succ]
        congr 1
        omega
  change (f d (p-1) == 1 && L.all (fun u => f d ((p-1)/u) != 1)) = true at hcheck
  obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp hcheck
  apply lucas_primality p (a : ZMod p)
  · rw [← (hf d (p-1) hd).2, eq_of_beq hw, Nat.cast_one]
  intro q hq hdiv heq
  have hmem := factorMem hq L hL (hq.dvd_of_dvd_pow (hdiv.trans (Nat.dvd_of_mod_eq_zero hdv)))
  have hn := List.all_eq_true.mp ht q hmem
  obtain ⟨hbound, hc⟩ := hf d ((p-1)/q) ((Nat.div_le_self _ _).trans_lt hd)
  have hcast := hc.trans heq
  rw [← Nat.cast_one (R := ZMod p)] at hcast
  have hm := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
  unfold Nat.ModEq at hm
  rw [Nat.mod_eq_of_lt hbound, Nat.mod_eq_of_lt hp] at hm
  simp [hm] at hn


/- Lower witnesses for all four rows. The smaller auxiliary primes
are shared among the certificates. -/
lemma p5 : Nat.Prime 5 :=
  certify 5 2 3 2 [2] (by decide) (by decide)
    (primesCons Nat.prime_two primesNil) rfl rfl
lemma p3 : Nat.Prime 3 :=
  certify 3 2 2 1 [2] (by decide) (by decide)
    (primesCons Nat.prime_two primesNil) rfl rfl
lemma p13 : Nat.Prime 13 :=
  certify 13 2 4 2 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p37 : Nat.Prime 37 :=
  certify 37 2 6 2 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p109 : Nat.Prime 109 :=
  certify 109 6 7 3 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p79 : Nat.Prime 79 :=
  certify 79 3 7 1 [2, 3, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 primesNil))) rfl rfl
lemma p317 : Nat.Prime 317 :=
  certify 317 2 9 2 [2, 79] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p79 primesNil)) rfl rfl
lemma p11 : Nat.Prime 11 :=
  certify 11 2 4 1 [2, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 primesNil)) rfl rfl
lemma p7 : Nat.Prime 7 :=
  certify 7 3 3 1 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p43 : Nat.Prime 43 :=
  certify 43 3 6 1 [2, 3, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 primesNil))) rfl rfl
lemma p947 : Nat.Prime 947 :=
  certify 947 2 10 1 [2, 11, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p43 primesNil))) rfl rfl
lemma p29 : Nat.Prime 29 :=
  certify 29 2 5 2 [2, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 primesNil)) rfl rfl
lemma p59 : Nat.Prime 59 :=
  certify 59 2 6 1 [2, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p29 primesNil)) rfl rfl
lemma p709 : Nat.Prime 709 :=
  certify 709 2 10 2 [2, 3, 59] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p59 primesNil))) rfl rfl
lemma p2837 : Nat.Prime 2837 :=
  certify 2837 2 12 2 [2, 709] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p709 primesNil)) rfl rfl
lemma p17 : Nat.Prime 17 :=
  certify 17 3 5 4 [2] (by decide) (by decide)
    (primesCons Nat.prime_two primesNil) rfl rfl
lemma p8501 : Nat.Prime 8501 :=
  certify 8501 7 14 3 [2, 5, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p17 primesNil))) rfl rfl
lemma p23 : Nat.Prime 23 :=
  certify 23 5 5 1 [2, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 primesNil)) rfl rfl
lemma p47 : Nat.Prime 47 :=
  certify 47 5 6 1 [2, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p23 primesNil)) rfl rfl
lemma p283 : Nat.Prime 283 :=
  certify 283 3 9 1 [2, 3, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p47 primesNil))) rfl rfl
lemma p25471 : Nat.Prime 25471 :=
  certify 25471 6 15 2 [2, 3, 5, 283] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p283 primesNil)))) rfl rfl
lemma p19 : Nat.Prime 19 :=
  certify 19 2 5 2 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p191 : Nat.Prime 191 :=
  certify 191 19 8 1 [2, 5, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p19 primesNil))) rfl rfl
lemma p38201 : Nat.Prime 38201 :=
  certify 38201 3 16 3 [2, 5, 191] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p191 primesNil))) rfl rfl
lemma p76403 : Nat.Prime 76403 :=
  certify 76403 2 17 1 [2, 38201] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p38201 primesNil)) rfl rfl
lemma p31 : Nat.Prime 31 :=
  certify 31 3 5 1 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p5209 : Nat.Prime 5209 :=
  certify 5209 17 13 3 [2, 3, 7, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p31 primesNil)))) rfl rfl
lemma p114599 : Nat.Prime 114599 :=
  certify 114599 7 17 1 [2, 11, 5209] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p5209 primesNil))) rfl rfl
lemma p229199 : Nat.Prime 229199 :=
  certify 229199 11 18 1 [2, 114599] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p114599 primesNil)) rfl rfl
lemma p61 : Nat.Prime 61 :=
  certify 61 2 6 2 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p1409 : Nat.Prime 1409 :=
  certify 1409 3 11 7 [2, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 primesNil)) rfl rfl
lemma p687593 : Nat.Prime 687593 :=
  certify 687593 3 20 3 [2, 61, 1409] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p61 (primesCons p1409 primesNil))) rfl rfl
lemma p97 : Nat.Prime 97 :=
  certify 97 5 7 5 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p971 : Nat.Prime 971 :=
  certify 971 6 10 1 [2, 5, 97] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p97 primesNil))) rfl rfl
lemma p5827 : Nat.Prime 5827 :=
  certify 5827 2 13 1 [2, 3, 971] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p971 primesNil))) rfl rfl
lemma p2062759 : Nat.Prime 2062759 :=
  certify 2062759 3 21 1 [2, 3, 59, 5827] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p59 (primesCons p5827 primesNil)))) rfl rfl
lemma p2857 : Nat.Prime 2857 :=
  certify 2857 11 12 3 [2, 3, 7, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p17 primesNil)))) rfl rfl
lemma p6188263 : Nat.Prime 6188263 :=
  certify 6188263 3 23 2 [2, 3, 19, 2857] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 (primesCons p2857 primesNil)))) rfl rfl
lemma p89 : Nat.Prime 89 :=
  certify 89 3 7 3 [2, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 primesNil)) rfl rfl
lemma p179 : Nat.Prime 179 :=
  certify 179 2 8 1 [2, 89] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p89 primesNil)) rfl rfl
lemma p3581 : Nat.Prime 3581 :=
  certify 3581 2 12 2 [2, 5, 179] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p179 primesNil))) rfl rfl
lemma p21487 : Nat.Prime 21487 :=
  certify 21487 3 15 1 [2, 3, 3581] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p3581 primesNil))) rfl rfl
lemma p18564769 : Nat.Prime 18564769 :=
  certify 18564769 7 25 5 [2, 3, 21487] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p21487 primesNil))) rfl rfl
lemma p67 : Nat.Prime 67 :=
  certify 67 2 7 1 [2, 3, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 primesNil))) rfl rfl
lemma p269 : Nat.Prime 269 :=
  certify 269 2 9 2 [2, 67] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p67 primesNil)) rfl rfl
lemma p3137 : Nat.Prime 3137 :=
  certify 3137 3 12 6 [2, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 primesNil)) rfl rfl
lemma p55694299 : Nat.Prime 55694299 :=
  certify 55694299 3 26 1 [2, 3, 11, 269, 3137] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p269 (primesCons p3137 primesNil))))) rfl rfl
lemma p103 : Nat.Prime 103 :=
  certify 103 5 7 1 [2, 3, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 primesNil))) rfl rfl
lemma p751 : Nat.Prime 751 :=
  certify 751 3 10 3 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p405541 : Nat.Prime 405541 :=
  certify 405541 2 19 3 [2, 3, 5, 751] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p751 primesNil)))) rfl rfl
lemma p167082893 : Nat.Prime 167082893 :=
  certify 167082893 2 28 2 [2, 103, 405541] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p103 (primesCons p405541 primesNil))) rfl rfl
lemma p311 : Nat.Prime 311 :=
  certify 311 17 9 1 [2, 5, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p31 primesNil))) rfl rfl
lemma p7069 : Nat.Prime 7069 :=
  certify 7069 2 13 2 [2, 3, 19, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 (primesCons p31 primesNil)))) rfl rfl
lemma p501248653 : Nat.Prime 501248653 :=
  certify 501248653 2 29 2 [2, 3, 19, 311, 7069] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 (primesCons p311 (primesCons p7069 primesNil))))) rfl rfl
lemma p3061 : Nat.Prime 3061 :=
  certify 3061 6 12 2 [2, 3, 5, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p17 primesNil)))) rfl rfl
lemma p18367 : Nat.Prime 18367 :=
  certify 18367 3 15 1 [2, 3, 3061] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p3061 primesNil))) rfl rfl
lemma p514277 : Nat.Prime 514277 :=
  certify 514277 2 19 2 [2, 7, 18367] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p18367 primesNil))) rfl rfl
lemma p1503745949 : Nat.Prime 1503745949 :=
  certify 1503745949 2 31 2 [2, 17, 43, 514277] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p43 (primesCons p514277 primesNil)))) rfl rfl
lemma p101 : Nat.Prime 101 :=
  certify 101 2 7 2 [2, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 primesNil)) rfl rfl
lemma p12689 : Nat.Prime 12689 :=
  certify 12689 3 14 4 [2, 13, 61] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p61 primesNil))) rfl rfl
lemma p101513 : Nat.Prime 101513 :=
  certify 101513 3 17 3 [2, 12689] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p12689 primesNil)) rfl rfl
lemma p225561887 : Nat.Prime 225561887 :=
  certify 225561887 5 28 1 [2, 11, 101, 101513] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p101 (primesCons p101513 primesNil)))) rfl rfl
lemma p4511237741 : Nat.Prime 4511237741 :=
  certify 4511237741 2 33 2 [2, 5, 225561887] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p225561887 primesNil))) rfl rfl
lemma p229 : Nat.Prime 229 :=
  certify 229 6 8 2 [2, 3, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 primesNil))) rfl rfl
lemma p41 : Nat.Prime 41 :=
  certify 41 6 6 3 [2, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 primesNil)) rfl rfl
lemma p410411 : Nat.Prime 410411 :=
  certify 410411 2 19 1 [2, 5, 7, 11, 13, 41] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p11 (primesCons p13 (primesCons p41 primesNil)))))) rfl rfl
lemma p187968239 : Nat.Prime 187968239 :=
  certify 187968239 7 28 1 [2, 229, 410411] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p229 (primesCons p410411 primesNil))) rfl rfl
lemma p3383428303 : Nat.Prime 3383428303 :=
  certify 3383428303 5 32 2 [2, 3, 187968239] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p187968239 primesNil))) rfl rfl
lemma p13533713213 : Nat.Prime 13533713213 :=
  certify 13533713213 2 34 2 [2, 3383428303] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3383428303 primesNil)) rfl rfl
lemma p1657 : Nat.Prime 1657 :=
  certify 1657 11 11 3 [2, 3, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 primesNil))) rfl rfl
lemma p2917 : Nat.Prime 2917 :=
  certify 2917 5 12 6 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p1450040701 : Nat.Prime 1450040701 :=
  certify 1450040701 6 31 2 [2, 3, 5, 1657, 2917] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p1657 (primesCons p2917 primesNil))))) rfl rfl
lemma p40601139629 : Nat.Prime 40601139629 :=
  certify 40601139629 3 36 2 [2, 7, 1450040701] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p1450040701 primesNil))) rfl rfl
lemma p683 : Nat.Prime 683 :=
  certify 683 5 10 1 [2, 11, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p31 primesNil))) rfl rfl
lemma p165287 : Nat.Prime 165287 :=
  certify 165287 5 18 2 [2, 11, 683] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p683 primesNil))) rfl rfl
lemma p991723 : Nat.Prime 991723 :=
  certify 991723 5 20 1 [2, 3, 165287] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p165287 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p121803418861 : Nat.Prime 121803418861 :=
  certify 121803418861 2 37 2 [2, 3, 5, 23, 89, 991723] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p23 (primesCons p89 (primesCons p991723 primesNil)))))) rfl rfl
lemma p349 : Nat.Prime 349 :=
  certify 349 2 9 2 [2, 3, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p29 primesNil))) rfl rfl
lemma p463 : Nat.Prime 463 :=
  certify 463 3 9 1 [2, 3, 7, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p11 primesNil)))) rfl rfl
lemma p4219 : Nat.Prime 4219 :=
  certify 4219 2 13 1 [2, 3, 19, 37] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 (primesCons p37 primesNil)))) rfl rfl
lemma p2726942213 : Nat.Prime 2726942213 :=
  certify 2726942213 2 32 2 [2, 349, 463, 4219] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p349 (primesCons p463 (primesCons p4219 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p365410256543 : Nat.Prime 365410256543 :=
  certify 365410256543 5 39 1 [2, 67, 2726942213] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p67 (primesCons p2726942213 primesNil))) rfl rfl
lemma p1423 : Nat.Prime 1423 :=
  certify 1423 3 11 2 [2, 3, 79] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p79 primesNil))) rfl rfl
lemma p331 : Nat.Prime 331 :=
  certify 331 3 9 1 [2, 3, 5, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 primesNil)))) rfl rfl
lemma p1431907 : Nat.Prime 1431907 :=
  certify 1431907 5 21 1 [2, 3, 7, 103, 331] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p103 (primesCons p331 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1096230769619 : Nat.Prime 1096230769619 :=
  certify 1096230769619 2 40 1 [2, 269, 1423, 1431907] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p269 (primesCons p1423 (primesCons p1431907 primesNil)))) rfl rfl
lemma p53 : Nat.Prime 53 :=
  certify 53 2 6 2 [2, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 primesNil)) rfl rfl
lemma p397 : Nat.Prime 397 :=
  certify 397 5 9 2 [2, 3, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 primesNil))) rfl rfl
lemma p97687 : Nat.Prime 97687 :=
  certify 97687 5 17 6 [2, 3, 67] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p67 primesNil))) rfl rfl
lemma p3907481 : Nat.Prime 3907481 :=
  certify 3907481 3 22 3 [2, 5, 97687] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p97687 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p3288692308841 : Nat.Prime 3288692308841 :=
  certify 3288692308841 15 42 3 [2, 5, 53, 397, 3907481] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p53 (primesCons p397 (primesCons p3907481 primesNil))))) rfl rfl
lemma p17497 : Nat.Prime 17497 :=
  certify 17497 5 15 7 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p3464407 : Nat.Prime 3464407 :=
  certify 3464407 3 22 2 [2, 3, 11, 17497] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p17497 primesNil)))) rfl rfl
lemma p103932211 : Nat.Prime 103932211 :=
  certify 103932211 2 27 1 [2, 3, 5, 3464407] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p3464407 primesNil)))) rfl rfl
lemma p14134780697 : Nat.Prime 14134780697 :=
  certify 14134780697 3 34 3 [2, 17, 103932211] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p103932211 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p9866076926507 : Nat.Prime 9866076926507 :=
  certify 9866076926507 2 44 1 [2, 349, 14134780697] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p349 (primesCons p14134780697 primesNil))) rfl rfl
lemma p83 : Nat.Prime 83 :=
  certify 83 2 7 1 [2, 41] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p41 primesNil)) rfl rfl
lemma p2657 : Nat.Prime 2657 :=
  certify 2657 3 12 5 [2, 83] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p83 primesNil)) rfl rfl
lemma p1063 : Nat.Prime 1063 :=
  certify 1063 3 11 2 [2, 3, 59] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p59 primesNil))) rfl rfl
lemma p10631 : Nat.Prime 10631 :=
  certify 10631 11 14 1 [2, 5, 1063] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p1063 primesNil))) rfl rfl
lemma p85049 : Nat.Prime 85049 :=
  certify 85049 3 17 3 [2, 10631] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p10631 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p79995218323 : Nat.Prime 79995218323 :=
  certify 79995218323 2 37 1 [2, 3, 59, 2657, 85049] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p59 (primesCons p2657 (primesCons p85049 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p29598230779511 : Nat.Prime 29598230779511 :=
  certify 29598230779511 7 45 1 [2, 5, 37, 79995218323] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p37 (primesCons p79995218323 primesNil)))) rfl rfl
lemma p271 : Nat.Prime 271 :=
  certify 271 6 9 3 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p1153 : Nat.Prime 1153 :=
  certify 1153 5 11 7 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p6151 : Nat.Prime 6151 :=
  certify 6151 3 13 2 [2, 3, 5, 41] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p41 primesNil)))) rfl rfl
lemma p615101 : Nat.Prime 615101 :=
  certify 615101 2 20 2 [2, 5, 6151] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p6151 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p88794692338507 : Nat.Prime 88794692338507 :=
  certify 88794692338507 2 47 1 [2, 3, 7, 11, 271, 1153, 615101] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p11 (primesCons p271 (primesCons p1153 (primesCons p615101 primesNil))))))) rfl rfl
lemma p277 : Nat.Prime 277 :=
  certify 277 5 9 2 [2, 3, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 primesNil))) rfl rfl
lemma p2383 : Nat.Prime 2383 :=
  certify 2383 5 12 1 [2, 3, 397] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p397 primesNil))) rfl rfl
lemma p4241 : Nat.Prime 4241 :=
  certify 4241 3 13 4 [2, 5, 53] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p53 primesNil))) rfl rfl
lemma p313 : Nat.Prime 313 :=
  certify 313 10 9 3 [2, 3, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 primesNil))) rfl rfl
lemma p23789 : Nat.Prime 23789 :=
  certify 23789 2 15 2 [2, 19, 313] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p19 (primesCons p313 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p266384077010237 : Nat.Prime 266384077010237 :=
  certify 266384077010237 2 48 2 [2, 277, 2383, 4241, 23789] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p277 (primesCons p2383 (primesCons p4241 (primesCons p23789 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p799152231030709 : Nat.Prime 799152231030709 :=
  certify 799152231030709 7 50 2 [2, 3, 277, 2383, 4241, 23789] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p277 (primesCons p2383 (primesCons p4241 (primesCons p23789 primesNil)))))) rfl rfl
lemma p307 : Nat.Prime 307 :=
  certify 307 5 9 2 [2, 3, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 primesNil))) rfl rfl
lemma p1229 : Nat.Prime 1229 :=
  certify 1229 2 11 2 [2, 307] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p307 primesNil)) rfl rfl
lemma p929 : Nat.Prime 929 :=
  certify 929 3 10 5 [2, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p29 primesNil)) rfl rfl
lemma p7433 : Nat.Prime 7433 :=
  certify 7433 3 13 3 [2, 929] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p929 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2397456693088393 : Nat.Prime 2397456693088393 :=
  certify 2397456693088393 5 52 3 [2, 3, 13, 53, 59, 269, 1229, 7433] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p53 (primesCons p59 (primesCons p269 (primesCons p1229 (primesCons p7433 primesNil)))))))) rfl rfl
lemma p233 : Nat.Prime 233 :=
  certify 233 3 8 3 [2, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p29 primesNil)) rfl rfl
lemma p467 : Nat.Prime 467 :=
  certify 467 2 9 1 [2, 233] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p233 primesNil)) rfl rfl
lemma p911 : Nat.Prime 911 :=
  certify 911 17 10 1 [2, 5, 7, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p13 primesNil)))) rfl rfl
lemma p1693 : Nat.Prime 1693 :=
  certify 1693 2 11 2 [2, 3, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p47 primesNil))) rfl rfl
lemma p16931 : Nat.Prime 16931 :=
  certify 16931 2 15 1 [2, 5, 1693] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p1693 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p7192370079263359 : Nat.Prime 7192370079263359 :=
  certify 7192370079263359 11 53 3 [2, 3, 11, 41, 467, 911, 16931] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p41 (primesCons p467 (primesCons p911 (primesCons p16931 primesNil))))))) rfl rfl
lemma p1321 : Nat.Prime 1321 :=
  certify 1321 13 11 3 [2, 3, 5, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 primesNil)))) rfl rfl
lemma p4481 : Nat.Prime 4481 :=
  certify 4481 3 13 7 [2, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 primesNil))) rfl rfl
lemma p139 : Nat.Prime 139 :=
  certify 139 2 8 1 [2, 3, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 primesNil))) rfl rfl
lemma p7229 : Nat.Prime 7229 :=
  certify 7229 2 13 2 [2, 13, 139] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p139 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p21577110237774961 : Nat.Prime 21577110237774961 :=
  certify 21577110237774961 61 55 4 [2, 3, 5, 11, 191, 1321, 4481, 7229] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 (primesCons p191 (primesCons p1321 (primesCons p4481 (primesCons p7229 primesNil)))))))) rfl rfl
lemma p131 : Nat.Prime 131 :=
  certify 131 2 8 1 [2, 5, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p13 primesNil))) rfl rfl
lemma p1223 : Nat.Prime 1223 :=
  certify 1223 5 11 1 [2, 13, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p47 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p64731330713304449 : Nat.Prime 64731330713304449 :=
  certify 64731330713304449 3 56 7 [2, 29, 37, 43, 131, 1223] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p29 (primesCons p37 (primesCons p43 (primesCons p131 (primesCons p1223 primesNil)))))) rfl rfl
lemma p263 : Nat.Prime 263 :=
  certify 263 5 9 1 [2, 131] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p131 primesNil)) rfl rfl
lemma p12377 : Nat.Prime 12377 :=
  certify 12377 6 14 3 [2, 7, 13, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p13 (primesCons p17 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p194193992139813121 : Nat.Prime 194193992139813121 :=
  certify 194193992139813121 23 58 8 [2, 3, 5, 7, 13, 29, 263, 12377] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p13 (primesCons p29 (primesCons p263 (primesCons p12377 primesNil)))))))) rfl rfl
lemma p251 : Nat.Prime 251 :=
  certify 251 6 8 3 [2, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 primesNil)) rfl rfl
lemma p503 : Nat.Prime 503 :=
  certify 503 5 9 1 [2, 251] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p251 primesNil)) rfl rfl
lemma p127 : Nat.Prime 127 :=
  certify 127 3 7 2 [2, 3, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 primesNil))) rfl rfl
lemma p2287 : Nat.Prime 2287 :=
  certify 2287 19 12 2 [2, 3, 127] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p127 primesNil))) rfl rfl
lemma p2543 : Nat.Prime 2543 :=
  certify 2543 5 12 1 [2, 31, 41] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p31 (primesCons p41 primesNil))) rfl rfl
lemma p5087 : Nat.Prime 5087 :=
  certify 5087 5 13 1 [2, 2543] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p2543 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p582581976418865921 : Nat.Prime 582581976418865921 :=
  certify 582581976418865921 3 60 8 [2, 5, 7, 41, 271, 503, 2287, 5087] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p41 (primesCons p271 (primesCons p503 (primesCons p2287 (primesCons p5087 primesNil)))))))) rfl rfl
lemma p211 : Nat.Prime 211 :=
  certify 211 2 8 1 [2, 3, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 primesNil)))) rfl rfl
lemma p383 : Nat.Prime 383 :=
  certify 383 5 9 1 [2, 191] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p191 primesNil)) rfl rfl
lemma p239 : Nat.Prime 239 :=
  certify 239 7 8 1 [2, 7, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p17 primesNil))) rfl rfl
lemma p1913 : Nat.Prime 1913 :=
  certify 1913 3 11 3 [2, 239] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p239 primesNil)) rfl rfl
lemma p3739 : Nat.Prime 3739 :=
  certify 3739 7 12 1 [2, 3, 7, 89] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p89 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1747745929255040257 : Nat.Prime 1747745929255040257 :=
  certify 1747745929255040257 10 61 8 [2, 3, 31, 127, 211, 383, 1913, 3739] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p31 (primesCons p127 (primesCons p211 (primesCons p383 (primesCons p1913 (primesCons p3739 primesNil)))))))) rfl rfl
lemma p701 : Nat.Prime 701 :=
  certify 701 2 10 2 [2, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 primesNil))) rfl rfl
lemma p1987 : Nat.Prime 1987 :=
  certify 1987 2 11 1 [2, 3, 331] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p331 primesNil))) rfl rfl
lemma p7949 : Nat.Prime 7949 :=
  certify 7949 2 13 2 [2, 1987] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1987 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p5243237787764471809 : Nat.Prime 5243237787764471809 :=
  certify 5243237787764471809 7 63 11 [2, 3, 41, 97, 397, 701, 7949] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p41 (primesCons p97 (primesCons p397 (primesCons p701 (primesCons p7949 primesNil))))))) rfl rfl
lemma p71 : Nat.Prime 71 :=
  certify 71 7 7 1 [2, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 primesNil))) rfl rfl
lemma p2273 : Nat.Prime 2273 :=
  certify 2273 3 12 5 [2, 71] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p71 primesNil)) rfl rfl
lemma p17981 : Nat.Prime 17981 :=
  certify 17981 2 15 2 [2, 5, 29, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p29 (primesCons p31 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p15729713363291627521 : Nat.Prime 15729713363291627521 :=
  certify 15729713363291627521 7 64 13 [2, 3, 5, 47, 97, 229, 2273, 17981] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p47 (primesCons p97 (primesCons p229 (primesCons p2273 (primesCons p17981 primesNil)))))))) rfl rfl
lemma p2843 : Nat.Prime 2843 :=
  certify 2843 2 12 2 [2, 7, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p29 primesNil))) rfl rfl
lemma p7669 : Nat.Prime 7669 :=
  certify 7669 2 13 3 [2, 3, 71] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p71 primesNil))) rfl rfl
lemma p30677 : Nat.Prime 30677 :=
  certify 30677 2 15 2 [2, 7669] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7669 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p47189140089849618433 : Nat.Prime 47189140089849618433 :=
  certify 47189140089849618433 10 66 13 [2, 3, 11, 13, 911, 2843, 30677] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p13 (primesCons p911 (primesCons p2843 (primesCons p30677 primesNil))))))) rfl rfl
lemma p449 : Nat.Prime 449 :=
  certify 449 3 9 6 [2, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 primesNil)) rfl rfl
lemma p2011 : Nat.Prime 2011 :=
  certify 2011 3 11 1 [2, 3, 5, 67] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p67 primesNil)))) rfl rfl
lemma p181 : Nat.Prime 181 :=
  certify 181 2 8 2 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p3259 : Nat.Prime 3259 :=
  certify 3259 3 12 2 [2, 3, 181] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p181 primesNil))) rfl rfl
lemma p13037 : Nat.Prime 13037 :=
  certify 13037 2 14 2 [2, 3259] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3259 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p141567420269545340929 : Nat.Prime 141567420269545340929 :=
  certify 141567420269545340929 7 67 14 [2, 3, 11, 13, 29, 59, 449, 2011, 13037] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p13 (primesCons p29 (primesCons p59 (primesCons p449 (primesCons p2011 (primesCons p13037 primesNil))))))))) rfl rfl
lemma p73 : Nat.Prime 73 :=
  certify 73 5 7 3 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p293 : Nat.Prime 293 :=
  certify 293 2 9 2 [2, 73] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p73 primesNil)) rfl rfl
lemma p3539 : Nat.Prime 3539 :=
  certify 3539 2 12 1 [2, 29, 61] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p29 (primesCons p61 primesNil))) rfl rfl
lemma p22721 : Nat.Prime 22721 :=
  certify 22721 3 15 6 [2, 5, 71] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p71 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p424702260808606482433 : Nat.Prime 424702260808606482433 :=
  certify 424702260808606482433 11 69 16 [2, 3, 277, 293, 331, 3539, 22721] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p277 (primesCons p293 (primesCons p331 (primesCons p3539 (primesCons p22721 primesNil))))))) rfl rfl
lemma p149 : Nat.Prime 149 :=
  certify 149 2 8 2 [2, 37] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p37 primesNil)) rfl rfl
lemma p509 : Nat.Prime 509 :=
  certify 509 2 9 2 [2, 127] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p127 primesNil)) rfl rfl
lemma p599 : Nat.Prime 599 :=
  certify 599 7 10 1 [2, 13, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p23 primesNil))) rfl rfl
lemma p659 : Nat.Prime 659 :=
  certify 659 2 10 1 [2, 7, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p47 primesNil))) rfl rfl
lemma p157 : Nat.Prime 157 :=
  certify 157 5 8 2 [2, 3, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 primesNil))) rfl rfl
lemma p14759 : Nat.Prime 14759 :=
  certify 14759 17 14 1 [2, 47, 157] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p47 (primesCons p157 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1274106782425591054337 : Nat.Prime 1274106782425591054337 :=
  certify 1274106782425591054337 3 71 18 [2, 11, 149, 509, 599, 659, 14759] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p149 (primesCons p509 (primesCons p599 (primesCons p659 (primesCons p14759 primesNil))))))) rfl rfl
lemma p883 : Nat.Prime 883 :=
  certify 883 2 10 2 [2, 3, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 primesNil))) rfl rfl
lemma p8831 : Nat.Prime 8831 :=
  certify 8831 7 14 1 [2, 5, 883] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p883 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p3822320347276349276161 : Nat.Prime 3822320347276349276161 :=
  certify 3822320347276349276161 23 72 19 [2, 3, 5, 11, 19, 37, 97, 239, 307, 8831] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 (primesCons p19 (primesCons p37 (primesCons p97 (primesCons p239 (primesCons p307 (primesCons p8831 primesNil)))))))))) rfl rfl
lemma p677 : Nat.Prime 677 :=
  certify 677 2 10 2 [2, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 primesNil)) rfl rfl
lemma p691 : Nat.Prime 691 :=
  certify 691 3 10 1 [2, 3, 5, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p23 primesNil)))) rfl rfl
lemma p2153 : Nat.Prime 2153 :=
  certify 2153 3 12 3 [2, 269] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p269 primesNil)) rfl rfl
lemma p1663 : Nat.Prime 1663 :=
  certify 1663 3 11 1 [2, 3, 277] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p277 primesNil))) rfl rfl
lemma p6653 : Nat.Prime 6653 :=
  certify 6653 2 13 2 [2, 1663] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1663 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p11466961041828417110017 : Nat.Prime 11466961041828417110017 :=
  certify 11466961041828417110017 11 74 25 [2, 3, 17, 677, 691, 2153, 6653] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p677 (primesCons p691 (primesCons p2153 (primesCons p6653 primesNil))))))) rfl rfl
lemma p1831 : Nat.Prime 1831 :=
  certify 1831 3 11 1 [2, 3, 5, 61] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p61 primesNil)))) rfl rfl
lemma p39631 : Nat.Prime 39631 :=
  certify 39631 3 16 1 [2, 3, 5, 1321] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p1321 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p34400883125469136814081 : Nat.Prime 34400883125469136814081 :=
  certify 34400883125469136814081 3 75 23 [2, 5, 17, 59, 191, 1831, 39631] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p17 (primesCons p59 (primesCons p191 (primesCons p1831 (primesCons p39631 primesNil))))))) rfl rfl
lemma p641 : Nat.Prime 641 :=
  certify 641 3 10 7 [2, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 primesNil)) rfl rfl
lemma p1721 : Nat.Prime 1721 :=
  certify 1721 3 11 3 [2, 5, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p43 primesNil))) rfl rfl
lemma p8209 : Nat.Prime 8209 :=
  certify 8209 7 14 4 [2, 3, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p103202649376367623274497 : Nat.Prime 103202649376367623274497 :=
  certify 103202649376367623274497 5 77 24 [2, 3, 17, 19, 641, 701, 1721, 8209] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p19 (primesCons p641 (primesCons p701 (primesCons p1721 (primesCons p8209 primesNil)))))))) rfl rfl
lemma p107 : Nat.Prime 107 :=
  certify 107 2 7 1 [2, 53] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p53 primesNil)) rfl rfl
lemma p241 : Nat.Prime 241 :=
  certify 241 7 8 4 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p2411 : Nat.Prime 2411 :=
  certify 2411 6 12 1 [2, 5, 241] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p241 primesNil))) rfl rfl
lemma p10891 : Nat.Prime 10891 :=
  certify 10891 2 14 2 [2, 3, 5, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p309607948129008061775873 : Nat.Prime 309607948129008061775873 :=
  certify 309607948129008061775873 3 79 26 [2, 7, 23, 31, 47, 107, 2411, 10891] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p23 (primesCons p31 (primesCons p47 (primesCons p107 (primesCons p2411 (primesCons p10891 primesNil)))))))) rfl rfl
lemma p521 : Nat.Prime 521 :=
  certify 521 3 10 3 [2, 5, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p13 primesNil))) rfl rfl
lemma p2347 : Nat.Prime 2347 :=
  certify 2347 3 12 1 [2, 3, 17, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p23 primesNil)))) rfl rfl
lemma p3709 : Nat.Prime 3709 :=
  certify 3709 2 12 2 [2, 3, 103] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p103 primesNil))) rfl rfl
lemma p137 : Nat.Prime 137 :=
  certify 137 3 8 3 [2, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 primesNil)) rfl rfl
lemma p6577 : Nat.Prime 6577 :=
  certify 6577 5 13 4 [2, 3, 137] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p137 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p928823844386776218075137 : Nat.Prime 928823844386776218075137 :=
  certify 928823844386776218075137 3 80 30 [2, 29, 521, 2347, 3709, 6577] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p29 (primesCons p521 (primesCons p2347 (primesCons p3709 (primesCons p6577 primesNil)))))) rfl rfl
lemma p421 : Nat.Prime 421 :=
  certify 421 2 9 2 [2, 3, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 primesNil)))) rfl rfl
lemma p811 : Nat.Prime 811 :=
  certify 811 3 10 4 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p1607 : Nat.Prime 1607 :=
  certify 1607 5 11 1 [2, 11, 73] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p73 primesNil))) rfl rfl
lemma p18425863 : Nat.Prime 18425863 :=
  certify 18425863 7 25 2 [2, 3, 7, 13, 1607] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p13 (primesCons p1607 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2786471533160323822387201 : Nat.Prime 2786471533160323822387201 :=
  certify 2786471533160323822387201 14 82 29 [2, 3, 5, 11, 421, 811, 18425863] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 (primesCons p421 (primesCons p811 (primesCons p18425863 primesNil))))))) rfl rfl
lemma p1297 : Nat.Prime 1297 :=
  certify 1297 10 11 4 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p2393 : Nat.Prime 2393 :=
  certify 2393 3 12 3 [2, 13, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p23 primesNil))) rfl rfl
lemma p4787 : Nat.Prime 4787 :=
  certify 4787 2 13 1 [2, 2393] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p2393 primesNil)) rfl rfl
lemma p28723 : Nat.Prime 28723 :=
  certify 28723 2 15 1 [2, 3, 4787] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p4787 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p8359414599480415805767681 : Nat.Prime 8359414599480415805767681 :=
  certify 8359414599480415805767681 7 83 34 [2, 3, 5, 13, 83, 269, 1297, 28723] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p13 (primesCons p83 (primesCons p269 (primesCons p1297 (primesCons p28723 primesNil)))))))) rfl rfl
lemma p1279 : Nat.Prime 1279 :=
  certify 1279 3 11 2 [2, 3, 71] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p71 primesNil))) rfl rfl
lemma p1109 : Nat.Prime 1109 :=
  certify 1109 2 11 2 [2, 277] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p277 primesNil)) rfl rfl
lemma p19963 : Nat.Prime 19963 :=
  certify 19963 2 15 2 [2, 3, 1109] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p1109 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p25078243798424754742886401 : Nat.Prime 25078243798424754742886401 :=
  certify 25078243798424754742886401 13 85 34 [2, 3, 5, 11, 23, 131, 1279, 19963] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 (primesCons p23 (primesCons p131 (primesCons p1279 (primesCons p19963 primesNil)))))))) rfl rfl
lemma p419 : Nat.Prime 419 :=
  certify 419 2 9 1 [2, 11, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p19 primesNil))) rfl rfl
lemma p3457 : Nat.Prime 3457 :=
  certify 3457 7 12 7 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p3067 : Nat.Prime 3067 :=
  certify 3067 2 12 1 [2, 3, 7, 73] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p73 primesNil)))) rfl rfl
lemma p12269 : Nat.Prime 12269 :=
  certify 12269 2 14 2 [2, 3067] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3067 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p75234731395264214005186561 : Nat.Prime 75234731395264214005186561 :=
  certify 75234731395264214005186561 17 86 36 [2, 3, 5, 37, 419, 3457, 12269] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p37 (primesCons p419 (primesCons p3457 (primesCons p12269 primesNil))))))) rfl rfl
lemma p439 : Nat.Prime 439 :=
  certify 439 15 9 1 [2, 3, 73] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p73 primesNil))) rfl rfl
lemma p87991 : Nat.Prime 87991 :=
  certify 87991 6 17 1 [2, 3, 5, 7, 419] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p419 primesNil))))) rfl rfl
lemma p151 : Nat.Prime 151 :=
  certify 151 6 8 2 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p1511 : Nat.Prime 1511 :=
  certify 1511 11 11 1 [2, 5, 151] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p151 primesNil))) rfl rfl
lemma p3023 : Nat.Prime 3023 :=
  certify 3023 5 12 1 [2, 1511] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1511 primesNil)) rfl rfl
lemma p6047 : Nat.Prime 6047 :=
  certify 6047 5 13 1 [2, 3023] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3023 primesNil)) rfl rfl
lemma p520043 : Nat.Prime 520043 :=
  certify 520043 2 19 1 [2, 43, 6047] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p43 (primesCons p6047 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p225704194185791920461053953 : Nat.Prime 225704194185791920461053953 :=
  certify 225704194185791920461053953 7 88 35 [2, 3, 109, 439, 87991, 520043] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p109 (primesCons p439 (primesCons p87991 (primesCons p520043 primesNil)))))) rfl rfl
lemma p113 : Nat.Prime 113 :=
  certify 113 3 7 4 [2, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 primesNil)) rfl rfl
lemma p227 : Nat.Prime 227 :=
  certify 227 2 8 1 [2, 113] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p113 primesNil)) rfl rfl
lemma p367 : Nat.Prime 367 :=
  certify 367 6 9 1 [2, 3, 61] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p61 primesNil))) rfl rfl
lemma p571 : Nat.Prime 571 :=
  certify 571 3 10 1 [2, 3, 5, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p19 primesNil)))) rfl rfl
lemma p5441 : Nat.Prime 5441 :=
  certify 5441 3 13 6 [2, 5, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p17 primesNil))) rfl rfl
lemma p10883 : Nat.Prime 10883 :=
  certify 10883 2 14 1 [2, 5441] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5441 primesNil)) rfl rfl
lemma p21767 : Nat.Prime 21767 :=
  certify 21767 5 15 1 [2, 10883] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p10883 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p677112582557198774370828289 : Nat.Prime 677112582557198774370828289 :=
  certify 677112582557198774370828289 7 90 38 [2, 3, 13, 61, 227, 367, 571, 21767] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p61 (primesCons p227 (primesCons p367 (primesCons p571 (primesCons p21767 primesNil)))))))) rfl rfl
lemma p359 : Nat.Prime 359 :=
  certify 359 7 9 1 [2, 179] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p179 primesNil)) rfl rfl
lemma p1009 : Nat.Prime 1009 :=
  certify 1009 11 10 4 [2, 3, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 primesNil))) rfl rfl
lemma p7211 : Nat.Prime 7211 :=
  certify 7211 2 13 1 [2, 5, 7, 103] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p103 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2031337747671228811350900737 : Nat.Prime 2031337747671228811350900737 :=
  certify 2031337747671228811350900737 3 91 45 [2, 23, 31, 359, 1009, 7211] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p23 (primesCons p31 (primesCons p359 (primesCons p1009 (primesCons p7211 primesNil)))))) rfl rfl
lemma p443 : Nat.Prime 443 :=
  certify 443 2 9 1 [2, 13, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p17 primesNil))) rfl rfl
lemma p3121 : Nat.Prime 3121 :=
  certify 3121 7 12 4 [2, 3, 5, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p13 primesNil)))) rfl rfl
lemma p14843 : Nat.Prime 14843 :=
  certify 14843 2 14 1 [2, 41, 181] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p41 (primesCons p181 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p6094013243013320296680652801 : Nat.Prime 6094013243013320296680652801 :=
  certify 6094013243013320296680652801 7 93 40 [2, 3, 5, 13, 277, 443, 3121, 14843] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p13 (primesCons p277 (primesCons p443 (primesCons p3121 (primesCons p14843 primesNil)))))))) rfl rfl
lemma p642247 : Nat.Prime 642247 :=
  certify 642247 3 20 1 [2, 3, 11, 37, 263] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p37 (primesCons p263 primesNil))))) rfl rfl
lemma p1097 : Nat.Prime 1097 :=
  certify 1097 3 11 3 [2, 137] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p137 primesNil)) rfl rfl
lemma p7426691 : Nat.Prime 7426691 :=
  certify 7426691 2 23 1 [2, 5, 677, 1097] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p677 (primesCons p1097 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p18282039729039957591507075073 : Nat.Prime 18282039729039957591507075073 :=
  certify 18282039729039957591507075073 5 94 41 [2, 3, 7, 83, 642247, 7426691] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p83 (primesCons p642247 (primesCons p7426691 primesNil)))))) rfl rfl
lemma p199 : Nat.Prime 199 :=
  certify 199 3 8 2 [2, 3, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 primesNil))) rfl rfl
lemma p797 : Nat.Prime 797 :=
  certify 797 2 10 2 [2, 199] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p199 primesNil)) rfl rfl
lemma p4783 : Nat.Prime 4783 :=
  certify 4783 6 13 1 [2, 3, 797] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p797 primesNil))) rfl rfl
lemma p1091 : Nat.Prime 1091 :=
  certify 1091 2 11 1 [2, 5, 109] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p109 primesNil))) rfl rfl
lemma p6547 : Nat.Prime 6547 :=
  certify 6547 2 13 1 [2, 3, 1091] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p1091 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p54846119187069706456992317441 : Nat.Prime 54846119187069706456992317441 :=
  certify 54846119187069706456992317441 3 96 43 [2, 5, 7, 11, 311, 1663, 4783, 6547] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p11 (primesCons p311 (primesCons p1663 (primesCons p4783 (primesCons p6547 primesNil)))))))) rfl rfl
lemma p281 : Nat.Prime 281 :=
  certify 281 3 9 3 [2, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 primesNil))) rfl rfl
lemma p3373 : Nat.Prime 3373 :=
  certify 3373 5 12 2 [2, 3, 281] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p281 primesNil))) rfl rfl
lemma p487 : Nat.Prime 487 :=
  certify 487 3 9 5 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p4871 : Nat.Prime 4871 :=
  certify 4871 11 13 1 [2, 5, 487] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p487 primesNil))) rfl rfl
lemma p1753 : Nat.Prime 1753 :=
  certify 1753 7 11 3 [2, 3, 73] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p73 primesNil))) rfl rfl
lemma p827417 : Nat.Prime 827417 :=
  certify 827417 3 20 3 [2, 59, 1753] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p59 (primesCons p1753 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p164538357561208424479628197889 : Nat.Prime 164538357561208424479628197889 :=
  certify 164538357561208424479628197889 3 98 48 [2, 43, 3373, 4871, 827417] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p43 (primesCons p3373 (primesCons p4871 (primesCons p827417 primesNil))))) rfl rfl
lemma p881 : Nat.Prime 881 :=
  certify 881 3 10 4 [2, 5, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p11 primesNil))) rfl rfl
lemma p3323 : Nat.Prime 3323 :=
  certify 3323 2 12 1 [2, 11, 151] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p151 primesNil))) rfl rfl
lemma p373 : Nat.Prime 373 :=
  certify 373 2 9 2 [2, 3, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p31 primesNil))) rfl rfl
lemma p48491 : Nat.Prime 48491 :=
  certify 48491 2 16 1 [2, 5, 13, 373] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p13 (primesCons p373 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p493615072683340491131197587457 : Nat.Prime 493615072683340491131197587457 :=
  certify 493615072683340491131197587457 10 99 46 [2, 3, 7, 13, 181, 881, 3323, 48491] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p13 (primesCons p181 (primesCons p881 (primesCons p3323 (primesCons p48491 primesNil)))))))) rfl rfl
lemma p173 : Nat.Prime 173 :=
  certify 173 2 8 2 [2, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p43 primesNil)) rfl rfl
lemma p347 : Nat.Prime 347 :=
  certify 347 2 9 1 [2, 173] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p173 primesNil)) rfl rfl
lemma p2777 : Nat.Prime 2777 :=
  certify 2777 3 12 3 [2, 347] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p347 primesNil)) rfl rfl
lemma p23623 : Nat.Prime 23623 :=
  certify 23623 6 15 1 [2, 3, 31, 127] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p31 (primesCons p127 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1480845218049224969578245783553 : Nat.Prime 1480845218049224969578245783553 :=
  certify 1480845218049224969578245783553 5 101 53 [2, 3, 7, 131, 911, 2777, 23623] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p131 (primesCons p911 (primesCons p2777 (primesCons p23623 primesNil))))))) rfl rfl
lemma p1171 : Nat.Prime 1171 :=
  certify 1171 2 11 2 [2, 3, 5, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p13 primesNil)))) rfl rfl
lemma p12511 : Nat.Prime 12511 :=
  certify 12511 3 14 2 [2, 3, 5, 139] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p139 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p4442535654146828794954745118721 : Nat.Prime 4442535654146828794954745118721 :=
  certify 4442535654146828794954745118721 14 102 49 [2, 3, 5, 13, 67, 509, 1171, 12511] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p13 (primesCons p67 (primesCons p509 (primesCons p1171 (primesCons p12511 primesNil)))))))) rfl rfl
lemma p1399 : Nat.Prime 1399 :=
  certify 1399 13 11 1 [2, 3, 233] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p233 primesNil))) rfl rfl
lemma p4177 : Nat.Prime 4177 :=
  certify 4177 5 13 4 [2, 3, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p29 primesNil))) rfl rfl
lemma p6263 : Nat.Prime 6263 :=
  certify 6263 5 13 1 [2, 31, 101] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p31 (primesCons p101 primesNil))) rfl rfl
lemma p12527 : Nat.Prime 12527 :=
  certify 12527 5 14 1 [2, 6263] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p6263 primesNil)) rfl rfl
lemma p37579 : Nat.Prime 37579 :=
  certify 37579 2 16 1 [2, 3, 6263] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p6263 primesNil))) rfl rfl
lemma p112691 : Nat.Prime 112691 :=
  certify 112691 2 17 1 [2, 5, 59, 191] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p59 (primesCons p191 primesNil)))) rfl rfl
lemma p338033 : Nat.Prime 338033 :=
  certify 338033 3 19 4 [2, 37, 571] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p37 (primesCons p571 primesNil))) rfl rfl
lemma p3169 : Nat.Prime 3169 :=
  certify 3169 7 12 5 [2, 3, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 primesNil))) rfl rfl
lemma p126761 : Nat.Prime 126761 :=
  certify 126761 3 17 3 [2, 5, 3169] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p3169 primesNil))) rfl rfl
lemma p1014089 : Nat.Prime 1014089 :=
  certify 1014089 3 20 3 [2, 126761] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p126761 primesNil)) rfl rfl
lemma p1181 : Nat.Prime 1181 :=
  certify 1181 7 11 2 [2, 5, 59] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p59 primesNil))) rfl rfl
lemma p3042257 : Nat.Prime 3042257 :=
  certify 3042257 3 22 4 [2, 7, 23, 1181] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p23 (primesCons p1181 primesNil)))) rfl rfl
lemma p9126757 : Nat.Prime 9126757 :=
  certify 9126757 2 24 4 [2, 3, 17, 1657] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p1657 primesNil)))) rfl rfl
lemma p3907 : Nat.Prime 3907 :=
  certify 3907 2 12 2 [2, 3, 7, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p31 primesNil)))) rfl rfl
lemma p27380257 : Nat.Prime 27380257 :=
  certify 27380257 10 25 5 [2, 3, 73, 3907] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p73 (primesCons p3907 primesNil)))) rfl rfl
lemma p82140769 : Nat.Prime 82140769 :=
  certify 82140769 11 27 5 [2, 3, 73, 3907] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p73 (primesCons p3907 primesNil)))) rfl rfl
lemma p859 : Nat.Prime 859 :=
  certify 859 2 10 1 [2, 3, 11, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p13 primesNil)))) rfl rfl
lemma p25771 : Nat.Prime 25771 :=
  certify 25771 2 15 1 [2, 3, 5, 859] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p859 primesNil)))) rfl rfl
lemma p246422303 : Nat.Prime 246422303 :=
  certify 246422303 5 28 1 [2, 7, 683, 25771] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p683 (primesCons p25771 primesNil)))) rfl rfl
lemma p739266907 : Nat.Prime 739266907 :=
  certify 739266907 2 30 1 [2, 3, 7, 683, 25771] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p683 (primesCons p25771 primesNil))))) rfl rfl
lemma p2217800719 : Nat.Prime 2217800719 :=
  certify 2217800719 6 32 2 [2, 3, 7, 683, 25771] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p683 (primesCons p25771 primesNil))))) rfl rfl
lemma p809 : Nat.Prime 809 :=
  certify 809 3 10 3 [2, 101] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p101 primesNil)) rfl rfl
lemma p39163 : Nat.Prime 39163 :=
  certify 39163 2 16 1 [2, 3, 61, 107] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p61 (primesCons p107 primesNil)))) rfl rfl
lemma p6653402071 : Nat.Prime 6653402071 :=
  certify 6653402071 7 33 1 [2, 3, 5, 7, 809, 39163] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p809 (primesCons p39163 primesNil)))))) rfl rfl
lemma p2719 : Nat.Prime 2719 :=
  certify 2719 3 12 2 [2, 3, 151] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p151 primesNil))) rfl rfl
lemma p2729 : Nat.Prime 2729 :=
  certify 2729 3 12 3 [2, 11, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p31 primesNil))) rfl rfl
lemma p19960206191 : Nat.Prime 19960206191 :=
  certify 19960206191 14 35 1 [2, 5, 269, 2719, 2729] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p269 (primesCons p2719 (primesCons p2729 primesNil))))) rfl rfl
lemma p769 : Nat.Prime 769 :=
  certify 769 11 10 8 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p475243 : Nat.Prime 475243 :=
  certify 475243 2 19 1 [2, 3, 103, 769] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p103 (primesCons p769 primesNil)))) rfl rfl
lemma p118810751 : Nat.Prime 118810751 :=
  certify 118810751 11 27 3 [2, 5, 475243] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p475243 primesNil))) rfl rfl
lemma p1425729013 : Nat.Prime 1425729013 :=
  certify 1425729013 6 31 2 [2, 3, 118810751] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p118810751 primesNil))) rfl rfl
lemma p59880618547 : Nat.Prime 59880618547 :=
  certify 59880618547 3 36 1 [2, 3, 7, 1425729013] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p1425729013 primesNil)))) rfl rfl
lemma p18307 : Nat.Prime 18307 :=
  certify 18307 11 15 4 [2, 3, 113] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p113 primesNil))) rfl rfl
lemma p109843 : Nat.Prime 109843 :=
  certify 109843 2 17 1 [2, 3, 18307] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p18307 primesNil))) rfl rfl
lemma p3407 : Nat.Prime 3407 :=
  certify 3407 5 12 1 [2, 13, 131] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p131 primesNil))) rfl rfl
lemma p20443 : Nat.Prime 20443 :=
  certify 20443 2 15 1 [2, 3, 3407] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p3407 primesNil))) rfl rfl
lemma p817721 : Nat.Prime 817721 :=
  certify 817721 6 20 3 [2, 5, 20443] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p20443 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p179641855607 : Nat.Prime 179641855607 :=
  certify 179641855607 5 38 1 [2, 109843, 817721] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p109843 (primesCons p817721 primesNil))) rfl rfl
lemma p977 : Nat.Prime 977 :=
  certify 977 3 10 4 [2, 61] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p61 primesNil)) rfl rfl
lemma p54713 : Nat.Prime 54713 :=
  certify 54713 5 16 3 [2, 7, 977] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p977 primesNil))) rfl rfl
lemma p820837 : Nat.Prime 820837 :=
  certify 820837 5 20 2 [2, 3, 151] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p151 primesNil))) rfl rfl
lemma p4925023 : Nat.Prime 4925023 :=
  certify 4925023 3 23 1 [2, 3, 820837] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p820837 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p538925566799 : Nat.Prime 538925566799 :=
  certify 538925566799 7 39 1 [2, 54713, 4925023] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p54713 (primesCons p4925023 primesNil))) rfl rfl
lemma p39097 : Nat.Prime 39097 :=
  certify 39097 5 16 3 [2, 3, 181] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p181 primesNil))) rfl rfl
lemma p69592661 : Nat.Prime 69592661 :=
  certify 69592661 2 27 2 [2, 5, 89, 39097] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p89 (primesCons p39097 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1616776700353 : Nat.Prime 1616776700353 :=
  certify 1616776700353 5 41 6 [2, 3, 11, 69592661] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p69592661 primesNil)))) rfl rfl
lemma p167 : Nat.Prime 167 :=
  certify 167 5 8 1 [2, 83] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p83 primesNil)) rfl rfl
lemma p1373 : Nat.Prime 1373 :=
  certify 1373 2 11 3 [2, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 primesNil)) rfl rfl
lemma p1554592981 : Nat.Prime 1554592981 :=
  certify 1554592981 2 31 2 [2, 3, 5, 113, 167, 1373] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p113 (primesCons p167 (primesCons p1373 primesNil)))))) rfl rfl
lemma p15545929811 : Nat.Prime 15545929811 :=
  certify 15545929811 2 34 1 [2, 5, 1554592981] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p1554592981 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p4850330101033 : Nat.Prime 4850330101033 :=
  certify 4850330101033 10 43 3 [2, 3, 13, 15545929811] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p15545929811 primesNil)))) rfl rfl
lemma p52051 : Nat.Prime 52051 :=
  certify 52051 2 16 2 [2, 3, 5, 347] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p347 primesNil)))) rfl rfl
lemma p5839081181 : Nat.Prime 5839081181 :=
  certify 5839081181 2 33 2 [2, 5, 71, 79, 52051] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p71 (primesCons p79 (primesCons p52051 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p14550990303053 : Nat.Prime 14550990303053 :=
  certify 14550990303053 2 44 2 [2, 7, 89, 5839081181] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p89 (primesCons p5839081181 primesNil)))) rfl rfl
lemma p547 : Nat.Prime 547 :=
  certify 547 2 10 1 [2, 3, 7, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p13 primesNil)))) rfl rfl
lemma p2803 : Nat.Prime 2803 :=
  certify 2803 2 12 1 [2, 3, 467] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p467 primesNil))) rfl rfl
lemma p353179 : Nat.Prime 353179 :=
  certify 353179 10 19 2 [2, 3, 7, 2803] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p2803 primesNil)))) rfl rfl
lemma p10595371 : Nat.Prime 10595371 :=
  certify 10595371 2 24 1 [2, 3, 5, 353179] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p353179 primesNil)))) rfl rfl
lemma p5700309599 : Nat.Prime 5700309599 :=
  certify 5700309599 17 33 1 [2, 269, 10595371] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p269 (primesCons p10595371 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p43652970909143 : Nat.Prime 43652970909143 :=
  certify 43652970909143 7 46 1 [2, 7, 547, 5700309599] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p547 (primesCons p5700309599 primesNil)))) rfl rfl
lemma p3359 : Nat.Prime 3359 :=
  certify 3359 11 12 1 [2, 23, 73] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p23 (primesCons p73 primesNil))) rfl rfl
lemma p1941503 : Nat.Prime 1941503 :=
  certify 1941503 5 21 2 [2, 17, 3359] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p3359 primesNil))) rfl rfl
lemma p4974130687 : Nat.Prime 4974130687 :=
  certify 4974130687 3 33 1 [2, 3, 7, 61, 1941503] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p61 (primesCons p1941503 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p130958912727337 : Nat.Prime 130958912727337 :=
  certify 130958912727337 10 47 3 [2, 3, 1097, 4974130687] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p1097 (primesCons p4974130687 primesNil)))) rfl rfl
lemma p919 : Nat.Prime 919 :=
  certify 919 7 10 3 [2, 3, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 primesNil))) rfl rfl
lemma p2969 : Nat.Prime 2969 :=
  certify 2969 3 12 3 [2, 7, 53] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p53 primesNil))) rfl rfl
lemma p7321 : Nat.Prime 7321 :=
  certify 7321 7 13 3 [2, 3, 5, 61] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p61 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p392876738181709 : Nat.Prime 392876738181709 :=
  certify 392876738181709 10 49 2 [2, 3, 11, 149, 919, 2969, 7321] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p149 (primesCons p919 (primesCons p2969 (primesCons p7321 primesNil))))))) rfl rfl
lemma p631 : Nat.Prime 631 :=
  certify 631 3 10 2 [2, 3, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 primesNil)))) rfl rfl
lemma p1783 : Nat.Prime 1783 :=
  certify 1783 10 11 4 [2, 3, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 primesNil))) rfl rfl
lemma p907 : Nat.Prime 907 :=
  certify 907 2 10 1 [2, 3, 151] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p151 primesNil))) rfl rfl
lemma p5443 : Nat.Prime 5443 :=
  certify 5443 2 13 1 [2, 3, 907] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p907 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1178630214542653 : Nat.Prime 1178630214542653 :=
  certify 1178630214542653 2 51 2 [2, 3, 43, 373, 631, 1783, 5443] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p43 (primesCons p373 (primesCons p631 (primesCons p1783 (primesCons p5443 primesNil))))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p3535890643627957 : Nat.Prime 3535890643627957 :=
  certify 3535890643627957 2 52 2 [2, 3, 43, 373, 631, 1783, 5443] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p43 (primesCons p373 (primesCons p631 (primesCons p1783 (primesCons p5443 primesNil))))))) rfl rfl
lemma p1303 : Nat.Prime 1303 :=
  certify 1303 6 11 1 [2, 3, 7, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p31 primesNil)))) rfl rfl
lemma p2243 : Nat.Prime 2243 :=
  certify 2243 2 12 1 [2, 19, 59] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p19 (primesCons p59 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p10607671930882531 : Nat.Prime 10607671930882531 :=
  certify 10607671930882531 7 54 1 [2, 3, 5, 7, 71, 229, 1063, 1303, 2243] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p71 (primesCons p229 (primesCons p1063 (primesCons p1303 (primesCons p2243 primesNil))))))))) rfl rfl
lemma p563 : Nat.Prime 563 :=
  certify 563 2 10 1 [2, 281] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p281 primesNil)) rfl rfl
lemma p2251 : Nat.Prime 2251 :=
  certify 2251 7 12 3 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p4201 : Nat.Prime 4201 :=
  certify 4201 11 13 3 [2, 3, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p31823015792647249 : Nat.Prime 31823015792647249 :=
  certify 31823015792647249 17 55 4 [2, 3, 13, 31, 103, 563, 2251, 4201] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p31 (primesCons p103 (primesCons p563 (primesCons p2251 (primesCons p4201 primesNil)))))))) rfl rfl
lemma p2053 : Nat.Prime 2053 :=
  certify 2053 2 12 3 [2, 3, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 primesNil))) rfl rfl
lemma p1559 : Nat.Prime 1559 :=
  certify 1559 19 11 1 [2, 19, 41] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p19 (primesCons p41 primesNil))) rfl rfl
lemma p3119 : Nat.Prime 3119 :=
  certify 3119 7 12 1 [2, 1559] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1559 primesNil)) rfl rfl
lemma p11149 : Nat.Prime 11149 :=
  certify 11149 10 14 2 [2, 3, 929] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p929 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p95469047377919041 : Nat.Prime 95469047377919041 :=
  certify 95469047377919041 11 57 6 [2, 3, 5, 7, 199, 2053, 3119, 11149] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p199 (primesCons p2053 (primesCons p3119 (primesCons p11149 primesNil)))))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p286407142133757121 : Nat.Prime 286407142133757121 :=
  certify 286407142133757121 29 58 6 [2, 3, 5, 7, 199, 2053, 3119, 11149] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p199 (primesCons p2053 (primesCons p3119 (primesCons p11149 primesNil)))))))) rfl rfl
lemma p1151 : Nat.Prime 1151 :=
  certify 1151 17 11 2 [2, 5, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p23 primesNil))) rfl rfl
lemma p4933 : Nat.Prime 4933 :=
  certify 4933 2 13 2 [2, 3, 137] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p137 primesNil))) rfl rfl
lemma p14657 : Nat.Prime 14657 :=
  certify 14657 3 14 6 [2, 229] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p229 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p859221426400971649 : Nat.Prime 859221426400971649 :=
  certify 859221426400971649 31 60 7 [2, 3, 7, 23, 167, 1151, 4933, 14657] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p23 (primesCons p167 (primesCons p1151 (primesCons p4933 (primesCons p14657 primesNil)))))))) rfl rfl
lemma p433 : Nat.Prime 433 :=
  certify 433 5 9 4 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p2311 : Nat.Prime 2311 :=
  certify 2311 3 12 1 [2, 3, 5, 7, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p11 primesNil))))) rfl rfl
lemma p18131 : Nat.Prime 18131 :=
  certify 18131 7 15 2 [2, 5, 7, 37] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p37 primesNil)))) rfl rfl
lemma p36263 : Nat.Prime 36263 :=
  certify 36263 5 16 1 [2, 18131] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p18131 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2577664279202523649 : Nat.Prime 2577664279202523649 :=
  certify 2577664279202523649 7 62 9 [2, 3, 103, 433, 449, 2311, 36263] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p103 (primesCons p433 (primesCons p449 (primesCons p2311 (primesCons p36263 primesNil))))))) rfl rfl
lemma p2423 : Nat.Prime 2423 :=
  certify 2423 5 12 1 [2, 7, 173] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p173 primesNil))) rfl rfl
lemma p4297 : Nat.Prime 4297 :=
  certify 4297 5 13 3 [2, 3, 179] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p179 primesNil))) rfl rfl
lemma p9413 : Nat.Prime 9413 :=
  certify 9413 3 14 2 [2, 13, 181] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p181 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p7732992837605544961 : Nat.Prime 7732992837605544961 :=
  certify 7732992837605544961 31 63 10 [2, 3, 5, 11, 467, 2423, 4297, 9413] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 (primesCons p467 (primesCons p2423 (primesCons p4297 (primesCons p9413 primesNil)))))))) rfl rfl
lemma p1051 : Nat.Prime 1051 :=
  certify 1051 7 11 2 [2, 3, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 primesNil)))) rfl rfl
lemma p1033 : Nat.Prime 1033 :=
  certify 1033 5 11 3 [2, 3, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p43 primesNil))) rfl rfl
lemma p4133 : Nat.Prime 4133 :=
  certify 4133 2 13 2 [2, 1033] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1033 primesNil)) rfl rfl
lemma p4483 : Nat.Prime 4483 :=
  certify 4483 2 13 3 [2, 3, 83] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p83 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p23198978512810098689 : Nat.Prime 23198978512810098689 :=
  certify 23198978512810098689 3 65 14 [2, 19, 43, 89, 1051, 4133, 4483] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p19 (primesCons p43 (primesCons p89 (primesCons p1051 (primesCons p4133 (primesCons p4483 primesNil))))))) rfl rfl
lemma p1619 : Nat.Prime 1619 :=
  certify 1619 2 11 1 [2, 809] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p809 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p69596935538418270209 : Nat.Prime 69596935538418270209 :=
  certify 69596935538418270209 3 66 14 [2, 17, 37, 47, 131, 281, 1619, 2411] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p37 (primesCons p47 (primesCons p131 (primesCons p281 (primesCons p1619 (primesCons p2411 primesNil)))))))) rfl rfl
lemma p163 : Nat.Prime 163 :=
  certify 163 2 8 4 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p1787 : Nat.Prime 1787 :=
  certify 1787 2 11 1 [2, 19, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p19 (primesCons p47 primesNil))) rfl rfl
lemma p49123 : Nat.Prime 49123 :=
  certify 49123 2 16 2 [2, 3, 2729] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p2729 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p208790806615249911809 : Nat.Prime 208790806615249911809 :=
  certify 208790806615249911809 3 68 22 [2, 7, 71, 163, 1787, 49123] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p71 (primesCons p163 (primesCons p1787 (primesCons p49123 primesNil)))))) rfl rfl
lemma p491 : Nat.Prime 491 :=
  certify 491 2 9 2 [2, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 primesNil))) rfl rfl
lemma p431 : Nat.Prime 431 :=
  certify 431 7 9 1 [2, 5, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p43 primesNil))) rfl rfl
lemma p863 : Nat.Prime 863 :=
  certify 863 5 10 1 [2, 431] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p431 primesNil)) rfl rfl
lemma p10337 : Nat.Prime 10337 :=
  certify 10337 3 14 5 [2, 17, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p19 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p626372419845565710337 : Nat.Prime 626372419845565710337 :=
  certify 626372419845565710337 5 70 19 [2, 3, 23, 59, 67, 491, 863, 10337] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 (primesCons p59 (primesCons p67 (primesCons p491 (primesCons p863 (primesCons p10337 primesNil)))))))) rfl rfl
lemma p3527 : Nat.Prime 3527 :=
  certify 3527 5 12 1 [2, 41, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p41 (primesCons p43 primesNil))) rfl rfl
lemma p1811 : Nat.Prime 1811 :=
  certify 1811 6 11 1 [2, 5, 181] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p181 primesNil))) rfl rfl
lemma p3623 : Nat.Prime 3623 :=
  certify 3623 5 12 1 [2, 1811] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1811 primesNil)) rfl rfl
lemma p13633 : Nat.Prime 13633 :=
  certify 13633 5 14 6 [2, 3, 71] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p71 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1879117259536220553217 : Nat.Prime 1879117259536220553217 :=
  certify 1879117259536220553217 5 71 20 [2, 3, 127, 3527, 3623, 13633] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p127 (primesCons p3527 (primesCons p3623 (primesCons p13633 primesNil)))))) rfl rfl
lemma p1249 : Nat.Prime 1249 :=
  certify 1249 7 11 5 [2, 3, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 primesNil))) rfl rfl
lemma p1277 : Nat.Prime 1277 :=
  certify 1277 2 11 2 [2, 11, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p29 primesNil))) rfl rfl
lemma p10331 : Nat.Prime 10331 :=
  certify 10331 2 14 1 [2, 5, 1033] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p1033 primesNil))) rfl rfl
lemma p20663 : Nat.Prime 20663 :=
  certify 20663 5 15 1 [2, 10331] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p10331 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p5637351778608136323073 : Nat.Prime 5637351778608136323073 :=
  certify 5637351778608136323073 5 73 23 [2, 3, 7, 971, 1249, 1277, 20663] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p971 (primesCons p1249 (primesCons p1277 (primesCons p20663 primesNil))))))) rfl rfl
lemma p26209 : Nat.Prime 26209 :=
  certify 26209 11 15 5 [2, 3, 7, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p13 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p16912055335823943401473 : Nat.Prime 16912055335823943401473 :=
  certify 16912055335823943401473 10 74 22 [2, 3, 23, 29, 47, 1279, 26209] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 (primesCons p29 (primesCons p47 (primesCons p1279 (primesCons p26209 primesNil))))))) rfl rfl
lemma p1093 : Nat.Prime 1093 :=
  certify 1093 5 11 2 [2, 3, 7, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p13 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p50736166007460543332353 : Nat.Prime 50736166007460543332353 :=
  certify 50736166007460543332353 10 76 23 [2, 3, 7, 23, 137, 311, 433, 1093] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p23 (primesCons p137 (primesCons p311 (primesCons p433 (primesCons p1093 primesNil)))))))) rfl rfl
lemma p461 : Nat.Prime 461 :=
  certify 461 2 9 2 [2, 5, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p23 primesNil))) rfl rfl
lemma p3307 : Nat.Prime 3307 :=
  certify 3307 2 12 1 [2, 3, 19, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 (primesCons p29 primesNil)))) rfl rfl
lemma p13229 : Nat.Prime 13229 :=
  certify 13229 2 14 2 [2, 3307] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3307 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p152208498022325199831041 : Nat.Prime 152208498022325199831041 :=
  certify 152208498022325199831041 12 78 27 [2, 5, 7, 61, 251, 347, 461, 13229] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p61 (primesCons p251 (primesCons p347 (primesCons p461 (primesCons p13229 primesNil)))))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p456625494066975599493121 : Nat.Prime 456625494066975599493121 :=
  certify 456625494066975599493121 17 79 27 [2, 3, 5, 7, 61, 251, 347, 461, 13229] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p61 (primesCons p251 (primesCons p347 (primesCons p461 (primesCons p13229 primesNil))))))))) rfl rfl
lemma p1733 : Nat.Prime 1733 :=
  certify 1733 2 11 2 [2, 433] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p433 primesNil)) rfl rfl
lemma p3637 : Nat.Prime 3637 :=
  certify 3637 2 12 2 [2, 3, 101] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p101 primesNil))) rfl rfl
lemma p23909 : Nat.Prime 23909 :=
  certify 23909 2 15 2 [2, 43, 139] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p43 (primesCons p139 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1369876482200402946686977 : Nat.Prime 1369876482200402946686977 :=
  certify 1369876482200402946686977 5 81 31 [2, 3, 17, 83, 1733, 3637, 23909] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p83 (primesCons p1733 (primesCons p3637 (primesCons p23909 primesNil))))))) rfl rfl
lemma p197 : Nat.Prime 197 :=
  certify 197 2 8 2 [2, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 primesNil)) rfl rfl
lemma p4729 : Nat.Prime 4729 :=
  certify 4729 17 13 3 [2, 3, 197] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p197 primesNil))) rfl rfl
lemma p13613 : Nat.Prime 13613 :=
  certify 13613 2 14 2 [2, 41, 83] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p41 (primesCons p83 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p4109629446599137055211521 : Nat.Prime 4109629446599137055211521 :=
  certify 4109629446599137055211521 3 82 29 [2, 5, 17, 19, 61, 71, 4729, 13613] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p17 (primesCons p19 (primesCons p61 (primesCons p71 (primesCons p4729 (primesCons p13613 primesNil)))))))) rfl rfl
lemma p1123 : Nat.Prime 1123 :=
  certify 1123 2 11 1 [2, 3, 11, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p17 primesNil)))) rfl rfl
lemma p1601 : Nat.Prime 1601 :=
  certify 1601 3 11 6 [2, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 primesNil)) rfl rfl
lemma p3389 : Nat.Prime 3389 :=
  certify 3389 3 12 2 [2, 7, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p11 primesNil))) rfl rfl
lemma p20483 : Nat.Prime 20483 :=
  certify 20483 5 15 2 [2, 7, 11, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p11 (primesCons p19 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p12328888339794849754513409 : Nat.Prime 12328888339794849754513409 :=
  certify 12328888339794849754513409 3 84 32 [2, 23, 1123, 1601, 3389, 20483] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p23 (primesCons p1123 (primesCons p1601 (primesCons p3389 (primesCons p20483 primesNil)))))) rfl rfl
lemma p1489 : Nat.Prime 1489 :=
  certify 1489 14 11 4 [2, 3, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p31 primesNil))) rfl rfl
lemma p845753 : Nat.Prime 845753 :=
  certify 845753 3 20 3 [2, 71, 1489] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p71 (primesCons p1489 primesNil))) rfl rfl
lemma p16915061 : Nat.Prime 16915061 :=
  certify 16915061 2 25 2 [2, 5, 845753] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p845753 primesNil))) rfl rfl
lemma p18855931 : Nat.Prime 18855931 :=
  certify 18855931 2 25 1 [2, 3, 5, 43, 47, 311] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p43 (primesCons p47 (primesCons p311 primesNil)))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p36986665019384497723932673 : Nat.Prime 36986665019384497723932673 :=
  certify 36986665019384497723932673 5 85 32 [2, 3, 16915061, 18855931] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p16915061 (primesCons p18855931 primesNil)))) rfl rfl
lemma p389 : Nat.Prime 389 :=
  certify 389 2 9 2 [2, 97] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p97 primesNil)) rfl rfl
lemma p619 : Nat.Prime 619 :=
  certify 619 2 10 1 [2, 3, 103] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p103 primesNil))) rfl rfl
lemma p887 : Nat.Prime 887 :=
  certify 887 5 10 1 [2, 443] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p443 primesNil)) rfl rfl
lemma p1327 : Nat.Prime 1327 :=
  certify 1327 3 11 1 [2, 3, 13, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p17 primesNil)))) rfl rfl
lemma p5309 : Nat.Prime 5309 :=
  certify 5309 2 13 2 [2, 1327] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1327 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p110959995058127212266913793 : Nat.Prime 110959995058127212266913793 :=
  certify 110959995058127212266913793 3 87 40 [2, 89, 389, 619, 887, 5309] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p89 (primesCons p389 (primesCons p619 (primesCons p887 (primesCons p5309 primesNil)))))) rfl rfl
lemma p613 : Nat.Prime 613 :=
  certify 613 2 10 2 [2, 3, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 primesNil))) rfl rfl
lemma p1201 : Nat.Prime 1201 :=
  certify 1201 11 11 4 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p47791 : Nat.Prime 47791 :=
  certify 47791 7 16 4 [2, 3, 5, 59] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p59 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p332879985174374215097253889 : Nat.Prime 332879985174374215097253889 :=
  certify 332879985174374215097253889 17 89 38 [2, 3, 7, 11, 149, 613, 1201, 47791] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p11 (primesCons p149 (primesCons p613 (primesCons p1201 (primesCons p47791 primesNil)))))))) rfl rfl
lemma p3253 : Nat.Prime 3253 :=
  certify 3253 2 12 2 [2, 3, 271] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p271 primesNil))) rfl rfl
lemma p4969 : Nat.Prime 4969 :=
  certify 4969 11 13 3 [2, 3, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 primesNil))) rfl rfl
lemma p48781 : Nat.Prime 48781 :=
  certify 48781 6 16 2 [2, 3, 5, 271] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p271 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p998639955523039219847004161 : Nat.Prime 998639955523039219847004161 :=
  certify 998639955523039219847004161 3 90 37 [2, 5, 19, 97, 3253, 4969, 48781] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p19 (primesCons p97 (primesCons p3253 (primesCons p4969 (primesCons p48781 primesNil))))))) rfl rfl
lemma p8951 : Nat.Prime 8951 :=
  certify 8951 13 14 2 [2, 5, 179] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p179 primesNil))) rfl rfl
lemma p17903 : Nat.Prime 17903 :=
  certify 17903 5 15 1 [2, 8951] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p8951 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2995919866567852533974302721 : Nat.Prime 2995919866567852533974302721 :=
  certify 2995919866567852533974302721 3 92 43 [2, 5, 149, 179, 331, 431, 17903] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p149 (primesCons p179 (primesCons p331 (primesCons p431 (primesCons p17903 primesNil))))))) rfl rfl
lemma p4987 : Nat.Prime 4987 :=
  certify 4987 2 13 2 [2, 3, 277] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p277 primesNil))) rfl rfl
lemma p7507 : Nat.Prime 7507 :=
  certify 7507 2 13 3 [2, 3, 139] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p139 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p8987759599700852803318579201 : Nat.Prime 8987759599700852803318579201 :=
  certify 8987759599700852803318579201 7 93 42 [2, 3, 5, 17, 67, 71, 4987, 7507] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p17 (primesCons p67 (primesCons p71 (primesCons p4987 (primesCons p7507 primesNil)))))))) rfl rfl
lemma p4451 : Nat.Prime 4451 :=
  certify 4451 2 13 2 [2, 5, 89] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p89 primesNil))) rfl rfl
lemma p28027 : Nat.Prime 28027 :=
  certify 28027 2 15 4 [2, 3, 173] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p173 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p26963278799099039972746854401 : Nat.Prime 26963278799099039972746854401 :=
  certify 26963278799099039972746854401 3 95 42 [2, 5, 19, 157, 659, 4451, 28027] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p19 (primesCons p157 (primesCons p659 (primesCons p4451 (primesCons p28027 primesNil))))))) rfl rfl
lemma p4093 : Nat.Prime 4093 :=
  certify 4093 2 12 2 [2, 3, 11, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p31 primesNil)))) rfl rfl
lemma p26431 : Nat.Prime 26431 :=
  certify 26431 3 15 1 [2, 3, 5, 881] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p881 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p80889836397242553355177295873 : Nat.Prime 80889836397242553355177295873 :=
  certify 80889836397242553355177295873 3 97 46 [2, 17, 19, 67, 491, 4093, 26431] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p19 (primesCons p67 (primesCons p491 (primesCons p4093 (primesCons p26431 primesNil))))))) rfl rfl
lemma p787 : Nat.Prime 787 :=
  certify 787 2 10 1 [2, 3, 131] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p131 primesNil))) rfl rfl
lemma p3917 : Nat.Prime 3917 :=
  certify 3917 2 12 2 [2, 11, 89] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p89 primesNil))) rfl rfl
lemma p1013 : Nat.Prime 1013 :=
  certify 1013 3 10 2 [2, 11, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p23 primesNil))) rfl rfl
lemma p26339 : Nat.Prime 26339 :=
  certify 26339 2 15 1 [2, 13, 1013] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p1013 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p242669509191692721984047677441 : Nat.Prime 242669509191692721984047677441 :=
  certify 242669509191692721984047677441 13 98 45 [2, 3, 5, 7, 787, 809, 3917, 26339] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p787 (primesCons p809 (primesCons p3917 (primesCons p26339 primesNil)))))))) rfl rfl
lemma p5903 : Nat.Prime 5903 :=
  certify 5903 5 13 1 [2, 13, 227] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p227 primesNil))) rfl rfl
lemma p11807 : Nat.Prime 11807 :=
  certify 11807 5 14 1 [2, 5903] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5903 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p728008527574954352146762432513 : Nat.Prime 728008527574954352146762432513 :=
  certify 728008527574954352146762432513 5 100 51 [2, 3, 19, 37, 43, 53, 211, 11807] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 (primesCons p37 (primesCons p43 (primesCons p53 (primesCons p211 (primesCons p11807 primesNil)))))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2184025582724384548979879182337 : Nat.Prime 2184025582724384548979879182337 :=
  certify 2184025582724384548979879182337 3 101 50 [2, 7, 31, 59, 61, 683, 769, 4729] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p31 (primesCons p59 (primesCons p61 (primesCons p683 (primesCons p769 (primesCons p4729 primesNil)))))))) rfl rfl
lemma p479 : Nat.Prime 479 :=
  certify 479 13 9 1 [2, 239] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p239 primesNil)) rfl rfl
lemma p1901 : Nat.Prime 1901 :=
  certify 1901 2 11 2 [2, 5, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p19 primesNil))) rfl rfl
lemma p3719 : Nat.Prime 3719 :=
  certify 3719 7 12 2 [2, 11, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p13 primesNil))) rfl rfl
lemma p4721 : Nat.Prime 4721 :=
  certify 4721 6 13 4 [2, 5, 59] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p59 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p6552076748170087821493305081857 : Nat.Prime 6552076748170087821493305081857 :=
  certify 6552076748170087821493305081857 3 103 52 [2, 7, 13, 479, 1901, 3719, 4721] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p13 (primesCons p479 (primesCons p1901 (primesCons p3719 (primesCons p4721 primesNil))))))) rfl rfl
lemma p2357 : Nat.Prime 2357 :=
  certify 2357 2 12 2 [2, 19, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p19 (primesCons p31 primesNil))) rfl rfl
lemma p21193 : Nat.Prime 21193 :=
  certify 21193 11 15 3 [2, 3, 883] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p883 primesNil))) rfl rfl
lemma p63577 : Nat.Prime 63577 :=
  certify 63577 5 16 3 [2, 3, 883] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p883 primesNil))) rfl rfl
lemma p190717 : Nat.Prime 190717 :=
  certify 190717 2 18 2 [2, 3, 23, 691] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 (primesCons p691 primesNil)))) rfl rfl
lemma p572137 : Nat.Prime 572137 :=
  certify 572137 5 20 3 [2, 3, 31, 769] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p31 (primesCons p769 primesNil)))) rfl rfl
lemma p1716401 : Nat.Prime 1716401 :=
  certify 1716401 3 21 4 [2, 5, 7, 613] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p613 primesNil)))) rfl rfl
lemma p13003 : Nat.Prime 13003 :=
  certify 13003 5 14 1 [2, 3, 11, 197] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p197 primesNil)))) rfl rfl
lemma p5149189 : Nat.Prime 5149189 :=
  certify 5149189 6 23 2 [2, 3, 11, 13003] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p13003 primesNil)))) rfl rfl
lemma p15447547 : Nat.Prime 15447547 :=
  certify 15447547 2 24 2 [2, 3, 29, 101, 293] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p29 (primesCons p101 (primesCons p293 primesNil))))) rfl rfl
lemma p46342633 : Nat.Prime 46342633 :=
  certify 46342633 15 26 3 [2, 3, 7, 157, 251] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p157 (primesCons p251 primesNil))))) rfl rfl
lemma p139027897 : Nat.Prime 139027897 :=
  certify 139027897 11 28 3 [2, 3, 7, 157, 251] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p157 (primesCons p251 primesNil))))) rfl rfl
lemma p8273 : Nat.Prime 8273 :=
  certify 8273 3 14 4 [2, 11, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p47 primesNil))) rfl rfl
lemma p16547 : Nat.Prime 16547 :=
  certify 16547 2 15 1 [2, 8273] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p8273 primesNil)) rfl rfl
lemma p417083683 : Nat.Prime 417083683 :=
  certify 417083683 5 29 1 [2, 3, 4201, 16547] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p4201 (primesCons p16547 primesNil)))) rfl rfl
lemma p193 : Nat.Prime 193 :=
  certify 193 5 8 6 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p13177 : Nat.Prime 13177 :=
  certify 13177 5 14 3 [2, 3, 61] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p61 primesNil))) rfl rfl
lemma p79063 : Nat.Prime 79063 :=
  certify 79063 5 17 1 [2, 3, 13177] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13177 primesNil))) rfl rfl
lemma p1251251039 : Nat.Prime 1251251039 :=
  certify 1251251039 17 31 1 [2, 41, 193, 79063] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p41 (primesCons p193 (primesCons p79063 primesNil)))) rfl rfl
lemma p2267 : Nat.Prime 2267 :=
  certify 2267 2 12 1 [2, 11, 103] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p103 primesNil))) rfl rfl
lemma p2797 : Nat.Prime 2797 :=
  certify 2797 2 12 2 [2, 3, 233] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p233 primesNil))) rfl rfl
lemma p50726393 : Nat.Prime 50726393 :=
  certify 50726393 3 26 3 [2, 2267, 2797] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p2267 (primesCons p2797 primesNil))) rfl rfl
lemma p3753753083 : Nat.Prime 3753753083 :=
  certify 3753753083 2 32 1 [2, 37, 50726393] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p37 (primesCons p50726393 primesNil))) rfl rfl
lemma p4246327 : Nat.Prime 4246327 :=
  certify 4246327 5 23 2 [2, 3, 7, 67, 503] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p67 (primesCons p503 primesNil))))) rfl rfl
lemma p331213507 : Nat.Prime 331213507 :=
  certify 331213507 2 29 1 [2, 3, 13, 4246327] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p4246327 primesNil)))) rfl rfl
lemma p11261259239 : Nat.Prime 11261259239 :=
  certify 11261259239 29 34 1 [2, 17, 331213507] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p331213507 primesNil))) rfl rfl
lemma p18461 : Nat.Prime 18461 :=
  certify 18461 2 15 2 [2, 5, 13, 71] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p13 (primesCons p71 primesNil)))) rfl rfl
lemma p228751 : Nat.Prime 228751 :=
  certify 228751 3 18 4 [2, 3, 5, 61] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p61 primesNil)))) rfl rfl
lemma p33783777689 : Nat.Prime 33783777689 :=
  certify 33783777689 3 35 3 [2, 18461, 228751] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p18461 (primesCons p228751 primesNil))) rfl rfl
lemma p1889 : Nat.Prime 1889 :=
  certify 1889 3 11 5 [2, 59] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p59 primesNil)) rfl rfl
lemma p19553 : Nat.Prime 19553 :=
  certify 19553 3 15 5 [2, 13, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p47 primesNil))) rfl rfl
lemma p7239380933 : Nat.Prime 7239380933 :=
  certify 7239380933 2 33 2 [2, 7, 1889, 19553] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p1889 (primesCons p19553 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p101351333063 : Nat.Prime 101351333063 :=
  certify 101351333063 5 37 1 [2, 7, 7239380933] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p7239380933 primesNil))) rfl rfl
lemma p7489 : Nat.Prime 7489 :=
  certify 7489 7 13 6 [2, 3, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 primesNil))) rfl rfl
lemma p5067566653 : Nat.Prime 5067566653 :=
  certify 5067566653 5 33 2 [2, 3, 17, 31, 107, 7489] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p31 (primesCons p107 (primesCons p7489 primesNil)))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p304053999181 : Nat.Prime 304053999181 :=
  certify 304053999181 10 39 2 [2, 3, 5, 5067566653] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p5067566653 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p912161997541 : Nat.Prime 912161997541 :=
  certify 912161997541 6 40 2 [2, 3, 5, 5067566653] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p5067566653 primesNil)))) rfl rfl
lemma p9829 : Nat.Prime 9829 :=
  certify 9829 10 14 3 [2, 3, 7, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p13 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2736485992601 : Nat.Prime 2736485992601 :=
  certify 2736485992601 3 42 3 [2, 5, 97, 113, 127, 9829] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p97 (primesCons p113 (primesCons p127 (primesCons p9829 primesNil)))))) rfl rfl
lemma p1289 : Nat.Prime 1289 :=
  certify 1289 6 11 3 [2, 7, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p23 primesNil))) rfl rfl
lemma p23203 : Nat.Prime 23203 :=
  certify 23203 3 15 2 [2, 3, 1289] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p1289 primesNil))) rfl rfl
lemma p19423 : Nat.Prime 19423 :=
  certify 19423 3 15 2 [2, 3, 13, 83] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p83 primesNil)))) rfl rfl
lemma p427307 : Nat.Prime 427307 :=
  certify 427307 2 19 1 [2, 11, 19423] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p19423 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p8209457977789 : Nat.Prime 8209457977789 :=
  certify 8209457977789 2 43 2 [2, 3, 23, 23203, 427307] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 (primesCons p23203 (primesCons p427307 primesNil))))) rfl rfl
lemma p9227 : Nat.Prime 9227 :=
  certify 9227 2 14 1 [2, 7, 659] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p659 primesNil))) rfl rfl
lemma p365167753 : Nat.Prime 365167753 :=
  certify 365167753 5 29 3 [2, 3, 17, 97, 9227] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p97 (primesCons p9227 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p24628373933333 : Nat.Prime 24628373933333 :=
  certify 24628373933333 2 45 2 [2, 13, 1297, 365167753] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p1297 (primesCons p365167753 primesNil)))) rfl rfl
lemma p2087 : Nat.Prime 2087 :=
  certify 2087 5 12 1 [2, 7, 149] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p149 primesNil))) rfl rfl
lemma p337 : Nat.Prime 337 :=
  certify 337 10 9 4 [2, 3, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 primesNil))) rfl rfl
lemma p18199 : Nat.Prime 18199 :=
  certify 18199 11 15 3 [2, 3, 337] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p337 primesNil))) rfl rfl
lemma p327583 : Nat.Prime 327583 :=
  certify 327583 3 19 2 [2, 3, 18199] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p18199 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p972172655263 : Nat.Prime 972172655263 :=
  certify 972172655263 6 40 2 [2, 3, 79, 2087, 327583] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p79 (primesCons p2087 (primesCons p327583 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p73885121799989 : Nat.Prime 73885121799989 :=
  certify 73885121799989 2 47 2 [2, 19, 972172655263] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p19 (primesCons p972172655263 primesNil))) rfl rfl
lemma p1039 : Nat.Prime 1039 :=
  certify 1039 3 11 1 [2, 3, 173] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p173 primesNil))) rfl rfl
lemma p36073 : Nat.Prime 36073 :=
  certify 36073 5 16 3 [2, 3, 167] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p167 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p221655365399837 : Nat.Prime 221655365399837 :=
  certify 221655365399837 2 48 2 [2, 1039, 1423, 36073] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1039 (primesCons p1423 (primesCons p36073 primesNil)))) rfl rfl
lemma p719 : Nat.Prime 719 :=
  certify 719 11 10 1 [2, 359] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p359 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p664966096199089 : Nat.Prime 664966096199089 :=
  certify 664966096199089 7 50 4 [2, 3, 103, 113, 229, 719, 7229] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p103 (primesCons p113 (primesCons p229 (primesCons p719 (primesCons p7229 primesNil))))))) rfl rfl
lemma p1789 : Nat.Prime 1789 :=
  certify 1789 6 11 2 [2, 3, 149] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p149 primesNil))) rfl rfl
lemma p661 : Nat.Prime 661 :=
  certify 661 2 10 2 [2, 3, 5, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 primesNil)))) rfl rfl
lemma p31729 : Nat.Prime 31729 :=
  certify 31729 7 15 4 [2, 3, 661] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p661 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1994898288595631 : Nat.Prime 1994898288595631 :=
  certify 1994898288595631 11 51 1 [2, 5, 11, 23, 29, 479, 1789, 31729] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p11 (primesCons p23 (primesCons p29 (primesCons p479 (primesCons p1789 (primesCons p31729 primesNil)))))))) rfl rfl
lemma p12413 : Nat.Prime 12413 :=
  certify 12413 2 14 2 [2, 29, 107] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p29 (primesCons p107 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p5984694865786237 : Nat.Prime 5984694865786237 :=
  certify 5984694865786237 2 53 2 [2, 3, 79, 89, 131, 181, 241, 12413] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p79 (primesCons p89 (primesCons p131 (primesCons p181 (primesCons p241 (primesCons p12413 primesNil)))))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p17954084597358709 : Nat.Prime 17954084597358709 :=
  certify 17954084597358709 2 54 2 [2, 3, 79, 89, 131, 181, 241, 12413] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p79 (primesCons p89 (primesCons p131 (primesCons p181 (primesCons p241 (primesCons p12413 primesNil)))))))) rfl rfl
lemma p3547 : Nat.Prime 3547 :=
  certify 3547 2 12 2 [2, 3, 197] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p197 primesNil))) rfl rfl
lemma p1451 : Nat.Prime 1451 :=
  certify 1451 2 11 2 [2, 5, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p29 primesNil))) rfl rfl
lemma p2903 : Nat.Prime 2903 :=
  certify 2903 5 12 1 [2, 1451] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1451 primesNil)) rfl rfl
lemma p17419 : Nat.Prime 17419 :=
  certify 17419 3 15 1 [2, 3, 2903] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p2903 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p53862253792070569 : Nat.Prime 53862253792070569 :=
  certify 53862253792070569 7 56 3 [2, 3, 13, 31, 173, 521, 3547, 17419] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p31 (primesCons p173 (primesCons p521 (primesCons p3547 (primesCons p17419 primesNil)))))))) rfl rfl
lemma p4463 : Nat.Prime 4463 :=
  certify 4463 5 13 1 [2, 23, 97] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p23 (primesCons p97 primesNil))) rfl rfl
lemma p25321 : Nat.Prime 25321 :=
  certify 25321 19 15 3 [2, 3, 5, 211] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p211 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p161586761376210241 : Nat.Prime 161586761376210241 :=
  certify 161586761376210241 13 58 6 [2, 3, 5, 7, 113, 269, 4463, 25321] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p113 (primesCons p269 (primesCons p4463 (primesCons p25321 primesNil)))))))) rfl rfl
lemma p25463 : Nat.Prime 25463 :=
  certify 25463 5 15 1 [2, 29, 439] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p29 (primesCons p439 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p484760284128545921 : Nat.Prime 484760284128545921 :=
  certify 484760284128545921 6 59 7 [2, 5, 11, 89, 197, 1733, 25463] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p11 (primesCons p89 (primesCons p197 (primesCons p1733 (primesCons p25463 primesNil))))))) rfl rfl
lemma p4357 : Nat.Prime 4357 :=
  certify 4357 2 13 2 [2, 3, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 primesNil))) rfl rfl
lemma p28289 : Nat.Prime 28289 :=
  certify 28289 6 15 7 [2, 13, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p17 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1454280852383987713 : Nat.Prime 1454280852383987713 :=
  certify 1454280852383987713 10 61 11 [2, 3, 7, 251, 1093, 4357, 28289] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p251 (primesCons p1093 (primesCons p4357 (primesCons p28289 primesNil))))))) rfl rfl
lemma p577 : Nat.Prime 577 :=
  certify 577 5 10 6 [2, 3] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 primesNil)) rfl rfl
lemma p2749 : Nat.Prime 2749 :=
  certify 2749 6 12 2 [2, 3, 229] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p229 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p4362842557151346689 : Nat.Prime 4362842557151346689 :=
  certify 4362842557151346689 3 62 15 [2, 7, 97, 181, 577, 683, 2749] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p97 (primesCons p181 (primesCons p577 (primesCons p683 (primesCons p2749 primesNil))))))) rfl rfl
lemma p3617 : Nat.Prime 3617 :=
  certify 3617 3 12 5 [2, 113] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p113 primesNil)) rfl rfl
lemma p5237 : Nat.Prime 5237 :=
  certify 5237 3 13 2 [2, 7, 11, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p11 (primesCons p17 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p13088527671449395201 : Nat.Prime 13088527671449395201 :=
  certify 13088527671449395201 34 64 13 [2, 3, 5, 7, 347, 463, 3617, 5237] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p347 (primesCons p463 (primesCons p3617 (primesCons p5237 primesNil)))))))) rfl rfl
lemma p2477 : Nat.Prime 2477 :=
  certify 2477 2 12 2 [2, 619] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p619 primesNil)) rfl rfl
lemma p2339 : Nat.Prime 2339 :=
  certify 2339 2 12 1 [2, 7, 167] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p167 primesNil))) rfl rfl
lemma p4679 : Nat.Prime 4679 :=
  certify 4679 11 13 1 [2, 2339] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p2339 primesNil)) rfl rfl
lemma p1613 : Nat.Prime 1613 :=
  certify 1613 3 11 2 [2, 13, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p31 primesNil))) rfl rfl
lemma p9679 : Nat.Prime 9679 :=
  certify 9679 3 14 1 [2, 3, 1613] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p1613 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p39265583014342623233 : Nat.Prime 39265583014342623233 :=
  certify 39265583014342623233 3 66 16 [2, 7, 109, 2477, 4679, 9679] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p109 (primesCons p2477 (primesCons p4679 (primesCons p9679 primesNil)))))) rfl rfl
lemma p587 : Nat.Prime 587 :=
  certify 587 2 10 1 [2, 293] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p293 primesNil)) rfl rfl
lemma p3299 : Nat.Prime 3299 :=
  certify 3299 2 12 1 [2, 17, 97] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p97 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p117796749043023855617 : Nat.Prime 117796749043023855617 :=
  certify 117796749043023855617 3 67 14 [2, 7, 41, 79, 149, 157, 587, 3299] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p41 (primesCons p79 (primesCons p149 (primesCons p157 (primesCons p587 (primesCons p3299 primesNil)))))))) rfl rfl
lemma p643 : Nat.Prime 643 :=
  certify 643 11 10 1 [2, 3, 107] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p107 primesNil))) rfl rfl
lemma p15761 : Nat.Prime 15761 :=
  certify 15761 3 14 4 [2, 5, 197] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p197 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p353390247129008766977 : Nat.Prime 353390247129008766977 :=
  certify 353390247129008766977 3 69 16 [2, 13, 131, 397, 643, 787, 15761] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p131 (primesCons p397 (primesCons p643 (primesCons p787 (primesCons p15761 primesNil))))))) rfl rfl
lemma p4327 : Nat.Prime 4327 :=
  certify 4327 3 13 1 [2, 3, 7, 103] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p103 primesNil)))) rfl rfl
lemma p11047 : Nat.Prime 11047 :=
  certify 11047 3 14 1 [2, 3, 7, 263] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p263 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1060170741386885726209 : Nat.Prime 1060170741386885726209 :=
  certify 1060170741386885726209 17 70 19 [2, 3, 13, 547, 661, 4327, 11047] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p547 (primesCons p661 (primesCons p4327 (primesCons p11047 primesNil))))))) rfl rfl
lemma p673 : Nat.Prime 673 :=
  certify 673 5 10 5 [2, 3, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 primesNil))) rfl rfl
lemma p48751 : Nat.Prime 48751 :=
  certify 48751 3 16 4 [2, 3, 5, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p13 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p3180512224158318329857 : Nat.Prime 3180512224158318329857 :=
  certify 3180512224158318329857 7 72 21 [2, 3, 73, 83, 673, 2543, 48751] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p73 (primesCons p83 (primesCons p673 (primesCons p2543 (primesCons p48751 primesNil))))))) rfl rfl
lemma p1627 : Nat.Prime 1627 :=
  certify 1627 3 11 1 [2, 3, 271] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p271 primesNil))) rfl rfl
lemma p4733 : Nat.Prime 4733 :=
  certify 4733 5 13 2 [2, 7, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p13 primesNil))) rfl rfl
lemma p5843 : Nat.Prime 5843 :=
  certify 5843 2 13 1 [2, 23, 127] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p23 (primesCons p127 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p9541536672471337402369 : Nat.Prime 9541536672471337402369 :=
  certify 9541536672471337402369 13 74 22 [2, 3, 19, 887, 1627, 4733, 5843] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 (primesCons p887 (primesCons p1627 (primesCons p4733 (primesCons p5843 primesNil))))))) rfl rfl
lemma p1723 : Nat.Prime 1723 :=
  certify 1723 3 11 1 [2, 3, 7, 41] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p41 primesNil)))) rfl rfl
lemma p40241 : Nat.Prime 40241 :=
  certify 40241 3 16 4 [2, 5, 503] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p503 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p28624610017412917493761 : Nat.Prime 28624610017412917493761 :=
  certify 28624610017412917493761 7 75 24 [2, 3, 5, 43, 157, 1723, 40241] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p43 (primesCons p157 (primesCons p1723 (primesCons p40241 primesNil))))))) rfl rfl
lemma p3319 : Nat.Prime 3319 :=
  certify 3319 6 12 1 [2, 3, 7, 79] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p79 primesNil)))) rfl rfl
lemma p6073 : Nat.Prime 6073 :=
  certify 6073 10 13 3 [2, 3, 11, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p23 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p85873830052216153571329 : Nat.Prime 85873830052216153571329 :=
  certify 85873830052216153571329 7 77 31 [2, 3, 37, 61, 293, 3319, 6073] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p37 (primesCons p61 (primesCons p293 (primesCons p3319 (primesCons p6073 primesNil))))))) rfl rfl
lemma p3011 : Nat.Prime 3011 :=
  certify 3011 2 12 1 [2, 5, 7, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p43 primesNil)))) rfl rfl
lemma p5521 : Nat.Prime 5521 :=
  certify 5521 11 13 4 [2, 3, 5, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p23 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p257621490156568198512641 : Nat.Prime 257621490156568198512641 :=
  certify 257621490156568198512641 3 78 28 [2, 5, 3011, 3389, 3407, 5521] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p3011 (primesCons p3389 (primesCons p3407 (primesCons p5521 primesNil)))))) rfl rfl
lemma p557 : Nat.Prime 557 :=
  certify 557 2 10 2 [2, 139] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p139 primesNil)) rfl rfl
lemma p2399 : Nat.Prime 2399 :=
  certify 2399 11 12 1 [2, 11, 109] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p109 primesNil))) rfl rfl
lemma p1699 : Nat.Prime 1699 :=
  certify 1699 3 11 1 [2, 3, 283] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p283 primesNil))) rfl rfl
lemma p37379 : Nat.Prime 37379 :=
  certify 37379 2 16 1 [2, 11, 1699] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p1699 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p772864470469496423841793 : Nat.Prime 772864470469496423841793 :=
  certify 772864470469496423841793 5 80 27 [2, 3, 83, 463, 557, 2399, 37379] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p83 (primesCons p463 (primesCons p557 (primesCons p2399 (primesCons p37379 primesNil))))))) rfl rfl
lemma p5323 : Nat.Prime 5323 :=
  certify 5323 5 13 1 [2, 3, 887] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p887 primesNil))) rfl rfl
lemma p9547 : Nat.Prime 9547 :=
  certify 9547 2 14 1 [2, 3, 37, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p37 (primesCons p43 primesNil)))) rfl rfl
lemma p95471 : Nat.Prime 95471 :=
  certify 95471 43 17 1 [2, 5, 9547] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p9547 primesNil))) rfl rfl
lemma p10310869 : Nat.Prime 10310869 :=
  certify 10310869 2 24 3 [2, 3, 95471] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p95471 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p77269652287 : Nat.Prime 77269652287 :=
  certify 77269652287 3 37 1 [2, 3, 1249, 10310869] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p1249 (primesCons p10310869 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2318593411408479205195777 : Nat.Prime 2318593411408479205195777 :=
  certify 2318593411408479205195777 5 81 28 [2, 3, 7, 5323, 77269652287] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p5323 (primesCons p77269652287 primesNil))))) rfl rfl
lemma p3163 : Nat.Prime 3163 :=
  certify 3163 3 12 1 [2, 3, 17, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p31 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p6955780234223273220505601 : Nat.Prime 6955780234223273220505601 :=
  certify 6955780234223273220505601 3 83 30 [2, 5, 83, 643, 859, 1787, 3163] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p83 (primesCons p643 (primesCons p859 (primesCons p1787 (primesCons p3163 primesNil))))))) rfl rfl
lemma p6907 : Nat.Prime 6907 :=
  certify 6907 2 13 1 [2, 3, 1151] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p1151 primesNil))) rfl rfl
lemma p3251 : Nat.Prime 3251 :=
  certify 3251 6 12 3 [2, 5, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p13 primesNil))) rfl rfl
lemma p280808377 : Nat.Prime 280808377 :=
  certify 280808377 5 29 3 [2, 3, 59, 61, 3251] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p59 (primesCons p61 (primesCons p3251 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p20867340702669771343134721 : Nat.Prime 20867340702669771343134721 :=
  certify 20867340702669771343134721 19 85 32 [2, 3, 5, 167, 6907, 280808377] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p167 (primesCons p6907 (primesCons p280808377 primesNil)))))) rfl rfl
lemma p4447 : Nat.Prime 4447 :=
  certify 4447 3 13 2 [2, 3, 13, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p19 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p62602022108002025469902849 : Nat.Prime 62602022108002025469902849 :=
  certify 62602022108002025469902849 3 86 36 [2, 13, 19, 293, 1489, 1901, 4447] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p19 (primesCons p293 (primesCons p1489 (primesCons p1901 (primesCons p4447 primesNil))))))) rfl rfl
lemma p4621 : Nat.Prime 4621 :=
  certify 4621 2 13 2 [2, 3, 5, 7, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p11 primesNil))))) rfl rfl
lemma p36781 : Nat.Prime 36781 :=
  certify 36781 2 16 2 [2, 3, 5, 613] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p613 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p187806066323967387344306177 : Nat.Prime 187806066323967387344306177 :=
  certify 187806066323967387344306177 3 88 39 [2, 17, 137, 863, 4621, 36781] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p137 (primesCons p863 (primesCons p4621 (primesCons p36781 primesNil)))))) rfl rfl
lemma p1103 : Nat.Prime 1103 :=
  certify 1103 5 11 1 [2, 19, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p19 (primesCons p29 primesNil))) rfl rfl
lemma p2207 : Nat.Prime 2207 :=
  certify 2207 5 12 1 [2, 1103] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1103 primesNil)) rfl rfl
lemma p9901 : Nat.Prime 9901 :=
  certify 9901 2 14 2 [2, 3, 5, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p563418198971895152646291457 : Nat.Prime 563418198971895152646291457 :=
  certify 563418198971895152646291457 7 89 37 [2, 3, 17, 113, 2207, 3617, 9901] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p113 (primesCons p2207 (primesCons p3617 (primesCons p9901 primesNil))))))) rfl rfl
lemma p17669 : Nat.Prime 17669 :=
  certify 17669 2 15 2 [2, 7, 631] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p631 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1690254596914528909145407489 : Nat.Prime 1690254596914528909145407489 :=
  certify 1690254596914528909145407489 7 91 39 [2, 3, 17, 53, 139, 317, 487, 17669] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p53 (primesCons p139 (primesCons p317 (primesCons p487 (primesCons p17669 primesNil)))))))) rfl rfl
lemma p223 : Nat.Prime 223 :=
  certify 223 3 8 1 [2, 3, 37] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p37 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p5070763790742014975564316673 : Nat.Prime 5070763790742014975564316673 :=
  certify 5070763790742014975564316673 7 93 44 [2, 3, 59, 223, 463, 3719, 4241] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p59 (primesCons p223 (primesCons p463 (primesCons p3719 (primesCons p4241 primesNil))))))) rfl rfl
lemma p87721 : Nat.Prime 87721 :=
  certify 87721 11 17 3 [2, 3, 5, 17, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p17 (primesCons p43 primesNil))))) rfl rfl
lemma p5437 : Nat.Prime 5437 :=
  certify 5437 5 13 2 [2, 3, 151] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p151 primesNil))) rfl rfl
lemma p619819 : Nat.Prime 619819 :=
  certify 619819 10 20 1 [2, 3, 19, 5437] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p19 (primesCons p5437 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p15212291372225956965762727937 : Nat.Prime 15212291372225956965762727937 :=
  certify 15212291372225956965762727937 3 94 49 [2, 7, 71, 87721, 619819] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p71 (primesCons p87721 (primesCons p619819 primesNil))))) rfl rfl
lemma p353 : Nat.Prime 353 :=
  certify 353 3 9 5 [2, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 primesNil)) rfl rfl
lemma p1973 : Nat.Prime 1973 :=
  certify 1973 2 11 2 [2, 17, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p29 primesNil))) rfl rfl
lemma p86813 : Nat.Prime 86813 :=
  certify 86813 2 17 2 [2, 11, 1973] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p1973 primesNil))) rfl rfl
lemma p2083513 : Nat.Prime 2083513 :=
  certify 2083513 5 21 3 [2, 3, 86813] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p86813 primesNil))) rfl rfl
lemma p13301146993 : Nat.Prime 13301146993 :=
  certify 13301146993 10 34 4 [2, 3, 7, 19, 2083513] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p19 (primesCons p2083513 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p45636874116677598218404495361 : Nat.Prime 45636874116677598218404495361 :=
  certify 45636874116677598218404495361 3 96 43 [2, 5, 13, 17, 353, 13301146993] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p13 (primesCons p17 (primesCons p353 (primesCons p13301146993 primesNil)))))) rfl rfl
lemma p1579 : Nat.Prime 1579 :=
  certify 1579 3 11 1 [2, 3, 263] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p263 primesNil))) rfl rfl
lemma p1823 : Nat.Prime 1823 :=
  certify 1823 5 11 1 [2, 911] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p911 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p136910622349973658521825181697 : Nat.Prime 136910622349973658521825181697 :=
  certify 136910622349973658521825181697 5 97 48 [2, 3, 31, 71, 157, 163, 1579, 1823] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p31 (primesCons p71 (primesCons p157 (primesCons p163 (primesCons p1579 (primesCons p1823 primesNil)))))))) rfl rfl
lemma p1061 : Nat.Prime 1061 :=
  certify 1061 2 11 2 [2, 5, 53] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p53 primesNil))) rfl rfl
lemma p1759 : Nat.Prime 1759 :=
  certify 1759 6 11 1 [2, 3, 293] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p293 primesNil))) rfl rfl
lemma p12109 : Nat.Prime 12109 :=
  certify 12109 6 14 2 [2, 3, 1009] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p1009 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p410731867049836321966229815297 : Nat.Prime 410731867049836321966229815297 :=
  certify 410731867049836321966229815297 5 99 46 [2, 3, 7, 251, 1061, 1759, 12109] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p251 (primesCons p1061 (primesCons p1759 (primesCons p12109 primesNil))))))) rfl rfl
lemma p1609 : Nat.Prime 1609 :=
  certify 1609 7 11 3 [2, 3, 67] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p67 primesNil))) rfl rfl
lemma p16363 : Nat.Prime 16363 :=
  certify 16363 2 14 4 [2, 3, 101] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p101 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1232195601149412912562886934529 : Nat.Prime 1232195601149412912562886934529 :=
  certify 1232195601149412912562886934529 11 100 47 [2, 3, 7, 19, 263, 1609, 3169, 16363] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p19 (primesCons p263 (primesCons p1609 (primesCons p3169 (primesCons p16363 primesNil)))))))) rfl rfl
lemma p1021 : Nat.Prime 1021 :=
  certify 1021 10 10 2 [2, 3, 5, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p17 primesNil)))) rfl rfl
lemma p4931 : Nat.Prime 4931 :=
  certify 4931 6 13 1 [2, 5, 17, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p17 (primesCons p29 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p3696586803445894473345126105089 : Nat.Prime 3696586803445894473345126105089 :=
  certify 3696586803445894473345126105089 3 102 54 [2, 11, 17, 31, 79, 89, 1021, 4931] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p17 (primesCons p31 (primesCons p79 (primesCons p89 (primesCons p1021 (primesCons p4931 primesNil)))))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p11089760410337350153662952898561 : Nat.Prime 11089760410337350153662952898561 :=
  certify 11089760410337350153662952898561 11 104 53 [2, 5, 7, 13, 61, 73, 911, 13613] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p13 (primesCons p61 (primesCons p73 (primesCons p911 (primesCons p13613 primesNil)))))))) rfl rfl
lemma p379 : Nat.Prime 379 :=
  certify 379 2 9 3 [2, 3, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 primesNil))) rfl rfl
lemma p4940531 : Nat.Prime 4940531 :=
  certify 4940531 2 23 1 [2, 5, 7, 163, 433] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p163 (primesCons p433 primesNil))))) rfl rfl
lemma p39524249 : Nat.Prime 39524249 :=
  certify 39524249 3 26 3 [2, 4940531] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p4940531 primesNil)) rfl rfl
lemma p79048499 : Nat.Prime 79048499 :=
  certify 79048499 2 27 1 [2, 39524249] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p39524249 primesNil)) rfl rfl
lemma p158096999 : Nat.Prime 158096999 :=
  certify 158096999 7 28 1 [2, 79048499] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p79048499 primesNil)) rfl rfl
lemma p6956267957 : Nat.Prime 6956267957 :=
  certify 6956267957 3 33 2 [2, 11, 158096999] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p158096999 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p33269281231011942374597801803777 : Nat.Prime 33269281231011942374597801803777 :=
  certify 33269281231011942374597801803777 10 105 53 [2, 3, 379, 467, 6956267957] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p379 (primesCons p467 (primesCons p6956267957 primesNil))))) rfl rfl
lemma p409 : Nat.Prime 409 :=
  certify 409 21 9 3 [2, 3, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 primesNil))) rfl rfl
lemma p3659 : Nat.Prime 3659 :=
  certify 3659 2 12 1 [2, 31, 59] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p31 (primesCons p59 primesNil))) rfl rfl
lemma p10973 : Nat.Prime 10973 :=
  certify 10973 2 14 2 [2, 13, 211] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p211 primesNil))) rfl rfl
lemma p32917 : Nat.Prime 32917 :=
  certify 32917 2 16 2 [2, 3, 13, 211] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p211 primesNil)))) rfl rfl
lemma p98737 : Nat.Prime 98737 :=
  certify 98737 5 17 4 [2, 3, 11, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p17 primesNil)))) rfl rfl
lemma p1481 : Nat.Prime 1481 :=
  certify 1481 3 11 3 [2, 5, 37] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p37 primesNil))) rfl rfl
lemma p296201 : Nat.Prime 296201 :=
  certify 296201 3 19 3 [2, 5, 1481] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p1481 primesNil))) rfl rfl
lemma p888557 : Nat.Prime 888557 :=
  certify 888557 2 20 2 [2, 17, 73, 179] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p73 (primesCons p179 primesNil)))) rfl rfl
lemma p2665669 : Nat.Prime 2665669 :=
  certify 2665669 2 22 2 [2, 3, 17, 73, 179] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p73 (primesCons p179 primesNil))))) rfl rfl
lemma p40801 : Nat.Prime 40801 :=
  certify 40801 13 16 5 [2, 3, 5, 17] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p17 primesNil)))) rfl rfl
lemma p7996997 : Nat.Prime 7996997 :=
  certify 7996997 2 23 2 [2, 7, 40801] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p40801 primesNil))) rfl rfl
lemma p6679 : Nat.Prime 6679 :=
  certify 6679 7 13 2 [2, 3, 7, 53] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p53 primesNil)))) rfl rfl
lemma p23990969 : Nat.Prime 23990969 :=
  certify 23990969 3 25 3 [2, 449, 6679] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p449 (primesCons p6679 primesNil))) rfl rfl
lemma p8963 : Nat.Prime 8963 :=
  certify 8963 2 14 1 [2, 4481] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p4481 primesNil)) rfl rfl
lemma p71972891 : Nat.Prime 71972891 :=
  certify 71972891 2 27 1 [2, 5, 11, 73, 8963] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p11 (primesCons p73 (primesCons p8963 primesNil))))) rfl rfl
lemma p215918671 : Nat.Prime 215918671 :=
  certify 215918671 3 28 1 [2, 3, 5, 11, 73, 8963] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 (primesCons p73 (primesCons p8963 primesNil)))))) rfl rfl
lemma p1259 : Nat.Prime 1259 :=
  certify 1259 2 11 1 [2, 17, 37] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p17 (primesCons p37 primesNil))) rfl rfl
lemma p1321951 : Nat.Prime 1321951 :=
  certify 1321951 3 21 2 [2, 3, 5, 7, 1259] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p1259 primesNil))))) rfl rfl
lemma p647755991 : Nat.Prime 647755991 :=
  certify 647755991 11 30 2 [2, 5, 7, 1321951] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p1321951 primesNil)))) rfl rfl
lemma p1597 : Nat.Prime 1597 :=
  certify 1597 11 11 2 [2, 3, 7, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p19 primesNil)))) rfl rfl
lemma p7243 : Nat.Prime 7243 :=
  certify 7243 2 13 1 [2, 3, 17, 71] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p71 primesNil)))) rfl rfl
lemma p1943267929 : Nat.Prime 1943267929 :=
  certify 1943267929 13 31 3 [2, 3, 7, 1597, 7243] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p1597 (primesCons p7243 primesNil))))) rfl rfl
lemma p39857 : Nat.Prime 39857 :=
  certify 39857 3 16 4 [2, 47, 53] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p47 (primesCons p53 primesNil))) rfl rfl
lemma p57154939 : Nat.Prime 57154939 :=
  certify 57154939 3 26 1 [2, 3, 239, 39857] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p239 (primesCons p39857 primesNil)))) rfl rfl
lemma p5829803779 : Nat.Prime 5829803779 :=
  certify 5829803779 2 33 1 [2, 3, 17, 57154939] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p17 (primesCons p57154939 primesNil)))) rfl rfl
lemma p5851 : Nat.Prime 5851 :=
  certify 5851 2 13 2 [2, 3, 5, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p13 primesNil)))) rfl rfl
lemma p747283 : Nat.Prime 747283 :=
  certify 747283 2 20 1 [2, 3, 269, 463] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p269 (primesCons p463 primesNil)))) rfl rfl
lemma p17489411333 : Nat.Prime 17489411333 :=
  certify 17489411333 2 35 2 [2, 5851, 747283] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5851 (primesCons p747283 primesNil))) rfl rfl
lemma p52468233997 : Nat.Prime 52468233997 :=
  certify 52468233997 5 36 2 [2, 3, 5851, 747283] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5851 (primesCons p747283 primesNil)))) rfl rfl
lemma p7798489 : Nat.Prime 7798489 :=
  certify 7798489 11 23 3 [2, 3, 293, 1109] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p293 (primesCons p1109 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p157404701977 : Nat.Prime 157404701977 :=
  certify 157404701977 5 38 3 [2, 3, 29, 7798489] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p29 (primesCons p7798489 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p472214105929 : Nat.Prime 472214105929 :=
  certify 472214105929 7 39 3 [2, 3, 29, 7798489] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p29 (primesCons p7798489 primesNil)))) rfl rfl
lemma p1877 : Nat.Prime 1877 :=
  certify 1877 2 11 2 [2, 7, 67] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p67 primesNil))) rfl rfl
lemma p3943 : Nat.Prime 3943 :=
  certify 3943 3 12 3 [2, 3, 73] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p73 primesNil))) rfl rfl
lemma p6054026999 : Nat.Prime 6054026999 :=
  certify 6054026999 11 33 1 [2, 409, 1877, 3943] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p409 (primesCons p1877 (primesCons p3943 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1416642317767 : Nat.Prime 1416642317767 :=
  certify 1416642317767 6 41 2 [2, 3, 13, 6054026999] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p6054026999 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p4249926953299 : Nat.Prime 4249926953299 :=
  certify 4249926953299 2 42 3 [2, 3, 13, 6054026999] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p6054026999 primesNil)))) rfl rfl
lemma p45061 : Nat.Prime 45061 :=
  certify 45061 2 16 2 [2, 3, 5, 751] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p751 primesNil)))) rfl rfl
lemma p1129 : Nat.Prime 1129 :=
  certify 1129 11 11 3 [2, 3, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p47 primesNil))) rfl rfl
lemma p4517 : Nat.Prime 4517 :=
  certify 4517 2 13 2 [2, 1129] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1129 primesNil)) rfl rfl
lemma p7859581 : Nat.Prime 7859581 :=
  certify 7859581 6 23 2 [2, 3, 5, 29, 4517] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p29 (primesCons p4517 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p12749780859877 : Nat.Prime 12749780859877 :=
  certify 12749780859877 2 44 2 [2, 3, 45061, 7859581] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p45061 (primesCons p7859581 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p38249342579629 : Nat.Prime 38249342579629 :=
  certify 38249342579629 2 46 3 [2, 3, 45061, 7859581] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p45061 (primesCons p7859581 primesNil)))) rfl rfl
lemma p122201 : Nat.Prime 122201 :=
  certify 122201 3 17 3 [2, 5, 13, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p13 (primesCons p47 primesNil)))) rfl rfl
lemma p244403 : Nat.Prime 244403 :=
  certify 244403 2 18 1 [2, 122201] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p122201 primesNil)) rfl rfl
lemma p74857 : Nat.Prime 74857 :=
  certify 74857 5 17 3 [2, 3, 3119] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p3119 primesNil))) rfl rfl
lemma p2095997 : Nat.Prime 2095997 :=
  certify 2095997 2 21 2 [2, 7, 74857] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p74857 primesNil))) rfl rfl
lemma p29343959 : Nat.Prime 29343959 :=
  certify 29343959 7 25 1 [2, 7, 2095997] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p2095997 primesNil))) rfl rfl
lemma p58687919 : Nat.Prime 58687919 :=
  certify 58687919 11 26 1 [2, 29343959] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p29343959 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p57374013869429 : Nat.Prime 57374013869429 :=
  certify 57374013869429 2 46 2 [2, 244403, 58687919] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p244403 (primesCons p58687919 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p114748027738859 : Nat.Prime 114748027738859 :=
  certify 114748027738859 2 47 1 [2, 57374013869429] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p57374013869429 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p344244083215897 : Nat.Prime 344244083215897 :=
  certify 344244083215897 10 49 3 [2, 3, 53, 199, 467, 491, 659] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p53 (primesCons p199 (primesCons p467 (primesCons p491 (primesCons p659 primesNil))))))) rfl rfl
lemma p8111 : Nat.Prime 8111 :=
  certify 8111 11 13 1 [2, 5, 811] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p811 primesNil))) rfl rfl
lemma p16223 : Nat.Prime 16223 :=
  certify 16223 5 14 1 [2, 8111] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p8111 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1032732249647377 : Nat.Prime 1032732249647377 :=
  certify 1032732249647377 10 50 4 [2, 3, 317, 1259, 3323, 16223] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p317 (primesCons p1259 (primesCons p3323 (primesCons p16223 primesNil)))))) rfl rfl
lemma p877 : Nat.Prime 877 :=
  certify 877 2 10 2 [2, 3, 73] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p73 primesNil))) rfl rfl
lemma p15787 : Nat.Prime 15787 :=
  certify 15787 2 14 2 [2, 3, 877] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p877 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p3098196748934603 : Nat.Prime 3098196748934603 :=
  certify 3098196748934603 2 52 2 [2, 7, 47, 113, 211, 1787, 15787] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p47 (primesCons p113 (primesCons p211 (primesCons p1787 (primesCons p15787 primesNil))))))) rfl rfl
lemma p1301 : Nat.Prime 1301 :=
  certify 1301 2 11 2 [2, 5, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p13 primesNil))) rfl rfl
lemma p1493 : Nat.Prime 1493 :=
  certify 1493 2 11 2 [2, 373] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p373 primesNil)) rfl rfl
lemma p2417 : Nat.Prime 2417 :=
  certify 2417 3 12 4 [2, 151] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p151 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p9294590246798419 : Nat.Prime 9294590246798419 :=
  certify 9294590246798419 2 54 1 [2, 3, 181, 1301, 1493, 1823, 2417] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p181 (primesCons p1301 (primesCons p1493 (primesCons p1823 (primesCons p2417 primesNil))))))) rfl rfl
lemma p5923 : Nat.Prime 5923 :=
  certify 5923 2 13 2 [2, 3, 7, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p47 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p27883770740384261 : Nat.Prime 27883770740384261 :=
  certify 27883770740384261 2 55 2 [2, 5, 13, 97, 281, 599, 1109, 5923] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p13 (primesCons p97 (primesCons p281 (primesCons p599 (primesCons p1109 (primesCons p5923 primesNil)))))))) rfl rfl
lemma p8233 : Nat.Prime 8233 :=
  certify 8233 10 14 3 [2, 3, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 primesNil))) rfl rfl
lemma p32933 : Nat.Prime 32933 :=
  certify 32933 2 16 2 [2, 8233] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p8233 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p83651312221103329 : Nat.Prime 83651312221103329 :=
  certify 83651312221103329 7 57 5 [2, 3, 13, 17, 83, 809, 1783, 32933] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p17 (primesCons p83 (primesCons p809 (primesCons p1783 (primesCons p32933 primesNil)))))))) rfl rfl
lemma p4339 : Nat.Prime 4339 :=
  certify 4339 10 13 2 [2, 3, 241] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p241 primesNil))) rfl rfl
lemma p6661 : Nat.Prime 6661 :=
  certify 6661 6 13 2 [2, 3, 5, 37] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p37 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p250953936663288769 : Nat.Prime 250953936663288769 :=
  certify 250953936663288769 43 58 6 [2, 3, 7, 13, 17, 23, 31, 41, 4339, 6661] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p13 (primesCons p17 (primesCons p23 (primesCons p31 (primesCons p41 (primesCons p4339 (primesCons p6661 primesNil)))))))))) rfl rfl
lemma p739 : Nat.Prime 739 :=
  certify 739 3 10 2 [2, 3, 41] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p41 primesNil))) rfl rfl
lemma p3727 : Nat.Prime 3727 :=
  certify 3727 3 12 4 [2, 3, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 primesNil))) rfl rfl
lemma p12953 : Nat.Prime 12953 :=
  certify 12953 3 14 3 [2, 1619] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1619 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p752861809989682433 : Nat.Prime 752861809989682433 :=
  certify 752861809989682433 3 60 8 [2, 13, 17, 373, 739, 3727, 12953] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p17 (primesCons p373 (primesCons p739 (primesCons p3727 (primesCons p12953 primesNil))))))) rfl rfl
lemma p941 : Nat.Prime 941 :=
  certify 941 2 10 2 [2, 5, 47] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p47 primesNil))) rfl rfl
lemma p10627 : Nat.Prime 10627 :=
  certify 10627 5 14 1 [2, 3, 7, 11, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p11 (primesCons p23 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2258585429968694273 : Nat.Prime 2258585429968694273 :=
  certify 2258585429968694273 3 61 10 [2, 331, 521, 941, 1279, 10627] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p331 (primesCons p521 (primesCons p941 (primesCons p1279 (primesCons p10627 primesNil)))))) rfl rfl
lemma p1801 : Nat.Prime 1801 :=
  certify 1801 11 11 3 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
lemma p1193 : Nat.Prime 1193 :=
  certify 1193 3 11 3 [2, 149] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p149 primesNil)) rfl rfl
lemma p16703 : Nat.Prime 16703 :=
  certify 16703 5 15 1 [2, 7, 1193] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p1193 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p6775756289905242113 : Nat.Prime 6775756289905242113 :=
  certify 6775756289905242113 3 63 12 [2, 11, 641, 709, 1801, 16703] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p11 (primesCons p641 (primesCons p709 (primesCons p1801 (primesCons p16703 primesNil)))))) rfl rfl
lemma p18617 : Nat.Prime 18617 :=
  certify 18617 3 15 3 [2, 13, 179] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p179 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p20327268869711155201 : Nat.Prime 20327268869711155201 :=
  certify 20327268869711155201 14 65 12 [2, 3, 5, 29, 89, 449, 3067, 18617] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p29 (primesCons p89 (primesCons p449 (primesCons p3067 (primesCons p18617 primesNil)))))))) rfl rfl
lemma p1237 : Nat.Prime 1237 :=
  certify 1237 2 11 2 [2, 3, 103] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p103 primesNil))) rfl rfl
lemma p1483 : Nat.Prime 1483 :=
  certify 1483 2 11 1 [2, 3, 13, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p19 primesNil)))) rfl rfl
lemma p33751 : Nat.Prime 33751 :=
  certify 33751 6 16 4 [2, 3, 5] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p60981806609087119361 : Nat.Prime 60981806609087119361 :=
  certify 60981806609087119361 3 66 14 [2, 5, 11, 1093, 1237, 1483, 33751] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p11 (primesCons p1093 (primesCons p1237 (primesCons p1483 (primesCons p33751 primesNil))))))) rfl rfl
lemma p27031 : Nat.Prime 27031 :=
  certify 27031 6 15 1 [2, 3, 5, 17, 53] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p17 (primesCons p53 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p182945419827241910273 : Nat.Prime 182945419827241910273 :=
  certify 182945419827241910273 5 68 15 [2, 7, 43, 73, 83, 109, 1039, 27031] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p43 (primesCons p73 (primesCons p83 (primesCons p109 (primesCons p1039 (primesCons p27031 primesNil)))))))) rfl rfl
lemma p30341 : Nat.Prime 30341 :=
  certify 30341 2 15 2 [2, 5, 37, 41] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p37 (primesCons p41 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p548836259481425805313 : Nat.Prime 548836259481425805313 :=
  certify 548836259481425805313 5 69 23 [2, 3, 89, 137, 167, 353, 30341] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p89 (primesCons p137 (primesCons p167 (primesCons p353 (primesCons p30341 primesNil))))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1646508778444277415937 : Nat.Prime 1646508778444277415937 :=
  certify 1646508778444277415937 5 71 23 [2, 3, 89, 137, 167, 353, 30341] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p89 (primesCons p137 (primesCons p167 (primesCons p353 (primesCons p30341 primesNil))))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p4939526335332247142401 : Nat.Prime 4939526335332247142401 :=
  certify 4939526335332247142401 38 73 21 [2, 3, 5, 7, 29, 43, 277, 673, 919] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p29 (primesCons p43 (primesCons p277 (primesCons p673 (primesCons p919 primesNil))))))))) rfl rfl
lemma p2711 : Nat.Prime 2711 :=
  certify 2711 7 12 1 [2, 5, 271] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p271 primesNil))) rfl rfl
lemma p5413 : Nat.Prime 5413 :=
  certify 5413 5 13 2 [2, 3, 11, 41] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p41 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p14818579005996256985089 : Nat.Prime 14818579005996256985089 :=
  certify 14818579005996256985089 11 74 26 [2, 3, 7, 83, 89, 97, 2711, 5413] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p83 (primesCons p89 (primesCons p97 (primesCons p2711 (primesCons p5413 primesNil)))))))) rfl rfl
lemma p593 : Nat.Prime 593 :=
  certify 593 3 10 4 [2, 37] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p37 primesNil)) rfl rfl
lemma p1427 : Nat.Prime 1427 :=
  certify 1427 2 11 1 [2, 23, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p23 (primesCons p31 primesNil))) rfl rfl
lemma p2437 : Nat.Prime 2437 :=
  certify 2437 2 12 2 [2, 3, 7, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p29 primesNil)))) rfl rfl
lemma p9661 : Nat.Prime 9661 :=
  certify 9661 2 14 2 [2, 3, 5, 7, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 (primesCons p23 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p44455737017981841965057 : Nat.Prime 44455737017981841965057 :=
  certify 44455737017981841965057 3 76 24 [2, 7, 19, 593, 1427, 2437, 9661] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p19 (primesCons p593 (primesCons p1427 (primesCons p2437 (primesCons p9661 primesNil))))))) rfl rfl
lemma p2377 : Nat.Prime 2377 :=
  certify 2377 5 12 3 [2, 3, 11] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 primesNil))) rfl rfl
lemma p5153 : Nat.Prime 5153 :=
  certify 5153 5 13 5 [2, 7, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p23 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p133367211053943227416577 : Nat.Prime 133367211053943227416577 :=
  certify 133367211053943227416577 3 77 26 [2, 241, 739, 911, 2377, 5153] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p241 (primesCons p739 (primesCons p911 (primesCons p2377 (primesCons p5153 primesNil)))))) rfl rfl
lemma p1567 : Nat.Prime 1567 :=
  certify 1567 3 11 3 [2, 3, 29] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p29 primesNil))) rfl rfl
lemma p21713 : Nat.Prime 21713 :=
  certify 21713 3 15 4 [2, 23, 59] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p23 (primesCons p59 primesNil))) rfl rfl
lemma p43427 : Nat.Prime 43427 :=
  certify 43427 2 16 1 [2, 21713] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p21713 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p400101633161713785241601 : Nat.Prime 400101633161713785241601 :=
  certify 400101633161713785241601 3 79 30 [2, 5, 23, 89, 107, 1567, 43427] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p23 (primesCons p89 (primesCons p107 (primesCons p1567 (primesCons p43427 primesNil))))))) rfl rfl
lemma p3593 : Nat.Prime 3593 :=
  certify 3593 3 12 3 [2, 449] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p449 primesNil)) rfl rfl
lemma p7187 : Nat.Prime 7187 :=
  certify 7187 2 13 1 [2, 3593] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3593 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1200304899484867417341953 : Nat.Prime 1200304899484867417341953 :=
  certify 1200304899484867417341953 5 80 27 [2, 19, 467, 479, 811, 7187] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p19 (primesCons p467 (primesCons p479 (primesCons p811 (primesCons p7187 primesNil)))))) rfl rfl
lemma p6949 : Nat.Prime 6949 :=
  certify 6949 2 13 2 [2, 3, 193] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p193 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p3600914698454246172393473 : Nat.Prime 3600914698454246172393473 :=
  certify 3600914698454246172393473 3 82 33 [2, 13, 61, 211, 347, 1039, 6949] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p13 (primesCons p61 (primesCons p211 (primesCons p347 (primesCons p1039 (primesCons p6949 primesNil))))))) rfl rfl
lemma p607 : Nat.Prime 607 :=
  certify 607 3 10 1 [2, 3, 101] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p101 primesNil))) rfl rfl
lemma p3203 : Nat.Prime 3203 :=
  certify 3203 2 12 1 [2, 1601] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1601 primesNil)) rfl rfl
lemma p19219 : Nat.Prime 19219 :=
  certify 19219 2 15 1 [2, 3, 3203] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p3203 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p10802744095359856594124801 : Nat.Prime 10802744095359856594124801 :=
  certify 10802744095359856594124801 6 84 32 [2, 5, 7, 19, 61, 607, 1063, 19219] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p7 (primesCons p19 (primesCons p61 (primesCons p607 (primesCons p1063 (primesCons p19219 primesNil)))))))) rfl rfl
lemma p2683 : Nat.Prime 2683 :=
  certify 2683 2 12 2 [2, 3, 149] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p149 primesNil))) rfl rfl
lemma p6619 : Nat.Prime 6619 :=
  certify 6619 2 13 1 [2, 3, 1103] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p1103 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p32408232286065847361863681 : Nat.Prime 32408232286065847361863681 :=
  certify 32408232286065847361863681 13 85 33 [2, 3, 5, 11, 17, 23, 37, 89, 2683, 6619] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p11 (primesCons p17 (primesCons p23 (primesCons p37 (primesCons p89 (primesCons p2683 (primesCons p6619 primesNil)))))))))) rfl rfl
lemma p2281 : Nat.Prime 2281 :=
  certify 2281 7 12 3 [2, 3, 5, 19] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p19 primesNil)))) rfl rfl
lemma p13687 : Nat.Prime 13687 :=
  certify 13687 3 14 1 [2, 3, 2281] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p2281 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p97224696858168104379744257 : Nat.Prime 97224696858168104379744257 :=
  certify 97224696858168104379744257 3 87 34 [2, 23, 43, 53, 71, 241, 461, 13687] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p23 (primesCons p43 (primesCons p53 (primesCons p71 (primesCons p241 (primesCons p461 (primesCons p13687 primesNil)))))))) rfl rfl
lemma p6863 : Nat.Prime 6863 :=
  certify 6863 5 13 1 [2, 47, 73] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p47 (primesCons p73 primesNil))) rfl rfl
lemma p115327 : Nat.Prime 115327 :=
  certify 115327 3 17 2 [2, 3, 43, 149] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p43 (primesCons p149 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p291674090574503540045119489 : Nat.Prime 291674090574503540045119489 :=
  certify 291674090574503540045119489 19 88 35 [2, 3, 7, 157, 3253, 6863, 115327] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p157 (primesCons p3253 (primesCons p6863 (primesCons p115327 primesNil))))))) rfl rfl
lemma p2521 : Nat.Prime 2521 :=
  certify 2521 17 12 3 [2, 3, 5, 7] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p7 primesNil)))) rfl rfl
lemma p967 : Nat.Prime 967 :=
  certify 967 5 10 1 [2, 3, 7, 23] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p23 primesNil)))) rfl rfl
lemma p27077 : Nat.Prime 27077 :=
  certify 27077 2 15 2 [2, 7, 967] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p967 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p875022271723507081082306561 : Nat.Prime 875022271723507081082306561 :=
  certify 875022271723507081082306561 3 90 38 [2, 5, 67, 107, 1301, 2521, 27077] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p67 (primesCons p107 (primesCons p1301 (primesCons p2521 (primesCons p27077 primesNil))))))) rfl rfl
lemma p1669 : Nat.Prime 1669 :=
  certify 1669 2 11 2 [2, 3, 139] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p139 primesNil))) rfl rfl
lemma p2887 : Nat.Prime 2887 :=
  certify 2887 5 12 1 [2, 3, 13, 37] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 (primesCons p37 primesNil)))) rfl rfl
lemma p6737 : Nat.Prime 6737 :=
  certify 6737 3 13 4 [2, 421] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p421 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p2625066815169976160357449729 : Nat.Prime 2625066815169976160357449729 :=
  certify 2625066815169976160357449729 14 92 42 [2, 3, 227, 1669, 2887, 6737] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p227 (primesCons p1669 (primesCons p2887 (primesCons p6737 primesNil)))))) rfl rfl
lemma p2753 : Nat.Prime 2753 :=
  certify 2753 3 12 6 [2, 43] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p43 primesNil)) rfl rfl
lemma p16519 : Nat.Prime 16519 :=
  certify 16519 3 15 1 [2, 3, 2753] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p2753 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p7875200445509661299746799617 : Nat.Prime 7875200445509661299746799617 :=
  certify 7875200445509661299746799617 5 93 40 [2, 3, 11, 19, 29, 811, 16519] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p19 (primesCons p29 (primesCons p811 (primesCons p16519 primesNil))))))) rfl rfl
lemma p44269 : Nat.Prime 44269 :=
  certify 44269 2 16 2 [2, 3, 7, 17, 31] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p17 (primesCons p31 primesNil))))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p23625601336523271936334102529 : Nat.Prime 23625601336523271936334102529 :=
  certify 23625601336523271936334102529 3 95 45 [2, 7, 13, 53, 173, 44269] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p7 (primesCons p13 (primesCons p53 (primesCons p173 (primesCons p44269 primesNil)))))) rfl rfl
lemma p3391 : Nat.Prime 3391 :=
  certify 3391 3 12 1 [2, 3, 5, 113] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p113 primesNil)))) rfl rfl
lemma p3049 : Nat.Prime 3049 :=
  certify 3049 11 12 3 [2, 3, 127] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p127 primesNil))) rfl rfl
lemma p12197 : Nat.Prime 12197 :=
  certify 12197 2 14 2 [2, 3049] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3049 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p70876804009541369244168486913 : Nat.Prime 70876804009541369244168486913 :=
  certify 70876804009541369244168486913 5 96 44 [2, 3, 7, 23, 47, 613, 3391, 12197] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p23 (primesCons p47 (primesCons p613 (primesCons p3391 (primesCons p12197 primesNil)))))))) rfl rfl
lemma p3433 : Nat.Prime 3433 :=
  certify 3433 5 12 3 [2, 3, 11, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p11 (primesCons p13 primesNil)))) rfl rfl
lemma p6599 : Nat.Prime 6599 :=
  certify 6599 13 13 1 [2, 3299] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3299 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p212630412028591227936788447233 : Nat.Prime 212630412028591227936788447233 :=
  certify 212630412028591227936788447233 10 98 45 [2, 3, 7, 11, 277, 379, 3433, 6599] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p11 (primesCons p277 (primesCons p379 (primesCons p3433 (primesCons p6599 primesNil)))))))) rfl rfl
lemma p1571 : Nat.Prime 1571 :=
  certify 1571 2 11 1 [2, 5, 157] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p157 primesNil))) rfl rfl
lemma p12569 : Nat.Prime 12569 :=
  certify 12569 3 14 3 [2, 1571] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p1571 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p637891236085104371500119490561 : Nat.Prime 637891236085104371500119490561 :=
  certify 637891236085104371500119490561 13 100 49 [2, 3, 5, 41, 83, 563, 3137, 12569] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p41 (primesCons p83 (primesCons p563 (primesCons p3137 (primesCons p12569 primesNil)))))))) rfl rfl
lemma p2671 : Nat.Prime 2671 :=
  certify 2671 7 12 1 [2, 3, 5, 89] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p89 primesNil)))) rfl rfl
lemma p19183 : Nat.Prime 19183 :=
  certify 19183 3 15 1 [2, 3, 23, 139] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p23 (primesCons p139 primesNil)))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p1913673708253838748572348055553 : Nat.Prime 1913673708253838748572348055553 :=
  certify 1913673708253838748572348055553 15 101 50 [2, 3, 7, 19, 37, 107, 2671, 19183] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p19 (primesCons p37 (primesCons p107 (primesCons p2671 (primesCons p19183 primesNil)))))))) rfl rfl
lemma p937 : Nat.Prime 937 :=
  certify 937 5 10 3 [2, 3, 13] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p13 primesNil))) rfl rfl
lemma p9371 : Nat.Prime 9371 :=
  certify 9371 2 14 1 [2, 5, 937] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p5 (primesCons p937 primesNil))) rfl rfl
lemma p18743 : Nat.Prime 18743 :=
  certify 18743 5 15 1 [2, 9371] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p9371 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p5741021124756314588147431243777 : Nat.Prime 5741021124756314588147431243777 :=
  certify 5741021124756314588147431243777 15 103 50 [2, 3, 7, 41, 347, 479, 1901, 18743] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p7 (primesCons p41 (primesCons p347 (primesCons p479 (primesCons p1901 (primesCons p18743 primesNil)))))))) rfl rfl
lemma p983 : Nat.Prime 983 :=
  certify 983 5 10 1 [2, 491] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p491 primesNil)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p17223063374261989080717726842881 : Nat.Prime 17223063374261989080717726842881 :=
  certify 17223063374261989080717726842881 7 104 54 [2, 3, 5, 13, 17, 131, 599, 983, 3739] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p13 (primesCons p17 (primesCons p131 (primesCons p599 (primesCons p983 (primesCons p3739 primesNil))))))))) rfl rfl
lemma p8689 : Nat.Prime 8689 :=
  certify 8689 13 14 4 [2, 3, 181] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p181 primesNil))) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
lemma p51669190122769619175505825628161 : Nat.Prime 51669190122769619175505825628161 :=
  certify 51669190122769619175505825628161 11 106 53 [2, 3, 5, 31, 71, 109, 383, 479, 8689] (by decide) (by decide)
    (primesCons Nat.prime_two (primesCons p3 (primesCons p5 (primesCons p31 (primesCons p71 (primesCons p109 (primesCons p383 (primesCons p479 (primesCons p8689 primesNil))))))))) rfl rfl

set_option maxHeartbeats 1800000 in
lemma row0 : 4442535654146828794954745118721 ≤ T 0 64 := by
  have h0 : 2 ≤ T 0 0 := seeds.1.symm.le
  have h1 : 5 ≤ T 0 1 := link h0 p5 (by decide)
  have h2 : 13 ≤ T 0 2 := link h1 p13 (by decide)
  have h3 : 37 ≤ T 0 3 := link h2 p37 (by decide)
  have h4 : 109 ≤ T 0 4 := link h3 p109 (by decide)
  have h5 : 317 ≤ T 0 5 := link h4 p317 (by decide)
  have h6 : 947 ≤ T 0 6 := link h5 p947 (by decide)
  have h7 : 2837 ≤ T 0 7 := link h6 p2837 (by decide)
  have h8 : 8501 ≤ T 0 8 := link h7 p8501 (by decide)
  have h9 : 25471 ≤ T 0 9 := link h8 p25471 (by decide)
  have h10 : 76403 ≤ T 0 10 := link h9 p76403 (by decide)
  have h11 : 229199 ≤ T 0 11 := link h10 p229199 (by decide)
  have h12 : 687593 ≤ T 0 12 := link h11 p687593 (by decide)
  have h13 : 2062759 ≤ T 0 13 := link h12 p2062759 (by decide)
  have h14 : 6188263 ≤ T 0 14 := link h13 p6188263 (by decide)
  have h15 : 18564769 ≤ T 0 15 := link h14 p18564769 (by decide)
  have h16 : 55694299 ≤ T 0 16 := link h15 p55694299 (by decide)
  have h17 : 167082893 ≤ T 0 17 := link h16 p167082893 (by decide)
  have h18 : 501248653 ≤ T 0 18 := link h17 p501248653 (by decide)
  have h19 : 1503745949 ≤ T 0 19 := link h18 p1503745949 (by decide)
  have h20 : 4511237741 ≤ T 0 20 := link h19 p4511237741 (by decide)
  have h21 : 13533713213 ≤ T 0 21 := link h20 p13533713213 (by decide)
  have h22 : 40601139629 ≤ T 0 22 := link h21 p40601139629 (by decide)
  have h23 : 121803418861 ≤ T 0 23 := link h22 p121803418861 (by decide)
  have h24 : 365410256543 ≤ T 0 24 := link h23 p365410256543 (by decide)
  have h25 : 1096230769619 ≤ T 0 25 := link h24 p1096230769619 (by decide)
  have h26 : 3288692308841 ≤ T 0 26 := link h25 p3288692308841 (by decide)
  have h27 : 9866076926507 ≤ T 0 27 := link h26 p9866076926507 (by decide)
  have h28 : 29598230779511 ≤ T 0 28 := link h27 p29598230779511 (by decide)
  have h29 : 88794692338507 ≤ T 0 29 := link h28 p88794692338507 (by decide)
  have h30 : 266384077010237 ≤ T 0 30 := link h29 p266384077010237 (by decide)
  have h31 : 799152231030709 ≤ T 0 31 := link h30 p799152231030709 (by decide)
  have h32 : 2397456693088393 ≤ T 0 32 := link h31 p2397456693088393 (by decide)
  have h33 : 7192370079263359 ≤ T 0 33 := link h32 p7192370079263359 (by decide)
  have h34 : 21577110237774961 ≤ T 0 34 := link h33 p21577110237774961 (by decide)
  have h35 : 64731330713304449 ≤ T 0 35 := link h34 p64731330713304449 (by decide)
  have h36 : 194193992139813121 ≤ T 0 36 := link h35 p194193992139813121 (by decide)
  have h37 : 582581976418865921 ≤ T 0 37 := link h36 p582581976418865921 (by decide)
  have h38 : 1747745929255040257 ≤ T 0 38 := link h37 p1747745929255040257 (by decide)
  have h39 : 5243237787764471809 ≤ T 0 39 := link h38 p5243237787764471809 (by decide)
  have h40 : 15729713363291627521 ≤ T 0 40 := link h39 p15729713363291627521 (by decide)
  have h41 : 47189140089849618433 ≤ T 0 41 := link h40 p47189140089849618433 (by decide)
  have h42 : 141567420269545340929 ≤ T 0 42 := link h41 p141567420269545340929 (by decide)
  have h43 : 424702260808606482433 ≤ T 0 43 := link h42 p424702260808606482433 (by decide)
  have h44 : 1274106782425591054337 ≤ T 0 44 := link h43 p1274106782425591054337 (by decide)
  have h45 : 3822320347276349276161 ≤ T 0 45 := link h44 p3822320347276349276161 (by decide)
  have h46 : 11466961041828417110017 ≤ T 0 46 := link h45 p11466961041828417110017 (by decide)
  have h47 : 34400883125469136814081 ≤ T 0 47 := link h46 p34400883125469136814081 (by decide)
  have h48 : 103202649376367623274497 ≤ T 0 48 := link h47 p103202649376367623274497 (by decide)
  have h49 : 309607948129008061775873 ≤ T 0 49 := link h48 p309607948129008061775873 (by decide)
  have h50 : 928823844386776218075137 ≤ T 0 50 := link h49 p928823844386776218075137 (by decide)
  have h51 : 2786471533160323822387201 ≤ T 0 51 := link h50 p2786471533160323822387201 (by decide)
  have h52 : 8359414599480415805767681 ≤ T 0 52 := link h51 p8359414599480415805767681 (by decide)
  have h53 : 25078243798424754742886401 ≤ T 0 53 := link h52 p25078243798424754742886401 (by decide)
  have h54 : 75234731395264214005186561 ≤ T 0 54 := link h53 p75234731395264214005186561 (by decide)
  have h55 : 225704194185791920461053953 ≤ T 0 55 := link h54 p225704194185791920461053953 (by decide)
  have h56 : 677112582557198774370828289 ≤ T 0 56 := link h55 p677112582557198774370828289 (by decide)
  have h57 : 2031337747671228811350900737 ≤ T 0 57 := link h56 p2031337747671228811350900737 (by decide)
  have h58 : 6094013243013320296680652801 ≤ T 0 58 := link h57 p6094013243013320296680652801 (by decide)
  have h59 : 18282039729039957591507075073 ≤ T 0 59 := link h58 p18282039729039957591507075073 (by decide)
  have h60 : 54846119187069706456992317441 ≤ T 0 60 := link h59 p54846119187069706456992317441 (by decide)
  have h61 : 164538357561208424479628197889 ≤ T 0 61 := link h60 p164538357561208424479628197889 (by decide)
  have h62 : 493615072683340491131197587457 ≤ T 0 62 := link h61 p493615072683340491131197587457 (by decide)
  have h63 : 1480845218049224969578245783553 ≤ T 0 63 := link h62 p1480845218049224969578245783553 (by decide)
  have h64 : 4442535654146828794954745118721 ≤ T 0 64 := link h63 p4442535654146828794954745118721 (by decide)
  exact h64

set_option maxHeartbeats 1800000 in
lemma row1 : 6552076748170087821493305081857 ≤ T 1 64 := by
  have h0 : 3 ≤ T 1 0 := seeds.2.1.symm.le
  have h1 : 7 ≤ T 1 1 := link h0 p7 (by decide)
  have h2 : 19 ≤ T 1 2 := link h1 p19 (by decide)
  have h3 : 53 ≤ T 1 3 := link h2 p53 (by decide)
  have h4 : 157 ≤ T 1 4 := link h3 p157 (by decide)
  have h5 : 467 ≤ T 1 5 := link h4 p467 (by decide)
  have h6 : 1399 ≤ T 1 6 := link h5 p1399 (by decide)
  have h7 : 4177 ≤ T 1 7 := link h6 p4177 (by decide)
  have h8 : 12527 ≤ T 1 8 := link h7 p12527 (by decide)
  have h9 : 37579 ≤ T 1 9 := link h8 p37579 (by decide)
  have h10 : 112691 ≤ T 1 10 := link h9 p112691 (by decide)
  have h11 : 338033 ≤ T 1 11 := link h10 p338033 (by decide)
  have h12 : 1014089 ≤ T 1 12 := link h11 p1014089 (by decide)
  have h13 : 3042257 ≤ T 1 13 := link h12 p3042257 (by decide)
  have h14 : 9126757 ≤ T 1 14 := link h13 p9126757 (by decide)
  have h15 : 27380257 ≤ T 1 15 := link h14 p27380257 (by decide)
  have h16 : 82140769 ≤ T 1 16 := link h15 p82140769 (by decide)
  have h17 : 246422303 ≤ T 1 17 := link h16 p246422303 (by decide)
  have h18 : 739266907 ≤ T 1 18 := link h17 p739266907 (by decide)
  have h19 : 2217800719 ≤ T 1 19 := link h18 p2217800719 (by decide)
  have h20 : 6653402071 ≤ T 1 20 := link h19 p6653402071 (by decide)
  have h21 : 19960206191 ≤ T 1 21 := link h20 p19960206191 (by decide)
  have h22 : 59880618547 ≤ T 1 22 := link h21 p59880618547 (by decide)
  have h23 : 179641855607 ≤ T 1 23 := link h22 p179641855607 (by decide)
  have h24 : 538925566799 ≤ T 1 24 := link h23 p538925566799 (by decide)
  have h25 : 1616776700353 ≤ T 1 25 := link h24 p1616776700353 (by decide)
  have h26 : 4850330101033 ≤ T 1 26 := link h25 p4850330101033 (by decide)
  have h27 : 14550990303053 ≤ T 1 27 := link h26 p14550990303053 (by decide)
  have h28 : 43652970909143 ≤ T 1 28 := link h27 p43652970909143 (by decide)
  have h29 : 130958912727337 ≤ T 1 29 := link h28 p130958912727337 (by decide)
  have h30 : 392876738181709 ≤ T 1 30 := link h29 p392876738181709 (by decide)
  have h31 : 1178630214542653 ≤ T 1 31 := link h30 p1178630214542653 (by decide)
  have h32 : 3535890643627957 ≤ T 1 32 := link h31 p3535890643627957 (by decide)
  have h33 : 10607671930882531 ≤ T 1 33 := link h32 p10607671930882531 (by decide)
  have h34 : 31823015792647249 ≤ T 1 34 := link h33 p31823015792647249 (by decide)
  have h35 : 95469047377919041 ≤ T 1 35 := link h34 p95469047377919041 (by decide)
  have h36 : 286407142133757121 ≤ T 1 36 := link h35 p286407142133757121 (by decide)
  have h37 : 859221426400971649 ≤ T 1 37 := link h36 p859221426400971649 (by decide)
  have h38 : 2577664279202523649 ≤ T 1 38 := link h37 p2577664279202523649 (by decide)
  have h39 : 7732992837605544961 ≤ T 1 39 := link h38 p7732992837605544961 (by decide)
  have h40 : 23198978512810098689 ≤ T 1 40 := link h39 p23198978512810098689 (by decide)
  have h41 : 69596935538418270209 ≤ T 1 41 := link h40 p69596935538418270209 (by decide)
  have h42 : 208790806615249911809 ≤ T 1 42 := link h41 p208790806615249911809 (by decide)
  have h43 : 626372419845565710337 ≤ T 1 43 := link h42 p626372419845565710337 (by decide)
  have h44 : 1879117259536220553217 ≤ T 1 44 := link h43 p1879117259536220553217 (by decide)
  have h45 : 5637351778608136323073 ≤ T 1 45 := link h44 p5637351778608136323073 (by decide)
  have h46 : 16912055335823943401473 ≤ T 1 46 := link h45 p16912055335823943401473 (by decide)
  have h47 : 50736166007460543332353 ≤ T 1 47 := link h46 p50736166007460543332353 (by decide)
  have h48 : 152208498022325199831041 ≤ T 1 48 := link h47 p152208498022325199831041 (by decide)
  have h49 : 456625494066975599493121 ≤ T 1 49 := link h48 p456625494066975599493121 (by decide)
  have h50 : 1369876482200402946686977 ≤ T 1 50 := link h49 p1369876482200402946686977 (by decide)
  have h51 : 4109629446599137055211521 ≤ T 1 51 := link h50 p4109629446599137055211521 (by decide)
  have h52 : 12328888339794849754513409 ≤ T 1 52 := link h51 p12328888339794849754513409 (by decide)
  have h53 : 36986665019384497723932673 ≤ T 1 53 := link h52 p36986665019384497723932673 (by decide)
  have h54 : 110959995058127212266913793 ≤ T 1 54 := link h53 p110959995058127212266913793 (by decide)
  have h55 : 332879985174374215097253889 ≤ T 1 55 := link h54 p332879985174374215097253889 (by decide)
  have h56 : 998639955523039219847004161 ≤ T 1 56 := link h55 p998639955523039219847004161 (by decide)
  have h57 : 2995919866567852533974302721 ≤ T 1 57 := link h56 p2995919866567852533974302721 (by decide)
  have h58 : 8987759599700852803318579201 ≤ T 1 58 := link h57 p8987759599700852803318579201 (by decide)
  have h59 : 26963278799099039972746854401 ≤ T 1 59 := link h58 p26963278799099039972746854401 (by decide)
  have h60 : 80889836397242553355177295873 ≤ T 1 60 := link h59 p80889836397242553355177295873 (by decide)
  have h61 : 242669509191692721984047677441 ≤ T 1 61 := link h60 p242669509191692721984047677441 (by decide)
  have h62 : 728008527574954352146762432513 ≤ T 1 62 := link h61 p728008527574954352146762432513 (by decide)
  have h63 : 2184025582724384548979879182337 ≤ T 1 63 := link h62 p2184025582724384548979879182337 (by decide)
  have h64 : 6552076748170087821493305081857 ≤ T 1 64 := link h63 p6552076748170087821493305081857 (by decide)
  exact h64

set_option maxHeartbeats 1800000 in
lemma row2 : 33269281231011942374597801803777 ≤ T 2 64 := by
  have h0 : 11 ≤ T 2 0 := seeds.2.2.1.symm.le
  have h1 : 31 ≤ T 2 1 := link h0 p31 (by decide)
  have h2 : 89 ≤ T 2 2 := link h1 p89 (by decide)
  have h3 : 263 ≤ T 2 3 := link h2 p263 (by decide)
  have h4 : 787 ≤ T 2 4 := link h3 p787 (by decide)
  have h5 : 2357 ≤ T 2 5 := link h4 p2357 (by decide)
  have h6 : 7069 ≤ T 2 6 := link h5 p7069 (by decide)
  have h7 : 21193 ≤ T 2 7 := link h6 p21193 (by decide)
  have h8 : 63577 ≤ T 2 8 := link h7 p63577 (by decide)
  have h9 : 190717 ≤ T 2 9 := link h8 p190717 (by decide)
  have h10 : 572137 ≤ T 2 10 := link h9 p572137 (by decide)
  have h11 : 1716401 ≤ T 2 11 := link h10 p1716401 (by decide)
  have h12 : 5149189 ≤ T 2 12 := link h11 p5149189 (by decide)
  have h13 : 15447547 ≤ T 2 13 := link h12 p15447547 (by decide)
  have h14 : 46342633 ≤ T 2 14 := link h13 p46342633 (by decide)
  have h15 : 139027897 ≤ T 2 15 := link h14 p139027897 (by decide)
  have h16 : 417083683 ≤ T 2 16 := link h15 p417083683 (by decide)
  have h17 : 1251251039 ≤ T 2 17 := link h16 p1251251039 (by decide)
  have h18 : 3753753083 ≤ T 2 18 := link h17 p3753753083 (by decide)
  have h19 : 11261259239 ≤ T 2 19 := link h18 p11261259239 (by decide)
  have h20 : 33783777689 ≤ T 2 20 := link h19 p33783777689 (by decide)
  have h21 : 101351333063 ≤ T 2 21 := link h20 p101351333063 (by decide)
  have h22 : 304053999181 ≤ T 2 22 := link h21 p304053999181 (by decide)
  have h23 : 912161997541 ≤ T 2 23 := link h22 p912161997541 (by decide)
  have h24 : 2736485992601 ≤ T 2 24 := link h23 p2736485992601 (by decide)
  have h25 : 8209457977789 ≤ T 2 25 := link h24 p8209457977789 (by decide)
  have h26 : 24628373933333 ≤ T 2 26 := link h25 p24628373933333 (by decide)
  have h27 : 73885121799989 ≤ T 2 27 := link h26 p73885121799989 (by decide)
  have h28 : 221655365399837 ≤ T 2 28 := link h27 p221655365399837 (by decide)
  have h29 : 664966096199089 ≤ T 2 29 := link h28 p664966096199089 (by decide)
  have h30 : 1994898288595631 ≤ T 2 30 := link h29 p1994898288595631 (by decide)
  have h31 : 5984694865786237 ≤ T 2 31 := link h30 p5984694865786237 (by decide)
  have h32 : 17954084597358709 ≤ T 2 32 := link h31 p17954084597358709 (by decide)
  have h33 : 53862253792070569 ≤ T 2 33 := link h32 p53862253792070569 (by decide)
  have h34 : 161586761376210241 ≤ T 2 34 := link h33 p161586761376210241 (by decide)
  have h35 : 484760284128545921 ≤ T 2 35 := link h34 p484760284128545921 (by decide)
  have h36 : 1454280852383987713 ≤ T 2 36 := link h35 p1454280852383987713 (by decide)
  have h37 : 4362842557151346689 ≤ T 2 37 := link h36 p4362842557151346689 (by decide)
  have h38 : 13088527671449395201 ≤ T 2 38 := link h37 p13088527671449395201 (by decide)
  have h39 : 39265583014342623233 ≤ T 2 39 := link h38 p39265583014342623233 (by decide)
  have h40 : 117796749043023855617 ≤ T 2 40 := link h39 p117796749043023855617 (by decide)
  have h41 : 353390247129008766977 ≤ T 2 41 := link h40 p353390247129008766977 (by decide)
  have h42 : 1060170741386885726209 ≤ T 2 42 := link h41 p1060170741386885726209 (by decide)
  have h43 : 3180512224158318329857 ≤ T 2 43 := link h42 p3180512224158318329857 (by decide)
  have h44 : 9541536672471337402369 ≤ T 2 44 := link h43 p9541536672471337402369 (by decide)
  have h45 : 28624610017412917493761 ≤ T 2 45 := link h44 p28624610017412917493761 (by decide)
  have h46 : 85873830052216153571329 ≤ T 2 46 := link h45 p85873830052216153571329 (by decide)
  have h47 : 257621490156568198512641 ≤ T 2 47 := link h46 p257621490156568198512641 (by decide)
  have h48 : 772864470469496423841793 ≤ T 2 48 := link h47 p772864470469496423841793 (by decide)
  have h49 : 2318593411408479205195777 ≤ T 2 49 := link h48 p2318593411408479205195777 (by decide)
  have h50 : 6955780234223273220505601 ≤ T 2 50 := link h49 p6955780234223273220505601 (by decide)
  have h51 : 20867340702669771343134721 ≤ T 2 51 := link h50 p20867340702669771343134721 (by decide)
  have h52 : 62602022108002025469902849 ≤ T 2 52 := link h51 p62602022108002025469902849 (by decide)
  have h53 : 187806066323967387344306177 ≤ T 2 53 := link h52 p187806066323967387344306177 (by decide)
  have h54 : 563418198971895152646291457 ≤ T 2 54 := link h53 p563418198971895152646291457 (by decide)
  have h55 : 1690254596914528909145407489 ≤ T 2 55 := link h54 p1690254596914528909145407489 (by decide)
  have h56 : 5070763790742014975564316673 ≤ T 2 56 := link h55 p5070763790742014975564316673 (by decide)
  have h57 : 15212291372225956965762727937 ≤ T 2 57 := link h56 p15212291372225956965762727937 (by decide)
  have h58 : 45636874116677598218404495361 ≤ T 2 58 := link h57 p45636874116677598218404495361 (by decide)
  have h59 : 136910622349973658521825181697 ≤ T 2 59 := link h58 p136910622349973658521825181697 (by decide)
  have h60 : 410731867049836321966229815297 ≤ T 2 60 := link h59 p410731867049836321966229815297 (by decide)
  have h61 : 1232195601149412912562886934529 ≤ T 2 61 := link h60 p1232195601149412912562886934529 (by decide)
  have h62 : 3696586803445894473345126105089 ≤ T 2 62 := link h61 p3696586803445894473345126105089 (by decide)
  have h63 : 11089760410337350153662952898561 ≤ T 2 63 := link h62 p11089760410337350153662952898561 (by decide)
  have h64 : 33269281231011942374597801803777 ≤ T 2 64 := link h63 p33269281231011942374597801803777 (by decide)
  exact h64

set_option maxHeartbeats 1800000 in
lemma row3 : 51669190122769619175505825628161 ≤ T 3 64 := by
  have h0 : 17 ≤ T 3 0 := seeds.2.2.2.symm.le
  have h1 : 47 ≤ T 3 1 := link h0 p47 (by decide)
  have h2 : 139 ≤ T 3 2 := link h1 p139 (by decide)
  have h3 : 409 ≤ T 3 3 := link h2 p409 (by decide)
  have h4 : 1223 ≤ T 3 4 := link h3 p1223 (by decide)
  have h5 : 3659 ≤ T 3 5 := link h4 p3659 (by decide)
  have h6 : 10973 ≤ T 3 6 := link h5 p10973 (by decide)
  have h7 : 32917 ≤ T 3 7 := link h6 p32917 (by decide)
  have h8 : 98737 ≤ T 3 8 := link h7 p98737 (by decide)
  have h9 : 296201 ≤ T 3 9 := link h8 p296201 (by decide)
  have h10 : 888557 ≤ T 3 10 := link h9 p888557 (by decide)
  have h11 : 2665669 ≤ T 3 11 := link h10 p2665669 (by decide)
  have h12 : 7996997 ≤ T 3 12 := link h11 p7996997 (by decide)
  have h13 : 23990969 ≤ T 3 13 := link h12 p23990969 (by decide)
  have h14 : 71972891 ≤ T 3 14 := link h13 p71972891 (by decide)
  have h15 : 215918671 ≤ T 3 15 := link h14 p215918671 (by decide)
  have h16 : 647755991 ≤ T 3 16 := link h15 p647755991 (by decide)
  have h17 : 1943267929 ≤ T 3 17 := link h16 p1943267929 (by decide)
  have h18 : 5829803779 ≤ T 3 18 := link h17 p5829803779 (by decide)
  have h19 : 17489411333 ≤ T 3 19 := link h18 p17489411333 (by decide)
  have h20 : 52468233997 ≤ T 3 20 := link h19 p52468233997 (by decide)
  have h21 : 157404701977 ≤ T 3 21 := link h20 p157404701977 (by decide)
  have h22 : 472214105929 ≤ T 3 22 := link h21 p472214105929 (by decide)
  have h23 : 1416642317767 ≤ T 3 23 := link h22 p1416642317767 (by decide)
  have h24 : 4249926953299 ≤ T 3 24 := link h23 p4249926953299 (by decide)
  have h25 : 12749780859877 ≤ T 3 25 := link h24 p12749780859877 (by decide)
  have h26 : 38249342579629 ≤ T 3 26 := link h25 p38249342579629 (by decide)
  have h27 : 114748027738859 ≤ T 3 27 := link h26 p114748027738859 (by decide)
  have h28 : 344244083215897 ≤ T 3 28 := link h27 p344244083215897 (by decide)
  have h29 : 1032732249647377 ≤ T 3 29 := link h28 p1032732249647377 (by decide)
  have h30 : 3098196748934603 ≤ T 3 30 := link h29 p3098196748934603 (by decide)
  have h31 : 9294590246798419 ≤ T 3 31 := link h30 p9294590246798419 (by decide)
  have h32 : 27883770740384261 ≤ T 3 32 := link h31 p27883770740384261 (by decide)
  have h33 : 83651312221103329 ≤ T 3 33 := link h32 p83651312221103329 (by decide)
  have h34 : 250953936663288769 ≤ T 3 34 := link h33 p250953936663288769 (by decide)
  have h35 : 752861809989682433 ≤ T 3 35 := link h34 p752861809989682433 (by decide)
  have h36 : 2258585429968694273 ≤ T 3 36 := link h35 p2258585429968694273 (by decide)
  have h37 : 6775756289905242113 ≤ T 3 37 := link h36 p6775756289905242113 (by decide)
  have h38 : 20327268869711155201 ≤ T 3 38 := link h37 p20327268869711155201 (by decide)
  have h39 : 60981806609087119361 ≤ T 3 39 := link h38 p60981806609087119361 (by decide)
  have h40 : 182945419827241910273 ≤ T 3 40 := link h39 p182945419827241910273 (by decide)
  have h41 : 548836259481425805313 ≤ T 3 41 := link h40 p548836259481425805313 (by decide)
  have h42 : 1646508778444277415937 ≤ T 3 42 := link h41 p1646508778444277415937 (by decide)
  have h43 : 4939526335332247142401 ≤ T 3 43 := link h42 p4939526335332247142401 (by decide)
  have h44 : 14818579005996256985089 ≤ T 3 44 := link h43 p14818579005996256985089 (by decide)
  have h45 : 44455737017981841965057 ≤ T 3 45 := link h44 p44455737017981841965057 (by decide)
  have h46 : 133367211053943227416577 ≤ T 3 46 := link h45 p133367211053943227416577 (by decide)
  have h47 : 400101633161713785241601 ≤ T 3 47 := link h46 p400101633161713785241601 (by decide)
  have h48 : 1200304899484867417341953 ≤ T 3 48 := link h47 p1200304899484867417341953 (by decide)
  have h49 : 3600914698454246172393473 ≤ T 3 49 := link h48 p3600914698454246172393473 (by decide)
  have h50 : 10802744095359856594124801 ≤ T 3 50 := link h49 p10802744095359856594124801 (by decide)
  have h51 : 32408232286065847361863681 ≤ T 3 51 := link h50 p32408232286065847361863681 (by decide)
  have h52 : 97224696858168104379744257 ≤ T 3 52 := link h51 p97224696858168104379744257 (by decide)
  have h53 : 291674090574503540045119489 ≤ T 3 53 := link h52 p291674090574503540045119489 (by decide)
  have h54 : 875022271723507081082306561 ≤ T 3 54 := link h53 p875022271723507081082306561 (by decide)
  have h55 : 2625066815169976160357449729 ≤ T 3 55 := link h54 p2625066815169976160357449729 (by decide)
  have h56 : 7875200445509661299746799617 ≤ T 3 56 := link h55 p7875200445509661299746799617 (by decide)
  have h57 : 23625601336523271936334102529 ≤ T 3 57 := link h56 p23625601336523271936334102529 (by decide)
  have h58 : 70876804009541369244168486913 ≤ T 3 58 := link h57 p70876804009541369244168486913 (by decide)
  have h59 : 212630412028591227936788447233 ≤ T 3 59 := link h58 p212630412028591227936788447233 (by decide)
  have h60 : 637891236085104371500119490561 ≤ T 3 60 := link h59 p637891236085104371500119490561 (by decide)
  have h61 : 1913673708253838748572348055553 ≤ T 3 61 := link h60 p1913673708253838748572348055553 (by decide)
  have h62 : 5741021124756314588147431243777 ≤ T 3 62 := link h61 p5741021124756314588147431243777 (by decide)
  have h63 : 17223063374261989080717726842881 ≤ T 3 63 := link h62 p17223063374261989080717726842881 (by decide)
  have h64 : 51669190122769619175505825628161 ≤ T 3 64 := link h63 p51669190122769619175505825628161 (by decide)
  exact h64

lemma base (i : Fin 4) :
    (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i *
      (1 + 1/(14000*((64:ℝ)+2000))) < (T i.val 64 : ℝ) / 3^(64+1) := by
  have bridge {r p : ℕ} {b : ℝ} (hv : p ≤ T r 64) (hp : b < (p : ℝ) / 3^(64+1)) :
      b < (T r 64 : ℝ) / 3^(64+1) :=
    hp.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) (by positivity))
  fin_cases i
  · exact bridge row0 (by norm_num)
  · exact bridge row1 (by norm_num)
  · exact bridge row2 (by norm_num)
  · exact bridge row3 (by norm_num)

lemma room (s : ℝ) (hs : 2000 ≤ s) :
    (1 + 1/(14000*(s+1))) * (1 + 1/(29000*s^2)) <
    (1 + 1/(14000*s)) * (1 - 1/(29000*s^2)) := by
  have hp : 0 < s := by linarith
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hp.le]

lemma thetaGrows {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hg : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  by_contra! h
  have he : (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime =
      (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc,
      Nat.le_floor_iff hx, Nat.le_floor_iff (hx.trans hxy)]
    constructor
    · rintro ⟨⟨hp,hy⟩,hpr⟩
      exact ⟨⟨hp, le_of_not_gt fun hlt => (h p hpr hlt).not_ge hy⟩,hpr⟩
    · rintro ⟨⟨hp,hpx⟩,hpr⟩
      exact ⟨⟨hp, hpx.trans hxy⟩,hpr⟩
  unfold Chebyshev.theta at hg
  rw [he] at hg
  exact (lt_irrefl _ hg)


lemma intermediate {c t : ℝ} (k : ℕ) (hc : 1/3 ≤ c) (ht : 0 < t) :
    (3 : ℝ)^k ≤ c * (1 + 1/(14000*t)) * 3^(k+2) := by
  rw [pow_add, ← mul_assoc, mul_comm (c * _) ((3:ℝ)^k), mul_assoc]
  suffices h : 1 ≤ c * (1 + 1/(14000*t)) * 3^2 by
    exact le_mul_of_one_le_right (by positivity) h
  have hp : 0 ≤ c * (1/(14000*t)) := mul_nonneg (by linarith) (by positivity)
  linarith

lemma logBudget {k : ℕ} (hk : 64 ≤ k) {x : ℝ} (hx : (3:ℝ)^k ≤ x) :
    70 ≤ Real.log x ∧
      1/(24500*(Real.log x + 2200)^2) ≤ 1/(29000*((k:ℝ)+2000)^2) := by
  have h := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at h
  have hk' : 64 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp := mul_le_mul_of_nonneg_left (le_of_lt Real.log_three_gt_d9)
    (show (0:ℝ) ≤ k by positivity)
  have hlog : 1.09 * (k:ℝ) ≤ Real.log x := by linarith
  refine ⟨by linarith, one_div_le_one_div_of_le (by positivity) ?_⟩
  have he : (1.09 * (k:ℝ) + 2200)^2 ≤ (Real.log x + 2200)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  nlinarith [sq_nonneg (k:ℝ), show (0:ℝ) ≤ k by positivity]


lemma coefficient (i : Fin 4) : (1:ℝ)/3 ≤ (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i := by
  fin_cases i <;> norm_num

lemma advance (hlo : H1) (hhi : H2) (i : Fin 4) (k : ℕ) (hk : 64 ≤ k)
    (hi : (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i *
      (1 + 1/(14000*((k:ℝ)+2000))) < (T i.val k : ℝ) / 3^(k+1)) :
    (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i *
      (1 + 1/(14000*(((k+1:ℕ):ℝ)+2000))) < (T i.val (k+1) : ℝ) / 3^(k+1+1) := by
  let c := (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i
  let s : ℝ := (k:ℝ) + 2000
  let x := c * (1 + 1/(14000*((k:ℝ)+2001))) * 3^(k+2)
  let y := c * (1 + 1/(14000*s)) * 3^(k+2)
  let e : ℝ := 1/(29000*s^2)
  have hc : 0 < c := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (coefficient i)
  have hx : (3:ℝ)^k ≤ x := intermediate k (coefficient i) (by positivity)
  have hy : (3:ℝ)^k ≤ y := intermediate k (coefficient i) (by unfold s; positivity)
  obtain ⟨lx,ex⟩ := logBudget hk hx
  obtain ⟨ly,ey⟩ := logBudget hk hy
  have bx : 0 ≤ x := (by positivity : (0:ℝ) ≤ 3^k).trans hx
  have by' : 0 ≤ y := (by positivity : (0:ℝ) ≤ 3^k).trans hy
  have htx : Chebyshev.theta x ≤ x * (1+e) :=
    (hhi i k hk lx).trans (mul_le_mul_of_nonneg_left (add_le_add_right ex 1) bx)
  have hty : y * (1-e) ≤ Chebyshev.theta y :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ey 1) by').trans (hlo i k hk ly)
  have hgap : x * (1+e) < y * (1-e) := by
    have hs : 2000 ≤ s := le_add_of_nonneg_left (by positivity)
    have h := mul_lt_mul_of_pos_left (room s hs)
      (show 0 < c * 3^(k+2) by positivity)
    have he : (k:ℝ) + 2001 = s + 1 := by unfold s; ring
    unfold x y e
    have rearrange (u v : ℝ) : c * u * 3^(k+2) * v = c * 3^(k+2) * (u*v) := by ring
    rw [he, rearrange, rearrange]
    exact h
  have hg := htx.trans_lt (hgap.trans_le hty)
  obtain ⟨p,hp,hxp,hpy⟩ := thetaGrows bx
    (le_of_not_gt fun ht => (Chebyshev.theta_mono ht.le).not_gt hg) hg
  rw [lt_div_iff₀ (by positivity)] at hi
  have hyt : y < 3 * (T i.val k : ℝ) := by
    unfold y
    rw [pow_succ (3:ℝ) (k+1), ← mul_assoc, mul_comm _ (3:ℝ)]
    exact mul_lt_mul_of_pos_left hi (by norm_num)
  have hpt : p < 3 * T i.val k := by exact_mod_cast hpy.trans_lt hyt
  have hnext : p ≤ T i.val (k+1) := link le_rfl hp hpt
  rw [lt_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one,
    show (k:ℝ) + 1 + 2000 = (k:ℝ)+2001 by ring]
  exact hxp.trans_le (Nat.cast_le.mpr hnext)

theorem main : H1 → H2 → OMA.R_oeis_a229609_R1.H1 := by
  intro hlo hhi i k
  let c := (![0.431270, 0.636059, 3.229697, 5.015914] : Fin 4 → ℝ) i
  have hc : 0 < c := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (coefficient i)
  have lower (j : ℕ) (hj : 64 ≤ j) : c ≤ (T i.val j : ℝ) / 3^(j+1) := by
    have inv : c * (1 + 1/(14000*((j:ℝ)+2000))) < (T i.val j : ℝ) / 3^(j+1) := by
      induction j, hj using Nat.le_induction with
      | base => exact base i
      | succ n hn ih => exact advance hlo hhi i n hn ih
    exact le_trans (le_mul_of_one_le_right hc.le (le_add_of_nonneg_right (by positivity))) inv.le
  obtain hk|hk := le_total 64 k
  · exact lower k hk
  · exact (lower 64 le_rfl).trans (OMA.R_oeis_a229609_R1.ratio_antitone i.val hk)

end OMA.R_oeis_a229609_R1_H1_R1
