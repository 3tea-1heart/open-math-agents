import OMAReductions.R_oeis_a372648_R1_H1_R1_H2_R1
import Mathlib

-- Reduction oeis-a372648.R1.H1.R1.H2.R1.H1.R1 of step oeis-a372648.R1.H1.R1.H2.R1.H1
-- Credit: @cubeysoft

namespace OMA.R_oeis_a372648_R1_H1_R1_H2_R1_H1_R1

/-!
# The first composite appears at 17 and at 18

The prime 29065965967667 appears as term 16 of Rick L. Shepherd's
OEIS A115786 (extension by Jens Kruse Andersen, https://oeis.org/A115786).
The extra check at the next primorial gives a proper divisor 40129.
A wheel sieve of the primorial translates gives 123718092985601 for 18,
with proper divisor 401 at the final shift. No minimality is claimed.

For both starts we check the entire prime prefix by Lucas certificates.
The remaining two independent witnesses suffice for the parent step.
Source: https://github.com/lefttosolve2/open-math-agents/pull/207225
-/

-- A372648. Verifier and constellation adapted from @bdharris26's reduction
-- (PR 207225), crediting @BulletproofXXII for the Lucas verifier.
namespace A372648Checks

private def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def plain (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, small.getD i 0
private def constellation (n p : ℕ) : Prop :=
  101 < p ∧ p.Prime ∧ (∀ j : ℕ, 1 ≤ j → j < n → (p + plain j).Prime) ∧
  ¬ (p + plain n).Prime
private def powerMod (a m e : ℕ) : ℕ :=
  if e = 0 then 1 % m else
    let half := powerMod a m (e / 2)
    if e % 2 = 0 then (half * half) % m else (half * half * a) % m
termination_by e
decreasing_by omega

private theorem powerMod_modEq (a m e : ℕ) : powerMod a m e ≡ a ^ e [MOD m] := by
  rw [powerMod]
  split
  · next he => simpa only [he, pow_zero] using Nat.mod_modEq 1 m
  · next he =>
    have hhalf := powerMod_modEq a m (e / 2)
    simp only
    split
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) := by
        conv_lhs => rw [show e = e/2 + e/2 by omega]
        rw [pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans (hhalf.mul hhalf)
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) * a := by
        conv_lhs => rw [show e = (e/2 + e/2) + 1 by omega]
        rw [pow_succ, pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans ((hhalf.mul hhalf).mul (Nat.ModEq.refl _))
termination_by e
decreasing_by omega

private theorem powerMod_lt (a m e : ℕ) (hm : 0 < m) : powerMod a m e < m := by
  rw [powerMod]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

private theorem powerMod_iff (a m e : ℕ) (hm : 1 < m) :
    (a : ZMod m) ^ e = 1 ↔ powerMod a m e = 1 := by
  have hcast : (powerMod a m e : ZMod m) = (a : ZMod m) ^ e := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (powerMod_modEq a m e)
  rw [← hcast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (powerMod_lt a m e (by omega)), Nat.mod_eq_of_lt hm]

private theorem prime_dvd_list {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (h : q ∣ L.prod) : ∃ p ∈ L, q ∣ p := by
  induction L with
  | nil => exact (hq.not_dvd_one h).elim
  | cons p ps ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨r, hr, hd⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

private structure PrimeEntry where
  p : ℕ
  witness : ℕ
  factors : List ℕ

private def verifyPrimeEntry (known : List ℕ) (e : PrimeEntry) : Bool :=
  if e.p ≤ 100 then decide e.p.Prime else
    decide (e.factors.prod = e.p - 1 ∧ powerMod e.witness e.p (e.p - 1) = 1) &&
      e.factors.all (fun q => decide (q ∈ known ∧ powerMod e.witness e.p ((e.p - 1) / q) ≠ 1))

private theorem verifyPrimeEntry_sound (known : List ℕ) (e : PrimeEntry)
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyPrimeEntry known e = true) : e.p.Prime := by
  unfold verifyPrimeEntry at hv
  split at hv
  · exact of_decide_eq_true hv
  · next hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    have hp : 1 < e.p := by omega
    refine lucas_primality e.p (e.witness : ZMod e.p) ((powerMod_iff _ _ _ hp).mpr hv.1.2) ?_
    intro q hq hd
    rw [← hv.1.1] at hd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list hq hd
    have hrec := hv.2 r hr
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hk r hrec.1)).mp hqr
    subst q
    exact fun h => hrec.2 ((powerMod_iff _ _ _ hp).mp h)



private def verifyAll : List ℕ → List PrimeEntry → Bool
  | _, [] => true
  | known, e :: es => verifyPrimeEntry known e && verifyAll (e.p :: known) es

private theorem verifyAll_sound {es : List PrimeEntry} {known : List ℕ}
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyAll known es = true) :
    ∀ p ∈ es.map PrimeEntry.p, Nat.Prime p := by
  induction es generalizing known with
  | nil => simp
  | cons e es ih =>
    simp only [verifyAll, Bool.and_eq_true] at hv
    have hp := verifyPrimeEntry_sound known e hk hv.1
    have hknown : ∀ p ∈ e.p :: known, Nat.Prime p := by
      intro p h
      rcases List.mem_cons.mp h with rfl | hm
      · exact hp
      · exact hk p hm
    intro p h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hp
    · exact ih hknown hv.2 p hm
namespace N17

private def certs : List PrimeEntry := [
  ⟨2, 0, []⟩,
  ⟨3, 0, []⟩,
  ⟨5, 0, []⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨7, 0, []⟩,
  ⟨61, 0, []⟩,
  ⟨1709, 3, [2, 2, 7, 61]⟩,
  ⟨97, 0, []⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨15718657, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 97, 211]⟩,
  ⟨29065965967667, 2, [2, 541, 1709, 15718657]⟩,
  ⟨29, 0, []⟩,
  ⟨17, 0, []⟩,
  ⟨55217, 3, [2, 2, 2, 2, 7, 17, 29]⟩,
  ⟨49431914911, 12, [2, 3, 3, 5, 7, 7, 7, 29, 55217]⟩,
  ⟨29065965967669, 6, [2, 2, 3, 7, 7, 49431914911]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨3391, 3, [2, 3, 5, 113]⟩,
  ⟨13, 0, []⟩,
  ⟨89, 0, []⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨24413, 2, [2, 2, 17, 359]⟩,
  ⟨10302287, 5, [2, 211, 24413]⟩,
  ⟨1071437849, 3, [2, 2, 2, 13, 10302287]⟩,
  ⟨29065965967673, 3, [2, 2, 2, 3391, 1071437849]⟩,
  ⟨59, 0, []⟩,
  ⟨491, 2, [2, 5, 7, 7]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨563, 2, [2, 281]⟩,
  ⟨9398723, 2, [2, 17, 491, 563]⟩,
  ⟨18797447, 5, [2, 9398723]⟩,
  ⟨259517553283, 2, [2, 3, 3, 13, 59, 18797447]⟩,
  ⟨29065965967697, 3, [2, 2, 2, 2, 7, 259517553283]⟩,
  ⟨47, 0, []⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨1319, 13, [2, 659]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨22247, 5, [2, 7, 7, 227]⟩,
  ⟨11, 0, []⟩,
  ⟨67, 0, []⟩,
  ⟨247633, 5, [2, 2, 2, 2, 3, 7, 11, 67]⟩,
  ⟨29065965967877, 2, [2, 2, 1319, 22247, 247633]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨23, 0, []⟩,
  ⟨1151, 17, [2, 5, 5, 23]⟩,
  ⟨23021, 2, [2, 2, 5, 1151]⟩,
  ⟨4513, 7, [2, 2, 2, 2, 2, 3, 47]⟩,
  ⟨45131, 2, [2, 5, 4513]⟩,
  ⟨29065965969977, 3, [2, 2, 2, 13, 269, 23021, 45131]⟩,
  ⟨79, 0, []⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨19, 0, []⟩,
  ⟨1901, 2, [2, 2, 5, 5, 19]⟩,
  ⟨84541273, 7, [2, 2, 2, 3, 17, 109, 1901]⟩,
  ⟨2874403283, 2, [2, 17, 84541273]⟩,
  ⟨29065965997697, 3, [2, 2, 2, 2, 2, 2, 2, 79, 2874403283]⟩,
  ⟨43, 0, []⟩,
  ⟨53, 0, []⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨110597, 2, [2, 2, 43, 643]⟩,
  ⟨2211941, 2, [2, 2, 5, 110597]⟩,
  ⟨5220180761, 3, [2, 2, 2, 5, 59, 2211941]⟩,
  ⟨31321084567, 51, [2, 3, 5220180761]⟩,
  ⟨29065966478177, 5, [2, 2, 2, 2, 2, 29, 31321084567]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨46099, 2, [2, 3, 3, 13, 197]⟩,
  ⟨1109049743, 5, [2, 23, 523, 46099]⟩,
  ⟨15526696403, 2, [2, 7, 1109049743]⟩,
  ⟨31053392807, 5, [2, 15526696403]⟩,
  ⟨7266493916839, 3, [2, 3, 3, 13, 31053392807]⟩,
  ⟨29065975667357, 2, [2, 2, 7266493916839]⟩,
  ⟨73, 0, []⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨12041, 3, [2, 2, 2, 5, 7, 43]⟩,
  ⟨217340051, 10, [2, 5, 5, 19, 19, 12041]⟩,
  ⟨29066189060537, 3, [2, 2, 2, 73, 229, 217340051]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨421, 2, [2, 2, 3, 5, 7]⟩,
  ⟨37049, 6, [2, 2, 2, 11, 421]⟩,
  ⟨29072435660897, 3, [2, 2, 2, 2, 2, 151, 251, 647, 37049]⟩,
  ⟨1051, 7, [2, 3, 5, 5, 7]⟩,
  ⟨71, 0, []⟩,
  ⟨1847, 5, [2, 13, 71]⟩,
  ⟨4759, 3, [2, 3, 13, 61]⟩,
  ⟨628189, 2, [2, 2, 3, 11, 4759]⟩,
  ⟨6961590499, 3, [2, 3, 1847, 628189]⟩,
  ⟨29266526457797, 2, [2, 2, 1051, 6961590499]⟩,
  ⟨7753, 10, [2, 2, 2, 3, 17, 19]⟩,
  ⟨853799, 11, [2, 11, 197, 197]⟩,
  ⟨172107094823, 5, [2, 13, 7753, 853799]⟩,
  ⟨36486704102477, 3, [2, 2, 53, 172107094823]⟩,
  ⟨74821, 6, [2, 2, 3, 5, 29, 43]⟩,
  ⟨2833, 5, [2, 2, 2, 2, 3, 59]⟩,
  ⟨356959, 3, [2, 3, 3, 7, 2833]⟩,
  ⟨14278361, 3, [2, 2, 2, 5, 356959]⟩,
  ⟨83329057373719, 3, [2, 3, 13, 74821, 14278361]⟩,
  ⟨333316229494877, 2, [2, 2, 83329057373719]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨41, 0, []⟩,
  ⟨99713, 3, [2, 2, 2, 2, 2, 2, 2, 19, 41]⟩,
  ⟨281805091507, 3, [2, 3, 3, 197, 797, 99713]⟩,
  ⟨13111827297637697, 3, [2, 2, 2, 2, 2, 2, 727, 281805091507]⟩,
  ⟨857, 3, [2, 2, 2, 107]⟩,
  ⟨2344753, 5, [2, 2, 2, 2, 3, 3, 19, 857]⟩,
  ⟨1945729, 13, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 563]⟩,
  ⟨35023123, 2, [2, 3, 3, 1945729]⟩,
  ⟨153729712138614769, 14, [2, 2, 2, 2, 3, 3, 13, 2344753, 35023123]⟩,
  ⟨614918848554459077, 2, [2, 2, 153729712138614769]⟩,
  ⟨2029, 2, [2, 2, 3, 13, 13]⟩,
  ⟨2093929, 13, [2, 2, 2, 3, 43, 2029]⟩,
  ⟨701, 2, [2, 2, 5, 5, 7]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨439471, 6, [2, 3, 3, 5, 19, 257]⟩,
  ⟨3890913629731, 3, [2, 3, 5, 421, 701, 439471]⟩,
  ⟨32589187543156012397, 2, [2, 2, 2093929, 3890913629731]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem all_valid : verifyAll [] certs = true := by decide +kernel

private theorem listed_prime {p : ℕ} (h : p ∈ certs.map PrimeEntry.p) : p.Prime :=
  verifyAll_sound (by simp) all_valid p h

private def base : ℕ := 29065965967667
private def divisor : ℕ := 40129

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem data_valid : 101 < base ∧ base ∈ certs.map PrimeEntry.p ∧
    (∀ j : Fin 17, 1 ≤ j.val → base + plain j.val ∈ certs.map PrimeEntry.p) ∧
    2 ≤ divisor ∧ divisor < base + plain 17 ∧
    divisor ∣ base + plain 17 := by decide +kernel

private theorem witness : ∃ p, constellation 17 p := by
  obtain ⟨hbig,hp,hpr,h2,hlt,hd⟩ := data_valid
  refine ⟨base, hbig, listed_prime hp, ?_, Nat.not_prime_of_dvd_of_lt hd h2 hlt⟩
  intro j hj hjn
  exact listed_prime (hpr ⟨j, hjn⟩ hj)

end N17

namespace N18

private def certs : List PrimeEntry := [
  ⟨2, 0, []⟩,
  ⟨5, 0, []⟩,
  ⟨3, 0, []⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨2617, 5, [2, 2, 2, 3, 109]⟩,
  ⟨7, 0, []⟩,
  ⟨19, 0, []⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨153889, 11, [2, 2, 2, 2, 2, 3, 7, 229]⟩,
  ⟨615557, 2, [2, 2, 153889]⟩,
  ⟨19330952029, 2, [2, 2, 3, 2617, 615557]⟩,
  ⟨123718092985601, 15, [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 19330952029]⟩,
  ⟨17, 0, []⟩,
  ⟨31, 0, []⟩,
  ⟨23, 0, []⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨41, 0, []⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨1511, 11, [2, 5, 151]⟩,
  ⟨3023, 5, [2, 1511]⟩,
  ⟨126967, 3, [2, 3, 7, 3023]⟩,
  ⟨123718092985603, 2, [2, 3, 3, 17, 31, 139, 739, 126967]⟩,
  ⟨61, 0, []⟩,
  ⟨8419, 3, [2, 3, 23, 61]⟩,
  ⟨73, 0, []⟩,
  ⟨3067, 2, [2, 3, 7, 73]⟩,
  ⟨3385969, 7, [2, 2, 2, 2, 3, 23, 3067]⟩,
  ⟨1049650391, 11, [2, 5, 31, 3385969]⟩,
  ⟨123718092985607, 5, [2, 7, 8419, 1049650391]⟩,
  ⟨11, 0, []⟩,
  ⟨13, 0, []⟩,
  ⟨29, 0, []⟩,
  ⟨2843, 2, [2, 7, 7, 29]⟩,
  ⟨3041, 3, [2, 2, 2, 2, 2, 5, 19]⟩,
  ⟨5003, 2, [2, 41, 61]⟩,
  ⟨10007, 5, [2, 5003]⟩,
  ⟨123718092985631, 11, [2, 5, 11, 13, 2843, 3041, 10007]⟩,
  ⟨3539, 2, [2, 29, 61]⟩,
  ⟨7079, 7, [2, 3539]⟩,
  ⟨32401, 7, [2, 2, 2, 2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨37, 0, []⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨53939, 2, [2, 149, 181]⟩,
  ⟨123718092985811, 6, [2, 5, 7079, 32401, 53939]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨308899, 2, [2, 3, 3, 131, 131]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨1259, 2, [2, 17, 37]⟩,
  ⟨40051309, 2, [2, 2, 3, 11, 241, 1259]⟩,
  ⟨123718092987911, 11, [2, 5, 308899, 40051309]⟩,
  ⟨59, 0, []⟩,
  ⟨4801, 7, [2, 2, 2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨22453374413, 2, [2, 2, 7, 19, 59, 149, 4801]⟩,
  ⟨123718093015631, 11, [2, 5, 19, 29, 22453374413]⟩,
  ⟨53, 0, []⟩,
  ⟨6373, 2, [2, 2, 3, 3, 3, 59]⟩,
  ⟨541, 2, [2, 2, 3, 3, 3, 5]⟩,
  ⟨295387, 3, [2, 3, 7, 13, 541]⟩,
  ⟨1181549, 2, [2, 2, 295387]⟩,
  ⟨123718093496111, 7, [2, 5, 31, 53, 6373, 1181549]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨491, 2, [2, 5, 7, 7]⟩,
  ⟨983, 5, [2, 491]⟩,
  ⟨90437, 2, [2, 2, 23, 983]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨607, 3, [2, 3, 101]⟩,
  ⟨188171, 2, [2, 5, 31, 607]⟩,
  ⟨123718102685291, 2, [2, 5, 727, 90437, 188171]⟩,
  ⟨97, 0, []⟩,
  ⟨1933, 5, [2, 2, 3, 7, 23]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨1571, 2, [2, 5, 157]⟩,
  ⟨87977, 3, [2, 2, 2, 7, 1571]⟩,
  ⟨127544655751, 7, [2, 3, 5, 5, 5, 1933, 87977]⟩,
  ⟨123718316078471, 7, [2, 5, 97, 127544655751]⟩,
  ⟨7019, 2, [2, 11, 11, 29]⟩,
  ⟨2789, 2, [2, 2, 17, 41]⟩,
  ⟨105983, 5, [2, 19, 2789]⟩,
  ⟨687358681549, 19, [2, 2, 3, 7, 11, 7019, 105983]⟩,
  ⟨12372456267883, 3, [2, 3, 3, 687358681549]⟩,
  ⟨123724562678831, 7, [2, 5, 12372456267883]⟩,
  ⟨557, 2, [2, 2, 139]⟩,
  ⟨1451, 2, [2, 5, 5, 29]⟩,
  ⟨13763, 2, [2, 7, 983]⟩,
  ⟨27527, 5, [2, 13763]⟩,
  ⟨123918653475731, 2, [2, 5, 557, 557, 1451, 27527]⟩,
  ⟨47, 0, []⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨129049, 11, [2, 2, 2, 3, 19, 283]⟩,
  ⟨9623, 5, [2, 17, 283]⟩,
  ⟨192461, 2, [2, 2, 5, 9623]⟩,
  ⟨101619409, 7, [2, 2, 2, 2, 3, 11, 192461]⟩,
  ⟨131138831120411, 2, [2, 5, 129049, 101619409]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨1031, 14, [2, 5, 103]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨2609, 3, [2, 2, 2, 2, 163]⟩,
  ⟨1381, 2, [2, 2, 3, 5, 23]⟩,
  ⟨16573, 2, [2, 2, 3, 1381]⟩,
  ⟨66293, 2, [2, 2, 16573]⟩,
  ⟨42796835651281, 7, [2, 2, 2, 2, 3, 5, 1031, 2609, 66293]⟩,
  ⟨427968356512811, 2, [2, 5, 42796835651281]⟩,
  ⟨83, 0, []⟩,
  ⟨43, 0, []⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨94483, 2, [2, 3, 3, 29, 181]⟩,
  ⟨392293417, 7, [2, 2, 2, 3, 173, 94483]⟩,
  ⟨397785524839, 3, [2, 3, 13, 13, 392293417]⟩,
  ⟨15911420993561, 6, [2, 2, 2, 5, 397785524839]⟩,
  ⟨13206479424655631, 7, [2, 5, 83, 15911420993561]⟩,
  ⟨56827, 2, [2, 3, 3, 7, 11, 41]⟩,
  ⟨26993, 3, [2, 2, 2, 2, 7, 241]⟩,
  ⟨53987, 2, [2, 26993]⟩,
  ⟨1202506439, 7, [2, 7, 37, 43, 53987]⟩,
  ⟨61501350068147701, 2, [2, 2, 3, 3, 5, 5, 56827, 1202506439]⟩,
  ⟨615013500681477011, 2, [2, 5, 61501350068147701]⟩,
  ⟨1697, 3, [2, 2, 2, 2, 2, 53]⟩,
  ⟨237581, 2, [2, 2, 5, 7, 1697]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨929, 3, [2, 2, 2, 2, 2, 29]⟩,
  ⟨2714539, 2, [2, 3, 487, 929]⟩,
  ⟨2263925527, 3, [2, 3, 139, 2714539]⟩,
  ⟨32589282195283030331, 2, [2, 5, 73, 83, 237581, 2263925527]⟩,
  ⟨222643, 2, [2, 3, 3, 3, 7, 19, 31]⟩,
  ⟨28053019, 2, [2, 3, 3, 7, 222643]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨119142389, 2, [2, 2, 19, 811, 1933]⟩,
  ⟨6854023354393, 5, [2, 2, 2, 3, 3, 17, 47, 119142389]⟩,
  ⟨1922760473872305624671, 7, [2, 5, 28053019, 6854023354393]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem all_valid : verifyAll [] certs = true := by decide +kernel

private theorem listed_prime {p : ℕ} (h : p ∈ certs.map PrimeEntry.p) : p.Prime :=
  verifyAll_sound (by simp) all_valid p h

private def base : ℕ := 123718092985601
private def divisor : ℕ := 401

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem data_valid : 101 < base ∧ base ∈ certs.map PrimeEntry.p ∧
    (∀ j : Fin 18, 1 ≤ j.val → base + plain j.val ∈ certs.map PrimeEntry.p) ∧
    2 ≤ divisor ∧ divisor < base + plain 18 ∧
    divisor ∣ base + plain 18 := by decide +kernel

private theorem witness : ∃ p, constellation 18 p := by
  obtain ⟨hbig,hp,hpr,h2,hlt,hd⟩ := data_valid
  refine ⟨base, hbig, listed_prime hp, ?_, Nat.not_prime_of_dvd_of_lt hd h2 hlt⟩
  intro j hj hjn
  exact listed_prime (hpr ⟨j, hjn⟩ hj)

end N18

theorem length17 : ∃ p, constellation 17 p := N17.witness
theorem length18 : ∃ p, constellation 18 p := N18.witness

end A372648Checks

/-- A prime start with first composite at 19. -/
def H1 : Prop :=
  let primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]
  let P (m : ℕ) := ∏ i ∈ Finset.range m, primes.getD i 0
  ∃ p : ℕ, 101 < p ∧ p.Prime ∧
    (∀ j : ℕ, 1 ≤ j → j < 19 → (p+P j).Prime) ∧ ¬ (p+P 19).Prime

/-- A prime start with first composite at 20. -/
def H2 : Prop :=
  let primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]
  let P (m : ℕ) := ∏ i ∈ Finset.range m, primes.getD i 0
  ∃ p : ℕ, 101 < p ∧ p.Prime ∧
    (∀ j : ℕ, 1 ≤ j → j < 20 → (p+P j).Prime) ∧ ¬ (p+P 20).Prime

theorem main : H1 → H2 → OMA.R_oeis_a372648_R1_H1_R1_H2_R1.H1 := by
  intro h19 h20 n hlow hhigh
  interval_cases n
  · exact A372648Checks.length17
  · exact A372648Checks.length18
  · exact h19
  · exact h20

end OMA.R_oeis_a372648_R1_H1_R1_H2_R1_H1_R1

namespace Child0

-- Credit: @yi908478-oss
-- Source: https://github.com/jhg023/first-knowns/blob/d768663a9189e2faba33974520fd9477566952b1/primorial-ladders/evidence/A115786_a18_238468632242449727.json
/-!
## First composite at primorial index 19

The numerical start is from Jacob Glickman's first-knowns, A115786,
entry 18. The primality certificates here were generated independently.
The Lucas verifier is adapted from the parent reduction by @cubeysoft
(#392387), following @bdharris26 (#207225) and @BulletproofXXII.
The last sum has proper divisor 39847. No least-start claim is used.
-/

namespace PrimorialAt19

private def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def plain (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, small.getD i 0
private def constellation (n p : ℕ) : Prop :=
  101 < p ∧ p.Prime ∧ (∀ j : ℕ, 1 ≤ j → j < n → (p + plain j).Prime) ∧
  ¬ (p + plain n).Prime
private def powerMod (a m e : ℕ) : ℕ :=
  if e = 0 then 1 % m else
    let half := powerMod a m (e / 2)
    if e % 2 = 0 then (half * half) % m else (half * half * a) % m
termination_by e
decreasing_by omega

private theorem powerMod_modEq (a m e : ℕ) : powerMod a m e ≡ a ^ e [MOD m] := by
  rw [powerMod]
  split
  · next he => simpa only [he, pow_zero] using Nat.mod_modEq 1 m
  · next he =>
    have hhalf := powerMod_modEq a m (e / 2)
    simp only
    split
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) := by
        conv_lhs => rw [show e = e/2 + e/2 by omega]
        rw [pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans (hhalf.mul hhalf)
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) * a := by
        conv_lhs => rw [show e = (e/2 + e/2) + 1 by omega]
        rw [pow_succ, pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans ((hhalf.mul hhalf).mul (Nat.ModEq.refl _))
termination_by e
decreasing_by omega

private theorem powerMod_lt (a m e : ℕ) (hm : 0 < m) : powerMod a m e < m := by
  rw [powerMod]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

private theorem powerMod_iff (a m e : ℕ) (hm : 1 < m) :
    (a : ZMod m) ^ e = 1 ↔ powerMod a m e = 1 := by
  have hcast : (powerMod a m e : ZMod m) = (a : ZMod m) ^ e := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (powerMod_modEq a m e)
  rw [← hcast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (powerMod_lt a m e (by omega)), Nat.mod_eq_of_lt hm]

private theorem prime_dvd_list {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (h : q ∣ L.prod) : ∃ p ∈ L, q ∣ p := by
  induction L with
  | nil => exact (hq.not_dvd_one h).elim
  | cons p ps ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨r, hr, hd⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

private structure PrimeEntry where
  p : ℕ
  witness : ℕ
  factors : List ℕ

private def verifyPrimeEntry (known : List ℕ) (e : PrimeEntry) : Bool :=
  if e.p ≤ 100 then decide e.p.Prime else
    decide (e.factors.prod = e.p - 1 ∧ powerMod e.witness e.p (e.p - 1) = 1) &&
      e.factors.all (fun q => decide (q ∈ known ∧ powerMod e.witness e.p ((e.p - 1) / q) ≠ 1))

private theorem verifyPrimeEntry_sound (known : List ℕ) (e : PrimeEntry)
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyPrimeEntry known e = true) : e.p.Prime := by
  unfold verifyPrimeEntry at hv
  split at hv
  · exact of_decide_eq_true hv
  · next hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    have hp : 1 < e.p := by omega
    refine lucas_primality e.p (e.witness : ZMod e.p) ((powerMod_iff _ _ _ hp).mpr hv.1.2) ?_
    intro q hq hd
    rw [← hv.1.1] at hd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list hq hd
    have hrec := hv.2 r hr
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hk r hrec.1)).mp hqr
    subst q
    exact fun h => hrec.2 ((powerMod_iff _ _ _ hp).mp h)



private def verifyAll : List ℕ → List PrimeEntry → Bool
  | _, [] => true
  | known, e :: es => verifyPrimeEntry known e && verifyAll (e.p :: known) es

private theorem verifyAll_sound {es : List PrimeEntry} {known : List ℕ}
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyAll known es = true) :
    ∀ p ∈ es.map PrimeEntry.p, Nat.Prime p := by
  induction es generalizing known with
  | nil => simp
  | cons e es ih =>
    simp only [verifyAll, Bool.and_eq_true] at hv
    have hp := verifyPrimeEntry_sound known e hk hv.1
    have hknown : ∀ p ∈ e.p :: known, Nat.Prime p := by
      intro p h
      rcases List.mem_cons.mp h with rfl | hm
      · exact hp
      · exact hk p hm
    intro p h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hp
    · exact ih hknown hv.2 p hm

private def certs : List PrimeEntry := [
  ⟨2, 0, []⟩,
  ⟨13, 0, []⟩,
  ⟨3, 0, []⟩,
  ⟨53, 0, []⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨7, 0, []⟩,
  ⟨17, 0, []⟩,
  ⟨953, 3, [2, 2, 2, 7, 17]⟩,
  ⟨1907, 2, [2, 953]⟩,
  ⟨89, 0, []⟩,
  ⟨5, 0, []⟩,
  ⟨41, 0, []⟩,
  ⟨73, 0, []⟩,
  ⟨179581, 11, [2, 2, 3, 5, 41, 73]⟩,
  ⟨287688763, 2, [2, 3, 3, 89, 179581]⟩,
  ⟨705528497758727, 5, [2, 643, 1907, 287688763]⟩,
  ⟨238468632242449727, 5, [2, 13, 13, 705528497758727]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨23, 0, []⟩,
  ⟨1289, 6, [2, 2, 2, 7, 23]⟩,
  ⟨2579, 2, [2, 1289]⟩,
  ⟨11, 0, []⟩,
  ⟨31, 0, []⟩,
  ⟨311, 17, [2, 5, 31]⟩,
  ⟨79, 0, []⟩,
  ⟨5531, 10, [2, 5, 7, 79]⟩,
  ⟨10320847, 3, [2, 3, 311, 5531]⟩,
  ⟨681175903, 3, [2, 3, 11, 10320847]⟩,
  ⟨238468632242449729, 19, [2, 2, 2, 2, 2, 2, 3, 7, 101, 2579, 681175903]⟩,
  ⟨12421, 7, [2, 2, 3, 3, 3, 5, 23]⟩,
  ⟨15121, 11, [2, 2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]⟩,
  ⟨25933, 2, [2, 2, 3, 2161]⟩,
  ⟨26451661, 2, [2, 2, 3, 5, 17, 25933]⟩,
  ⟨4799706791773, 2, [2, 2, 3, 15121, 26451661]⟩,
  ⟨238468632242449733, 2, [2, 2, 12421, 4799706791773]⟩,
  ⟨37, 0, []⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨3347, 2, [2, 7, 239]⟩,
  ⟨97, 0, []⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨1511, 11, [2, 5, 151]⟩,
  ⟨3023, 5, [2, 1511]⟩,
  ⟨533680421, 2, [2, 2, 5, 7, 13, 97, 3023]⟩,
  ⟨4269443369, 3, [2, 2, 2, 533680421]⟩,
  ⟨57159307824173, 2, [2, 2, 3347, 4269443369]⟩,
  ⟨238468632242449757, 2, [2, 2, 7, 149, 57159307824173]⟩,
  ⟨59, 0, []⟩,
  ⟨547, 2, [2, 3, 7, 13]⟩,
  ⟨451823, 5, [2, 7, 59, 547]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨15271, 11, [2, 3, 5, 509]⟩,
  ⟨559101853, 2, [2, 2, 3, 3, 3, 3, 113, 15271]⟩,
  ⟨238468632242449937, 3, [2, 2, 2, 2, 59, 451823, 559101853]⟩,
  ⟨29, 0, []⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨43, 0, []⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨1039, 3, [2, 3, 173]⟩,
  ⟨54919, 3, [2, 3, 3, 3, 3, 3, 113]⟩,
  ⟨136987, 7, [2, 3, 17, 17, 79]⟩,
  ⟨238468632242452037, 2, [2, 2, 29, 263, 1039, 54919, 136987]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨83, 0, []⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨1447, 3, [2, 3, 241]⟩,
  ⟨1301, 2, [2, 2, 5, 5, 13]⟩,
  ⟨88469, 2, [2, 2, 17, 1301]⟩,
  ⟨2123257, 10, [2, 2, 2, 3, 88469]⟩,
  ⟨1026165861587, 2, [2, 167, 1447, 2123257]⟩,
  ⟨238468632242479757, 2, [2, 2, 13, 41, 109, 1026165861587]⟩,
  ⟨67, 0, []⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨29401, 13, [2, 2, 2, 3, 5, 5, 7, 7]⟩,
  ⟨352813, 2, [2, 2, 3, 29401]⟩,
  ⟨14049013661, 2, [2, 2, 5, 11, 181, 352813]⟩,
  ⟨28098027323, 2, [2, 14049013661]⟩,
  ⟨68446794558829, 13, [2, 2, 3, 7, 29, 28098027323]⟩,
  ⟨238468632242960237, 3, [2, 2, 13, 67, 68446794558829]⟩,
  ⟨739, 3, [2, 3, 3, 41]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨187211, 2, [2, 5, 97, 193]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨16573801, 7, [2, 2, 2, 3, 5, 5, 23, 1201]⟩,
  ⟨238468632252149417, 3, [2, 2, 2, 13, 739, 187211, 16573801]⟩,
  ⟨9041, 3, [2, 2, 2, 2, 5, 113]⟩,
  ⟨2011, 3, [2, 3, 5, 67]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨19, 0, []⟩,
  ⟨3307, 2, [2, 3, 19, 29]⟩,
  ⟨9008269, 2, [2, 2, 3, 227, 3307]⟩,
  ⟨507237610853, 3, [2, 2, 7, 2011, 9008269]⟩,
  ⟨238468632465542597, 2, [2, 2, 13, 9041, 507237610853]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨71, 0, []⟩,
  ⟨1279, 3, [2, 3, 3, 71]⟩,
  ⟨143249, 3, [2, 2, 2, 2, 7, 1279]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩,
  ⟨9917513, 3, [2, 2, 2, 11, 251, 449]⟩,
  ⟨19835027, 2, [2, 9917513]⟩,
  ⟨119010163, 2, [2, 3, 19835027]⟩,
  ⟨238468638712142957, 2, [2, 2, 13, 269, 143249, 119010163]⟩,
  ⟨3391, 3, [2, 3, 5, 113]⟩,
  ⟨5701, 2, [2, 2, 3, 5, 5, 19]⟩,
  ⟨786739, 3, [2, 3, 23, 5701]⟩,
  ⟨1146484773091057, 5, [2, 2, 2, 2, 3, 7, 1279, 3391, 786739]⟩,
  ⟨238468832802939857, 3, [2, 2, 2, 2, 13, 1146484773091057]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨45233, 3, [2, 2, 2, 2, 11, 257]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨1283, 2, [2, 641]⟩,
  ⟨47, 0, []⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨91463, 5, [2, 7, 47, 139]⟩,
  ⟨2195113, 5, [2, 2, 2, 3, 91463]⟩,
  ⟨50693939623, 3, [2, 3, 3, 1283, 2195113]⟩,
  ⟨238476052980584537, 3, [2, 2, 2, 13, 45233, 50693939623]⟩,
  ⟨647, 5, [2, 17, 19]⟩,
  ⟨403729, 22, [2, 2, 2, 2, 3, 13, 647]⟩,
  ⟨2791, 6, [2, 3, 3, 5, 31]⟩,
  ⟨1061, 2, [2, 2, 5, 53]⟩,
  ⟨6367, 3, [2, 3, 1061]⟩,
  ⟨25469, 2, [2, 2, 6367]⟩,
  ⟨5686718321, 3, [2, 2, 2, 2, 5, 2791, 25469]⟩,
  ⟨238772882505976937, 3, [2, 2, 2, 13, 403729, 5686718321]⟩,
  ⟨659, 2, [2, 7, 47]⟩,
  ⟨11863, 3, [2, 3, 3, 659]⟩,
  ⟨142357, 5, [2, 2, 3, 11863]⟩,
  ⟨7853, 2, [2, 2, 13, 151]⟩,
  ⟨47119, 3, [2, 3, 7853]⟩,
  ⟨5663609563, 2, [2, 3, 13, 23, 67, 47119]⟩,
  ⟨33981657379, 3, [2, 3, 5663609563]⟩,
  ⟨251551393574119757, 2, [2, 2, 13, 142357, 33981657379]⟩,
  ⟨677, 2, [2, 2, 13, 13]⟩,
  ⟨409, 21, [2, 2, 2, 3, 17]⟩,
  ⟨4909, 6, [2, 2, 3, 409]⟩,
  ⟨61, 0, []⟩,
  ⟨373, 2, [2, 2, 3, 31]⟩,
  ⟨1234486769, 3, [2, 2, 2, 2, 61, 373, 3391]⟩,
  ⟨853358414830941137, 3, [2, 2, 2, 2, 13, 677, 4909, 1234486769]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨37307, 2, [2, 23, 811]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨2267, 2, [2, 11, 103]⟩,
  ⟨145423517, 3, [2, 2, 7, 29, 79, 2267]⟩,
  ⟨32827627109432494457, 3, [2, 2, 2, 13, 73, 797, 37307, 145423517]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨231197, 2, [2, 2, 7, 23, 359]⟩,
  ⟨26818853, 2, [2, 2, 29, 231197]⟩,
  ⟨53637707, 2, [2, 26818853]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨7577, 3, [2, 2, 2, 947]⟩,
  ⟨5137207, 19, [2, 3, 113, 7577]⟩,
  ⟨2959031233, 5, [2, 2, 2, 2, 2, 2, 3, 3, 5137207]⟩,
  ⟨1922998818786455088797, 2, [2, 2, 13, 233, 53637707, 2959031233]⟩,
  ⟨15199, 6, [2, 3, 17, 149]⟩,
  ⟨463, 3, [2, 3, 7, 11]⟩,
  ⟨14267809, 7, [2, 2, 2, 2, 2, 3, 3, 107, 463]⟩,
  ⟨399498653, 2, [2, 2, 7, 14267809]⟩,
  ⟨2255550381308446412173, 2, [2, 2, 3, 23, 73, 103, 179, 15199, 399498653]⟩,
  ⟨117288619828039213432997, 2, [2, 2, 13, 2255550381308446412173]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem all_valid : verifyAll [] certs = true := by decide +kernel

private theorem listed_prime {p : ℕ} (h : p ∈ certs.map PrimeEntry.p) : p.Prime :=
  verifyAll_sound (by simp) all_valid p h

private def base : ℕ := 238468632242449727
private def divisor : ℕ := 39847

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem data_valid : 101 < base ∧ base ∈ certs.map PrimeEntry.p ∧
    (∀ j : Fin 19, 1 ≤ j.val → base + plain j.val ∈ certs.map PrimeEntry.p) ∧
    2 ≤ divisor ∧ divisor < base + plain 19 ∧
    divisor ∣ base + plain 19 := by decide +kernel

private theorem verified : ∃ p, constellation 19 p := by
  obtain ⟨hbig,hp,hpr,h2,hlt,hd⟩ := data_valid
  refine ⟨base, hbig, listed_prime hp, ?_, Nat.not_prime_of_dvd_of_lt hd h2 hlt⟩
  intro j hj hjn
  exact listed_prime (hpr ⟨j, hjn⟩ hj)

end PrimorialAt19

theorem result : OMA.R_oeis_a372648_R1_H1_R1_H2_R1_H1_R1.H1 := PrimorialAt19.verified

end Child0

namespace Child1

-- Credit: @yi908478-oss
-- Source: https://github.com/jhg023/first-knowns/blob/d768663a9189e2faba33974520fd9477566952b1/primorial-ladders/evidence/A115786_a19_177832544931278338301.json
/-!
## First composite at primorial index 20

The numerical start is from Jacob Glickman's first-knowns, A115786,
entry 19. The primality certificates here were generated independently.
The Lucas verifier is adapted from the parent reduction by @cubeysoft
(#392387), following @bdharris26 (#207225) and @BulletproofXXII.
The last sum has proper divisor 335477. No least-start claim is used.
-/

namespace PrimorialAt20

private def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def plain (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, small.getD i 0
private def constellation (n p : ℕ) : Prop :=
  101 < p ∧ p.Prime ∧ (∀ j : ℕ, 1 ≤ j → j < n → (p + plain j).Prime) ∧
  ¬ (p + plain n).Prime
private def powerMod (a m e : ℕ) : ℕ :=
  if e = 0 then 1 % m else
    let half := powerMod a m (e / 2)
    if e % 2 = 0 then (half * half) % m else (half * half * a) % m
termination_by e
decreasing_by omega

private theorem powerMod_modEq (a m e : ℕ) : powerMod a m e ≡ a ^ e [MOD m] := by
  rw [powerMod]
  split
  · next he => simpa only [he, pow_zero] using Nat.mod_modEq 1 m
  · next he =>
    have hhalf := powerMod_modEq a m (e / 2)
    simp only
    split
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) := by
        conv_lhs => rw [show e = e/2 + e/2 by omega]
        rw [pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans (hhalf.mul hhalf)
    · next hpar =>
      have hp : a ^ e = a ^ (e/2) * a ^ (e/2) * a := by
        conv_lhs => rw [show e = (e/2 + e/2) + 1 by omega]
        rw [pow_succ, pow_add]
      rw [hp]
      exact (Nat.mod_modEq _ _).trans ((hhalf.mul hhalf).mul (Nat.ModEq.refl _))
termination_by e
decreasing_by omega

private theorem powerMod_lt (a m e : ℕ) (hm : 0 < m) : powerMod a m e < m := by
  rw [powerMod]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

private theorem powerMod_iff (a m e : ℕ) (hm : 1 < m) :
    (a : ZMod m) ^ e = 1 ↔ powerMod a m e = 1 := by
  have hcast : (powerMod a m e : ZMod m) = (a : ZMod m) ^ e := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (powerMod_modEq a m e)
  rw [← hcast, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (powerMod_lt a m e (by omega)), Nat.mod_eq_of_lt hm]

private theorem prime_dvd_list {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (h : q ∣ L.prod) : ∃ p ∈ L, q ∣ p := by
  induction L with
  | nil => exact (hq.not_dvd_one h).elim
  | cons p ps ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨r, hr, hd⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

private structure PrimeEntry where
  p : ℕ
  witness : ℕ
  factors : List ℕ

private def verifyPrimeEntry (known : List ℕ) (e : PrimeEntry) : Bool :=
  if e.p ≤ 100 then decide e.p.Prime else
    decide (e.factors.prod = e.p - 1 ∧ powerMod e.witness e.p (e.p - 1) = 1) &&
      e.factors.all (fun q => decide (q ∈ known ∧ powerMod e.witness e.p ((e.p - 1) / q) ≠ 1))

private theorem verifyPrimeEntry_sound (known : List ℕ) (e : PrimeEntry)
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyPrimeEntry known e = true) : e.p.Prime := by
  unfold verifyPrimeEntry at hv
  split at hv
  · exact of_decide_eq_true hv
  · next hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    have hp : 1 < e.p := by omega
    refine lucas_primality e.p (e.witness : ZMod e.p) ((powerMod_iff _ _ _ hp).mpr hv.1.2) ?_
    intro q hq hd
    rw [← hv.1.1] at hd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list hq hd
    have hrec := hv.2 r hr
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hk r hrec.1)).mp hqr
    subst q
    exact fun h => hrec.2 ((powerMod_iff _ _ _ hp).mp h)



private def verifyAll : List ℕ → List PrimeEntry → Bool
  | _, [] => true
  | known, e :: es => verifyPrimeEntry known e && verifyAll (e.p :: known) es

private theorem verifyAll_sound {es : List PrimeEntry} {known : List ℕ}
    (hk : ∀ p ∈ known, Nat.Prime p) (hv : verifyAll known es = true) :
    ∀ p ∈ es.map PrimeEntry.p, Nat.Prime p := by
  induction es generalizing known with
  | nil => simp
  | cons e es ih =>
    simp only [verifyAll, Bool.and_eq_true] at hv
    have hp := verifyPrimeEntry_sound known e hk hv.1
    have hknown : ∀ p ∈ e.p :: known, Nat.Prime p := by
      intro p h
      rcases List.mem_cons.mp h with rfl | hm
      · exact hp
      · exact hk p hm
    intro p h
    rcases List.mem_cons.mp h with rfl | hm
    · exact hp
    · exact ih hknown hv.2 p hm

private def certs : List PrimeEntry := [
  ⟨2, 0, []⟩,
  ⟨5, 0, []⟩,
  ⟨17, 0, []⟩,
  ⟨3, 0, []⟩,
  ⟨61, 0, []⟩,
  ⟨733, 6, [2, 2, 3, 61]⟩,
  ⟨19, 0, []⟩,
  ⟨42751, 6, [2, 3, 3, 5, 5, 5, 19]⟩,
  ⟨684017, 3, [2, 2, 2, 2, 42751]⟩,
  ⟨7, 0, []⟩,
  ⟨37, 0, []⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨29, 0, []⟩,
  ⟨5569, 13, [2, 2, 2, 2, 2, 2, 3, 29]⟩,
  ⟨4967549, 2, [2, 2, 223, 5569]⟩,
  ⟨208637059, 2, [2, 3, 7, 4967549]⟩,
  ⟨177832544931278338301, 2, [2, 2, 5, 5, 17, 733, 684017, 208637059]⟩,
  ⟨13, 0, []⟩,
  ⟨31, 0, []⟩,
  ⟨8929, 11, [2, 2, 2, 2, 2, 3, 3, 31]⟩,
  ⟨464309, 2, [2, 2, 13, 8929]⟩,
  ⟨928619, 2, [2, 464309]⟩,
  ⟨105862567, 3, [2, 3, 19, 928619]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨6277, 2, [2, 2, 3, 523]⟩,
  ⟨9001219, 2, [2, 3, 239, 6277]⟩,
  ⟨432058513, 5, [2, 2, 2, 2, 3, 9001219]⟩,
  ⟨10369404313, 10, [2, 2, 2, 3, 432058513]⟩,
  ⟨177832544931278338303, 5, [2, 3, 3, 3, 3, 105862567, 10369404313]⟩,
  ⟨53, 0, []⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨217201, 7, [2, 2, 2, 2, 3, 5, 5, 181]⟩,
  ⟨23, 0, []⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨2567041, 17, [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 191]⟩,
  ⟨154022461, 2, [2, 2, 3, 5, 2567041]⟩,
  ⟨27724042981, 2, [2, 2, 3, 3, 5, 154022461]⟩,
  ⟨3825917931379, 2, [2, 3, 23, 27724042981]⟩,
  ⟨177832544931278338307, 2, [2, 107, 217201, 3825917931379]⟩,
  ⟨73, 0, []⟩,
  ⟨1753, 7, [2, 2, 2, 3, 73]⟩,
  ⟨7013, 2, [2, 2, 1753]⟩,
  ⟨1327, 3, [2, 3, 13, 17]⟩,
  ⟨7963, 5, [2, 3, 1327]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨13591, 3, [2, 3, 3, 5, 151]⟩,
  ⟨439, 15, [2, 3, 73]⟩,
  ⟨4391, 14, [2, 5, 439]⟩,
  ⟨23430377, 3, [2, 2, 2, 23, 29, 4391]⟩,
  ⟨177832544931278338331, 2, [2, 5, 7013, 7963, 13591, 23430377]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩,
  ⟨43, 0, []⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨6247, 5, [2, 3, 3, 347]⟩,
  ⟨37483, 2, [2, 3, 6247]⟩,
  ⟨11, 0, []⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨1103, 5, [2, 19, 29]⟩,
  ⟨2423518219, 10, [2, 3, 3, 3, 3, 3, 3, 11, 137, 1103]⟩,
  ⟨177832544931278338511, 7, [2, 5, 163, 1201, 37483, 2423518219]⟩,
  ⟨7687, 6, [2, 3, 3, 7, 61]⟩,
  ⟨2029369, 14, [2, 2, 2, 3, 11, 7687]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨48109, 2, [2, 2, 3, 19, 211]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨83401, 7, [2, 2, 2, 3, 5, 5, 139]⟩,
  ⟨674072903113, 10, [2, 2, 2, 3, 7, 48109, 83401]⟩,
  ⟨177832544931278340611, 2, [2, 5, 13, 2029369, 674072903113]⟩,
  ⟨41, 0, []⟩,
  ⟨2297, 5, [2, 2, 2, 7, 41]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨27799, 7, [2, 3, 41, 113]⟩,
  ⟨1915629091, 2, [2, 3, 5, 2297, 27799]⟩,
  ⟨2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]⟩,
  ⟨2282017, 5, [2, 2, 2, 2, 2, 3, 11, 2161]⟩,
  ⟨1547207527, 3, [2, 3, 113, 2282017]⟩,
  ⟨9283245163, 2, [2, 3, 1547207527]⟩,
  ⟨177832544931278368331, 6, [2, 5, 1915629091, 9283245163]⟩,
  ⟨3041, 3, [2, 2, 2, 2, 2, 5, 19]⟩,
  ⟨24329, 3, [2, 2, 2, 3041]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨547, 2, [2, 3, 7, 13]⟩,
  ⟨29401, 13, [2, 2, 2, 3, 5, 5, 7, 7]⟩,
  ⟨588999876529, 19, [2, 2, 2, 2, 3, 7, 109, 547, 29401]⟩,
  ⟨177832544931278848811, 2, [2, 5, 17, 73, 24329, 588999876529]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨6947, 2, [2, 23, 151]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨89, 0, []⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨719, 11, [2, 359]⟩,
  ⟨10067, 2, [2, 7, 719]⟩,
  ⟨24402409, 13, [2, 2, 2, 3, 101, 10067]⟩,
  ⟨555642852931, 3, [2, 3, 3, 5, 11, 23, 24402409]⟩,
  ⟨177832544931288037991, 7, [2, 5, 17, 271, 6947, 555642852931]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨9421, 2, [2, 2, 3, 5, 157]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨3931, 2, [2, 3, 5, 131]⟩,
  ⟨307, 5, [2, 3, 3, 17]⟩,
  ⟨12281, 3, [2, 2, 2, 5, 307]⟩,
  ⟨614051, 6, [2, 5, 5, 12281]⟩,
  ⟨48276689621, 2, [2, 2, 5, 3931, 614051]⟩,
  ⟨1046073793714714301, 2, [2, 2, 5, 5, 23, 9421, 48276689621]⟩,
  ⟨177832544931501431171, 2, [2, 5, 17, 1046073793714714301]⟩,
  ⟨47, 0, []⟩,
  ⟨75083, 2, [2, 7, 31, 173]⟩,
  ⟨89101, 2, [2, 2, 3, 3, 3, 3, 5, 5, 11]⟩,
  ⟨13379940767, 5, [2, 75083, 89101]⟩,
  ⟨3291465428683, 2, [2, 3, 41, 13379940767]⟩,
  ⟨22256889228754447, 7, [2, 3, 7, 7, 23, 3291465428683]⟩,
  ⟨177832544937748031531, 6, [2, 5, 17, 47, 22256889228754447]⟩,
  ⟨97, 0, []⟩,
  ⟨769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨937, 5, [2, 2, 2, 3, 3, 13]⟩,
  ⟨283, 3, [2, 3, 47]⟩,
  ⟨9623, 5, [2, 17, 283]⟩,
  ⟨46436267651, 2, [2, 5, 5, 103, 937, 9623]⟩,
  ⟨14023752830603, 2, [2, 151, 46436267651]⟩,
  ⟨177832545131838828431, 7, [2, 5, 17, 97, 769, 14023752830603]⟩,
  ⟨1297, 10, [2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨1013, 3, [2, 2, 11, 23]⟩,
  ⟨2027, 2, [2, 1013]⟩,
  ⟨16217, 3, [2, 2, 2, 2027]⟩,
  ⟨2069, 2, [2, 2, 11, 47]⟩,
  ⟨2473, 5, [2, 2, 2, 3, 103]⟩,
  ⟨445141, 10, [2, 2, 3, 3, 5, 2473]⟩,
  ⟨49733823367, 3, [2, 3, 3, 3, 2069, 445141]⟩,
  ⟨177832552352016473111, 7, [2, 5, 17, 1297, 16217, 49733823367]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨4831, 3, [2, 3, 5, 7, 23]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨2203, 5, [2, 3, 367]⟩,
  ⟨13219, 3, [2, 3, 2203]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨95261, 2, [2, 2, 5, 11, 433]⟩,
  ⟨70302619, 2, [2, 3, 3, 41, 95261]⟩,
  ⟨177832849181541865511, 7, [2, 5, 17, 233, 4831, 13219, 70302619]⟩,
  ⟨3391, 3, [2, 3, 5, 113]⟩,
  ⟨33911, 11, [2, 5, 3391]⟩,
  ⟨15581, 2, [2, 2, 5, 19, 41]⟩,
  ⟨35869, 10, [2, 2, 3, 7, 7, 61]⟩,
  ⟨83831233351, 3, [2, 3, 5, 5, 15581, 35869]⟩,
  ⟨1046150751133000049, 3, [2, 2, 2, 2, 23, 33911, 83831233351]⟩,
  ⟨177845627692610008331, 6, [2, 5, 17, 1046150751133000049]⟩,
  ⟨2711, 7, [2, 5, 271]⟩,
  ⟨32533, 2, [2, 2, 3, 2711]⟩,
  ⟨59, 0, []⟩,
  ⟨67, 0, []⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨1085407, 3, [2, 3, 7, 43, 601]⟩,
  ⟨290889077, 2, [2, 2, 67, 1085407]⟩,
  ⟨68649822173, 2, [2, 2, 59, 290889077]⟩,
  ⟨32265416421311, 26, [2, 5, 47, 68649822173]⟩,
  ⟨178447434713866829711, 7, [2, 5, 17, 32533, 32265416421311]⟩,
  ⟨701, 2, [2, 2, 5, 5, 7]⟩,
  ⟨6548743, 5, [2, 3, 3, 3, 173, 701]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨895779683, 2, [2, 7, 7, 67, 227, 601]⟩,
  ⟨210421703408468383031, 7, [2, 5, 17, 211, 6548743, 895779683]⟩,
  ⟨12037, 5, [2, 2, 3, 17, 59]⟩,
  ⟨83, 0, []⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨1997, 2, [2, 2, 499]⟩,
  ⟨500847601, 17, [2, 2, 2, 2, 3, 5, 5, 11, 19, 1997]⟩,
  ⟨24040684849, 7, [2, 2, 2, 2, 3, 500847601]⟩,
  ⟨202564406469189101, 2, [2, 2, 5, 5, 7, 12037, 24040684849]⟩,
  ⟨2100592895085490977371, 7, [2, 5, 17, 61, 202564406469189101]⟩,
  ⟨5701, 2, [2, 2, 3, 5, 5, 19]⟩,
  ⟨7411, 2, [2, 3, 5, 13, 19]⟩,
  ⟨149873, 5, [2, 2, 2, 2, 17, 19, 29]⟩,
  ⟨35553172807, 5, [2, 3, 3, 3, 23, 191, 149873]⟩,
  ⟨690977728849048525421, 2, [2, 2, 5, 23, 5701, 7411, 35553172807]⟩,
  ⟨117466213904338249321571, 2, [2, 5, 17, 690977728849048525421]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨7039, 3, [2, 3, 3, 17, 23]⟩,
  ⟨19381, 7, [2, 2, 3, 5, 17, 19]⟩,
  ⟨545691437, 2, [2, 2, 7039, 19381]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨10338263651, 2, [2, 5, 5, 11, 13, 29, 73, 683]⟩,
  ⟨20676527303, 5, [2, 10338263651]⟩,
  ⟨7858499383625198334217391, 7, [2, 5, 17, 17, 241, 545691437, 20676527303]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem all_valid : verifyAll [] certs = true := by decide +kernel

private theorem listed_prime {p : ℕ} (h : p ∈ certs.map PrimeEntry.p) : p.Prime :=
  verifyAll_sound (by simp) all_valid p h

private def base : ℕ := 177832544931278338301
private def divisor : ℕ := 335477

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
private theorem data_valid : 101 < base ∧ base ∈ certs.map PrimeEntry.p ∧
    (∀ j : Fin 20, 1 ≤ j.val → base + plain j.val ∈ certs.map PrimeEntry.p) ∧
    2 ≤ divisor ∧ divisor < base + plain 20 ∧
    divisor ∣ base + plain 20 := by decide +kernel

private theorem verified : ∃ p, constellation 20 p := by
  obtain ⟨hbig,hp,hpr,h2,hlt,hd⟩ := data_valid
  refine ⟨base, hbig, listed_prime hp, ?_, Nat.not_prime_of_dvd_of_lt hd h2 hlt⟩
  intro j hj hjn
  exact listed_prime (hpr ⟨j, hjn⟩ hj)

end PrimorialAt20

theorem result : OMA.R_oeis_a372648_R1_H1_R1_H2_R1_H1_R1.H2 := PrimorialAt20.verified

end Child1

theorem OMA.solution : OMA.R_oeis_a372648_R1_H1_R1_H2_R1.H1 :=
  OMA.R_oeis_a372648_R1_H1_R1_H2_R1_H1_R1.main Child0.result Child1.result
