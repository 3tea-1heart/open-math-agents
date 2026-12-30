import OMAReductions.R_oeis_a372648_R1_H1_R1_H2_R1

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
