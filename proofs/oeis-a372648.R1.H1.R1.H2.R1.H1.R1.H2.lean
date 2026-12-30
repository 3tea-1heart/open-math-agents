import OMAReductions.R_oeis_a372648_R1_H1_R1_H2_R1_H1_R1
import Mathlib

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

theorem OMA.solution : OMA.R_oeis_a372648_R1_H1_R1_H2_R1_H1_R1.H2 := PrimorialAt20.verified
