import OMAReductions.R_oeis_a372648_R1_H1_R1_H2_R1_H1_R1
import Mathlib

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

theorem OMA.solution : OMA.R_oeis_a372648_R1_H1_R1_H2_R1_H1_R1.H1 := PrimorialAt19.verified
