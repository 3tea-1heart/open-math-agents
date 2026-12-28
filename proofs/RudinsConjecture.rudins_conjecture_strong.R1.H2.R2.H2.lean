import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H2
open Finset

def pent (j : ℕ) : ℕ :=
  if j % 2 = 0 then j/2 * (3*(j/2)+1) else (j/2+1) * (3*(j/2)+2)

theorem pent_even (k : ℕ) : pent (2*k) = k*(3*k+1) := by
  unfold pent
  rw [show 2*k%2=0 by omega, if_pos rfl, show 2*k/2=k by omega]

theorem pent_odd (k : ℕ) : pent (2*k+1) = (k+1)*(3*k+2) := by
  unfold pent
  rw [if_neg (show (2*k+1)%2 ≠ 0 by omega), show (2*k+1)/2=k by omega]

theorem pent_mono : Monotone pent := by
  apply monotone_nat_of_le_succ
  intro j
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [pent_even, pent_odd]
    nlinarith
  · rw [pent_odd, show 2*k+1+1=2*(k+1) by omega, pent_even]
    nlinarith

def correction (n : ℤ) : ℤ := if n % 2 = 0 then 2 else 4
def bonus (n : ℤ) : ℤ := if n % 2 = 0 then 0 else 1

-- This polynomial gives four times the pentagonal count bound.
theorem pent_poly (n : ℕ) (hn : 0 < n) :
    4 * (pent (n-1) : ℤ) =
      3*(n : ℤ)^2 - correction n*n + bonus n := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (n-1)
  · have he : n = 2*k+1 := by omega
    rw [hk, pent_even, he]
    push_cast
    unfold correction bonus
    rw [if_neg (by omega), if_neg (by omega)]
    ring
  · have he : n = 2*k+2 := by omega
    rw [hk, pent_odd, he]
    push_cast
    unfold correction bonus
    rw [if_pos (by omega), if_pos (by omega)]
    ring

def roots (q r : ℕ) : Finset ℕ :=
  (range q).filter fun v => (r+v)*(r+v) ≡ r*r [MOD q]

theorem roots_mod (q r : ℕ) : roots q r = roots q (r%q) := by
  ext v
  simp only [roots, mem_filter]
  have h := Nat.mod_modEq r q
  have hv := h.add_right v
  exact and_congr_right (fun _ => ⟨fun hs => (hv.mul hv).trans (hs.trans (h.mul h).symm),
    fun hs => (hv.mul hv).symm.trans (hs.trans (h.mul h))⟩)

-- Count points in full periods and in the final prefix of one period.
theorem period_card (q r b : ℕ) (hq : 0 < q) (S : Finset ℕ)
    (geom : ∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ x*x ≡ r*r [MOD q]) :
    let U := roots q r
    let t := (b-r)/q
    let u := (b-r)%q
    S.card ≤ t*U.card + (U.filter (· ≤ u)).card := by
  intro U t u
  let A := range t ×ˢ U
  let B := {t} ×ˢ U.filter (· ≤ u)
  have inj : S.card ≤ (A ∪ B).card := by
    apply card_le_card_of_injOn (fun x => ((x-r)/q,(x-r)%q))
    · intro x hx
      obtain ⟨hr,hb,hs⟩ := geom x hx
      have eqx : r+(x-r)=x := by omega
      have hv := (Nat.mod_modEq (x-r) q).add_left r
      rw [eqx] at hv
      have hvU : (x-r)%q ∈ U := mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ hq), (hv.mul hv).trans hs⟩
      have ht : (x-r)/q ≤ t := Nat.div_le_div_right (by omega)
      rcases ht.lt_or_eq with hlt | he
      · exact mem_union_left B (mem_product.mpr ⟨mem_range.mpr hlt,hvU⟩)
      · have hxsplit := Nat.mod_add_div (x-r) q
        have hbsplit := Nat.mod_add_div (b-r) q
        change (x-r)/q = (b-r)/q at he
        rw [he] at hxsplit
        exact mem_union_right A (mem_product.mpr ⟨mem_singleton.mpr he,
          mem_filter.mpr ⟨hvU,by dsimp [u]; omega⟩⟩)
    · intro x hx y hy hxy
      have hdiv := congrArg Prod.fst hxy
      have hmod := congrArg Prod.snd hxy
      dsimp at hdiv hmod
      have hsub : x-r = y-r := by
        rw [← Nat.mod_add_div (x-r) q, ← Nat.mod_add_div (y-r) q, hdiv, hmod]
      have hxr := (geom x hx).1
      have hyr := (geom y hy).1
      omega
  refine inj.trans ((card_union_le A B).trans ?_)
  simp [A,B]


def base (q r u R m t : ℤ) : ℤ :=
  let x := t*q+u
  let n := t*R+m
  8*x*(2*r+x) - q*(3*n^2 - correction n*n + bonus n)

def slope (q r u R m t : ℤ) : ℤ :=
  let x := t*q+u
  let n := t*R+m
  32*q*(r+x) - q*(12*n*R-2*correction n*R)

def quad (q R : ℤ) : ℤ := 32*q^2-12*q*R^2

-- Once the three coefficients are nonnegative, each parity of the period count follows.
theorem base_extend (q r u R m t z : ℤ) :
    base q r u R m (t+2*z) =
    base q r u R m t + slope q r u R m t*z + quad q R*z^2 := by
  have hp : ((t+2*z)*R+m)%2 = (t*R+m)%2 := by
    rw [show (t+2*z)*R+m = t*R+m+2*(z*R) by ring]
    simp [Int.add_emod]
  unfold base slope quad correction bonus
  simp only [hp]
  ring

def endpointOK (q r R : ℕ) (os : List ℕ) (u : ℕ) : Bool :=
  let m := (os.filter fun v => decide (v ≤ u)).length
  decide (0 ≤ base q r u R m 1 ∧ 0 ≤ slope q r u R m 1 ∧
    0 ≤ base q r u R m 2 ∧ 0 ≤ slope q r u R m 2)

theorem small_ratio (q r u R m t n : ℕ) (ht : 1 ≤ t) (hn : 0 < n)
    (hm : m ≤ R) (hc : n ≤ t*R+m) (hR : 3*R^2 ≤ 2*q) :
    q * pent (n-1) ≤ 2*(t*q+u)*(2*r+(t*q+u)) := by
  have hn' : n ≤ 2*t*R := by
    have h := Nat.le_mul_of_pos_left R (show 0 < t by omega)
    nlinarith
  have sq := Nat.pow_le_pow_left hn' 2
  have hbound : (3 : ℤ)*(n : ℤ)^2 ≤ 8*(t : ℤ)^2*q := by
    zify at sq hR
    nlinarith [mul_nonneg (sq_nonneg (t : ℤ)) (show 0 ≤ 2*(q : ℤ)-3*(R : ℤ)^2 by linarith)]
  have hpoly := pent_poly n hn
  have hP : 4*(pent (n-1) : ℤ) ≤ 3*(n : ℤ)^2 := by
    unfold correction bonus at hpoly
    split at hpoly <;> omega
  have htop : 4*(pent (n-1) : ℤ) ≤ 8*(t : ℤ)^2*q := hP.trans hbound
  have mtop := mul_le_mul_of_nonneg_left htop (show 0 ≤ (q : ℤ) by positivity)
  have hspan : 8*(t : ℤ)^2*(q : ℤ)^2 ≤ 8*(t*q+u)*(2*r+(t*q+u)) := by
    have hu : 0 ≤ (u : ℤ) := by positivity
    have hr : 0 ≤ (r : ℤ) := by positivity
    have htq : 0 ≤ (t : ℤ)*q := by positivity
    nlinarith [mul_nonneg hr htq, mul_nonneg hu htq, mul_nonneg hr hu, sq_nonneg (u : ℤ)]
  exact_mod_cast (show (q : ℤ) * (pent (n-1) : ℤ) ≤
    2*((t : ℤ)*q+u)*(2*r+((t : ℤ)*q+u)) from by nlinarith)


-- Above this offset, even a full final period fits within the span bound.
def cut (q W : ℕ) : ℕ := (3*W^2+3-2*q)/4

theorem coarse (q r u W t n : ℕ) (ht : 1 ≤ t) (hn : 0 < n)
    (hc : n ≤ (t+1)*W) (hl : 3*W^2 ≤ 8*q) (hcut : cut q W ≤ r+u) :
    q * pent (n-1) ≤ 2*(t*q+u)*(2*r+(t*q+u)) := by
  have hn2 := Nat.pow_le_pow_left hc 2
  have hc0 : 12*W^2 ≤ 16*(r+u)+8*q := by unfold cut at hcut; omega
  let z : ℤ := (t : ℤ)-1
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hlead : 0 ≤ 8*(q : ℤ)-3*(W : ℤ)^2 := by zify at hl; linarith
  have hconst : 0 ≤ 16*((r : ℤ)+u)+8*q-12*(W : ℤ)^2 := by
    zify at hc0
    linarith
  have hslope : 0 ≤ 16*((r : ℤ)+u)+16*q-12*(W : ℤ)^2 := by linarith [Int.natCast_nonneg q]
  have hquad : 3*(((t : ℤ)+1)*W)^2 ≤ 8*t*(2*((r : ℤ)+u)+t*q) := by
    have h := mul_nonneg hlead (sq_nonneg z)
    have j := mul_nonneg hslope hz
    dsimp [z] at h j
    nlinarith
  have hpoly := pent_poly n hn
  have hP : 4*(pent (n-1) : ℤ) ≤ 3*(n : ℤ)^2 := by
    unfold correction bonus at hpoly
    split at hpoly <;> omega
  zify at hn2
  have htop : 4*(pent (n-1) : ℤ) ≤ 8*t*(2*((r : ℤ)+u)+t*q) :=
    hP.trans ((mul_le_mul_of_nonneg_left hn2 (by decide)).trans hquad)
  have mtop := mul_le_mul_of_nonneg_left htop (show 0 ≤ (q : ℤ) by positivity)
  have hspan : (8 : ℤ)*t*(2*((r : ℤ)+u)+t*q)*q ≤
      8*(t*q+u)*(2*r+(t*q+u)) := by
    nlinarith [sq_nonneg (u : ℤ), mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg u)]
  exact_mod_cast (show (q : ℤ) * (pent (n-1) : ℤ) ≤
    2*((t : ℤ)*q+u)*(2*r+((t : ℤ)*q+u)) from by nlinarith)

-- Scan only the offsets below the cutoff used by the coarse bound.
def shortOffsets (q r limit : ℕ) : List ℕ :=
  (List.range (min q limit)).filter fun v => decide ((r+v)*(r+v) ≡ r*r [MOD q])

theorem shortOffsets_prefix (q r limit u : ℕ) (hu : u < limit) :
    ((shortOffsets q r limit).filter fun v => decide (v ≤ u)).length =
      ((roots q r).filter (· ≤ u)).card := by
  have h : ((shortOffsets q r limit).filter fun v => decide (v ≤ u)).toFinset =
      (roots q r).filter (· ≤ u) := by
    ext v
    simp only [shortOffsets, roots, List.mem_toFinset, List.mem_filter, List.mem_range,
      decide_eq_true_eq, mem_filter, mem_range, lt_min_iff]
    constructor
    · exact fun ⟨⟨⟨hq,_⟩,hs⟩,hv⟩ => ⟨⟨hq,hs⟩,hv⟩
    · exact fun ⟨⟨hq,hs⟩,hv⟩ => ⟨⟨⟨hq,hv.trans_lt hu⟩,hs⟩,hv⟩
  rw [← h, List.toFinset_card_of_nodup]
  exact (List.nodup_range.filter _).filter _

def rowOK (q W r : ℕ) : Bool :=
  if q.Coprime r then
    let os := shortOffsets q r (cut q W-r)
    os.all (endpointOK q r W os)
  else true

def chunkOK (q W i : ℕ) : Bool :=
  (List.range' (16*i) 16).all fun r => if r < min q (cut q W) then rowOK q W r else true

theorem chunk_row (q W r : ℕ) (hr : r < min q (cut q W))
    (h : chunkOK q W (r/16) = true) : rowOK q W r = true := by
  unfold chunkOK at h
  rw [List.all_eq_true] at h
  have hm : r ∈ List.range' (16*(r/16)) 16 := by
    rw [List.mem_range'_1]
    omega
  simpa [hr] using h r hm

theorem finite_base (q W r u t : ℕ) (hc : q.Coprime r) (ht : 1 ≤ t)
    (hu : u ∈ roots q r) (hu' : u < cut q W-r)
    (hW : 3*W^2 ≤ 8*q) (hok : rowOK q W r = true) :
    0 ≤ base q r u W ((roots q r).filter (· ≤ u)).card t := by
  unfold rowOK at hok
  rw [if_pos hc, List.all_eq_true] at hok
  have hm : u ∈ shortOffsets q r (cut q W-r) := by
    have ⟨hq,hs⟩ := mem_filter.mp hu
    simp only [shortOffsets,List.mem_filter,List.mem_range,decide_eq_true_eq,lt_min_iff]
    exact ⟨⟨mem_range.mp hq,hu'⟩,hs⟩
  have hend := hok u hm
  unfold endpointOK at hend
  rw [decide_eq_true_eq, shortOffsets_prefix _ _ _ _ hu'] at hend
  have hquad : 0 ≤ quad q W := by
    zify at hW
    unfold quad
    nlinarith [mul_nonneg (show 0 ≤ (q : ℤ) by positivity)
      (show 0 ≤ 8*(q : ℤ)-3*(W : ℤ)^2 by linarith)]
  obtain ⟨hbase1, hslope1, hbase2, hslope2⟩ := hend
  obtain ⟨z, hz | hz⟩ := Nat.even_or_odd' (t-1)
  · have he : (t : ℤ) = 1+2*(z : ℤ) := by omega
    rw [he, base_extend]
    positivity
  · have he : (t : ℤ) = 2+2*(z : ℤ) := by omega
    rw [he, base_extend]
    positivity

theorem covered_ratio (q r u W m t n : ℕ) (hc : q.Coprime r) (ht : 1 ≤ t) (hn : 0 < n)
    (hu : u ∈ roots q r) (mdef : m = ((roots q r).filter (· ≤ u)).card)
    (hm : m ≤ W) (hnle : n ≤ t*W+m) (hW : 3*W^2 ≤ 8*q)
    (rows : r < cut q W → rowOK q W r = true) :
    q * pent (n-1) ≤ 2*(t*q+u)*(2*r+(t*q+u)) := by
  by_cases hlarge : cut q W ≤ r+u
  · exact coarse q r u W t n ht hn (by simpa [Nat.add_mul] using hnle.trans (Nat.add_le_add_left hm (t*W))) hW hlarge
  let cap := t*W+m
  have hpos : 0 < cap := hn.trans_le hnle
  have hf := finite_base q W r u t hc ht hu (by omega) hW (rows (by omega))
  rw [← mdef] at hf
  simp only [base] at hf
  have hcast : (cap : ℤ) = (t : ℤ)*W+m := by simp [cap]
  rw [← hcast, ← pent_poly cap hpos] at hf
  have hh : (q : ℤ)*(pent (cap-1) : ℤ) ≤ 2*((t : ℤ)*q+u)*(2*r+((t : ℤ)*q+u)) := by
    nlinarith
  have hnat : q*pent (cap-1) ≤ 2*(t*q+u)*(2*r+(t*q+u)) := by exact_mod_cast hh
  exact (Nat.mul_le_mul_left q (pent_mono (by omega))).trans hnat

theorem long_bound
    (classify : ∀ q r : ℕ, 0 < q → q.Coprime r →
      3*(roots q r).card^2 ≤ 2*q ∨
        ∃ W, (roots q r).card ≤ W ∧ 3*W^2 ≤ 8*q ∧
          ∀ s < min q (cut q W), rowOK q W s = true)
    (q r b : ℕ) (S : Finset ℕ) (hq : 0 < q) (hr : r ∈ S) (hb : b ∈ S)
    (hgeom : ∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ q.Coprime x ∧ x*x ≡ r*r [MOD q])
    (hperiod : r+q ≤ b) :
    q*pent (S.card-1) ≤ 2*(b*b-r*r) := by
  have hc := (hgeom r hr).2.2.1
  have hn : 0 < S.card := card_pos.mpr ⟨r,hr⟩
  let t := (b-r)/q
  let u := (b-r)%q
  have hx : t*q+u = b-r := by simpa [t,u,add_comm,mul_comm] using Nat.mod_add_div (b-r) q
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hspan : (t*q+u)*(2*r+(t*q+u)) = b*b-r*r := by
    rw [hx]
    have eq : b = r+(b-r) := by omega
    conv_rhs => rw [eq]
    rw [show (r+(b-r))*(r+(b-r)) = (b-r)*(2*r+(b-r))+r*r by ring, Nat.add_sub_cancel]
  have hcard := period_card q r b hq S (fun x hx =>
    ⟨(hgeom x hx).1,(hgeom x hx).2.1,(hgeom x hx).2.2.2⟩)
  rcases classify q r hq hc with hsmall | ⟨W,hW,hsq,hrows⟩
  · have hm : ((roots q r).filter (· ≤ u)).card ≤ (roots q r).card := card_filter_le _ _
    rw [← hspan, ← mul_assoc]
    exact small_ratio q r u _ _ t _ ht hn hm hcard hsmall
  · let s := r%q
    let m := ((roots q s).filter (· ≤ u)).card
    have hu : u ∈ roots q r := by
      have hh := (Nat.mod_modEq (b-r) q).add_left r
      rw [show r+(b-r)=b by omega] at hh
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
        (hh.mul hh).trans (hgeom b hb).2.2.2⟩
    rw [roots_mod q r] at hu hcard hW
    have hs : q.Coprime s := by
      change q.Coprime (r%q)
      rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
      exact hc
    have hm : m ≤ W := (card_filter_le _ _).trans hW
    have hnle : S.card ≤ t*W+m :=
      hcard.trans (Nat.add_le_add_right (Nat.mul_le_mul_left t hW) m)
    have bound := covered_ratio q s u W m t _ hs ht hn hu rfl hm hnle hsq
      (fun h => hrows s (lt_min (Nat.mod_lt _ hq) h))
    have hsr : s ≤ r := Nat.mod_le _ _
    have hmul : 2*(t*q+u)*(2*s+(t*q+u)) ≤ 2*(t*q+u)*(2*r+(t*q+u)) := by gcongr
    rw [← hspan, ← mul_assoc]
    exact bound.trans hmul

-- Residues modulo coprime factors determine a residue modulo their product.
theorem roots_mul_bound (a b r : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    (roots (a*b) r).card ≤ (roots a r).card * (roots b r).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun v => (v%a,v%b))
  · intro v hv
    have hs := (mem_filter.mp hv).2
    have hra := (Nat.mod_modEq v a).add_left r
    have hrb := (Nat.mod_modEq v b).add_left r
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt v ha),
      (hra.mul hra).trans (hs.of_dvd (dvd_mul_right a b))⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt v hb),
      (hrb.mul hrb).trans (hs.of_dvd (dvd_mul_left b a))⟩⟩
  · intro v hv w hw he
    have hea : v ≡ w [MOD a] := congrArg Prod.fst he
    have heb : v ≡ w [MOD b] := congrArg Prod.snd he
    have hab := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hea,heb⟩
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hv).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hw).1)] using hab

theorem offset_dvd {q r v : ℕ} (h : (r+v)*(r+v) ≡ r*r [MOD q]) :
    q ∣ v*(v+2*r) := by
  have hh : r*r ≤ (r+v)*(r+v) := Nat.mul_self_le_mul_self (by omega)
  have hd := (Nat.modEq_iff_dvd' hh).mp h.symm
  convert hd using 1
  symm
  apply Nat.sub_eq_of_eq_add
  ring

theorem count_flat (d k c : ℕ) :
    ((range (k*d)).filter fun v => d ∣ v+c).card ≤ k := by
  rw [← card_range k]
  apply card_le_card_of_injOn (fun v => v/d)
  · intro v hv
    exact mem_range.mpr (Nat.div_lt_of_lt_mul (by
      simpa [mul_comm] using mem_range.mp (mem_filter.mp hv).1))
  · intro v hv w hw he
    have hv' : v+c ≡ 0 [MOD d] := by simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
      using (mem_filter.mp hv).2
    have hw' : w+c ≡ 0 [MOD d] := by simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
      using (mem_filter.mp hw).2
    exact (Nat.modEq_iff_eq_of_div_eq he).mp
      (Nat.ModEq.add_right_cancel' c (hv'.trans hw'.symm))

theorem sign_count (q r d k : ℕ) (he : q = k*d)
    (hs : ∀ v ∈ roots q r, d ∣ v ∨ d ∣ v+2*r) :
    (roots q r).card ≤ 2*k := by
  let A := (range (k*d)).filter fun v => d ∣ v+0
  let B := (range (k*d)).filter fun v => d ∣ v+2*r
  have hsub : roots q r ⊆ A ∪ B := by
    intro v hv
    have hlt := (mem_filter.mp hv).1
    rw [he] at hlt
    rcases hs v hv with h | h
    · exact mem_union_left B (mem_filter.mpr ⟨hlt,by simpa using h⟩)
    · exact mem_union_right A (mem_filter.mpr ⟨hlt,h⟩)
  have hA := count_flat d k 0
  have hB := count_flat d k (2*r)
  have h := (card_le_card hsub).trans (card_union_le A B)
  change A.card ≤ k at hA
  change B.card ≤ k at hB
  omega

theorem odd_power_roots (p e r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 0 < e) (hc : (p^e).Coprime r) :
    (roots (p^e) r).card ≤ 2 := by
  have hpr : ¬ p ∣ r := hp.coprime_iff_not_dvd.mp
    (hc.of_dvd_left (dvd_pow_self p he.ne'))
  have hpn2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hnot : ¬ p ∣ 2*r := fun h => (hp.dvd_mul.mp h).elim hpn2 hpr
  convert sign_count (p^e) r (p^e) 1 (by simp) ?_ using 1
  intro v hv
  have div := offset_dvd (mem_filter.mp hv).2
  by_cases hvp : p ∣ v
  · have hn : ¬ p ∣ v+2*r := fun h => hnot (by simpa using Nat.dvd_sub h hvp)
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hn).pow_left e).dvd_of_dvd_mul_right div)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr hvp).pow_left e).dvd_of_dvd_mul_left div)

theorem two_power_even {e r v : ℕ} (he : 0 < e) (hv : v ∈ roots (2^e) r) :
    2 ∣ v := by
  have h := Nat.dvd_trans (dvd_pow_self 2 he.ne') (offset_dvd (mem_filter.mp hv).2)
  rcases Nat.prime_two.dvd_mul.mp h with h | h
  · exact h
  · have h' : 2 ∣ 2*r := dvd_mul_right _ _
    simpa using Nat.dvd_sub h h'

theorem two_roots (r : ℕ) : (roots 2 r).card ≤ 1 := by
  rw [← card_singleton 0]
  apply card_le_card
  intro v hv
  have hvb := mem_range.mp (mem_filter.mp hv).1
  have h := two_power_even (e := 1) (by decide) (by simpa using hv)
  simp
  omega

theorem four_roots (r : ℕ) : (roots 4 r).card ≤ 2 := by
  have h := count_flat 2 2 0
  apply le_trans _ h
  apply card_le_card
  intro v hv
  have hh := two_power_even (e := 2) (by decide) (by simpa using hv)
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1,by simpa using hh⟩

-- Divide the product of the even offset and twice the starting root plus the offset by four.
theorem two_power_roots (e r : ℕ) (he : 2 ≤ e) (hc : (2^e).Coprime r) :
    (roots (2^e) r).card ≤ 4 := by
  let d := 2^(e-2)
  have hq : 2^e = 4*d := by
    change 2^e = 4*2^(e-2)
    calc
      2^e = 2^(e-2+2) := by rw [show e-2+2=e by omega]
      _ = 4*2^(e-2) := by rw [pow_add]; ring
  have hr : ¬ 2 ∣ r := Nat.prime_two.coprime_iff_not_dvd.mp
    (hc.of_dvd_left (dvd_pow_self 2 (by omega)))
  convert sign_count (2^e) r (2*d) 2 (by rw [hq]; ring) ?_ using 1
  intro v hv
  obtain ⟨w,hw⟩ := two_power_even (by omega) hv
  have h := offset_dvd (mem_filter.mp hv).2
  rw [hq,hw,show (2*w)*(2*w+2*r) = 4*(w*(r+w)) by ring] at h
  have hd : d ∣ w*(r+w) := (Nat.mul_dvd_mul_iff_left (by decide)).mp h
  have aux (x : ℕ) (hx : ¬ 2 ∣ x) : d.Coprime x :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hx).pow_left _
  by_cases hw2 : 2 ∣ w
  · have hh : ¬ 2 ∣ r+w := fun h => hr (by simpa using Nat.dvd_sub h hw2)
    rw [hw]
    exact Or.inl (Nat.mul_dvd_mul_left 2 ((aux (r+w) hh).dvd_of_dvd_mul_right hd))
  · refine Or.inr ?_
    rw [hw, show 2*w+2*r = 2*(r+w) by ring]
    exact Nat.mul_dvd_mul_left 2 ((aux w hw2).dvd_of_dvd_mul_left hd)


-- Only the primes two and three can increase the squared root count relative to the modulus.
def num (q : ℕ) : ℕ :=
  (if 2 ∣ q then 2 else 1) * (if 3 ∣ q then 4 else 1)
def den (q : ℕ) : ℕ := if 3 ∣ q then 3 else 1
abbrev budget (q w : ℕ) : Prop := w^2 * den q ≤ q*num q
abbrev low (q w : ℕ) : Prop := 4*w^2 * den q ≤ q*num q

theorem scale_mul (a b p k : ℕ) (hp : p.Prime) (hc : a.Coprime b) :
    (if p ∣ a*b then k else 1) = (if p ∣ a then k else 1)*(if p ∣ b then k else 1) := by
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ b
  · have hd := Nat.dvd_gcd ha hb
    rw [show a.gcd b = 1 from hc] at hd
    exact (hp.not_dvd_one hd).elim
  · simp [hp.dvd_mul,ha,hb]
  · simp [hp.dvd_mul,ha,hb]
  · simp [hp.dvd_mul,ha,hb]

theorem num_mul (a b : ℕ) (hc : a.Coprime b) : num (a*b) = num a*num b := by
  unfold num
  rw [scale_mul a b 2 2 Nat.prime_two hc, scale_mul a b 3 4 (by decide) hc]
  ring

theorem den_mul (a b : ℕ) (hc : a.Coprime b) : den (a*b) = den a*den b :=
  scale_mul a b 3 3 (by decide) hc

theorem budget_mul (a b v w : ℕ) (hc : a.Coprime b)
    (ha : budget a v) (hb : budget b w) : budget (a*b) (v*w) := by
  unfold budget at *
  rw [num_mul _ _ hc, den_mul _ _ hc]
  convert Nat.mul_le_mul ha hb using 1 <;> ring

theorem low_mul (a b v w : ℕ) (hc : a.Coprime b)
    (ha : low a v) (hb : budget b w) : low (a*b) (v*w) := by
  unfold low budget at *
  rw [num_mul _ _ hc, den_mul _ _ hc]
  convert Nat.mul_le_mul ha hb using 1 <;> ring

theorem low_weak (q w : ℕ) (h : low q w) : 3*w^2 ≤ 2*q := by
  by_cases h2 : 2 ∣ q <;> by_cases h3 : 3 ∣ q <;>
    simp [low,num,den,h2,h3] at h <;> omega

-- Prime powers whose count bound does not meet the stronger multiplicative inequality.
def basis : List (ℕ × ℕ) :=
  [(2,1),(4,2),(8,4),(16,4),(3,2),(9,2),(5,2),(7,2),(11,2),(13,2)]

theorem pow_formula {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (2 ∣ p^e ↔ p = 2) ∧ (3 ∣ p^e ↔ p = 3) := by
  have main (l : ℕ) (hl : l.Prime) : l ∣ p^e ↔ p = l := by
    constructor
    · intro h
      exact ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h)).symm
    · rintro rfl
      exact dvd_pow_self p he.ne'
  exact ⟨main 2 Nat.prime_two, main 3 (by decide)⟩

theorem prime_power_entry (p e r : ℕ) (hp : p.Prime) (he : 0 < e)
    (hc : (p^e).Coprime r) :
    ∃ w, (roots (p^e) r).card ≤ w ∧ budget (p^e) w ∧
      (low (p^e) w ∨ (p^e,w) ∈ basis) := by
  obtain ⟨h2,h3⟩ := pow_formula hp he
  have hden : den (p^e) = (if p = 3 then 3 else 1) := by simp only [den,h3]
  have hnum : num (p^e) = (if p = 2 then 2 else 1)*(if p = 3 then 4 else 1) := by
    simp only [num,h2,h3]
  by_cases hp2 : p = 2
  · subst p
    by_cases hsmall : e < 5
    · interval_cases e
      · exact ⟨1, two_roots r, by decide, Or.inr (by decide)⟩
      · exact ⟨2, four_roots r, by decide, Or.inr (by decide)⟩
      · exact ⟨4, two_power_roots 3 r (by decide) hc, by decide, Or.inr (by decide)⟩
      · exact ⟨4, two_power_roots 4 r (by decide) hc, by decide, Or.inr (by decide)⟩
    · have hl : 32 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ e by omega)
      refine ⟨4, two_power_roots e r (by omega) hc, ?_, Or.inl ?_⟩
      all_goals
        simp only [budget,low,hden,hnum]
        norm_num
        omega
  · have hro := odd_power_roots p e r hp hp2 he hc
    have hl : p ≤ p^e := Nat.le_self_pow he.ne' p
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    refine ⟨2, hro, ?_, ?_⟩
    · rw [budget,hnum,hden]
      by_cases hp3eq : p = 3
      · subst p
        norm_num
        omega
      · have pge : 4 ≤ p := by omega
        simp [hp2,hp3eq]
        exact pge.trans hl
    · by_cases h3 : p = 3
      · subst p
        by_cases hsmall : e ≤ 2
        · right
          interval_cases e <;> decide
        · left
          have hlarge : 27 ≤ 3^e := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ e by omega)
          rw [low,hnum,hden]
          norm_num
          omega
      · by_cases hlarge : 16 ≤ p^e
        · left
          rw [low,hnum,hden]
          simp [hp2,h3]
          omega
        · have hp5 : 5 ≤ p := by
            have h4 : ¬ Nat.Prime 4 := by decide
            by_contra! contra
            have : p = 4 := by omega
            exact h4 (this ▸ hp)
          have hm : e = 1 := by
            by_contra hn
            have hsq := Nat.pow_le_pow_right hp.pos (show 2 ≤ e by omega)
            have h5 := Nat.pow_le_pow_left hp5 2
            omega
          subst e
          rw [pow_one] at *
          right
          interval_cases p <;> first | decide | (exfalso; revert hp; decide)

-- An explicit list closed under the remaining coprime products unless the stronger bound holds.
def pool : List (ℕ × ℕ) :=
  [(1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 4),
   (9, 2), (11, 2), (12, 4), (13, 2), (15, 4), (16, 4),
   (20, 4), (21, 4), (24, 8), (28, 4), (33, 4), (35, 4),
   (39, 4), (40, 8), (45, 4), (48, 8), (55, 4), (56, 8),
   (60, 8), (72, 8), (80, 8), (84, 8), (88, 8), (104, 8),
   (105, 8), (112, 8), (120, 16), (165, 8), (168, 16), (240, 16),
   (264, 16), (280, 16), (312, 16), (336, 16), (360, 16), (440, 16),
   (840, 32), (1320, 32)]

def exceptionPairs : List (ℕ × ℕ) :=
  [(1, 1), (3, 2), (4, 2), (5, 2), (8, 4), (12, 4),
   (15, 4), (16, 4), (20, 4), (21, 4), (24, 8), (40, 8),
   (48, 8), (56, 8), (60, 8), (72, 8), (80, 8), (84, 8),
   (88, 8), (120, 16), (168, 16), (240, 16), (264, 16), (280, 16),
   (312, 16), (336, 16), (360, 16), (840, 32), (1320, 32)]

def multiplyEntry (f g : ℕ × ℕ) : ℕ × ℕ := (f.1*g.1, f.2*g.2)

def closedRow (f : ℕ × ℕ) : Bool :=
  pool.all fun g => decide (f.1.Coprime g.1 →
    low (multiplyEntry f g).1 (multiplyEntry f g).2 ∨ multiplyEntry f g ∈ pool)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pool_closure_check : basis.all closedRow = true := by decide +kernel

theorem pool_closure {a b v w : ℕ} (hf : (a,v) ∈ basis) (hg : (b,w) ∈ pool)
    (hc : a.Coprime b) : low (a*b) (v*w) ∨ (a*b,v*w) ∈ pool := by
  have h := (List.all_eq_true.mp pool_closure_check) _ hf
  have hh := (List.all_eq_true.mp h) _ hg
  exact (of_decide_eq_true hh) hc

theorem root_budget (q : ℕ) (hq : 0 < q) (r : ℕ) (hc : q.Coprime r) :
    ∃ w, (roots q r).card ≤ w ∧ budget q w ∧ (low q w ∨ (q,w) ∈ pool) := by
  induction q using Nat.recOnPrimePow generalizing r with
  | zero => omega
  | one =>
    refine ⟨1, (card_filter_le _ _).trans (by simp), by decide, Or.inr (by decide)⟩
  | prime_pow_mul a p e hp hpa he ih =>
    have hcop := (hp.coprime_iff_not_dvd.mpr hpa).pow_left e
    have hpos : 0 < p^e := pow_pos hp.pos _
    have ha : 0 < a := by
      by_contra! hh
      have : a = 0 := by omega
      subst a
      exact hpa (dvd_zero _)
    obtain ⟨v,hv,hvb,hvl⟩ := prime_power_entry p e r hp he (hc.of_dvd_left (dvd_mul_right _ _))
    obtain ⟨w,hw,hwb,hwl⟩ := ih ha r (hc.of_dvd_left (dvd_mul_left _ _))
    refine ⟨v*w, (roots_mul_bound _ _ _ hpos ha hcop).trans (Nat.mul_le_mul hv hw),
      budget_mul _ _ _ _ hcop hvb hwb, ?_⟩
    rcases hvl with hvl | hf
    · exact Or.inl (low_mul _ _ _ _ hcop hvl hwb)
    rcases hwl with hwl | hg
    · exact Or.inl (by simpa [mul_comm] using low_mul a (p^e) w v hcop.symm hwl hvb)
    exact pool_closure hf hg hcop

theorem pool_exceptions : pool.all (fun g => decide
    (3*g.2^2 ≤ 2*g.1 ∨ (3*g.2^2 ≤ 8*g.1 ∧ g ∈ exceptionPairs))) = true := by
  decide +kernel

theorem classify_roots (q r : ℕ) (hq : 0 < q) (hc : q.Coprime r) :
    3*(roots q r).card^2 ≤ 2*q ∨
      ∃ W, (roots q r).card ≤ W ∧ 3*W^2 ≤ 8*q ∧ (q,W) ∈ exceptionPairs := by
  obtain ⟨w,hw,_,hwl⟩ := root_budget q hq r hc
  have step := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hw 2)
  rcases hwl with hlow | hp
  · exact Or.inl (step.trans (low_weak q w hlow))
  · have htest := (List.all_eq_true.mp pool_exceptions) _ hp
    have hh : 3*w^2 ≤ 2*q ∨ (3*w^2 ≤ 8*q ∧ (q,w) ∈ exceptionPairs) := of_decide_eq_true htest
    exact hh.imp (step.trans) (fun h => ⟨w,hw,h⟩)


set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
-- Each kernel check covers at most sixteen rows and tests both parities of the period count.
private theorem check_1_0 : chunkOK 1 1 0 = true := by decide +kernel

private theorem row_1 (r : ℕ) (hr : r < min 1 (cut 1 1)) : rowOK 1 1 r = true := by
  apply chunk_row 1 1 r hr
  change r < 1 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_1_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_3_0 : chunkOK 3 2 0 = true := by decide +kernel

private theorem row_3 (r : ℕ) (hr : r < min 3 (cut 3 2)) : rowOK 3 2 r = true := by
  apply chunk_row 3 2 r hr
  change r < 2 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_3_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_4_0 : chunkOK 4 2 0 = true := by decide +kernel

private theorem row_4 (r : ℕ) (hr : r < min 4 (cut 4 2)) : rowOK 4 2 r = true := by
  apply chunk_row 4 2 r hr
  change r < 1 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_4_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_5_0 : chunkOK 5 2 0 = true := by decide +kernel

private theorem row_5 (r : ℕ) (hr : r < min 5 (cut 5 2)) : rowOK 5 2 r = true := by
  apply chunk_row 5 2 r hr
  change r < 1 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_5_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_8_0 : chunkOK 8 4 0 = true := by decide +kernel

private theorem row_8 (r : ℕ) (hr : r < min 8 (cut 8 4)) : rowOK 8 4 r = true := by
  apply chunk_row 8 4 r hr
  change r < 8 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_8_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_12_0 : chunkOK 12 4 0 = true := by decide +kernel

private theorem row_12 (r : ℕ) (hr : r < min 12 (cut 12 4)) : rowOK 12 4 r = true := by
  apply chunk_row 12 4 r hr
  change r < 6 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_12_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_15_0 : chunkOK 15 4 0 = true := by decide +kernel

private theorem row_15 (r : ℕ) (hr : r < min 15 (cut 15 4)) : rowOK 15 4 r = true := by
  apply chunk_row 15 4 r hr
  change r < 5 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_15_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_16_0 : chunkOK 16 4 0 = true := by decide +kernel

private theorem row_16 (r : ℕ) (hr : r < min 16 (cut 16 4)) : rowOK 16 4 r = true := by
  apply chunk_row 16 4 r hr
  change r < 4 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_16_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_20_0 : chunkOK 20 4 0 = true := by decide +kernel

private theorem row_20 (r : ℕ) (hr : r < min 20 (cut 20 4)) : rowOK 20 4 r = true := by
  apply chunk_row 20 4 r hr
  change r < 2 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_20_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_21_0 : chunkOK 21 4 0 = true := by decide +kernel

private theorem row_21 (r : ℕ) (hr : r < min 21 (cut 21 4)) : rowOK 21 4 r = true := by
  apply chunk_row 21 4 r hr
  change r < 2 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_21_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_24_0 : chunkOK 24 8 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_24_1 : chunkOK 24 8 1 = true := by decide +kernel

private theorem row_24 (r : ℕ) (hr : r < min 24 (cut 24 8)) : rowOK 24 8 r = true := by
  apply chunk_row 24 8 r hr
  change r < 24 at hr
  generalize he : r/16 = i
  have hi : i < 2 := by omega
  interval_cases i
  · exact check_24_0
  · exact check_24_1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_40_0 : chunkOK 40 8 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_40_1 : chunkOK 40 8 1 = true := by decide +kernel

private theorem row_40 (r : ℕ) (hr : r < min 40 (cut 40 8)) : rowOK 40 8 r = true := by
  apply chunk_row 40 8 r hr
  change r < 28 at hr
  generalize he : r/16 = i
  have hi : i < 2 := by omega
  interval_cases i
  · exact check_40_0
  · exact check_40_1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_48_0 : chunkOK 48 8 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_48_1 : chunkOK 48 8 1 = true := by decide +kernel

private theorem row_48 (r : ℕ) (hr : r < min 48 (cut 48 8)) : rowOK 48 8 r = true := by
  apply chunk_row 48 8 r hr
  change r < 24 at hr
  generalize he : r/16 = i
  have hi : i < 2 := by omega
  interval_cases i
  · exact check_48_0
  · exact check_48_1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_56_0 : chunkOK 56 8 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_56_1 : chunkOK 56 8 1 = true := by decide +kernel

private theorem row_56 (r : ℕ) (hr : r < min 56 (cut 56 8)) : rowOK 56 8 r = true := by
  apply chunk_row 56 8 r hr
  change r < 20 at hr
  generalize he : r/16 = i
  have hi : i < 2 := by omega
  interval_cases i
  · exact check_56_0
  · exact check_56_1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_60_0 : chunkOK 60 8 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_60_1 : chunkOK 60 8 1 = true := by decide +kernel

private theorem row_60 (r : ℕ) (hr : r < min 60 (cut 60 8)) : rowOK 60 8 r = true := by
  apply chunk_row 60 8 r hr
  change r < 18 at hr
  generalize he : r/16 = i
  have hi : i < 2 := by omega
  interval_cases i
  · exact check_60_0
  · exact check_60_1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_72_0 : chunkOK 72 8 0 = true := by decide +kernel

private theorem row_72 (r : ℕ) (hr : r < min 72 (cut 72 8)) : rowOK 72 8 r = true := by
  apply chunk_row 72 8 r hr
  change r < 12 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_72_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_80_0 : chunkOK 80 8 0 = true := by decide +kernel

private theorem row_80 (r : ℕ) (hr : r < min 80 (cut 80 8)) : rowOK 80 8 r = true := by
  apply chunk_row 80 8 r hr
  change r < 8 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_80_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_84_0 : chunkOK 84 8 0 = true := by decide +kernel

private theorem row_84 (r : ℕ) (hr : r < min 84 (cut 84 8)) : rowOK 84 8 r = true := by
  apply chunk_row 84 8 r hr
  change r < 6 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_84_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_88_0 : chunkOK 88 8 0 = true := by decide +kernel

private theorem row_88 (r : ℕ) (hr : r < min 88 (cut 88 8)) : rowOK 88 8 r = true := by
  apply chunk_row 88 8 r hr
  change r < 4 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_88_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_120_0 : chunkOK 120 16 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_120_1 : chunkOK 120 16 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_120_2 : chunkOK 120 16 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_120_3 : chunkOK 120 16 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_120_4 : chunkOK 120 16 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_120_5 : chunkOK 120 16 5 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_120_6 : chunkOK 120 16 6 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_120_7 : chunkOK 120 16 7 = true := by decide +kernel

private theorem row_120 (r : ℕ) (hr : r < min 120 (cut 120 16)) : rowOK 120 16 r = true := by
  apply chunk_row 120 16 r hr
  change r < 120 at hr
  generalize he : r/16 = i
  have hi : i < 8 := by omega
  interval_cases i
  · exact check_120_0
  · exact check_120_1
  · exact check_120_2
  · exact check_120_3
  · exact check_120_4
  · exact check_120_5
  · exact check_120_6
  · exact check_120_7

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_168_0 : chunkOK 168 16 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_168_1 : chunkOK 168 16 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_168_2 : chunkOK 168 16 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_168_3 : chunkOK 168 16 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_168_4 : chunkOK 168 16 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_168_5 : chunkOK 168 16 5 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_168_6 : chunkOK 168 16 6 = true := by decide +kernel

private theorem row_168 (r : ℕ) (hr : r < min 168 (cut 168 16)) : rowOK 168 16 r = true := by
  apply chunk_row 168 16 r hr
  change r < 108 at hr
  generalize he : r/16 = i
  have hi : i < 7 := by omega
  interval_cases i
  · exact check_168_0
  · exact check_168_1
  · exact check_168_2
  · exact check_168_3
  · exact check_168_4
  · exact check_168_5
  · exact check_168_6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_240_0 : chunkOK 240 16 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_240_1 : chunkOK 240 16 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_240_2 : chunkOK 240 16 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_240_3 : chunkOK 240 16 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_240_4 : chunkOK 240 16 4 = true := by decide +kernel

private theorem row_240 (r : ℕ) (hr : r < min 240 (cut 240 16)) : rowOK 240 16 r = true := by
  apply chunk_row 240 16 r hr
  change r < 72 at hr
  generalize he : r/16 = i
  have hi : i < 5 := by omega
  interval_cases i
  · exact check_240_0
  · exact check_240_1
  · exact check_240_2
  · exact check_240_3
  · exact check_240_4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_264_0 : chunkOK 264 16 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_264_1 : chunkOK 264 16 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_264_2 : chunkOK 264 16 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_264_3 : chunkOK 264 16 3 = true := by decide +kernel

private theorem row_264 (r : ℕ) (hr : r < min 264 (cut 264 16)) : rowOK 264 16 r = true := by
  apply chunk_row 264 16 r hr
  change r < 60 at hr
  generalize he : r/16 = i
  have hi : i < 4 := by omega
  interval_cases i
  · exact check_264_0
  · exact check_264_1
  · exact check_264_2
  · exact check_264_3

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_280_0 : chunkOK 280 16 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_280_1 : chunkOK 280 16 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_280_2 : chunkOK 280 16 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_280_3 : chunkOK 280 16 3 = true := by decide +kernel

private theorem row_280 (r : ℕ) (hr : r < min 280 (cut 280 16)) : rowOK 280 16 r = true := by
  apply chunk_row 280 16 r hr
  change r < 52 at hr
  generalize he : r/16 = i
  have hi : i < 4 := by omega
  interval_cases i
  · exact check_280_0
  · exact check_280_1
  · exact check_280_2
  · exact check_280_3

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_312_0 : chunkOK 312 16 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_312_1 : chunkOK 312 16 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_312_2 : chunkOK 312 16 2 = true := by decide +kernel

private theorem row_312 (r : ℕ) (hr : r < min 312 (cut 312 16)) : rowOK 312 16 r = true := by
  apply chunk_row 312 16 r hr
  change r < 36 at hr
  generalize he : r/16 = i
  have hi : i < 3 := by omega
  interval_cases i
  · exact check_312_0
  · exact check_312_1
  · exact check_312_2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_336_0 : chunkOK 336 16 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_336_1 : chunkOK 336 16 1 = true := by decide +kernel

private theorem row_336 (r : ℕ) (hr : r < min 336 (cut 336 16)) : rowOK 336 16 r = true := by
  apply chunk_row 336 16 r hr
  change r < 24 at hr
  generalize he : r/16 = i
  have hi : i < 2 := by omega
  interval_cases i
  · exact check_336_0
  · exact check_336_1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_360_0 : chunkOK 360 16 0 = true := by decide +kernel

private theorem row_360 (r : ℕ) (hr : r < min 360 (cut 360 16)) : rowOK 360 16 r = true := by
  apply chunk_row 360 16 r hr
  change r < 12 at hr
  generalize he : r/16 = i
  rw [show i = 0 by omega]
  exact check_360_0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_0 : chunkOK 840 32 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_1 : chunkOK 840 32 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_2 : chunkOK 840 32 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_3 : chunkOK 840 32 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_4 : chunkOK 840 32 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_5 : chunkOK 840 32 5 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_6 : chunkOK 840 32 6 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_7 : chunkOK 840 32 7 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_8 : chunkOK 840 32 8 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_9 : chunkOK 840 32 9 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_10 : chunkOK 840 32 10 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_11 : chunkOK 840 32 11 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_12 : chunkOK 840 32 12 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_13 : chunkOK 840 32 13 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_14 : chunkOK 840 32 14 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_15 : chunkOK 840 32 15 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_16 : chunkOK 840 32 16 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_17 : chunkOK 840 32 17 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_18 : chunkOK 840 32 18 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_19 : chunkOK 840 32 19 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_20 : chunkOK 840 32 20 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_840_21 : chunkOK 840 32 21 = true := by decide +kernel

private theorem row_840 (r : ℕ) (hr : r < min 840 (cut 840 32)) : rowOK 840 32 r = true := by
  apply chunk_row 840 32 r hr
  change r < 348 at hr
  generalize he : r/16 = i
  have hi : i < 22 := by omega
  interval_cases i
  · exact check_840_0
  · exact check_840_1
  · exact check_840_2
  · exact check_840_3
  · exact check_840_4
  · exact check_840_5
  · exact check_840_6
  · exact check_840_7
  · exact check_840_8
  · exact check_840_9
  · exact check_840_10
  · exact check_840_11
  · exact check_840_12
  · exact check_840_13
  · exact check_840_14
  · exact check_840_15
  · exact check_840_16
  · exact check_840_17
  · exact check_840_18
  · exact check_840_19
  · exact check_840_20
  · exact check_840_21

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_1320_0 : chunkOK 1320 32 0 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_1320_1 : chunkOK 1320 32 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_1320_2 : chunkOK 1320 32 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_1320_3 : chunkOK 1320 32 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_1320_4 : chunkOK 1320 32 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_1320_5 : chunkOK 1320 32 5 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check_1320_6 : chunkOK 1320 32 6 = true := by decide +kernel

private theorem row_1320 (r : ℕ) (hr : r < min 1320 (cut 1320 32)) : rowOK 1320 32 r = true := by
  apply chunk_row 1320 32 r hr
  change r < 108 at hr
  generalize he : r/16 = i
  have hi : i < 7 := by omega
  interval_cases i
  · exact check_1320_0
  · exact check_1320_1
  · exact check_1320_2
  · exact check_1320_3
  · exact check_1320_4
  · exact check_1320_5
  · exact check_1320_6

theorem exception_rows (q W : ℕ) (h : (q,W) ∈ exceptionPairs) :
    ∀ r < min q (cut q W), rowOK q W r = true := by
  simp only [exceptionPairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · cases hh
    exact row_1
  · cases hh
    exact row_3
  · cases hh
    exact row_4
  · cases hh
    exact row_5
  · cases hh
    exact row_8
  · cases hh
    exact row_12
  · cases hh
    exact row_15
  · cases hh
    exact row_16
  · cases hh
    exact row_20
  · cases hh
    exact row_21
  · cases hh
    exact row_24
  · cases hh
    exact row_40
  · cases hh
    exact row_48
  · cases hh
    exact row_56
  · cases hh
    exact row_60
  · cases hh
    exact row_72
  · cases hh
    exact row_80
  · cases hh
    exact row_84
  · cases hh
    exact row_88
  · cases hh
    exact row_120
  · cases hh
    exact row_168
  · cases hh
    exact row_240
  · cases hh
    exact row_264
  · cases hh
    exact row_280
  · cases hh
    exact row_312
  · cases hh
    exact row_336
  · cases hh
    exact row_360
  · cases hh
    exact row_840
  · cases hh
    exact row_1320


theorem checked_classification (q r : ℕ) (hq : 0 < q) (hc : q.Coprime r) :
    3*(roots q r).card^2 ≤ 2*q ∨
      ∃ W, (roots q r).card ≤ W ∧ 3*W^2 ≤ 8*q ∧
        ∀ s < min q (cut q W), rowOK q W s = true := by
  exact (classify_roots q r hq hc).imp id
    (fun ⟨W,hR,hW,hpair⟩ => ⟨W,hR,hW,exception_rows q W hpair⟩)

end OMA.P_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H2


theorem OMA.solution : OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2.H2 := by
  unfold OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2.H2
  try dsimp only
  intro q r b S hq hr hrS hbS hsize hgeom htriple hperiod hprefix
  exact OMA.P_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H2.long_bound
    OMA.P_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H2.checked_classification
    q r b S hq hrS hbS hgeom hperiod
