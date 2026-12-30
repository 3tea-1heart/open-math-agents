import OMAReductions.R_oeis_a327701_R2

-- Step oeis-a327701.R2.H1, hypothesis H1 of the reduction by @bjquinn.
-- Credit: @Smart-turtle
-- Source: https://lefttosolve.com/p/oeis-a327701.R2.H1

/-!
# Positive bounded weights for prime phases

A move from t on input u either exits or goes to t + 1 - delta, where
delta is the number of intervening nonprimes. If the mean of delta is
greater than one away from exits, we use a linear potential on the cycle,
cut at a longest prime gap. A three-step exit near that cut absorbs wraparound.

Put r = omega(2L), with omega counting distinct prime factors. For r >= 9
the drift follows from a parity count of the small delays, a primorial
bound, and the Chebyshev estimate. The same argument covers certain missing
small factors for r = 7 and r = 8.

For the other cases two finite sets of shifts suffice, uniformly in L.
One finds a unit at backwards distance at most 3m. The other consists of
ranks at the ends of long prime gaps and lets us take any backwards step
from 0 through m. Thus three inputs reach a unit and the next input exits.
The lists of shifts and their covering certificates are checked in Lean.
The last section assembles both constructions for every decoder.

This proves the weight inequality. The separate prime-word hypothesis H2
is not used.
-/

namespace Phase327
open Finset OMA.S_oeis_a327701 OMA.R_oeis_a327701_R2

def nrank (z : ℕ) := ((Icc 1 z).filter fun i => ¬ i.Prime).card

def Decode (n L : ℕ) (g : ZMod L → ℕ) : Prop :=
  ∀ x : ℕ, 0 < x → x < n → ¬ x.Prime → g ↑(nrank x) = x

noncomputable def pp (L : ℕ) (g : ZMod L → ℕ) (t : ZMod L) (u : (ZMod L)ˣ) : ℕ :=
  nextPrime (g ((u : ZMod L) - t))

noncomputable def dest (L : ℕ) (g : ZMod L → ℕ) (t : ZMod L) (u : (ZMod L)ˣ) : ZMod L :=
  (u : ZMod L) + 1 - ↑(nrank (pp L g t u))

noncomputable def delta (L : ℕ) (g : ZMod L → ℕ) (t : ZMod L) (u : (ZMod L)ˣ) : ℕ :=
  nrank (pp L g t u) - nrank (g ((u : ZMod L) - t))

def Drift (n L : ℕ) [NeZero L] (g : ZMod L → ℕ) : Prop :=
  ∀ t, (∀ u, pp L g t u < n) →
    Fintype.card (ZMod L)ˣ < ∑ u, delta L g t u

def Escape (n L : ℕ) (g : ZMod L → ℕ) : ℕ → ZMod L → Prop
  | 0, _ => False
  | k + 1, t => ∃ u, n ≤ pp L g t u ∨ Escape n L g k (dest L g t u)

def Good (n L : ℕ) [NeZero L] (g : ZMod L → ℕ) : Prop :=
  ∃ V : ZMod L → ℕ, (∀ t, 1 ≤ V t ∧ V t ≤ (L+1)^4) ∧
    ∀ t : ZMod L, (∑ u : (ZMod L)ˣ,
      if pp L g t u < n then V (dest L g t u) else 0) + 1 ≤
      Fintype.card (ZMod L)ˣ * V t

end Phase327

namespace Phase327
open Finset OMA.S_oeis_a327701 OMA.R_oeis_a327701_R2

lemma count_rank_add (z : ℕ) : z.primeCounting + nrank z = z := by
  have hpos : ((Icc 1 z).filter Nat.Prime) = z.primesLE := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨h, hp⟩ => ⟨h.2, hp⟩, fun ⟨h, hp⟩ => ⟨⟨hp.pos, h⟩, hp⟩⟩
  have h := card_filter_add_card_filter_not (s := Icc 1 z) Nat.Prime
  rw [hpos, Nat.primesLE_card_eq_primeCounting, Nat.card_Icc, Nat.add_sub_cancel] at h
  exact h

lemma count_strict {p q : ℕ} (hlt : p < q) (hq : q.Prime) :
    p.primeCounting < q.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply card_lt_card
  refine ⟨Nat.primesLE_mono hlt.le, ?_⟩
  intro h
  exact hlt.not_ge (Nat.mem_primesLE.mp (h (Nat.mem_primesLE.mpr ⟨le_rfl, hq⟩))).1

/-- Two equal delays for an even modulus give equal parities of the prime indices. -/
lemma count_parity {L p q i : ℕ} (hL : 2 ∣ L) (t : ZMod L) (u v : (ZMod L)ˣ)
    (hu : (nrank p : ZMod L) = (u : ZMod L) - t + i)
    (hv : (nrank q : ZMod L) = (v : ZMod L) - t + i)
    (hp : Odd p) (hq : Odd q) :
    p.primeCounting % 2 = q.primeCounting % 2 := by
  let f := ZMod.castHom hL (ZMod 2)
  have hunit (w : (ZMod L)ˣ) : f ↑w = 1 := by
    have hvv : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact hvv _ (w.isUnit.map f).ne_zero
  have h₁ := congrArg f hu
  have h₂ := congrArg f hv
  simp only [map_natCast, map_add, map_sub, hunit] at h₁ h₂
  have hm := congrArg ZMod.val (h₁.trans h₂.symm)
  rw [ZMod.val_natCast, ZMod.val_natCast] at hm
  have pp' := count_rank_add p
  have qq' := count_rank_add q
  rw [Nat.odd_iff] at hp hq
  omega

/-- In a delay fibre send a unit to the index of its next prime.
The primes 2 and 3 have equal nonprime rank, so we always use 3 for this pair.
For an even modulus divide the index by two, using the fixed parity. -/
lemma count_fibre {n L : ℕ} [NeZero L] {g : ZMod L → ℕ} (hn : 3 < n)
    (gprop : ∀ r : ZMod L, 0 < g r ∧ g r < n ∧ ¬ (g r).Prime ∧ (↑(nrank (g r)) : ZMod L) = r)
    (t : ZMod L) (he : ∀ u, pp L g t u < n)
    (d : ℕ) (hd : d = 1 ∨ d = 2 ∧ 2 ∣ L) (i : ℕ) :
    (univ.filter fun u => delta L g t u = i).card ≤ (n-1).primeCounting / d := by
  let q := fun u : (ZMod L)ˣ => max (pp L g t u) 3
  have basic (u : (ZMod L)ˣ) :
      (q u).Prime ∧ 3 ≤ q u ∧ q u < n ∧
      (nrank (q u) : ZMod L) = (u : ZMod L) - t + delta L g t u := by
    let x := g ((u : ZMod L) - t)
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (x+1)
    have hnxt : pp L g t u ∈ {z : ℕ | z.Prime ∧ x < z} :=
      Nat.sInf_mem ⟨p, hpp, hp⟩
    have hprime := hnxt.1
    have hlt := hnxt.2
    have hq : (q u).Prime ∧ nrank (q u) = nrank (pp L g t u) := by
      dsimp only [q]
      rcases le_or_gt 3 (pp L g t u) with h3 | h3
      · rw [max_eq_left h3]
        exact ⟨hprime, rfl⟩
      · have hp2 := hprime.two_le
        rw [show pp L g t u = 2 by omega]
        decide
    refine ⟨hq.1, le_max_right _ _, max_lt (he u) hn, ?_⟩
    have hsum : nrank (pp L g t u) = nrank x + delta L g t u :=
      (Nat.add_sub_of_le (rank_mono hlt.le)).symm
    rw [hq.2, hsum, Nat.cast_add, (gprop _).2.2.2]
  let j := fun u => (q u).primeCounting / d
  have inj : Set.InjOn j (↑(univ.filter fun u => delta L g t u = i)) := by
    intro u hu v hv huv
    obtain ⟨pu, h3u, _, hru⟩ := basic u
    obtain ⟨pv, h3v, _, hrv⟩ := basic v
    rw [(mem_filter.mp hu).2] at hru
    rw [(mem_filter.mp hv).2] at hrv
    have hcount : (q u).primeCounting = (q v).primeCounting := by
      dsimp only [j] at huv
      rcases hd with h1 | ⟨h2, hL⟩
      · simpa only [h1, Nat.div_one] using huv
      rw [h2] at huv
      have hpar := count_parity hL t u v hru hrv
        (pu.odd_of_ne_two (by omega)) (pv.odd_of_ne_two (by omega))
      omega
    have heq : q u = q v := by
      rcases lt_trichotomy (q u) (q v) with h | h | h
      · exact ((count_strict h pv).ne hcount).elim
      · exact h
      · exact ((count_strict h pu).ne hcount.symm).elim
    rw [heq, hrv] at hru
    exact Units.ext (sub_left_inj.mp (add_right_cancel hru.symm))
  have hmap : Set.MapsTo j (↑(univ.filter fun u => delta L g t u = i))
      (↑(Icc 1 ((n-1).primeCounting / d))) := by
    intro u _
    have h3 := (basic u).2.1
    have hlt := (basic u).2.2.1
    have hlo := Nat.monotone_primeCounting h3
    have hhi := Nat.monotone_primeCounting (show q u ≤ n - 1 by omega)
    rw [show Nat.primeCounting 3 = 2 by decide] at hlo
    apply mem_Icc.mpr
    dsimp only [j]
    rcases hd with h | ⟨h, _⟩ <;> rw [h] <;> omega
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card_of_injOn j hmap inj

lemma count_weight {U : Type} [Fintype U] (a : U → ℕ)
    {b : ℕ} (hb : 3*b < Fintype.card U)
    (hc : ∀ i : ℕ, (univ.filter fun u => a u = i).card ≤ b) :
    Fintype.card U < ∑ u, a u := by
  have hw : ∑ _ : U, (3 : ℕ) ≤
      ∑ u, (a u + (if a u = 0 then 3 else 0) +
        (if a u = 1 then 2 else 0) + (if a u = 2 then 1 else 0)) := by
    apply sum_le_sum
    intro u _
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← sum_filter, ← sum_filter, ← sum_filter] at hw
  simp only [sum_const, card_univ, smul_eq_mul] at hw
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  omega

theorem countDrift {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hn : 2 < n) (hp : ¬ n.Prime)
    (gprop : ∀ r : ZMod L, 0 < g r ∧ g r < n ∧ ¬ (g r).Prime ∧ (↑(nrank (g r)) : ZMod L) = r)
    (h : 3 * (n-1).primeCounting < (2*L).totient) : Drift n L g := by
  -- The rank identity for the decoder already suffices on the no-exit phases.
  have hn3 : 3 < n := by
    have hne : n ≠ 3 := fun e => hp (e.symm ▸ Nat.prime_three)
    omega
  intro t he
  rcases Nat.even_or_odd L with hl | hl
  · apply count_weight _ _ (count_fibre hn3 gprop t he 2 (Or.inr ⟨rfl, even_iff_two_dvd.mp hl⟩))
    rw [Nat.totient_two_mul_of_even hl] at h
    rw [ZMod.card_units_eq_totient]
    omega
  · apply count_weight _ _ (count_fibre hn3 gprop t he 1 (Or.inl rfl))
    rw [Nat.totient_two_mul_of_odd hl] at h
    rwa [ZMod.card_units_eq_totient, Nat.div_one]

end Phase327

namespace Phase327
open Finset OMA.S_oeis_a327701 OMA.R_oeis_a327701_R2

lemma center_next (x : ℕ) : (nextPrime x).Prime ∧ x < nextPrime x := by
  obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (x+1)
  exact Nat.sInf_mem (s := {z : ℕ | z.Prime ∧ x < z}) ⟨p, hp, h⟩

lemma center_next_one : nextPrime 1 = 2 := by
  have hu : nextPrime 1 ≤ 2 :=
    Nat.sInf_le (s := {z : ℕ | z.Prime ∧ 1 < z}) ⟨Nat.prime_two, by decide⟩
  have hl := (center_next 1).2
  omega

lemma center_unit {n L : ℕ} {g : ZMod L → ℕ}
    (hn : 2 < n) (hq : ¬ (n-1).Prime) (hL : L = nrank (n-1)) (hg : Decode n L g)
    {t : ZMod L} (ht : IsUnit t) (k : ℕ) : Escape n L g (k+1) t := by
  rw [Escape]
  refine ⟨ht.unit, Or.inl ?_⟩
  have he := hg (n-1) (by omega) (by omega) hq
  rw [← hL, ZMod.natCast_self] at he
  rw [pp, ht.unit_spec, sub_self, he]
  have hv := (center_next (n-1)).2
  omega

theorem unitExit {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hn : 2 < n) (hq : ¬ (n-1).Prime)
    (hL : L = nrank (n-1)) (hg : Decode n L g) {t : ZMod L}
    (ht : IsUnit t) : Escape n L g 1 t :=
  center_unit hn hq hL hg ht 0

lemma center_two {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hn : 2 < n) (hq : ¬ (n-1).Prime)
    (hL : L = nrank (n-1)) (hg : Decode n L g) {s : ZMod L}
    (hs : IsUnit s ∨ IsUnit (s + 1)) : Escape n L g 2 s := by
  rcases hs with hs | hs
  · exact center_unit hn hq hL hg hs 1
  have h1 := hg 1 (by decide) (by omega) Nat.not_prime_one
  rw [show nrank 1 = 1 by decide, Nat.cast_one] at h1
  rw [Escape]
  refine ⟨hs.unit, Or.inr ?_⟩
  have hp2 : pp L g s hs.unit = 2 := by
    rw [pp, hs.unit_spec, add_sub_cancel_left, h1, center_next_one]
  rw [dest, hp2, show nrank 2 = 1 by decide, Nat.cast_one, add_sub_cancel_right,
    hs.unit_spec]
  exact unitExit hn hq hL hg hs

/-- Choose two units with prescribed even difference, using one congruence
at each prime dividing the modulus. -/
lemma center_units (L D : ℕ) [NeZero L] (hd : 2 ∣ D) :
    ∃ u : (ZMod L)ˣ, IsUnit ((u : ZMod L) - D) := by
  let b : ℕ → ℕ := fun p => if p ∣ 1 + D then 2 else 1
  obtain ⟨v, hv⟩ := Nat.chineseRemainderOfFinset b id L.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  have aux (p : ℕ) (hp : p.Prime) (hpL : p ∣ L) : ¬ p ∣ v ∧ ¬ p ∣ v + D := by
    have hm : v ≡ b p [MOD p] := hv p (Nat.mem_primeFactors.mpr ⟨hp, hpL, NeZero.ne L⟩)
    rw [hm.dvd_iff (dvd_refl p), (hm.add_right D).dvd_iff (dvd_refl p)]
    dsimp only [b]
    split_ifs with h
    · constructor
      · intro h2
        have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
        have hbound := hp.two_le
        have heq : p = 2 := by omega
        subst p
        omega
      · intro h2
        have h1 := Nat.dvd_sub h2 h
        rw [show 2 + D - (1 + D) = 1 by omega] at h1
        exact hp.not_dvd_one h1
    · exact ⟨hp.not_dvd_one, h⟩
  have hva : IsUnit (v : ZMod L) := by
    rw [ZMod.isUnit_iff_coprime]
    by_contra hc
    obtain ⟨p, hp, hpv, hpL⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (aux p hp hpL).1 hpv
  have hvb : IsUnit (↑(v+D) : ZMod L) := by
    rw [ZMod.isUnit_iff_coprime]
    by_contra hc
    obtain ⟨p, hp, hpv, hpL⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (aux p hp hpL).2 hpv
  refine ⟨hvb.unit, ?_⟩
  rwa [hvb.unit_spec, Nat.cast_add, add_sub_cancel_right]

lemma center_place (L Y : ℕ) [NeZero L] (hY : 0 < Y) :
    ∃ u : (ZMod L)ˣ, IsUnit ((u : ZMod L) - Y + 1) ∨
      IsUnit ((u : ZMod L) - Y + 1 + 1) := by
  let D := 2 * ((Y-1)/2)
  obtain ⟨u, hu⟩ := center_units L D (dvd_mul_right 2 _)
  refine ⟨u, ?_⟩
  have hcase : Y = D + 1 ∨ Y = D + 2 := by dsimp only [D]; omega
  rcases hcase with h | h
  · left
    rwa [h, Nat.cast_add, Nat.cast_one, show (u : ZMod L) - (↑D + 1) + 1 = ↑u - ↑D by abel]
  · right
    rwa [h, Nat.cast_add, Nat.cast_ofNat,
      show (u : ZMod L) - (↑D + 2) + 1 + 1 = ↑u - ↑D by
        rw [show (2 : ZMod L) = 1 + 1 by norm_num]
        abel]

/-- All nonprime ranks from the chosen start up to the rank of the
next prime lead to that same prime. -/
lemma center_same {x z : ℕ} (hx : ¬ x.Prime) (hz : ¬ z.Prime)
    (ha : nrank x ≤ nrank z) (hb : nrank z ≤ nrank (nextPrime x)) :
    nextPrime z = nextPrime x := by
  have hxz : x ≤ z := by
    by_contra! h
    exact (rank_lt h hx).not_ge ha
  have hzp : z < nextPrime x := by
    rcases lt_trichotomy z (nextPrime x) with h | h | h
    · exact h
    · exact (hz (h.symm ▸ (center_next x).1)).elim
    · exact ((rank_lt h hz).not_ge hb).elim
  exact le_antisymm
    (Nat.sInf_le (s := {p : ℕ | p.Prime ∧ z < p}) ⟨(center_next x).1, hzp⟩)
    (Nat.sInf_le (s := {p : ℕ | p.Prime ∧ x < p})
      ⟨(center_next z).1, hxz.trans_lt (center_next z).2⟩)

lemma center_window {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hL : L = nrank (n-1))
    (gprop : ∀ r : ZMod L, 0 < g r ∧ g r < n ∧ ¬ (g r).Prime ∧ (↑(nrank (g r)) : ZMod L) = r)
    {r : ZMod L} (hr : nextPrime (g r) < n) (u : (ZMod L)ˣ)
    (t : ZMod L) (j : ℕ)
    (hj : j ≤ nrank (nextPrime (g r)) - nrank (g r))
    (he : (j : ZMod L) = t - ((u : ZMod L) - nrank (nextPrime (g r)))) :
    pp L g t u = nextPrime (g r) := by
  let Y := nrank (nextPrime (g r))
  have hx : 0 < nrank (g r) := rank_pos (gprop r).1
  have hl : nrank (g r) ≤ Y := rank_mono (center_next (g r)).2.le
  have hh : Y ≤ L := hL.symm ▸ rank_mono (show nextPrime (g r) ≤ n-1 by omega)
  change j ≤ Y - nrank (g r) at hj
  have hjy : j ≤ Y := by omega
  obtain ⟨hz, hzn, hnz, heq⟩ := gprop (↑u - t)
  have hm : nrank (g (↑u - t)) ≤ L := by
    exact (rank_mono (show g (↑u - t) ≤ n - 1 by omega)).trans hL.ge
  have hcode : (nrank (g (↑u - t)) : ZMod L) = ↑(Y-j) := by
    rw [heq, Nat.cast_sub hjy, he]
    dsimp only [Y]
    abel
  have hval : nrank (g (↑u - t)) = Y-j :=
    cast_injective (rank_pos hz) hm (by omega) (by omega) hcode
  exact center_same (gprop r).2.2.1 hnz (by omega) (hval.le.trans (Nat.sub_le _ _))

lemma center_distance {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (gprop : ∀ r : ZMod L, 0 < g r ∧ g r < n ∧ ¬ (g r).Prime ∧ (↑(nrank (g r)) : ZMod L) = r)
    (a t : ZMod L) (u : (ZMod L)ˣ) (h : delta L g t u ≤ (t - a).val) :
    (dest L g t u - a).val + delta L g t u ≤ (t - a).val + 1 := by
  have hm : nrank (g ((u : ZMod L) - t)) ≤ nrank (pp L g t u) :=
    rank_mono (center_next _).2.le
  have hd : dest L g t u - a = (↑((t-a).val + 1 - delta L g t u) : ZMod L) := by
    rw [Nat.cast_sub (by omega : delta L g t u ≤ (t-a).val + 1), Nat.cast_add,
      ZMod.natCast_zmod_val, Nat.cast_one, delta, Nat.cast_sub hm, (gprop _).2.2.2, dest]
    abel
  rw [hd, ZMod.val_natCast]
  exact (Nat.add_le_add_right (Nat.mod_le _ _) _).trans
    (Nat.sub_add_cancel (by omega)).le

set_option maxHeartbeats 700000 in
theorem center {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hn : 2 < n) (hq : ¬ (n-1).Prime)
    (hL : L = nrank (n-1)) (hg : Decode n L g)
    (gprop : ∀ r : ZMod L, 0 < g r ∧ g r < n ∧ ¬ (g r).Prime ∧ (↑(nrank (g r)) : ZMod L) = r) :
    ∃ (a : ZMod L) (G : ℕ), (∀ t : ZMod L, (t - a).val < G → Escape n L g 3 t) ∧
      (∀ t u, pp L g t u < n → G ≤ (t - a).val →
        (dest L g t u - a).val + delta L g t u ≤ (t - a).val + 1) := by
  let S := univ.filter fun r : ZMod L => nextPrime (g r) < n
  let w := fun r : ZMod L => nrank (nextPrime (g r)) - nrank (g r)
  have hs : S.Nonempty := by
    refine ⟨↑(nrank 1), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [hg 1 (by decide) (by omega) Nat.not_prime_one, center_next_one]
    exact hn
  obtain ⟨r, hr, hm⟩ := exists_max_image S w hs
  have hrn := (mem_filter.mp hr).2
  let Y := nrank (nextPrime (g r))
  have hy : 0 < Y := rank_pos (center_next (g r)).1.pos
  obtain ⟨u, hu⟩ := center_place L Y hy
  let a : ZMod L := ↑u - Y
  refine ⟨a, w r + 1, ?_, ?_⟩
  · intro t ht
    have he := center_window hL gprop (r := r) hrn u t (t-a).val (Nat.le_of_lt_succ ht)
      (ZMod.natCast_zmod_val _)
    rw [Escape]
    refine ⟨u, Or.inr ?_⟩
    have hd : dest L g t u = a + 1 := by
      rw [dest, he]
      dsimp only [a, Y]
      abel
    rw [hd]
    exact center_two hn hq hL hg (s := a+1) hu
  · intro t v hv hd
    apply center_distance gprop
    have hmem : ↑v - t ∈ S := mem_filter.mpr ⟨mem_univ _, hv⟩
    exact (hm _ hmem).trans (Nat.le_of_succ_le hd)

end Phase327

namespace Phase327
open Finset

/-- A single input saving D from a common cap pays for the current
state's discount d on all outgoing inputs, with one unit left over. -/
private theorem saveOnOneInput {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    {V : ZMod L → ℕ} {C : ℕ} (cap : ∀ t, V t ≤ C)
    {k : ℕ} {t : ZMod L} (exit : Escape n L g (k+1) t)
    (d D : ℕ) (le : D ≤ C) (discount : C ≤ V t + d)
    (pays : Fintype.card (ZMod L)ˣ * d < D)
    (next : ∀ s, Escape n L g k s → V s + D ≤ C) :
    (∑ u : (ZMod L)ˣ, if pp L g t u < n then V (dest L g t u) else 0) + 1 ≤
      Fintype.card (ZMod L)ˣ * V t := by
  let f := fun u => if pp L g t u < n then V (dest L g t u) else 0
  change (∑ u, f u) + 1 ≤ _
  rw [Escape] at exit
  obtain ⟨v, hv⟩ := exit
  have total : (∑ u, f u) + D ≤ Fintype.card (ZMod L)ˣ * C := by
    calc
      _ = ∑ u, (f u + if u = v then D else 0) := by
        rw [sum_add_distrib]
        simp
      _ ≤ ∑ _ : (ZMod L)ˣ, C := by
        apply sum_le_sum
        intro u _
        by_cases e : u = v
        · subst u
          rw [if_pos rfl]
          dsimp only [f]
          split
          · rename_i hp
            exact next _ (hv.resolve_left (not_le.mpr hp))
          · simpa using le
        · rw [if_neg e, add_zero]
          dsimp only [f]
          split
          · exact cap _
          · exact Nat.zero_le _
      _ = _ := by simp
  have cost := Nat.mul_le_mul_left (Fintype.card (ZMod L)ˣ) discount
  rw [Nat.mul_add] at cost
  omega

private theorem capPolynomial {L h : ℕ} (hL : h ≤ L) :
    h * (h * (h * L + L) + L) + L ≤ (L+1)^4 := by
  calc
    _ ≤ L * (L * (L * L + L) + L) + L := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- The four levels pay successive discounts 0, 1, h+1 and h(h+1)+1.
The cap is the next term of the same recurrence. -/
theorem weightsByReach {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (h : ∀ t, Escape n L g 4 t) : Good n L g := by
  classical
  let m := Fintype.card (ZMod L)ˣ
  have hm : 1 ≤ m := Fintype.card_pos
  have hL : m ≤ L := by
    dsimp only [m]
    rw [ZMod.card_units_eq_totient]
    exact Nat.totient_le _
  let A := m + 1
  let B := m * A + 1
  let C := m * B + 1
  have ha : 1 ≤ A := by dsimp only [A]; omega
  have hb : A < B := by
    have := Nat.mul_le_mul_right A hm
    rw [one_mul] at this
    dsimp only [B]
    omega
  have hc : B < C := by
    have := Nat.mul_le_mul_right B hm
    rw [one_mul] at this
    dsimp only [C]
    omega
  have upper : C ≤ (L+1)^4 := by
    refine le_trans ?_ (capPolynomial hL)
    have hpos : 1 ≤ L := NeZero.pos L
    have hA : A ≤ m * L + L := by
      have hh := Nat.mul_le_mul_left m hpos
      rw [mul_one] at hh
      dsimp only [A]
      omega
    dsimp only [C, B]
    gcongr
  let W := fun t => if Escape n L g 1 t then B else
    if Escape n L g 2 t then A else if Escape n L g 3 t then 1 else 0
  let V := fun t => C - W t
  have cap (t) : V t ≤ C := Nat.sub_le _ _
  refine ⟨V, ?_, ?_⟩
  · intro t
    refine ⟨?_, (cap t).trans upper⟩
    have hw : W t ≤ B := by
      dsimp only [W]
      split_ifs <;> omega
    dsimp only [V]
    omega
  intro t
  by_cases h₁ : Escape n L g 1 t
  · refine saveOnOneInput cap h₁ B C le_rfl ?_ ?_ ?_
    · simp only [V, W, if_pos h₁]
      omega
    · exact Nat.lt_succ_self _
    · intro s hs
      simp [Escape] at hs
  by_cases h₂ : Escape n L g 2 t
  · refine saveOnOneInput cap h₂ A B hc.le ?_ ?_ ?_
    · simp only [V, W, if_neg h₁, if_pos h₂]
      omega
    · exact Nat.lt_succ_self _
    · intro s hs
      simp only [V, W, if_pos hs]
      omega
  by_cases h₃ : Escape n L g 3 t
  · refine saveOnOneInput cap h₃ 1 A (by omega) ?_ ?_ ?_
    · simp only [V, W, if_neg h₁, if_neg h₂, if_pos h₃]
      omega
    · rw [mul_one]
      exact Nat.lt_succ_self _
    · intro s hs
      simp only [V, W, if_pos hs]
      split <;> omega
  refine saveOnOneInput cap (h t) 0 1 (by omega) ?_ ?_ ?_
  · simp [V, W, h₁, h₂, h₃]
  · simp
  · intro s hs
    simp only [V, W, if_pos hs]
    split_ifs <;> omega

/-- The distance part pays for a strict drift away from the initial
interval. Inside it, one short path suffices to pay for all inputs. -/
theorem weightsByDrift {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hd : Drift n L g) (a : ZMod L) (G : ℕ)
    (reach : ∀ t : ZMod L, (t - a).val < G → Escape n L g 3 t)
    (step : ∀ t u, pp L g t u < n → G ≤ (t - a).val →
      (dest L g t u - a).val + delta L g t u ≤ (t - a).val + 1) :
    Good n L g := by
  classical
  let m := Fintype.card (ZMod L)ˣ
  have hm : 0 < m := Fintype.card_pos
  have hL : m ≤ L := by
    dsimp only [m]
    rw [ZMod.card_units_eq_totient]
    exact Nat.totient_le _
  let D₁ := m * L
  let D₂ := m * (D₁ + L)
  let B := m * (D₂ + L)
  let C := B + (L - 1)
  have hpos : 0 < L := NeZero.pos L
  have ha : 0 < D₁ := Nat.mul_pos hm hpos
  have hb : D₁ < D₂ := Nat.mul_lt_mul_of_pos_left (by omega) hm
  have hc : D₂ < B := Nat.mul_lt_mul_of_pos_left (by omega) hm
  have upper : C ≤ (L+1)^4 := by
    exact le_trans (Nat.add_le_add_left (Nat.sub_le L 1) B) (capPolynomial hL)
  let W := fun t => if Escape n L g 1 t then D₂ else if Escape n L g 2 t then D₁ else 0
  let V := fun t => B + (t - a).val - W t
  have cap (t) : V t ≤ C := by
    have ht := (t - a).val_lt
    dsimp only [V, C]
    omega
  refine ⟨V, ?_, ?_⟩
  · intro t
    refine ⟨?_, (cap t).trans upper⟩
    have hw : W t ≤ D₂ := by
      dsimp only [W]
      split_ifs <;> omega
    dsimp only [V]
    omega
  intro t
  by_cases h₁ : Escape n L g 1 t
  · refine saveOnOneInput cap h₁ (D₂ + (L-1)) B (by dsimp only [C]; omega) ?_ ?_ ?_
    · simp only [V, W, C, if_pos h₁]
      omega
    · exact Nat.mul_lt_mul_of_pos_left (by omega) hm
    · intro s hs
      simp [Escape] at hs
  by_cases h₂ : Escape n L g 2 t
  · refine saveOnOneInput cap h₂ (D₁ + (L-1)) D₂ (by dsimp only [C]; omega) ?_ ?_ ?_
    · simp only [V, W, C, if_neg h₁, if_pos h₂]
      omega
    · exact Nat.mul_lt_mul_of_pos_left (by omega) hm
    · intro s hs
      have hv := (s - a).val_lt
      simp only [V, W, C, if_pos hs]
      omega
  have wt : V t = B + (t - a).val := by simp [V, W, h₁, h₂]
  by_cases h₃ : (t - a).val < G
  · refine saveOnOneInput cap (reach t h₃) (L-1) D₁ (by dsimp only [C]; omega) ?_ ?_ ?_
    · rw [wt]
      dsimp only [C]
      omega
    · exact Nat.mul_lt_mul_of_pos_left (by omega) hm
    · intro s hs
      have hv := (s - a).val_lt
      simp only [V, W, C, if_pos hs]
      split <;> omega
  have noExit (u) : pp L g t u < n := by
    by_contra! hu
    exact h₁ (by rw [Escape]; exact ⟨u, Or.inl hu⟩)
  have gain := hd t noExit
  have total :
      (∑ u, if pp L g t u < n then V (dest L g t u) else 0) +
      (∑ u, delta L g t u) ≤ Fintype.card (ZMod L)ˣ * (V t + 1) := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _ : (ZMod L)ˣ, (V t + 1) := by
        apply sum_le_sum
        intro u _
        have hs := step t u (noExit u) (le_of_not_gt h₃)
        rw [if_pos (noExit u), wt]
        dsimp only [V]
        omega
      _ = _ := by simp
  rw [Nat.mul_add, mul_one] at total
  omega

end Phase327

namespace Phase327
open Finset


/- The prime factors are inserted in increasing order.  For ranks below
nine the table records exact primorials and the ratios 3P/Q multiplied
by 1658880, the product of p-1 over the first eight primes. -/
def gateMin (r : ℕ) : ℕ :=
  if r < 9 then [2,3,5,7,11,13,17,19,23].getD r 0 else r+2

def gateProd (r : ℕ) : ℕ :=
  if r < 10 then [1,2,6,30,210,2310,30030,510510,9699690,223092870].getD r 0
  else 3 * (2*r+3) * 2^(2*r+3)

def gateRatio (r : ℕ) : ℕ :=
  if r < 9 then
    [4976640,9953280,14929920,18662400,21772800,23950080,
      25945920,27567540,29099070].getD r 0
  else 1658880 * (2*r+1)

theorem gateMin_le {s : Finset ℕ} {q : ℕ}
    (hs : ∀ p ∈ insert q s, Nat.Prime p) (hq : ∀ p ∈ s, p < q) :
    s.card + 2 ≤ q ∧ gateMin s.card ≤ q := by
  have hqp := hs q (mem_insert_self _ _)
  have hsq : s ⊆ Ico 2 q := by
    intro p hp
    exact mem_Ico.mpr ⟨(hs p (mem_insert_of_mem hp)).two_le, hq p hp⟩
  have hcard := card_le_card hsq
  rw [Nat.card_Ico] at hcard
  have h0 := hqp.two_le
  have h1 : s.card + 2 ≤ q := by omega
  refine ⟨h1, ?_⟩
  by_cases hr : s.card < 9
  · have table : ∀ i : Fin 9, ((gateMin i.val - 1).primesLE).card = i.val := by
      decide +kernel
    have hh := table ⟨s.card, hr⟩
    change ((gateMin s.card - 1).primesLE).card = s.card at hh
    by_contra! hlt
    have ht : insert q s ⊆ (gateMin s.card - 1).primesLE := by
      intro p hp
      apply Nat.mem_primesLE.mpr
      refine ⟨?_, hs p hp⟩
      rcases mem_insert.mp hp with rfl | hx
      · omega
      · have := hq p hx
        omega
    have hc := card_le_card ht
    have hn : q ∉ s := fun h => lt_irrefl q (hq q h)
    rw [card_insert_of_notMem hn, hh] at hc
    omega
  · simpa only [gateMin, if_neg hr] using h1

theorem gateStepSmall (r : ℕ) :
    1 ≤ gateMin r ∧ gateRatio r ≤ gateRatio (r+1) ∧
      gateRatio r * gateMin r ≤ gateRatio (r+1) * (gateMin r - 1) ∧
      gateProd (r+1) ≤ gateMin r * gateProd r := by
  by_cases hr : r < 10
  · have table : ∀ i : Fin 10, 1 ≤ gateMin i.val ∧
        gateRatio i.val ≤ gateRatio (i.val+1) ∧
        gateRatio i.val * gateMin i.val ≤ gateRatio (i.val+1) * (gateMin i.val - 1) ∧
        gateProd (i.val+1) ≤ gateMin i.val * gateProd i.val := by
      decide +kernel
    exact table ⟨r, hr⟩
  · have h1 : ¬r+1 < 10 := by omega
    have h9 : ¬r < 9 := by omega
    have h10 : ¬r+1 < 9 := by omega
    simp only [gateMin, gateRatio, gateProd, if_neg hr, if_neg h1, if_neg h9, if_neg h10]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [show r + 2 - 1 = r+1 by omega]
      nlinarith
    · rw [show 2*(r+1)+3 = 2*r+3+2 by omega, pow_add]
      have hi : 3 * (2*r+3+2) * 2^2 ≤ (r+2) * (3*(2*r+3)) := by
        nlinarith
      calc
        _ = (3 * (2*r+3+2) * 2^2) * 2^(2*r+3) := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ hi).trans_eq (by ring)

theorem gateStep (r q : ℕ) (hq : gateMin r ≤ q) :
    gateRatio r * q ≤ gateRatio (r+1) * (q-1) ∧
      gateProd (r+1) ≤ q * gateProd r := by
  obtain ⟨hpos, hmon, hratio, hprod⟩ := gateStepSmall r
  refine ⟨?_, hprod.trans (Nat.mul_le_mul_right _ hq)⟩
  have h := Nat.mul_le_mul_right (q-gateMin r) hmon
  rw [show q-1 = (gateMin r-1)+(q-gateMin r) by omega, Nat.mul_add]
  exact (show gateRatio r * q = gateRatio r * gateMin r +
    gateRatio r * (q-gateMin r) by rw [← Nat.mul_add, Nat.add_sub_of_le hq]).trans_le
      (Nat.add_le_add hratio h)

theorem gateProducts (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (s.card+1).factorial ≤ ∏ p ∈ s, p ∧ gateProd s.card ≤ ∏ p ∈ s, p ∧
    4976640 * (∏ p ∈ s, p) ≤ gateRatio s.card * ∏ p ∈ s, (p-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp [gateProd, gateRatio]
  | insert q s hq ih =>
    have hn : q ∉ s := fun h => lt_irrefl q (hq q h)
    obtain ⟨hf, hp, hw⟩ := ih (fun p h => hs p (mem_insert_of_mem h))
    obtain ⟨hcard, hmin⟩ := gateMin_le hs hq
    obtain ⟨hstep, hpstep⟩ := gateStep _ _ hmin
    rw [card_insert_of_notMem hn, prod_insert hn, prod_insert hn, Nat.factorial_succ]
    refine ⟨Nat.mul_le_mul hcard hf, hpstep.trans (Nat.mul_le_mul_left _ hp), ?_⟩
    calc
      _ = 4976640 * (∏ p ∈ s, p) * q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hw
      _ = gateRatio s.card * q * (∏ p ∈ s, (p-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hstep
      _ = _ := by ring


theorem gateLogFactorial (k : ℕ) (hk : 0 < k) :
    (k : ℝ) * (Real.log k - 1) ≤ Real.log (k.factorial : ℝ) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := Real.log_le_log (by positivity)
    (Real.pow_div_factorial_le_exp (k : ℝ) hk'.le k)
  rw [Real.log_div (by positivity) hf.ne', Real.log_exp, Real.log_pow] at h
  linarith

theorem gateTheta (z D : ℕ) (hD : 0 < D) (hz : 3 * D * 2^D ≤ 2*z) :
    D * z.primeCounting < 2*z := by
  let m := z.primeCounting
  by_contra! hc
  change 2*z ≤ D*m at hc
  have hm : 3 * 2^D < m+1 := by
    have h0 : D * (3 * 2^D) ≤ D*m := by
      rw [show D * (3 * 2^D) = 3*D*2^D by ring]
      exact hz.trans hc
    exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left h0 hD)
  have hf : (m+1).factorial ≤ primorial z := by
    have hp := (gateProducts (Nat.primesLE z)
      (fun _ h => Nat.prime_of_mem_primesLE h)).1
    rw [Nat.primesLE_card_eq_primeCounting] at hp
    rw [primorial_eq_prod_primesLE]
    exact hp
  have ht := Chebyshev.theta_le_log4_mul_x (x := (z : ℝ)) (by positivity)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at ht
  have hub := (gateLogFactorial (m+1) (by omega)).trans
    ((Real.log_le_log (by positivity)
        (show ((m+1).factorial : ℝ) ≤ (primorial z : ℝ) by exact_mod_cast hf)).trans ht)
  have hpow : 3 * (2:ℝ)^D < ((m+1 : ℕ) : ℝ) := by exact_mod_cast hm
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  have hthree : 1 < Real.log 3 := by
    have := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    rwa [Real.log_exp] at this
  have hbig : (D : ℝ) * Real.log 2 < Real.log ((m+1 : ℕ) : ℝ)-1 := by linarith
  have hmul : 2 * (z : ℝ) ≤ (D : ℝ) * ((m+1 : ℕ) : ℝ) := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_left D (Nat.le_succ m))
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [hfour] at hub
  apply (not_lt_of_ge hub)
  calc
    _ = 2 * (z:ℝ) * Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmul htwo.le
    _ = ((m+1 : ℕ) : ℝ) * ((D:ℝ) * Real.log 2) := by ring
    _ < _ := mul_lt_mul_of_pos_left hbig (by positivity)


theorem gateLower (m : ℕ) (hm : 0 < m) :
    gateProd m.primeFactors.card ≤ m ∧
      4976640 * m ≤ gateRatio m.primeFactors.card * m.totient := by
  obtain ⟨_, hp, hw⟩ := gateProducts m.primeFactors
    (fun _ h => Nat.prime_of_mem_primeFactors h)
  refine ⟨hp.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)), ?_⟩
  have hpos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = m * (4976640 * ∏ p ∈ m.primeFactors, p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left m hw
    _ = gateRatio m.primeFactors.card * (m * ∏ p ∈ m.primeFactors, (p-1)) := by ring
    _ = _ := by rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]

theorem gateRankPos {n L : ℕ} (hn : 2 < n) (hL : L = nrank (n-1)) :
    0 < 2*L := by
  apply Nat.mul_pos (by decide)
  rw [hL]
  apply Finset.card_pos.mpr
  exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.not_prime_one⟩⟩

theorem analyticGate {n L : ℕ} (hn : 2 < n) (hL : L = nrank (n-1))
    (hr : 9 ≤ (2*L).primeFactors.card) :
    3 * (n-1).primeCounting < (2*L).totient := by
  have hsum := count_rank_add (n-1)
  rw [← hL] at hsum
  obtain ⟨hp, hw⟩ := gateLower (2*L) (gateRankPos hn hL)
  have hprod : 3 * (2*(2*L).primeFactors.card+3) * 2^(2*(2*L).primeFactors.card+3) ≤ 2*L := by
    refine le_trans ?_ hp
    by_cases h9 : (2*L).primeFactors.card = 9
    · rw [h9]
      decide +kernel
    · rw [gateProd, if_neg (by omega : ¬ (2*L).primeFactors.card < 10)]
  rw [gateRatio, if_neg (not_lt.mpr hr)] at hw
  let D := 2 * (2*L).primeFactors.card + 3
  have htheta := gateTheta (n-1) D (by unfold D; omega)
    (hprod.trans (Nat.mul_le_mul_left 2 (by omega)))
  by_contra! hf
  have hh := hw.trans (Nat.mul_le_mul_left _ hf)
  unfold D at htheta
  nlinarith only [hh, htheta, hsum]


/- Removing one of the small primes substantially improves the bound
for the totient. Apply both product estimates after inserting that prime. -/
theorem gateInsert {m q r : ℕ} (hm : 0 < m) (hq : Nat.Prime q)
    (hnq : ¬q ∣ m) (hr : m.primeFactors.card = r) :
    gateProd (r+1) ≤ q*m ∧
    4976640 * (q*m) ≤ gateRatio (r+1) * ((q-1)*m.totient) := by
  have hn : q ∉ m.primeFactors := fun h => hnq (Nat.dvd_of_mem_primeFactors h)
  have hc : (q*m).primeFactors.card = r+1 := by
    rw [Nat.primeFactors_mul hq.ne_zero hm.ne', hq.primeFactors,
      Finset.singleton_union, card_insert_of_notMem hn, hr]
  have h := gateLower (q*m) (Nat.mul_pos hq.pos hm)
  rw [hc, Nat.totient_mul_of_prime_of_not_dvd hq hnq] at h
  exact h

theorem analyticGate8 {n L : ℕ} (hn : 2 < n) (hL : L = nrank (n-1))
    (hr : (2*L).primeFactors.card = 8)
    (hbad : ¬ 3 ∣ 2*L ∨ ¬ 5 ∣ 2*L ∨ ¬ 7 ∣ 2*L) :
    3 * (n-1).primeCounting < (2*L).totient := by
  have hsum := count_rank_add (n-1)
  rw [← hL] at hsum
  have hpos := gateRankPos hn hL
  have hex : ∃ q : ℕ, (q=3 ∨ q=5 ∨ q=7) ∧ Nat.Prime q ∧ ¬q ∣ 2*L := by
    rcases hbad with h | h | h
    · exact ⟨3, by decide, by decide, h⟩
    · exact ⟨5, by decide, by decide, h⟩
    · exact ⟨7, by decide, by decide, h⟩
  obtain ⟨q, hcases, hq, hmiss⟩ := hex
  obtain ⟨hp, hw⟩ := gateInsert hpos hq hmiss hr
  rw [show gateProd (8+1) = 223092870 by decide +kernel] at hp
  rw [show gateRatio (8+1) = 31518720 by decide +kernel] at hw
  have hx : 3*19*2^19 ≤ 2*(n-1) := by
    have hbound := hp.trans (Nat.mul_le_mul_right _ (show q ≤ 7 by omega))
    omega
  have htheta := gateTheta (n-1) 19 (by decide) hx
  rcases hcases with rfl | rfl | rfl <;> omega

theorem analyticGate7 {n L : ℕ} (hn : 2 < n) (hL : L = nrank (n-1))
    (hr : (2*L).primeFactors.card = 7) (h3 : ¬ 3 ∣ 2*L) :
    3 * (n-1).primeCounting < (2*L).totient := by
  have hsum := count_rank_add (n-1)
  rw [← hL] at hsum
  have hpos := gateRankPos hn hL
  obtain ⟨hp, hw⟩ := gateInsert hpos Nat.prime_three h3 hr
  rw [show gateProd (7+1) = 9699690 by decide +kernel] at hp
  rw [show gateRatio (7+1) = 29099070 by decide +kernel] at hw
  have htheta := gateTheta (n-1) 15 (by decide) (by omega)
  omega

end Phase327

namespace Phase327
open Finset OMA.S_oeis_a327701

/- Only these twelve transitions are used. Each line gives a nonprime,
its rank, its successor prime, and the latter's rank. -/
private def tinyRows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1,1,2,1), (4,2,5,2), (6,3,7,3), (24,15,29,19),
   (25,16,29,19), (26,17,29,19), (32,21,37,25), (14,8,17,10),
   (10,6,11,6), (12,7,13,7), (16,10,17,10), (18,11,19,11)]

private theorem tinyRows_ok :
    ∀ r ∈ tinyRows, 0 < r.1 ∧ ¬ r.1.Prime ∧ nrank r.1 = r.2.1 ∧
      r.1 < r.2.2.1 ∧ r.2.2.1.Prime ∧ nrank r.2.2.1 = r.2.2.2 ∧
      r.2.2.2 ≤ r.2.1 + 4 ∧ ∀ q ∈ Ioo r.1 r.2.2.1, ¬ q.Prime := by
  decide +kernel

private def tinyWalk (L : ℕ) : ℕ → ℕ → Bool
  | 0, z => Nat.gcd z L == 1
  | k+1, z => Nat.gcd z L == 1 || tinyRows.any fun r =>
      (r.1 ≤ 8 || r.1 ≤ L) && (Nat.gcd (z + r.2.1) L == 1) &&
      tinyWalk L k (z + r.2.1 + 1 + L - r.2.2.2)

private def tinyForall (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => f m && tinyForall f m

private theorem tinyForall_ok {f : ℕ → Bool} {m : ℕ} (h : tinyForall f m = true)
    (z : ℕ) (hz : z < m) : f z = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [tinyForall, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with e | lt
    · exact e.symm ▸ h.1
    · exact ih h.2 lt

private theorem tiny_walks :
    tinyForall (fun L => decide (L < 4) || tinyForall (tinyWalk L 3) L) 270 = true := by
  decide +kernel

private theorem tiny_exit {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hn : 2 < n) (hq : ¬ (n-1).Prime) (hL : L = nrank (n-1))
    (hg : Decode n L g) {z k : ℕ} (hz : Nat.gcd z L = 1) :
    Escape n L g (k+1) (z : ZMod L) := by
  have h0 := hg (n-1) (by omega) (by omega) hq
  rw [← hL, ZMod.natCast_self] at h0
  rw [Escape]
  refine ⟨ZMod.unitOfCoprime z hz, Or.inl ?_⟩
  rw [pp, ZMod.coe_unitOfCoprime, sub_self, h0]
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes n
  have hmem : nextPrime (n-1) ∈ {q : ℕ | q.Prime ∧ n-1 < q} :=
    Nat.sInf_mem ⟨p, hp, by omega⟩
  have := hmem.2
  omega

private theorem tiny_prime_eval {d p : ℕ} (lt : d < p) (hp : p.Prime)
    (minimal : ∀ q ∈ Ioo d p, ¬ q.Prime) : nextPrime d = p := by
  have hmem : nextPrime d ∈ {q : ℕ | q.Prime ∧ d < q} :=
    Nat.sInf_mem ⟨p, hp, lt⟩
  have upper : nextPrime d ≤ p :=
    Nat.sInf_le (s := {q : ℕ | q.Prime ∧ d < q}) ⟨hp, lt⟩
  exact le_antisymm upper (le_of_not_gt fun h =>
    minimal _ (mem_Ioo.mpr ⟨hmem.2, h⟩) hmem.1)

private theorem tiny_sound {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hn : 8 < n) (hq : ¬ (n-1).Prime) (hL : L = nrank (n-1))
    (hg : Decode n L g) (h4 : 4 ≤ L) (hln : L < n)
    (k z : ℕ) (hw : tinyWalk L k z = true) :
    Escape n L g (k+1) (z : ZMod L) := by
  induction k generalizing z with
  | zero =>
    rw [tinyWalk, beq_iff_eq] at hw
    exact tiny_exit (by omega) hq hL hg hw
  | succ k ih =>
    rw [tinyWalk, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hw
    rcases hw with hu | ⟨⟨d,x,p,y⟩, hr, hu⟩
    · exact tiny_exit (by omega) hq hL hg hu
    obtain ⟨hd, hnp, hx, hdp, hp, hy, hxy, hmin⟩ := tinyRows_ok _ hr
    dsimp only at hd hnp hx hdp hp hy hxy hmin hu
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
    obtain ⟨⟨hbound, hunit⟩, hwalk⟩ := hu
    let u : (ZMod L)ˣ := ZMod.unitOfCoprime (z+x) hunit
    have eu : (u : ZMod L) = ↑z + ↑x := by
      rw [show u = ZMod.unitOfCoprime (z+x) hunit from rfl, ZMod.coe_unitOfCoprime, Nat.cast_add]
    have eg := hg d hd (by omega) hnp
    rw [hx] at eg
    have ep : pp L g (z : ZMod L) u = p := by
      rw [pp, eu, add_sub_cancel_left, eg, tiny_prime_eval hdp hp hmin]
    have es : dest L g (z : ZMod L) u = ↑(z + x + 1 + L - y) := by
      rw [dest, ep, hy, eu, Nat.cast_sub (by omega), Nat.cast_add,
        ZMod.natCast_self, add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_add]
    rw [Escape]
    refine ⟨u, Or.inr ?_⟩
    rw [es]
    exact ih _ hwalk

/-- All small bases use a common family of at most three transitions,
followed by immediate exit at a unit. -/
theorem tinyReach {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hn : 2 < n) (hp : ¬ n.Prime) (hq : ¬ (n-1).Prime)
    (hL : L = nrank (n-1)) (hg : Decode n L g) (h : n < 270) :
    ∀ t, Escape n L g 4 t := by
  have hn8 : 8 < n := by
    by_contra! h8
    interval_cases n <;> first | exact hp (by decide) | exact hq (by decide)
  have h4 : 4 ≤ L := by
    rw [hL, show 4 = nrank 8 by decide]
    apply card_le_card
    exact filter_subset_filter _ (Icc_subset_Icc_right (by omega))
  have hln : L < n := by
    rw [hL, nrank]
    have hc := card_filter_le (Icc 1 (n-1)) (fun i => ¬ i.Prime)
    rw [Nat.card_Icc] at hc
    omega
  have table := tinyForall_ok tiny_walks L (by omega)
  rw [Bool.or_eq_true, decide_eq_true_eq] at table
  intro t
  have hw := tinyForall_ok (table.resolve_left (not_lt.mpr h4)) t.val t.val_lt
  simpa only [ZMod.natCast_zmod_val] using tiny_sound hn8 hq hL hg h4 hln _ _ hw

end Phase327

namespace Phase327
open Finset

structure MaskState where
  rank : ℕ
  run : ℕ
  bits : ℕ

def maskTrial : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
    67,71,73,79,83,89,97,101,103,107,109,113,127,131,137]

def maskPrime (p : ℕ) : Bool :=
  if p < 19000 then
    decide (2 ≤ p) && maskTrial.all (fun q => decide (p < q*q) || decide (p % q ≠ 0))
  else decide p.Prime

def maskStep (m p : ℕ) (s : MaskState) : MaskState :=
  if maskPrime p then
    ⟨s.rank, 0, if m+2 ≤ s.run then s.bits ||| 2^(s.rank-1) else s.bits⟩
  else ⟨s.rank+1, s.run+1, s.bits⟩

def maskRun (m : ℕ) : ℕ → MaskState
  | 0 => ⟨0,0,0⟩
  | k+1 => maskStep m (k+1) (maskRun m k)

def endpointMask (B m : ℕ) : ℕ :=
  (maskRun m (B-1)).bits


theorem maskPrime_iff (p : ℕ) : maskPrime p = true ↔ p.Prime := by
  have hsmall : ∀ i : Fin 138, i.val.Prime → i.val ∈ maskTrial := by decide +kernel
  have htwo : ∀ q ∈ maskTrial, 2 ≤ q := by decide +kernel
  unfold maskPrime
  by_cases hp : p < 19000
  · simp only [if_pos hp, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true]
    constructor
    · rintro ⟨h2, hd⟩
      by_contra hn
      have hmin := Nat.minFac_prime (n:=p) (by omega)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
      have hlim : p.minFac < 138 := by
        by_contra! hc
        have h := Nat.mul_le_mul hc hc
        rw [sq] at hsq
        omega
      have hm : p.minFac ∈ maskTrial := hsmall ⟨p.minFac,hlim⟩ hmin
      rcases hd p.minFac hm with h | h
      · rw [sq] at hsq
        omega
      · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
    · intro h
      refine ⟨h.two_le, ?_⟩
      intro q hq
      by_cases hlt : p < q*q
      · exact Or.inl hlt
      · right
        intro hdiv
        have hq2 := htwo q hq
        exact (Nat.prime_def_le_sqrt.mp h).2 q hq2
          (Nat.le_sqrt.mpr (by omega)) (Nat.dvd_of_mod_eq_zero hdiv)
  · simp [hp]

theorem maskNrank (n : ℕ) :
    nrank (n+1) = if (n+1).Prime then nrank n else nrank n + 1 := by
  have hi : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hn : n+1 ∉ (Icc 1 n).filter (fun p => ¬ p.Prime) := by
    simp
  unfold nrank
  rw [hi, filter_insert]
  split <;> simp_all

def MaskWitness (n m x : ℕ) : Prop :=
  ∃ p : ℕ, p ≤ n ∧ p.Prime ∧ m+2 < p ∧ nrank p = x+1 ∧
    ∀ i : ℕ, 0 < i → i ≤ m+2 → ¬ (p-i).Prime

theorem maskInvariant (m n : ℕ) :
    (maskRun m n).rank = nrank n ∧
    (maskRun m n).run ≤ n ∧
    (∀ i : ℕ, i < (maskRun m n).run → ¬(n-i).Prime) ∧
    ∀ x : ℕ, (maskRun m n).bits.testBit x = true → MaskWitness n m x := by
  induction n with
  | zero => simp [maskRun, nrank]
  | succ n ih =>
    obtain ⟨hr, hb, hg, hw⟩ := ih
    have hprev (x : ℕ) (hx : (maskRun m n).bits.testBit x = true) :
        MaskWitness (n+1) m x := by
      obtain ⟨p, hp, ht⟩ := hw x hx
      exact ⟨p, hp.trans (Nat.le_succ n), ht⟩
    rw [maskRun, maskStep, maskNrank]
    simp only [maskPrime_iff]
    by_cases hq : (n+1).Prime
    · simp only [if_pos hq]
      refine ⟨hr, Nat.zero_le _, fun i hi => (Nat.not_lt_zero _ hi).elim, ?_⟩
      intro x hx
      by_cases hrun : m+2 ≤ (maskRun m n).run
      · simp only [if_pos hrun, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
          decide_eq_true_eq] at hx
        rcases hx with hh | hh
        · exact hprev x hh
        · have hrpos : 0 < nrank n := by
            apply Finset.card_pos.mpr
            exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.not_prime_one⟩⟩
          refine ⟨n+1, le_rfl, hq, by omega, ?_, ?_⟩
          · rw [maskNrank, if_pos hq]
            omega
          · intro i hi hj
            rw [show n+1-i = n-(i-1) by omega]
            exact hg (i-1) (by omega)
      · apply hprev x
        simpa only [if_neg hrun] using hx
    · simp only [if_neg hq]
      refine ⟨congrArg Nat.succ hr, Nat.succ_le_succ hb, ?_, hprev⟩
      intro i hi
      cases i with
      | zero => simpa using hq
      | succ i =>
        rw [show n+1-(i+1) = n-i by omega]
        exact hg i (Nat.lt_of_succ_lt_succ hi)

theorem endpointSound {B m x : ℕ} (h : (endpointMask B m).testBit x = true) :
    ∃ p : ℕ, p < B ∧ p.Prime ∧ m+2 < p ∧ nrank p = x+1 ∧
      ∀ i : ℕ, 0 < i → i ≤ m+2 → ¬ (p-i).Prime := by
  obtain ⟨p, hp, hp', ht, hw⟩ := (maskInvariant m (B-1)).2.2.2 x h
  exact ⟨p, by omega, hp', ht, hw⟩

/- Equations at intermediate indices keep individual certificate checks small. -/
def maskChunk (m start : ℕ) (initial : MaskState) : ℕ → MaskState
  | 0 => initial
  | k+1 => maskStep m (start+k+1) (maskChunk m start initial k)

theorem maskAppend (m start len : ℕ) :
    maskRun m (start+len) = maskChunk m start (maskRun m start) len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [Nat.add_succ, maskRun, maskChunk, ih]

theorem maskState_eq {s : MaskState} {r g b : ℕ}
    (h : s.rank = r ∧ s.run = g ∧ s.bits = b) : s = ⟨r,g,b⟩ := by
  cases s with
  | mk a c d =>
    change a = r ∧ c = g ∧ d = b at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl


set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem endpointMask270 : endpointMask 270 3 =
    0x84210040040080008021010820080800000810100821001040000 := by
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem endpointMask1062 : endpointMask 1062 5 =
    0x40100020000800080000800000204020080000020000200100040100201000100020000204020402000400000100800000000800000400100004000080204000100000802010040000020002000800008004000000010000040080008000000020000800000800000000000000000 := by
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock6000_3072 : maskRun 7 3072 =
    ⟨2633, 5, 0x40000200000401000000000080040080000020002000000000200100000080100800001004000000000000010080040000200020040000000001008000400000000040000800001000000008000000080000200000000400000100000004000008000008000100010020008000804002008000000000040000100010000002004000010008000020040200002000000000401002001000000010000200000002000000000008000200400000402000000000400201000000004000000000800000004000201000000040000004000401000000000000020000040100020000800000000800000004000080000020000200100040100201000000000000004000400000400000100800000000800000400100004000000004000000000802000000000000002000800008004000000010000040080008000000020000800000000000000000000000⟩ := by
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem endpointMask6000 : endpointMask 6000 7 =
    0x4000000800400100000100010000000100000000800010000000004000004000004002000004000800000010000000800000002000400000100000000200000000008000000080040200000400002004000000100008000200004000100000000002000040000040080008000000800040000001002000800400040200000010001000001000000040000010000801000100000008001000000004000040040000000080040100000000200008010001000080000401008000000000401000200802000402000004000020000080010000800080000400000000020040000200000800000040000008004002001004000002001000200000000080000080004008000000000040020080400400000400100004000000004000800000800080008020008000000008000001000100000000002000040008000004000402000000400040000200000401000000000080040080000020002000000000200100000080100800001004000000000000010080040000200020040000000001008000400000000040000800001000000008000000080000200000000400000100000004000008000008000100010020008000804002008000000000040000100010000002004000010008000020040200002000000000401002001000000010000200000002000000000008000200400000402000000000400201000000004000000000800000004000201000000040000004000401000000000000020000040100020000800000000800000004000080000020000200100040100201000000000000004000400000400000100800000000800000400100004000000004000000000802000000000000002000800008004000000010000040080008000000020000800000000000000000000000 := by
  change (maskRun 7 (3072 + 2927)).bits = _
  rw [maskAppend, rankBlock6000_3072]
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock13000_3072 : maskRun 9 3072 =
    ⟨2633, 5, 0x40000200000001000000000080040000000000002000000000200100000080000800000000000000000000000080040000200020040000000000008000400000000040000800001000000008000000080000200000000400000100000004000008000000000100010000008000004000000000000000040000100010000002000000010008000020000200002000000000001000001000000010000000000002000000000008000200400000002000000000400001000000004000000000800000004000001000000040000000000001000000000000020000000000000000800000000800000000000080000020000200000000100001000000000000000000000000400000000800000000000000000100004000000004000000000000000000000000000000800008000000000000000040080000000000000000800000000000000000000000⟩ := by
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock13000_6144 : maskRun 9 6144 =
    ⟨5343, 1, 0x800000000080000000400004000004000000800400100000100000000000100000000000010000000004000000000004000000004000800000000000000800000002000400000100000000200000000008000000080000200000400002004000000100008000000004000100000000002000040000040080000000000800000000001000000800400000200000010001000001000000040000010000801000000000008001000000004000040040000000080000100000000200008010001000000000000008000000000000000000000000002000004000020000080010000800080000400000000020040000200000800000040000008000002000004000002000000200000000000000080004008000000000040000000400000000000100004000000004000800000800080000020008000000008000001000100000000002000040008000004000002000000400040000200000001000000000080040000000000002000000000200100000080000800000000000000000000000080040000200020040000000000008000400000000040000800001000000008000000080000200000000400000100000004000008000000000100010000008000004000000000000000040000100010000002000000010008000020000200002000000000001000001000000010000000000002000000000008000200400000002000000000400001000000004000000000800000004000001000000040000000000001000000000000020000000000000000800000000800000000000080000020000200000000100001000000000000000000000000400000000800000000000000000100004000000004000000000000000000000000000000800008000000000000000040080000000000000000800000000000000000000000⟩ := by
  change (maskRun 9 (3072 + 3072)) = _
  rw [maskAppend, rankBlock13000_3072]
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock13000_9216 : maskRun 9 9216 =
    ⟨8074, 7, 0x40000080001000008000020040000000000200400000200000001000000002000000008000010000000010004000010000000000400000000000001000010002000004000000080000000000801000000000400040000400000000000000400000800080000800004000000000008000400000100080000000000000200000100080000010002000000100100000040004000000200100200001000000400000002004000020000000001000000200010001000000800000000000000000004000008000400004000200000400010000008000040020000000000000000400000080000080000010001000000010020002000004000000000000080000000000800100000400000020000000004000400000100000000000010000800100008000200000000002000002000000000002000080000020000000000000000000000000080000000000400000000008000000080000000000800000000080000000400004000004000000800400100000100000000000100000000000010000000004000000000004000000004000800000000000000800000002000400000100000000200000000008000000080000200000400002004000000100008000000004000100000000002000040000040080000000000800000000001000000800400000200000010001000001000000040000010000801000000000008001000000004000040040000000080000100000000200008010001000000000000008000000000000000000000000002000004000020000080010000800080000400000000020040000200000800000040000008000002000004000002000000200000000000000080004008000000000040000000400000000000100004000000004000800000800080000020008000000008000001000100000000002000040008000004000002000000400040000200000001000000000080040000000000002000000000200100000080000800000000000000000000000080040000200020040000000000008000400000000040000800001000000008000000080000200000000400000100000004000008000000000100010000008000004000000000000000040000100010000002000000010008000020000200002000000000001000001000000010000000000002000000000008000200400000002000000000400001000000004000000000800000004000001000000040000000000001000000000000020000000000000000800000000800000000000080000020000200000000100001000000000000000000000000400000000800000000000000000100004000000004000000000000000000000000000000800008000000000000000040080000000000000000800000000000000000000000⟩ := by
  change (maskRun 9 (6144 + 3072)) = _
  rw [maskAppend, rankBlock13000_6144]
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock13000_12288 : maskRun 9 12288 =
    ⟨10819, 7, 0x1002000000400000000000200000000020000020000000800000080000000000080000040000000400001000000000000040000400000002004004000000008000100000200080000000200000020000002000000040010000002001002000001000800080000000080100000200000010000008001000000000040002000400000080000001000020000000000010000000100000001000080000000000400000000000004000200000080080000800000008000040000000200000020000002000400400004000040000080000000200001002000000000002004000000000800010020001000000000000200000000100000040000100000010000000004000000000800008000801000080001000002000040040000001001000000000400080008000004008004000000000001000010000400000200000000000000200008000000200000400000010000200020002000040000080001000008000020040000000000200400000200000001000000002000000008000010000000010004000010000000000400000000000001000010002000004000000080000000000801000000000400040000400000000000000400000800080000800004000000000008000400000100080000000000000200000100080000010002000000100100000040004000000200100200001000000400000002004000020000000001000000200010001000000800000000000000000004000008000400004000200000400010000008000040020000000000000000400000080000080000010001000000010020002000004000000000000080000000000800100000400000020000000004000400000100000000000010000800100008000200000000002000002000000000002000080000020000000000000000000000000080000000000400000000008000000080000000000800000000080000000400004000004000000800400100000100000000000100000000000010000000004000000000004000000004000800000000000000800000002000400000100000000200000000008000000080000200000400002004000000100008000000004000100000000002000040000040080000000000800000000001000000800400000200000010001000001000000040000010000801000000000008001000000004000040040000000080000100000000200008010001000000000000008000000000000000000000000002000004000020000080010000800080000400000000020040000200000800000040000008000002000004000002000000200000000000000080004008000000000040000000400000000000100004000000004000800000800080000020008000000008000001000100000000002000040008000004000002000000400040000200000001000000000080040000000000002000000000200100000080000800000000000000000000000080040000200020040000000000008000400000000040000800001000000008000000080000200000000400000100000004000008000000000100010000008000004000000000000000040000100010000002000000010008000020000200002000000000001000001000000010000000000002000000000008000200400000002000000000400001000000004000000000800000004000001000000040000000000001000000000000020000000000000000800000000800000000000080000020000200000000100001000000000000000000000000400000000800000000000000000100004000000004000000000000000000000000000000800008000000000000000040080000000000000000800000000000000000000000⟩ := by
  change (maskRun 9 (9216 + 3072)) = _
  rw [maskAppend, rankBlock13000_9216]
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem endpointMask13000 : endpointMask 13000 9 =
    0x400800000000008000000010020001000000001000004000400000000002000100000008000000080000008000002000000000000010000100010000000008001000000100004000020000000000001002000000400000000000200000000020000020000000800000080000000000080000040000000400001000000000000040000400000002004004000000008000100000200080000000200000020000002000000040010000002001002000001000800080000000080100000200000010000008001000000000040002000400000080000001000020000000000010000000100000001000080000000000400000000000004000200000080080000800000008000040000000200000020000002000400400004000040000080000000200001002000000000002004000000000800010020001000000000000200000000100000040000100000010000000004000000000800008000801000080001000002000040040000001001000000000400080008000004008004000000000001000010000400000200000000000000200008000000200000400000010000200020002000040000080001000008000020040000000000200400000200000001000000002000000008000010000000010004000010000000000400000000000001000010002000004000000080000000000801000000000400040000400000000000000400000800080000800004000000000008000400000100080000000000000200000100080000010002000000100100000040004000000200100200001000000400000002004000020000000001000000200010001000000800000000000000000004000008000400004000200000400010000008000040020000000000000000400000080000080000010001000000010020002000004000000000000080000000000800100000400000020000000004000400000100000000000010000800100008000200000000002000002000000000002000080000020000000000000000000000000080000000000400000000008000000080000000000800000000080000000400004000004000000800400100000100000000000100000000000010000000004000000000004000000004000800000000000000800000002000400000100000000200000000008000000080000200000400002004000000100008000000004000100000000002000040000040080000000000800000000001000000800400000200000010001000001000000040000010000801000000000008001000000004000040040000000080000100000000200008010001000000000000008000000000000000000000000002000004000020000080010000800080000400000000020040000200000800000040000008000002000004000002000000200000000000000080004008000000000040000000400000000000100004000000004000800000800080000020008000000008000001000100000000002000040008000004000002000000400040000200000001000000000080040000000000002000000000200100000080000800000000000000000000000080040000200020040000000000008000400000000040000800001000000008000000080000200000000400000100000004000008000000000100010000008000004000000000000000040000100010000002000000010008000020000200002000000000001000001000000010000000000002000000000008000200400000002000000000400001000000004000000000800000004000001000000040000000000001000000000000020000000000000000800000000800000000000080000020000200000000100001000000000000000000000000400000000800000000000000000100004000000004000000000000000000000000000000800008000000000000000040080000000000000000800000000000000000000000 := by
  change (maskRun 9 (12288 + 711)).bits = _
  rw [maskAppend, rankBlock13000_12288]
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock19000_3072 : maskRun 11 3072 =
    ⟨2633, 5, 0x200000001000000000080000000000000002000000000200100000000000800000000000000000000000080000000200000040000000000008000400000000000000800000000000008000000080000000000000400000100000004000008000000000100000000000000004000000000000000040000100010000000000000010008000000000000002000000000000000001000000010000000000002000000000000000000000000000000000000400001000000004000000000000000004000000000000000000000000001000000000000020000000000000000000000000800000000000080000020000200000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800008000000000000000000000000000000000000800000000000000000000000⟩ := by
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock19000_6144 : maskRun 11 6144 =
    ⟨5343, 1, 0x80000000400004000004000000800000100000100000000000000000000000010000000004000000000004000000004000800000000000000800000000000400000100000000000000000008000000080000200000400000004000000100000000000004000100000000000000040000000080000000000800000000000000000800000000200000010000000001000000040000010000000000000000008001000000004000000040000000080000100000000200000000001000000000000008000000000000000000000000002000004000020000080000000000080000400000000000040000200000000000040000008000002000004000002000000200000000000000080000008000000000040000000000000000000000004000000004000800000800080000000000000000008000000000100000000000000000008000004000002000000000000000200000001000000000080000000000000002000000000200100000000000800000000000000000000000080000000200000040000000000008000400000000000000800000000000008000000080000000000000400000100000004000008000000000100000000000000004000000000000000040000100010000000000000010008000000000000002000000000000000001000000010000000000002000000000000000000000000000000000000400001000000004000000000000000004000000000000000000000000001000000000000020000000000000000000000000800000000000080000020000200000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800008000000000000000000000000000000000000800000000000000000000000⟩ := by
  change (maskRun 11 (3072 + 3072)) = _
  rw [maskAppend, rankBlock19000_3072]
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock19000_9216 : maskRun 11 9216 =
    ⟨8074, 7, 0x1000008000000040000000000000400000200000000000000002000000008000000000000000004000010000000000000000000000001000000002000004000000080000000000001000000000400000000400000000000000400000000080000800004000000000008000000000100080000000000000000000100080000010002000000000000000000004000000200000000001000000400000000004000020000000001000000200010000000000000000000000000000004000008000400004000200000400010000000000040020000000000000000400000080000080000000001000000000020000000000000000000000080000000000800000000400000020000000004000400000100000000000000000800100000000200000000002000002000000000002000080000020000000000000000000000000000000000000400000000008000000000000000000000000000080000000400004000004000000800000100000100000000000000000000000010000000004000000000004000000004000800000000000000800000000000400000100000000000000000008000000080000200000400000004000000100000000000004000100000000000000040000000080000000000800000000000000000800000000200000010000000001000000040000010000000000000000008001000000004000000040000000080000100000000200000000001000000000000008000000000000000000000000002000004000020000080000000000080000400000000000040000200000000000040000008000002000004000002000000200000000000000080000008000000000040000000000000000000000004000000004000800000800080000000000000000008000000000100000000000000000008000004000002000000000000000200000001000000000080000000000000002000000000200100000000000800000000000000000000000080000000200000040000000000008000400000000000000800000000000008000000080000000000000400000100000004000008000000000100000000000000004000000000000000040000100010000000000000010008000000000000002000000000000000001000000010000000000002000000000000000000000000000000000000400001000000004000000000000000004000000000000000000000000001000000000000020000000000000000000000000800000000000080000020000200000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800008000000000000000000000000000000000000800000000000000000000000⟩ := by
  change (maskRun 11 (6144 + 3072)) = _
  rw [maskAppend, rankBlock19000_6144]
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock19000_12288 : maskRun 11 12288 =
    ⟨10819, 7, 0x2000000400000000000200000000020000020000000800000080000000000000000040000000400001000000000000000000400000000000004000000008000100000000080000000200000020000002000000000010000002000000000001000800080000000000000000000000010000008001000000000040000000400000000000001000020000000000010000000100000000000080000000000400000000000004000200000000080000800000000000040000000200000020000002000000000004000040000080000000200000002000000000000004000000000800000020000000000000000200000000000000040000100000010000000004000000000800008000000000000000000000000000040000000001000000000400000000000000008004000000000000000010000000000200000000000000200008000000200000400000010000200000000000000000000001000008000000040000000000000400000200000000000000002000000008000000000000000004000010000000000000000000000001000000002000004000000080000000000001000000000400000000400000000000000400000000080000800004000000000008000000000100080000000000000000000100080000010002000000000000000000004000000200000000001000000400000000004000020000000001000000200010000000000000000000000000000004000008000400004000200000400010000000000040020000000000000000400000080000080000000001000000000020000000000000000000000080000000000800000000400000020000000004000400000100000000000000000800100000000200000000002000002000000000002000080000020000000000000000000000000000000000000400000000008000000000000000000000000000080000000400004000004000000800000100000100000000000000000000000010000000004000000000004000000004000800000000000000800000000000400000100000000000000000008000000080000200000400000004000000100000000000004000100000000000000040000000080000000000800000000000000000800000000200000010000000001000000040000010000000000000000008001000000004000000040000000080000100000000200000000001000000000000008000000000000000000000000002000004000020000080000000000080000400000000000040000200000000000040000008000002000004000002000000200000000000000080000008000000000040000000000000000000000004000000004000800000800080000000000000000008000000000100000000000000000008000004000002000000000000000200000001000000000080000000000000002000000000200100000000000800000000000000000000000080000000200000040000000000008000400000000000000800000000000008000000080000000000000400000100000004000008000000000100000000000000004000000000000000040000100010000000000000010008000000000000002000000000000000001000000010000000000002000000000000000000000000000000000000400001000000004000000000000000004000000000000000000000000001000000000000020000000000000000000000000800000000000080000020000200000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800008000000000000000000000000000000000000800000000000000000000000⟩ := by
  change (maskRun 11 (9216 + 3072)) = _
  rw [maskAppend, rankBlock19000_9216]
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock19000_15360 : maskRun 11 15360 =
    ⟨13566, 1, 0x80000000000000000004000000001000000200000000000000400000000000000400002000200000010000000000000800000000000200000000000200040000000000000000080040008000001000000200000020000000000008004000800002000000000000000000020001000000400020000000010000000020000100000400001000000400000000800000008000200002000000200000002000000000000040000040020000004000000000040000010000000000000000040000800000008000080000200100020000080000000000000008000000001000200100000000100000001000000000000000020000000000000008000000000008000000400000100000010000000000000800000000008000000000000000000000001000004000400000000002000000000008000000000000008000000000000000000010000100000000000000001000000100004000000000000000000002000000400000000000200000000020000020000000800000080000000000000000040000000400001000000000000000000400000000000004000000008000100000000080000000200000020000002000000000010000002000000000001000800080000000000000000000000010000008001000000000040000000400000000000001000020000000000010000000100000000000080000000000400000000000004000200000000080000800000000000040000000200000020000002000000000004000040000080000000200000002000000000000004000000000800000020000000000000000200000000000000040000100000010000000004000000000800008000000000000000000000000000040000000001000000000400000000000000008004000000000000000010000000000200000000000000200008000000200000400000010000200000000000000000000001000008000000040000000000000400000200000000000000002000000008000000000000000004000010000000000000000000000001000000002000004000000080000000000001000000000400000000400000000000000400000000080000800004000000000008000000000100080000000000000000000100080000010002000000000000000000004000000200000000001000000400000000004000020000000001000000200010000000000000000000000000000004000008000400004000200000400010000000000040020000000000000000400000080000080000000001000000000020000000000000000000000080000000000800000000400000020000000004000400000100000000000000000800100000000200000000002000002000000000002000080000020000000000000000000000000000000000000400000000008000000000000000000000000000080000000400004000004000000800000100000100000000000000000000000010000000004000000000004000000004000800000000000000800000000000400000100000000000000000008000000080000200000400000004000000100000000000004000100000000000000040000000080000000000800000000000000000800000000200000010000000001000000040000010000000000000000008001000000004000000040000000080000100000000200000000001000000000000008000000000000000000000000002000004000020000080000000000080000400000000000040000200000000000040000008000002000004000002000000200000000000000080000008000000000040000000000000000000000004000000004000800000800080000000000000000008000000000100000000000000000008000004000002000000000000000200000001000000000080000000000000002000000000200100000000000800000000000000000000000080000000200000040000000000008000400000000000000800000000000008000000080000000000000400000100000004000008000000000100000000000000004000000000000000040000100010000000000000010008000000000000002000000000000000001000000010000000000002000000000000000000000000000000000000400001000000004000000000000000004000000000000000000000000001000000000000020000000000000000000000000800000000000080000020000200000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800008000000000000000000000000000000000000800000000000000000000000⟩ := by
  change (maskRun 11 (12288 + 3072)) = _
  rw [maskAppend, rankBlock19000_12288]
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem rankBlock19000_18432 : maskRun 11 18432 =
    ⟨16322, 5, 0x100000020000004000000008000000008000000080000000000000000040000000000800000000100000004000000800000000000400000000000000008000000000004000080000400000000000200002000000000010000000100000200000200000020000000000000004000000000020000000080000000000004000008000000040000040000000001000004000020000000004000800000000000002000000200040000000020000000000200000000000004000008000000000000400000001000000000800000000040000000000008000002000000000800000100000002000000000000000004002000100000001000100000010000000400000000000020000000040000040000080000000010000000800004000000000000800040000000000000002000000000000400000000000000000000000000020000000000000800400080008000000000000010000000000000000080000000000000000004000000001000000200000000000000400000000000000400002000200000010000000000000800000000000200000000000200040000000000000000080040008000001000000200000020000000000008004000800002000000000000000000020001000000400020000000010000000020000100000400001000000400000000800000008000200002000000200000002000000000000040000040020000004000000000040000010000000000000000040000800000008000080000200100020000080000000000000008000000001000200100000000100000001000000000000000020000000000000008000000000008000000400000100000010000000000000800000000008000000000000000000000001000004000400000000002000000000008000000000000008000000000000000000010000100000000000000001000000100004000000000000000000002000000400000000000200000000020000020000000800000080000000000000000040000000400001000000000000000000400000000000004000000008000100000000080000000200000020000002000000000010000002000000000001000800080000000000000000000000010000008001000000000040000000400000000000001000020000000000010000000100000000000080000000000400000000000004000200000000080000800000000000040000000200000020000002000000000004000040000080000000200000002000000000000004000000000800000020000000000000000200000000000000040000100000010000000004000000000800008000000000000000000000000000040000000001000000000400000000000000008004000000000000000010000000000200000000000000200008000000200000400000010000200000000000000000000001000008000000040000000000000400000200000000000000002000000008000000000000000004000010000000000000000000000001000000002000004000000080000000000001000000000400000000400000000000000400000000080000800004000000000008000000000100080000000000000000000100080000010002000000000000000000004000000200000000001000000400000000004000020000000001000000200010000000000000000000000000000004000008000400004000200000400010000000000040020000000000000000400000080000080000000001000000000020000000000000000000000080000000000800000000400000020000000004000400000100000000000000000800100000000200000000002000002000000000002000080000020000000000000000000000000000000000000400000000008000000000000000000000000000080000000400004000004000000800000100000100000000000000000000000010000000004000000000004000000004000800000000000000800000000000400000100000000000000000008000000080000200000400000004000000100000000000004000100000000000000040000000080000000000800000000000000000800000000200000010000000001000000040000010000000000000000008001000000004000000040000000080000100000000200000000001000000000000008000000000000000000000000002000004000020000080000000000080000400000000000040000200000000000040000008000002000004000002000000200000000000000080000008000000000040000000000000000000000004000000004000800000800080000000000000000008000000000100000000000000000008000004000002000000000000000200000001000000000080000000000000002000000000200100000000000800000000000000000000000080000000200000040000000000008000400000000000000800000000000008000000080000000000000400000100000004000008000000000100000000000000004000000000000000040000100010000000000000010008000000000000002000000000000000001000000010000000000002000000000000000000000000000000000000400001000000004000000000000000004000000000000000000000000001000000000000020000000000000000000000000800000000000080000020000200000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800008000000000000000000000000000000000000800000000000000000000000⟩ := by
  change (maskRun 11 (15360 + 3072)) = _
  rw [maskAppend, rankBlock19000_15360]
  apply maskState_eq
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 30000 in
theorem endpointMask19000 : endpointMask 19000 11 =
    0x8000008000000000100000000040000800000000000800400000000000000000000000020000040000800000010000000000800010000000080000000000100000020000004000000008000000008000000080000000000000000040000000000800000000100000004000000800000000000400000000000000008000000000004000080000400000000000200002000000000010000000100000200000200000020000000000000004000000000020000000080000000000004000008000000040000040000000001000004000020000000004000800000000000002000000200040000000020000000000200000000000004000008000000000000400000001000000000800000000040000000000008000002000000000800000100000002000000000000000004002000100000001000100000010000000400000000000020000000040000040000080000000010000000800004000000000000800040000000000000002000000000000400000000000000000000000000020000000000000800400080008000000000000010000000000000000080000000000000000004000000001000000200000000000000400000000000000400002000200000010000000000000800000000000200000000000200040000000000000000080040008000001000000200000020000000000008004000800002000000000000000000020001000000400020000000010000000020000100000400001000000400000000800000008000200002000000200000002000000000000040000040020000004000000000040000010000000000000000040000800000008000080000200100020000080000000000000008000000001000200100000000100000001000000000000000020000000000000008000000000008000000400000100000010000000000000800000000008000000000000000000000001000004000400000000002000000000008000000000000008000000000000000000010000100000000000000001000000100004000000000000000000002000000400000000000200000000020000020000000800000080000000000000000040000000400001000000000000000000400000000000004000000008000100000000080000000200000020000002000000000010000002000000000001000800080000000000000000000000010000008001000000000040000000400000000000001000020000000000010000000100000000000080000000000400000000000004000200000000080000800000000000040000000200000020000002000000000004000040000080000000200000002000000000000004000000000800000020000000000000000200000000000000040000100000010000000004000000000800008000000000000000000000000000040000000001000000000400000000000000008004000000000000000010000000000200000000000000200008000000200000400000010000200000000000000000000001000008000000040000000000000400000200000000000000002000000008000000000000000004000010000000000000000000000001000000002000004000000080000000000001000000000400000000400000000000000400000000080000800004000000000008000000000100080000000000000000000100080000010002000000000000000000004000000200000000001000000400000000004000020000000001000000200010000000000000000000000000000004000008000400004000200000400010000000000040020000000000000000400000080000080000000001000000000020000000000000000000000080000000000800000000400000020000000004000400000100000000000000000800100000000200000000002000002000000000002000080000020000000000000000000000000000000000000400000000008000000000000000000000000000080000000400004000004000000800000100000100000000000000000000000010000000004000000000004000000004000800000000000000800000000000400000100000000000000000008000000080000200000400000004000000100000000000004000100000000000000040000000080000000000800000000000000000800000000200000010000000001000000040000010000000000000000008001000000004000000040000000080000100000000200000000001000000000000008000000000000000000000000002000004000020000080000000000080000400000000000040000200000000000040000008000002000004000002000000200000000000000080000008000000000040000000000000000000000004000000004000800000800080000000000000000008000000000100000000000000000008000004000002000000000000000200000001000000000080000000000000002000000000200100000000000800000000000000000000000080000000200000040000000000008000400000000000000800000000000008000000080000000000000400000100000004000008000000000100000000000000004000000000000000040000100010000000000000010008000000000000002000000000000000001000000010000000000002000000000000000000000000000000000000400001000000004000000000000000004000000000000000000000000001000000000000020000000000000000000000000800000000000080000020000200000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800008000000000000000000000000000000000000800000000000000000000000 := by
  change (maskRun 11 (18432 + 567)).bits = _
  rw [maskAppend, rankBlock19000_18432]
  decide +kernel

end Phase327

namespace Phase327
open Finset

/- A finite set of shifts is stored by its characteristic bits. A certificate
splits on the small prime divisors of the modulus and the current residue.
At a leaf with at most k unprocessed primes, k+1 shifts suffice if their
pairwise differences have only processed prime divisors. -/

def Hits (L mask : ℕ) : Prop :=
  ∀ t : ZMod L, ∃ x : ℕ, mask.testBit x = true ∧ IsUnit (t + (x : ZMod L))

inductive CoverPlan where
  | pick (code : ℕ)
  | split (p : ℕ) (omitted : CoverPlan) (branches : List CoverPlan)

def unpackShifts : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, code => code % 65536 :: unpackShifts k (code / 65536)

lemma unpackSize (k c : ℕ) : (unpackShifts k c).length = k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => simp only [unpackShifts, List.length_cons, ih]

def shiftFits (mask : ℕ) (rs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  mask.testBit x && rs.all (fun r => (r.2 + x) % r.1 != 0)

def freeList (mask D : ℕ) (rs : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | x :: xs => (shiftFits mask rs x &&
      xs.all (fun y => D % (y-x) == 0)) && freeList mask D rs xs

def checkCover (mask W : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → CoverPlan → Bool
  | 0, _, _, _, _ => false
  | _+1, k, D, rs, .pick c => freeList mask (D^16) rs (unpackShifts (k+1) c)
  | j+1, k, D, rs, .split p no yes =>
      ((decide p.Prime && (D % p != 0)) &&
        ((W % p == 0) || checkCover mask W j k (D*p) rs no)) &&
      (List.range p).all (fun i =>
        checkCover mask W j (k-1) (D*p) ((p,i)::rs) (yes.getD i (.pick 0)))

lemma freeList_sound {mask D t : ℕ} {rs : List (ℕ × ℕ)} {xs : List ℕ} {S : Finset ℕ}
    (hc : freeList mask (D^16) rs xs = true)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ D) (hk : S.card < xs.length) :
    ∃ x ∈ xs, shiftFits mask rs x = true ∧ ∀ p ∈ S, ¬ p ∣ t+x := by
  induction xs generalizing S with
  | nil => simp at hk
  | cons x xs ih =>
    rw [freeList, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hc
    obtain ⟨⟨hx, hall⟩, hc⟩ := hc
    by_cases h : ∀ p ∈ S, ¬ p ∣ t+x
    · exact ⟨x, List.mem_cons_self, hx, h⟩
    simp only [not_forall, not_not] at h
    obtain ⟨p, hpS, hpx⟩ := h
    have hk' : (S.erase p).card < xs.length := by
      rw [card_erase_of_mem hpS]
      rw [List.length_cons] at hk
      have := card_pos.mpr (show S.Nonempty from ⟨_,hpS⟩)
      omega
    obtain ⟨y, hy, hf, hh⟩ := ih hc (fun q hq => hp q (mem_of_mem_erase hq)) hk'
    refine ⟨y, List.mem_cons_of_mem x hy, hf, ?_⟩
    intro q hq hqy
    by_cases eq : q = p
    · subst q
      have hsub := Nat.dvd_sub hqy hpx
      rw [Nat.add_sub_add_left] at hsub
      have hd : y-x ∣ D^16 := Nat.dvd_iff_mod_eq_zero.mpr (eq_of_beq (hall y hy))
      exact (hp p hpS).2 ((hp p hpS).1.dvd_of_dvd_pow (hsub.trans hd))
    · exact hh q (mem_erase.mpr ⟨eq,hq⟩) hqy

lemma checkCover_sound {mask W j k D t : ℕ} {rs : List (ℕ × ℕ)} {tree : CoverPlan}
    {S : Finset ℕ} (hc : checkCover mask W j k D rs tree = true)
    (hp : ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ D)
    (hw : ∀ p : ℕ, p.Prime → p ∣ W → ¬ p ∣ D → p ∈ S)
    (hk : S.card ≤ k) :
    ∃ x, shiftFits mask rs x = true ∧ ∀ p ∈ S, ¬ p ∣ t+x := by
  induction j generalizing tree k D rs S with
  | zero => simp [checkCover] at hc
  | succ j ih =>
    cases tree with
    | pick c =>
      rw [checkCover] at hc
      have hlen : S.card < (unpackShifts (k+1) c).length := by
        rw [unpackSize]
        omega
      obtain ⟨x, _, hfit, hx⟩ := freeList_sound (t := t) hc hp hlen
      exact ⟨x, hfit, hx⟩
    | split q no yes =>
      rw [checkCover, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true,
        List.all_eq_true] at hc
      obtain ⟨⟨⟨hq, hD⟩, hno⟩, hyes⟩ := hc
      have hq' : Nat.Prime q := of_decide_eq_true hq
      have ht : ¬ q ∣ D := by simpa [Nat.dvd_iff_mod_eq_zero] using hD
      have hn : ∀ p ∈ S, p ≠ q → p.Prime ∧ ¬ p ∣ D*q := by
        intro p hps hne
        obtain ⟨pp, hpd⟩ := hp p hps
        exact ⟨pp, fun h => hne ((Nat.prime_dvd_prime_iff_eq pp hq').mp
          ((pp.dvd_mul.mp h).resolve_left hpd))⟩
      have hw' : ∀ p : ℕ, p.Prime → p ∣ W → ¬ p ∣ D*q → p ∈ S.erase q := by
        intro p pp hpw hpd
        refine mem_erase.mpr ⟨?_, hw p pp hpw (fun h => hpd (dvd_mul_of_dvd_left h q))⟩
        intro e
        subst p
        exact hpd (dvd_mul_left q D)
      by_cases hqs : q ∈ S
      · have hlt := Nat.mod_lt t hq'.pos
        specialize hyes (t % q) (List.mem_range.mpr hlt)
        have hsize : (S.erase q).card ≤ k-1 := by rw [card_erase_of_mem hqs]; omega
        obtain ⟨x, hx, hx'⟩ := ih hyes
          (fun p h => hn p (mem_erase.mp h).2 (mem_erase.mp h).1) hw' hsize
        simp only [shiftFits, List.all_cons, Bool.and_eq_true] at hx
        refine ⟨x, by rw [shiftFits, Bool.and_eq_true]; exact ⟨hx.1, hx.2.2⟩, ?_⟩
        intro p hps
        by_cases he : p = q
        · subst p
          simpa [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod] using hx.2.1
        · exact hx' p (mem_erase.mpr ⟨he,hps⟩)
      · have hfail : ¬ (W % q == 0) = true := fun h =>
          hqs (hw q hq' (Nat.dvd_iff_mod_eq_zero.mpr (eq_of_beq h)) ht)
        exact ih (hno.resolve_left hfail)
          (fun p h => hn p h (fun e => hqs (e ▸ h)))
          (fun p pp h w => mem_of_mem_erase (hw' p pp h w)) hk

theorem certifiedHits {L mask W k : ℕ} [NeZero L] (j : ℕ) (tree : CoverPlan)
    (hw : W ∣ 2*L) (hk : (2*L).primeFactors.card ≤ k)
    (hc : checkCover mask W j k 1 [] tree = true) : Hits L mask := by
  intro t
  have hp : ∀ p ∈ (2*L).primeFactors, Nat.Prime p ∧ ¬ p ∣ 1 :=
    fun p h => ⟨Nat.prime_of_mem_primeFactors h, (Nat.prime_of_mem_primeFactors h).not_dvd_one⟩
  have hn : 2*L ≠ 0 := mul_ne_zero (by decide) (NeZero.ne L)
  obtain ⟨x, hx, h⟩ := checkCover_sound (t := t.val) hc hp
    (fun p pp hw' _ => Nat.mem_primeFactors.mpr ⟨pp,hw'.trans hw,hn⟩) hk
  have hcp : (t.val + x).Coprime L := Nat.coprime_of_dvd (fun p pp hp' hpl =>
    h p (Nat.mem_primeFactors.mpr ⟨pp, dvd_mul_of_dvd_right hpl 2, hn⟩) hp')
  refine ⟨x, by simpa [shiftFits] using hx, ?_⟩
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using
    (ZMod.isUnit_iff_coprime (t.val+x) L).mpr hcp

end Phase327

namespace Phase327

/- For each row, the first certificate supplies a unit somewhere from t - 3m
through t. The second supplies a usable prime gap for each backwards step.
The columns are the bound on r, the step size m, the prime cutoff and a
known divisor of 2L. The first row includes every smaller value of r.
   4   3     270    2
   5   5    1062    2
   6   7    6000    2
   7   9   13000    6
   8  11   19000  210
At each split the optional branch is followed by the children for residues
0 through p - 1 in order. The shifts at a leaf use low-order digits first,
in base 65536. -/

def interval4Plan : CoverPlan :=
  .split 2 (.pick 0) [.split 3 (.pick 1970346312007681) [.pick 30065098753, .pick 30064967681, .pick 38655033347], .split 3 (.pick 1688867040264192) [.pick 34360000514, .pick 25770065920, .pick 25769934848]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem interval4Check : checkCover (2 ^ 10 - 1) 2 3 4 1 [] interval4Plan = true := by
  decide +kernel

theorem interval4Hits {L : ℕ} [NeZero L] (hw : 2 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 4) : Hits L (2 ^ 10 - 1) :=
  certifiedHits 3 interval4Plan hw hk interval4Check

def terminal4Plan : CoverPlan :=
  .split 2 (.pick 0) [
    .split 3 (.pick 33495930255114287) [.pick 408024973353, .pick 906248781971, .pick 408024973353],
    .split 3 (.split 5 (.pick 52354912606224408) [.pick 154620395538, .pick 798872567844, .pick 240520527896, .pick 154620395538, .pick 532580139032]) [
      .split 5 (.split 7 (.pick 884776108088) [.pick 8126528, .pick 4194360, .pick 4194360, .pick 4194360, .pick 4194360, .pick 4194360, .pick 12845112]) [.pick 4194360, .pick 13500472, .pick 4194360, .pick 4194360, .pick 8126528],
      .pick 154620395538,
      .pick 154620395538]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem terminal4Check : checkCover 0x84210040040080008021010820080800000810100821001040000 2 5 4 1 [] terminal4Plan = true := by
  decide +kernel

theorem terminal4Hits {L : ℕ} [NeZero L] (hw : 2 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 4) : Hits L 0x84210040040080008021010820080800000810100821001040000 :=
  certifiedHits 5 terminal4Plan hw hk terminal4Check

def interval5Plan : CoverPlan :=
  .split 2 (.pick 0) [
    .split 3 (.pick 166022667009697972225) [.pick 3659204762337281, .pick 2533304855363585, .pick 3096263398850563],
    .split 3 (.pick 147575641456716677120) [.pick 2814784127107074, .pick 3377725490593792, .pick 2251825583620096]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem interval5Check : checkCover (2 ^ 16 - 1) 2 3 5 1 [] interval5Plan = true := by
  decide +kernel

theorem interval5Hits {L : ℕ} [NeZero L] (hw : 2 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 5) : Hits L (2 ^ 16 - 1) :=
  certifiedHits 3 interval5Plan hw hk interval5Check

def terminal5Plan : CoverPlan :=
  .split 2 (.pick 0) [
    .split 3 (.split 5 (.split 7 (.pick 14812848926733976666275) [.pick 74028404212432967, .pick 74028404212432967, .pick 74028404212432967, .pick 173671748571824241, .pick 74028404212432967, .pick 74028404212432967, .pick 144961103376875615]) [.pick 113435459302129811, .pick 113435459302129811, .pick 204071922248778293, .pick 236160954350371079, .pick 113435459302129811]) [.pick 204072008148123941, .split 5 (.pick 113435459302129811) [.pick 1043687735443, .pick 1043687735443, .pick 2564132503829, .pick 1730887745699, .pick 1043687735443], .pick 204072008148123941],
    .split 3 (.split 5 (.split 7 (.pick 9666221686153038790886) [.pick 147494837726609582, .pick 245447992193188208, .pick 147494837726609582, .pick 147494837726609582, .pick 147494837726609582, .pick 147494837726609582, .pick 147494837726609582]) [
        .split 7 (.pick 161568887224533166) [.pick 2912008667310, .pick 2869062271294, .pick 2465332068526, .pick 2465332068526, .pick 2250592616622, .pick 2465332068526, .pick 2465332068526],
        .pick 123850802254184816,
        .pick 245448069504958850,
        .split 7 (.pick 147494837726609582) [.pick 1949930225838, .pick 2869062271294, .pick 1949930225838, .pick 1949930225838, .pick 1949930225838, .pick 1949930225838, .pick 1949930225838],
        .split 7 (.pick 147494837726609582) [.pick 1949930225838, .pick 2869062271294, .pick 1949930225838, .pick 1949930225838, .pick 1949930225838, .pick 1949930225838, .pick 1949930225838]]) [
      .pick 123850802254184816,
      .split 5 (.split 7 (.split 11 (.pick 190841442979938478) [
            .pick 1408762118318,
            .pick 1408762118318,
            .pick 2912030294334,
            .pick 1408762118318,
            .pick 1408762118318,
            .pick 1408762118318,
            .pick 1408762118318,
            .pick 1408762118318,
            .pick 1408762118318,
            .pick 1408762118318,
            .pick 1408762118318]) [
          .pick 2912008667310,
          .split 11 (.pick 3788198772932) [.pick 37617860, .pick 37617860, .pick 37617982, .pick 37617860, .pick 37617860, .pick 37617860, .pick 37617860, .pick 37617860, .pick 37617860, .pick 42467646, .pick 37617860],
          .pick 2465332068526,
          .pick 2465332068526,
          .pick 2465340981422,
          .pick 2465332068526,
          .pick 2465332068526]) [
        .pick 2465332068526,
        .split 7 (.pick 2912009322814) [.pick 21496126, .pick 57802948, .pick 57802948, .pick 57802948, .pick 57802948, .pick 57802948, .pick 57802948],
        .pick 2465347273158,
        .pick 2465332068526,
        .pick 2465332068526],
      .pick 123850802254184816]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem terminal5Check : checkCover 0x40100020000800080000800000204020080000020000200100040100201000100020000204020402000400000100800000000800000400100004000080204000100000802010040000020002000800008004000000010000040080008000000020000800000800000000000000000 2 6 5 1 [] terminal5Plan = true := by
  decide +kernel

theorem terminal5Hits {L : ℕ} [NeZero L] (hw : 2 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 5) : Hits L 0x40100020000800080000800000204020080000020000200100040100201000100020000204020402000400000100800000000800000400100004000080204000100000802010040000020002000800008004000000010000040080008000000020000800000800000000000000000 :=
  certifiedHits 6 terminal5Plan hw hk terminal5Check

def interval6Plan : CoverPlan :=
  .split 2 (.pick 0) [
    .split 3 (.split 5 (.pick 13298350038427930619740161) [.pick 202916718115660431361, .pick 202916155157117075457, .pick 202916718115660562433, .pick 202916718107070496769, .pick 239810206263079665667]) [
      .split 5 (.pick 239810769213033086977) [.pick 3659221942337537, .pick 3096254808915969, .pick 3096254808915969, .pick 3659221942206465, .pick 4785130439114757],
      .split 5 (.pick 239810206263079534593) [.pick 2533304855363585, .pick 3659204762206209, .pick 5348063212666881, .pick 3659213352140801, .pick 3659213352402947],
      .split 5 (.pick 276704257369042124803) [.pick 5911021756153859, .pick 4222171895627779, .pick 4222171895889925, .pick 3096263398850563, .pick 4222163305693187]],
    .split 3 (.split 5 (.pick 12089405771787748463738880) [.pick 221363180710098370562, .pick 184469692562679136256, .pick 184469129604135780352, .pick 184469692562679267328, .pick 184469692554089201664]) [
      .split 5 (.pick 258257231816060829698) [.pick 3940684033949698, .pick 5629542484410370, .pick 3940692623884290, .pick 3940692624146436, .pick 2814784127107074],
      .split 5 (.pick 221363743660051791872) [.pick 4503651167371268, .pick 3377742670594048, .pick 2814775537172480, .pick 2814775537172480, .pick 3377742670462976],
      .split 5 (.pick 221363180710098239488) [.pick 3377734080659458, .pick 2251825583620096, .pick 3377725490462720, .pick 5066583940923392, .pick 3377734080397312]]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem interval6Check : checkCover (2 ^ 22 - 1) 2 4 6 1 [] interval6Plan = true := by
  decide +kernel

theorem interval6Hits {L : ℕ} [NeZero L] (hw : 2 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 6) : Hits L (2 ^ 22 - 1) :=
  certifiedHits 4 interval6Plan hw hk interval6Check

def terminal6Plan : CoverPlan :=
  .split 2 (.pick 0) [
    .split 3 (.split 5 (.split 7 (.split 11 (.pick 1333458553069350522502709343) [
            .pick 43589966714204566126687,
            .pick 24811181249925611585631,
            .pick 24811181249925611585631,
            .pick 43589966714204566126687,
            .pick 53219235241233140482161,
            .pick 43589966714204566126687,
            .pick 43589966714204566126687,
            .pick 43589966714204566126687,
            .pick 9500208025964634374239,
            .pick 43589966714204566126687,
            .pick 43589966714204566126687]) [
          .pick 20346903674405012308063,
          .pick 20346903674405012308063,
          .pick 20346903674405012308063,
          .pick 80484076929912229527715,
          .pick 20346903674405012308063,
          .pick 20346903674405012308063,
          .pick 20346903674405012308063]) [
        .split 7 (.pick 80484076929912229527715) [.pick 226025535890981027, .pick 1223585240046043283, .pick 1223585240046043283, .pick 1223589191512948883, .pick 1223585240046043283, .pick 1223585240046043283, .pick 1223585240046043283],
        .pick 26582145807035209417889,
        .pick 26582145807035209417889,
        .pick 85575508341261690932063,
        .split 7 (.pick 20346903674405012308063) [.pick 665126499551084639, .pick 665126499551084639, .pick 665126499551084639, .pick 1223583900113240211, .pick 665126499551084639, .pick 665126499551084639, .pick 144961103376875615]]) [
      .split 5 (.pick 85575508341261690932063) [.pick 236160954350371079, .pick 1096361248027118695, .pick 1027116213198718273, .pick 236160954350371079, .pick 236160954350371079],
      .split 5 (.pick 26582145807035209417889) [.pick 428129628715025665, .pick 378589345606599361, .pick 378589345606599361, .pick 378589345606599361, .pick 919023225046893249],
      .split 5 (.split 7 (.pick 20346903674405012308063) [.pick 665126499551084639, .pick 665126499551084639, .pick 665126499551084639, .pick 1223583900113240211, .pick 665126499551084639, .pick 665126499551084639, .pick 144961103376875615]) [.pick 236160954350371079, .pick 808125829504894449, .pick 808125829504894449, .pick 236160954350371079, .pick 236160954350371079]],
    .split 3 (.split 5 (.split 7 (.pick 6131743183616490154240246632) [
          .pick 18705145985579211948206,
          .pick 93562975824226222605160,
          .pick 18705145985579211948206,
          .pick 18705145985579211948206,
          .pick 18705145985579211948206,
          .pick 18705145985579211948206,
          .pick 18705145985579211948206]) [.pick 69250100145802129311830, .pick 50360267167586614642170, .pick 50360267167586614642170, .pick 50360267167586614642170, .pick 50360267167586614642170]) [
      .split 5 (.pick 69250100145802129311830) [.pick 321448168660402598, .pick 245448069504958850, .pick 245448069504958850, .pick 357477816101110530, .pick 321448168660402598],
      .pick 78805677962223483228120,
      .pick 78805677962223483228120]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem terminal6Check : checkCover 0x4000000800400100000100010000000100000000800010000000004000004000004002000004000800000010000000800000002000400000100000000200000000008000000080040200000400002004000000100008000200004000100000000002000040000040080008000000800040000001002000800400040200000010001000001000000040000010000801000100000008001000000004000040040000000080040100000000200008010001000080000401008000000000401000200802000402000004000020000080010000800080000400000000020040000200000800000040000008004002001004000002001000200000000080000080004008000000000040020080400400000400100004000000004000800000800080008020008000000008000001000100000000002000040008000004000402000000400040000200000401000000000080040080000020002000000000200100000080100800001004000000000000010080040000200020040000000001008000400000000040000800001000000008000000080000200000000400000100000004000008000008000100010020008000804002008000000000040000100010000002004000010008000020040200002000000000401002001000000010000200000002000000000008000200400000402000000000400201000000004000000000800000004000201000000040000004000401000000000000020000040100020000800000000800000004000080000020000200100040100201000000000000004000400000400000100800000000800000400100004000000004000000000802000000000000002000800008004000000010000040080008000000020000800000000000000000000000 2 6 6 1 [] terminal6Plan = true := by
  decide +kernel

theorem terminal6Hits {L : ℕ} [NeZero L] (hw : 2 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 6) : Hits L 0x4000000800400100000100010000000100000000800010000000004000004000004002000004000800000010000000800000002000400000100000000200000000008000000080040200000400002004000000100008000200004000100000000002000040000040080008000000800040000001002000800400040200000010001000001000000040000010000801000100000008001000000004000040040000000080040100000000200008010001000080000401008000000000401000200802000402000004000020000080010000800080000400000000020040000200000800000040000008004002001004000002001000200000000080000080004008000000000040020080400400000400100004000000004000800000800080008020008000000008000001000100000000002000040008000004000402000000400040000200000401000000000080040080000020002000000000200100000080100800001004000000000000010080040000200020040000000001008000400000000040000800001000000008000000080000200000000400000100000004000008000008000100010020008000804002008000000000040000100010000002004000010008000020040200002000000000401002001000000010000200000002000000000008000200400000402000000000400201000000004000000000800000004000201000000040000004000401000000000000020000040100020000800000000800000004000080000020000200100040100201000000000000004000400000400000100800000000800000400100004000000004000000000802000000000000002000800008004000000010000040080008000000020000800000000000000000000000 :=
  certifiedHits 6 terminal6Plan hw hk terminal6Check

def interval7Plan : CoverPlan :=
  .split 2 (.pick 0) [
    .split 3 (.pick 0) [
      .split 5 (.pick 20551978744217909003091969) [
        .pick 313598308475004715009,
        .pick 239810769213033086977,
        .pick 313597745507871293441,
        .split 7 (.pick 350491796622423687169) [.pick 3659221942206465, .pick 5348071802470401, .pick 7036930253062145, .pick 5348080392404993, .pick 3659221942206465, .pick 3659221942206465, .pick 5348080392798213],
        .pick 424279898825758801925],
      .split 5 (.pick 22969830382884217398951937) [
        .pick 239810206263079534593,
        .split 7 (.pick 276704820310405480449) [.pick 4222180485431297, .pick 4222154715627521, .pick 3659204762206209, .pick 3659204762206209, .pick 4222180485693441, .pick 3659204762206209, .pick 5911030345957379],
        .pick 461173949905951457281,
        .pick 350491796613833621505,
        .pick 276704820318995677187],
      .split 5 (.pick 25387718916164581710954499) [
        .pick 498068001011914047491,
        .pick 387385847719796211715,
        .pick 313598871424958267397,
        .pick 276704257369042124803,
        .split 7 (.pick 313598871416368070659) [.pick 4222163305693187, .pick 4222163305693187, .pick 4785139029180419, .pick 4222163305693187, .pick 6473988889444357, .pick 4785139028918275, .pick 4785113259114499]]],
    .split 3 (.pick 0) [
      .split 5 (.pick 24178774649524399554953218) [
        .split 7 (.pick 295151845863386775554) [.pick 4503633987371010, .pick 3940684033949698, .pick 3940684033949698, .pick 4503659757436930, .pick 3940684033949698, .pick 6192509617700868, .pick 4503659757174786],
        .pick 479620975458932752386,
        .pick 368938822166814916610,
        .pick 295151845871976972292,
        .pick 258257231816060829698],
      .split 5 (.pick 19343034477577726847090688) [
        .pick 405832873272777506820,
        .pick 295151282922023419904,
        .pick 221363743660051791872,
        .pick 295150719954889998336,
        .split 7 (.pick 332044771069442392064) [.pick 5066601121054724, .pick 3377742670462976, .pick 5066592530726912, .pick 6755450981318656, .pick 5066601120661504, .pick 3377742670462976, .pick 3377742670462976]],
      .split 5 (.pick 21760886116244035242950656) [
        .pick 258257794766014382082,
        .pick 221363180710098239488,
        .split 7 (.pick 258257794757424185344) [.pick 5629551074213890, .pick 3940701213687808, .pick 3940675443884032, .pick 3377725490462720, .pick 3377725490462720, .pick 3940701213949952, .pick 3377725490462720],
        .pick 442726924352970162176,
        .pick 332044771060852326400]]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem interval7Check : checkCover (2 ^ 28 - 1) 6 5 7 1 [] interval7Plan = true := by
  decide +kernel

theorem interval7Hits {L : ℕ} [NeZero L] (hw : 6 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 7) : Hits L (2 ^ 28 - 1) :=
  certifiedHits 5 interval7Plan hw hk interval7Check

def terminal7Plan : CoverPlan :=
  .split 2 (.pick 0) [
    .split 3 (.pick 0) [
      .split 5 (.split 7 (.split 11 (.pick 12129336831051433760568058257) [
            .pick 20346962784871676051551,
            .pick 204669607768114145198175,
            .pick 204669607768114145198175,
            .pick 20346962784871676051551,
            .pick 20346994874255988162823,
            .pick 20346962784871676051551,
            .pick 20346962784871676051551,
            .pick 20346962784871676051551,
            .pick 204669607768114145198175,
            .pick 20346962784871676051551,
            .pick 20346962784871676051551]) [
          .pick 134349682598075933333619,
          .pick 185078936440104441029567,
          .pick 134349682598075933333619,
          .pick 185078936440104441029567,
          .pick 185078936440104441029567,
          .pick 134349682598075933333619,
          .pick 185078936440104441029567]) [
        .split 7 (.pick 134349682598075933333619) [.pick 1228089552763551907, .pick 1228089552763551907, .pick 1228089552763551907, .pick 1228089552763551907, .pick 1228089552763551907, .pick 2438427872324419847, .pick 1228089552763551907],
        .split 7 (.split 11 (.pick 20346962784871676051551) [
            .pick 204071570040619103,
            .pick 665130107349958751,
            .pick 310470013180379231,
            .pick 204071570040619103,
            .pick 226026618224050339,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103]) [.pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071, .pick 1228089552763551907, .pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071],
        .split 7 (.split 11 (.pick 204669607768114145198175) [
            .pick 2982241959697121375,
            .pick 2982241959697121375,
            .pick 893691963160985695,
            .pick 2982241959697121375,
            .pick 2982252267933204995,
            .pick 2982241959697121375,
            .pick 2982241959697121375,
            .pick 2982241959697121375,
            .pick 2982241959697121375,
            .pick 893691963160985695,
            .pick 2982241959697121375]) [.pick 1579376018757845743, .pick 1579376018757845743, .pick 2383283138331871171, .pick 1977950667744807391, .pick 1579376018757845743, .pick 2383283138331871171, .pick 1579376018757845743],
        .split 7 (.pick 185078936440104441029567) [.pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071, .pick 1228089552763551907, .pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071],
        .split 7 (.pick 134349682598075933333619) [.pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071, .pick 1228089552763551907, .pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071]],
      .split 5 (.split 7 (.pick 6967119982516037846061220003) [
          .pick 80484076929912229527715,
          .pick 80484076929912229527715,
          .pick 80484076929912229527715,
          .pick 80484076929912229527715,
          .pick 80484076929912229527715,
          .pick 182791120207607560477197,
          .pick 80484076929912229527715]) [
        .split 7 (.pick 80484076929912229527715) [.pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 3008715098912654593, .pick 932536317455827107],
        .split 7 (.pick 80484076929912229527715) [.pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 1129009648026453819, .pick 932536317455827107],
        .split 7 (.pick 52961334362432803898865) [.pick 1579376018757845743, .pick 1579376018757845743, .pick 2575797573812421359, .pick 2575797573812421359, .pick 1579376018757845743, .pick 3008715098912654593, .pick 1579376018757845743],
        .split 7 (.pick 80484076929912229527715) [.pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 3008715098912654593, .pick 932536317455827107],
        .split 7 (.pick 80484076929912229527715) [.pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 932536317455827107, .pick 2383283138331871171, .pick 932536317455827107]],
      .split 5 (.split 7 (.split 11 (.split 13 (.pick 2856712058712153611506745439) [
              .pick 20346962784871676051551,
              .pick 20346962784871676051551,
              .pick 43589860317745711087711,
              .pick 38277304423733610610783,
              .pick 20346962784871676051551,
              .pick 43589966716188850847839,
              .pick 20346962784871676051551,
              .pick 20346962784871676051551,
              .pick 20346962784871676051551,
              .pick 20346984740821819130119,
              .pick 20347013451269443616863,
              .pick 20346962784871676051551,
              .pick 20346962784871676051551]) [
            .pick 20346962784871676051551,
            .pick 106900377966040068588035,
            .pick 159805518357594520224007,
            .pick 20346962784871676051551,
            .pick 20346994874255988162823,
            .pick 20346962784871676051551,
            .pick 20346962784871676051551,
            .pick 20346962784871676051551,
            .pick 106900377966040068588035,
            .pick 20346962784871676051551,
            .pick 20346962784871676051551]) [
          .pick 52961334362432803898865,
          .pick 182791120207607560477197,
          .pick 52961334362432803898865,
          .pick 86165549693353708684785,
          .pick 52961334362432803898865,
          .pick 182791120207607560477197,
          .split 11 (.pick 20346962784871676051551) [
            .pick 204071570040619103,
            .pick 665130107349958751,
            .pick 310470013180379231,
            .pick 204071570040619103,
            .pick 885808464827449587,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103]]) [
        .split 7 (.pick 52961334362432803898865) [.pick 2438427872324419847, .pick 2438427872324419847, .pick 2438427872324419847, .pick 1184737415552239089, .pick 2438427872324419847, .pick 2438427872324419847, .pick 2438427872324419847],
        .split 7 (.pick 52961334362432803898865) [.pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071, .pick 808125056393086449, .pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071],
        .split 7 (.pick 52961334362432803898865) [.pick 732126812681209329, .pick 1496058893216973315, .pick 1496058893216973315, .pick 808125056393086449, .pick 1496058893216973315, .pick 1129009648026453819, .pick 1496058893216973315],
        .split 7 (.pick 52961334362432803898865) [.pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071, .pick 1184737415552239089, .pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071],
        .split 7 (.split 11 (.pick 20346962784871676051551) [
            .pick 204071570040619103,
            .pick 665130107349958751,
            .pick 310470013180379231,
            .pick 204071570040619103,
            .pick 885808464827449587,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103,
            .pick 204071570040619103]) [.pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071, .pick 2609026318823917733, .pick 310469111237247071, .pick 310469111237247071, .pick 310469111237247071]]],
    .split 3 (.pick 0) [
      .split 5 (.split 7 (.split 11 (.pick 13685222534582502441140884380) [
            .pick 161189683682044387918246,
            .pick 128317494546038710993318,
            .pick 161189683682044387918246,
            .pick 161189683682044387918246,
            .pick 161189683682044387918246,
            .pick 128317494546038710993318,
            .pick 161189683682044387918246,
            .pick 127321147430841343149102,
            .pick 161189683682044387918246,
            .pick 127321147430841343149102,
            .pick 161189683682044387918246]) [
          .pick 108947849183358417504082,
          .pick 108947849183358417504082,
          .pick 110202485052244623625688,
          .pick 87586416525800559610828,
          .pick 108947849183358417504082,
          .pick 108947849183358417504082,
          .pick 108947849183358417504082]) [
        .split 7 (.pick 108947849183358417504082) [.pick 1475504721592059598, .pick 1954572580684826228, .pick 535936052352648820, .pick 535936052352648820, .pick 535936052352648820, .pick 535936052352648820, .pick 535936052352648820],
        .split 7 (.pick 87586416525800559610828) [.pick 757169577164931458, .pick 2033965970325897638, .pick 757169577164931458, .pick 757169577164931458, .pick 757169577164931458, .pick 1809899089886577190, .pick 757172282995507622],
        .split 7 (.pick 110202485052244623625688) [.pick 757169577164931458, .pick 2033965970325897638, .pick 757169577164931458, .pick 757169577164931458, .pick 757169577164931458, .pick 1475513921412006328, .pick 757172282995507622],
        .split 7 (.pick 155434223530381136892706) [.pick 1809899089886577190, .pick 1809899089886577190, .pick 1809899089886577190, .pick 1821165089726792750, .pick 1809899089886577190, .pick 1809899089886577190, .pick 1809899089886577190],
        .split 7 (.pick 87586416525800559610828) [.pick 757172282995507622, .pick 1809899089886577190, .pick 757172282995507622, .pick 757172282995507622, .pick 757172282995507622, .pick 1475513921412006328, .pick 757172282995507622]],
      .split 5 (.split 7 (.split 11 (.pick 13607870024338908608004097176) [
            .pick 157168610421920886686656,
            .pick 169231773908207242969638,
            .pick 95149649708189683679782,
            .pick 95149649708189683679782,
            .pick 95149649708189683679782,
            .pick 95149649708189683679782,
            .pick 95149649708189683679782,
            .pick 95149649708189683679782,
            .pick 95149649708189683679782,
            .pick 95149649708189683679782,
            .pick 95149649708189683679782]) [
          .pick 186277430700695562486408,
          .pick 186277430700695562486408,
          .pick 186277430700695562486408,
          .pick 81129937313095189661742,
          .pick 186277430700695562486408,
          .pick 186277430700695562486408,
          .pick 191221374288109697371430]) [
        .split 7 (.pick 186277430700695562486408) [.pick 600676594028511406, .pick 2209044376510268040, .pick 600676594028511406, .pick 600676594028511406, .pick 600676594028511406, .pick 600676594028511406, .pick 1231180713659072686],
        .split 7 (.pick 186277430700695562486408) [.pick 1809899089886577190, .pick 1809899089886577190, .pick 1809899089886577190, .pick 2398201230520222656, .pick 1809899089886577190, .pick 1809899089886577190, .pick 1809899089886577190],
        .split 7 (.pick 191221374288109697371430) [.pick 600676594028511406, .pick 1809899089886577190, .pick 600676594028511406, .pick 600676594028511406, .pick 600676594028511406, .pick 600676594028511406, .pick 1231180713659072686],
        .split 7 (.pick 186277430700695562486408) [.pick 600676594028511406, .pick 1809899089886577190, .pick 600676594028511406, .pick 600676594028511406, .pick 600676594028511406, .pick 600676594028511406, .pick 1231180713659072686],
        .split 7 (.pick 81129937313095189661742) [.pick 600676594028511406, .pick 1809899089886577190, .pick 600676594028511406, .pick 600676594028511406, .pick 600676594028511406, .pick 600676594028511406, .pick 1231180713659072686]],
      .split 5 (.split 7 (.split 11 (.pick 13607870024338908608004097176) [
            .pick 161189683682044387918246,
            .pick 128317494546038710993318,
            .pick 161189683682044387918246,
            .pick 161189683682044387918246,
            .pick 161189683682044387918246,
            .pick 128317494546038710993318,
            .pick 161189683682044387918246,
            .pick 186277430700695562486408,
            .pick 161189683682044387918246,
            .pick 186277430700695562486408,
            .pick 161189683682044387918246]) [
          .pick 186277430700695562486408,
          .pick 186277430700695562486408,
          .pick 186277430700695562486408,
          .pick 81129937313095189661742,
          .pick 186277430700695562486408,
          .pick 186277430700695562486408,
          .pick 108947849183358417504082]) [
        .split 7 (.pick 186277430700695562486408) [.pick 2413375444045136046, .pick 2079004827306426754, .pick 2413375444045136046, .pick 2413375444045136046, .pick 2413375444045136046, .pick 2413375444045136046, .pick 2413385236570570926],
        .split 7 (.pick 186277430700695562486408) [.pick 757169577164931458, .pick 2079004827306426754, .pick 757169577164931458, .pick 757169577164931458, .pick 757169577164931458, .pick 2079004827306426754, .pick 757172282995507622],
        .split 7 (.pick 205793858495506262005396) [.pick 589413196913574062, .pick 2079004827306426754, .pick 589413196913574062, .pick 589413196913574062, .pick 589413196913574062, .pick 589413196913574062, .pick 2413385236570570926],
        .split 7 (.pick 186277430700695562486408) [.pick 589413196913574062, .pick 2079004827306426754, .pick 589413196913574062, .pick 589413196913574062, .pick 589413196913574062, .pick 589413196913574062, .pick 2413385236570570926],
        .split 7 (.pick 81129937313095189661742) [.pick 589413196913574062, .pick 2842368021911569032, .pick 589413196913574062, .pick 589413196913574062, .pick 589413196913574062, .pick 589413196913574062, .pick 2413385236570570926]]]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem terminal7Check : checkCover 0x400800000000008000000010020001000000001000004000400000000002000100000008000000080000008000002000000000000010000100010000000008001000000100004000020000000000001002000000400000000000200000000020000020000000800000080000000000080000040000000400001000000000000040000400000002004004000000008000100000200080000000200000020000002000000040010000002001002000001000800080000000080100000200000010000008001000000000040002000400000080000001000020000000000010000000100000001000080000000000400000000000004000200000080080000800000008000040000000200000020000002000400400004000040000080000000200001002000000000002004000000000800010020001000000000000200000000100000040000100000010000000004000000000800008000801000080001000002000040040000001001000000000400080008000004008004000000000001000010000400000200000000000000200008000000200000400000010000200020002000040000080001000008000020040000000000200400000200000001000000002000000008000010000000010004000010000000000400000000000001000010002000004000000080000000000801000000000400040000400000000000000400000800080000800004000000000008000400000100080000000000000200000100080000010002000000100100000040004000000200100200001000000400000002004000020000000001000000200010001000000800000000000000000004000008000400004000200000400010000008000040020000000000000000400000080000080000010001000000010020002000004000000000000080000000000800100000400000020000000004000400000100000000000010000800100008000200000000002000002000000000002000080000020000000000000000000000000080000000000400000000008000000080000000000800000000080000000400004000004000000800400100000100000000000100000000000010000000004000000000004000000004000800000000000000800000002000400000100000000200000000008000000080000200000400002004000000100008000000004000100000000002000040000040080000000000800000000001000000800400000200000010001000001000000040000010000801000000000008001000000004000040040000000080000100000000200008010001000000000000008000000000000000000000000002000004000020000080010000800080000400000000020040000200000800000040000008000002000004000002000000200000000000000080004008000000000040000000400000000000100004000000004000800000800080000020008000000008000001000100000000002000040008000004000002000000400040000200000001000000000080040000000000002000000000200100000080000800000000000000000000000080040000200020040000000000008000400000000040000800001000000008000000080000200000000400000100000004000008000000000100010000008000004000000000000000040000100010000002000000010008000020000200002000000000001000001000000010000000000002000000000008000200400000002000000000400001000000004000000000800000004000001000000040000000000001000000000000020000000000000000800000000800000000000080000020000200000000100001000000000000000000000000400000000800000000000000000100004000000004000000000000000000000000000000800008000000000000000040080000000000000000800000000000000000000000 6 7 7 1 [] terminal7Plan = true := by
  decide +kernel

theorem terminal7Hits {L : ℕ} [NeZero L] (hw : 6 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 7) : Hits L 0x400800000000008000000010020001000000001000004000400000000002000100000008000000080000008000002000000000000010000100010000000008001000000100004000020000000000001002000000400000000000200000000020000020000000800000080000000000080000040000000400001000000000000040000400000002004004000000008000100000200080000000200000020000002000000040010000002001002000001000800080000000080100000200000010000008001000000000040002000400000080000001000020000000000010000000100000001000080000000000400000000000004000200000080080000800000008000040000000200000020000002000400400004000040000080000000200001002000000000002004000000000800010020001000000000000200000000100000040000100000010000000004000000000800008000801000080001000002000040040000001001000000000400080008000004008004000000000001000010000400000200000000000000200008000000200000400000010000200020002000040000080001000008000020040000000000200400000200000001000000002000000008000010000000010004000010000000000400000000000001000010002000004000000080000000000801000000000400040000400000000000000400000800080000800004000000000008000400000100080000000000000200000100080000010002000000100100000040004000000200100200001000000400000002004000020000000001000000200010001000000800000000000000000004000008000400004000200000400010000008000040020000000000000000400000080000080000010001000000010020002000004000000000000080000000000800100000400000020000000004000400000100000000000010000800100008000200000000002000002000000000002000080000020000000000000000000000000080000000000400000000008000000080000000000800000000080000000400004000004000000800400100000100000000000100000000000010000000004000000000004000000004000800000000000000800000002000400000100000000200000000008000000080000200000400002004000000100008000000004000100000000002000040000040080000000000800000000001000000800400000200000010001000001000000040000010000801000000000008001000000004000040040000000080000100000000200008010001000000000000008000000000000000000000000002000004000020000080010000800080000400000000020040000200000800000040000008000002000004000002000000200000000000000080004008000000000040000000400000000000100004000000004000800000800080000020008000000008000001000100000000002000040008000004000002000000400040000200000001000000000080040000000000002000000000200100000080000800000000000000000000000080040000200020040000000000008000400000000040000800001000000008000000080000200000000400000100000004000008000000000100010000008000004000000000000000040000100010000002000000010008000020000200002000000000001000001000000010000000000002000000000008000200400000002000000000400001000000004000000000800000004000001000000040000000000001000000000000020000000000000000800000000800000000000080000020000200000000100001000000000000000000000000400000000800000000000000000100004000000004000000000000000000000000000000800008000000000000000040080000000000000000800000000000000000000000 :=
  certifiedHits 7 terminal7Plan hw hk terminal7Check

def interval8Plan : CoverPlan :=
  .split 2 (.pick 0) [
    .split 3 (.pick 0) [
      .split 5 (.pick 0) [
        .pick 22969904170986429324132353,
        .pick 20551978744217909003091969,
        .split 7 (.pick 0) [
          .pick 350492922522330529793,
          .pick 313597745507871293441,
          .pick 461173386964587970561,
          .pick 350492922505150660609,
          .pick 350491233655290396673,
          .pick 313597745507871293441,
          .pick 350492922522330660869],
        .pick 37477235370105648062464011,
        .pick 30223569770264555126456325],
      .split 5 (.pick 0) [.pick 22969830382884217398951937, .pick 39895123903386012374335489, .pick 32641458303544919438458887, .pick 25387792703703826502451201, .pick 22969867277498273315094531],
      .split 5 (.pick 0) [
        .pick 35059346836825283750461449,
        .pick 27805681236984190814453763,
        .pick 25387755810778637627097093,
        .pick 25387718916164581710954499,
        .split 7 (.pick 0) [
          .pick 313598871416368070659,
          .pick 313598871416368070659,
          .pick 424279898834348867587,
          .pick 313598871416368070659,
          .pick 534962052126466441221,
          .pick 608747339571444121603,
          .pick 424279898808578801667]]],
    .split 3 (.pick 0) [
      .split 5 (.pick 0) [
        .split 7 (.pick 0) [
          .pick 405832873255597506562,
          .pick 295151845863386775554,
          .pick 295151845863386775554,
          .pick 405832873281367572482,
          .pick 295151845863386775554,
          .pick 516515026573485146116,
          .pick 590300314018462826498],
        .pick 33850402570185101594460168,
        .pick 26596736970344008658452482,
        .pick 24178811544138455471095812,
        .pick 24178774649524399554953218],
      .split 5 (.pick 0) [
        .pick 29014625503624372970455044,
        .pick 21760959904346247168131072,
        .pick 19343034477577726847090688,
        .split 7 (.pick 0) [
          .pick 332045896969349365764,
          .pick 332045896969349234688,
          .pick 295150719954889998336,
          .pick 442726361411606675456,
          .pick 332045896952169365504,
          .pick 332044208102309101568,
          .pick 295150719954889998336],
        .pick 36268291103465465906462730],
      .split 5 (.pick 0) [.pick 21760923010858091159093250, .pick 21760886116244035242950656, .pick 38686179636745830218334208, .pick 31432514036904737282457606, .pick 24178848437063644346449920]]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem interval8Check : checkCover (2 ^ 34 - 1) 210 5 8 1 [] interval8Plan = true := by
  decide +kernel

theorem interval8Hits {L : ℕ} [NeZero L] (hw : 210 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 8) : Hits L (2 ^ 34 - 1) :=
  certifiedHits 5 interval8Plan hw hk interval8Check

def terminal8Plan : CoverPlan :=
  .split 2 (.pick 0) [
    .split 3 (.pick 0) [
      .split 5 (.pick 0) [
        .split 7 (.pick 0) [
          .pick 219720156933272339679645,
          .split 11 (.split 13 (.pick 144126536328902043047421) [
              .pick 4684658849301856519,
              .pick 4684658849301856519,
              .pick 4684658849301856519,
              .pick 4684658849301856519,
              .pick 4684658849301856519,
              .pick 4684658849301856519,
              .pick 4684658849301856519,
              .pick 4684658849301856519,
              .pick 4684658849301856519,
              .pick 4684658849301856519,
              .pick 1305777702897648367,
              .pick 4684658849301856519,
              .pick 4684658849301856519]) [
            .pick 3575038164971881949,
            .pick 3575038164971881949,
            .pick 3575038164971881949,
            .pick 2974388939006610871,
            .pick 1305773270504376535,
            .pick 3575038164971881949,
            .pick 1305773270504376535,
            .pick 3575038164971881949,
            .pick 1305773270504376535,
            .pick 3575038164971881949,
            .pick 3575038164971881949],
          .pick 219720156933272339679645,
          .pick 307899121097893078053217,
          .pick 219720156933272339679645,
          .pick 219720156933272339679645,
          .pick 219720156933272339679645],
        .split 7 (.pick 0) [
          .pick 219720156933272339679645,
          .pick 307013413924456877993731,
          .pick 219720156933272339679645,
          .split 11 (.pick 237616107999681281339325) [
            .pick 3948295132789408649,
            .pick 1977937164161189827,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 4267502368112837513,
            .pick 3948295132789408649,
            .pick 1977937164161189827,
            .pick 1977937164161189827,
            .pick 3948295132789408649],
          .pick 219720156933272339679645,
          .pick 219720156933272339679645,
          .pick 219720156933272339679645],
        .split 7 (.pick 0) [
          .pick 258756017026540625789833,
          .split 11 (.pick 194929553488337610148967) [
            .pick 893691963160985695,
            .pick 3575038164971881949,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 1007976971424434589,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695],
          .pick 258756017026540625789833,
          .split 11 (.pick 237616107999681281339325) [
            .pick 3948295132789408649,
            .pick 1977937164161189827,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 4267502368112837513,
            .pick 3948295132789408649,
            .pick 1977937164161189827,
            .pick 1977937164161189827,
            .pick 3948295132789408649],
          .pick 219720156933272339679645,
          .pick 219720156933272339679645,
          .pick 258756017026540625789833],
        .split 7 (.pick 0) [
          .pick 219720156933272339679645,
          .split 11 (.split 13 (.pick 43590240310639337996383) [
              .pick 665128483835805791,
              .pick 665128483835805791,
              .pick 665128483835805791,
              .pick 1215704060951724127,
              .pick 665128483835805791,
              .pick 665128483835805791,
              .pick 665128483835805791,
              .pick 665128483835805791,
              .pick 665128483835805791,
              .pick 665128818873532679,
              .pick 584064463667527775,
              .pick 665128483835805791,
              .pick 665128483835805791]) [
            .pick 893691963160985695,
            .pick 3537869131343265887,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 3144939839302731991,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695],
          .pick 219720156933272339679645,
          .pick 307899121097893078053217,
          .pick 219720156933272339679645,
          .pick 219720156933272339679645,
          .pick 219720156933272339679645],
        .split 7 (.pick 0) [
          .pick 258756017009841506288521,
          .pick 307013413924456877993731,
          .pick 258756017009841506288521,
          .split 11 (.split 13 (.pick 195998552105616032203657) [
              .pick 1896322452046283657,
              .pick 2830805286955058057,
              .pick 2830805286955058057,
              .pick 2830805286955058057,
              .pick 2830805286955058057,
              .pick 3925225137156457793,
              .pick 2830805286955058057,
              .pick 4060319733711963017,
              .pick 2830805286955058057,
              .pick 2830805286955058057,
              .pick 2830805286955058057,
              .pick 2830805286955058057,
              .pick 2830805286955058057]) [
            .pick 3948295132789408649,
            .pick 1977950667744807391,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 1096360603777699009,
            .pick 3948295132789408649,
            .pick 1977950667744807391,
            .pick 1977950667744807391,
            .pick 3948295132789408649],
          .pick 307013413924456877993731,
          .split 11 (.pick 71851088529175282256999) [
            .pick 893691963160985695,
            .pick 3502403284354400351,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 1977950667744807391,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695,
            .pick 893691963160985695],
          .pick 258756017009841506288521]],
      .split 5 (.pick 0) [
        .split 7 (.pick 0) [
          .pick 219720748033128613743005,
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3488370037683585267,
            .pick 1604696792310285039],
          .pick 219720748033128613743005,
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3488370037683585267,
            .pick 1604696792310285039],
          .pick 219720748033128613743005,
          .pick 219720748033128613743005,
          .pick 219720748033128613743005],
        .split 7 (.pick 0) [
          .pick 219720748033128613743005,
          .split 11 (.pick 252410177755364561191155) [
            .pick 2302766614519677171,
            .pick 2302766614519677171,
            .pick 2302766614519677171,
            .pick 3378594796766429427,
            .pick 2302766614519677171,
            .pick 2302766614519677171,
            .pick 2302766614519677171,
            .pick 2302766614519677171,
            .pick 2302766614519677171,
            .pick 2302766614519677171,
            .pick 1604696792310285039],
          .pick 219720748033128613743005,
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3378594796766429427,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 1604696792310285039],
          .pick 219720748033128613743005,
          .pick 219720748033128613743005,
          .pick 219720748033128613743005],
        .split 7 (.pick 0) [
          .pick 219720748033128613743005,
          .split 11 (.pick 185520782330591604704577) [
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 1617085187378709185,
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 1001783783149996003,
            .pick 919027245136282305,
            .pick 1604696792310285039],
          .pick 219720748033128613743005,
          .split 11 (.pick 185520782330591604704577) [
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 1617085187378709185,
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 919027245136282305,
            .pick 1977937164161189827,
            .pick 919027245136282305,
            .pick 1604696792310285039],
          .pick 219720748033128613743005,
          .pick 219720748033128613743005,
          .pick 219720748033128613743005],
        .split 7 (.pick 0) [
          .pick 219720748033128613743005,
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3378594796766429427,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 1604696792310285039],
          .pick 219720748033128613743005,
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3378594796766429427,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 3260359792552771827,
            .pick 1604696792310285039],
          .pick 219720748033128613743005,
          .pick 219720748033128613743005,
          .pick 219720748033128613743005],
        .split 7 (.pick 0) [
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3488370037683585267,
            .pick 2830818515540837697],
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3488370037683585267,
            .pick 2830818515540837697],
          .split 11 (.pick 71851088529175282256999) [
            .pick 1228089552763553307,
            .pick 1228089552763553307,
            .pick 1228089552763553307,
            .pick 2892168902142002715,
            .pick 2892168902142002715,
            .pick 1228089552763553307,
            .pick 1228089552763553307,
            .pick 1228089552763553307,
            .pick 1228089552763553307,
            .pick 2892168902142002715,
            .pick 1184742853090543797],
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3488370037683585267,
            .pick 2830818515540837697],
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3851472757640331507,
            .pick 2830818515540837697],
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3488370037683585267,
            .pick 2830818515540837697],
          .split 11 (.pick 252410177755364561191155) [
            .pick 3851473659597226227,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3378594796766429427,
            .pick 3488370037683585267,
            .pick 4436941524949993687]]],
      .split 5 (.pick 0) [
        .split 7 (.pick 0) [
          .pick 221419635890184801824063,
          .pick 221419635890184801824063,
          .pick 307899121097893078053217,
          .pick 221419635890184801824063,
          .pick 221419635890184801824063,
          .pick 221419635890184801824063,
          .pick 221419635890184801824063],
        .split 7 (.pick 0) [
          .pick 221419635890184801824063,
          .pick 221419635890184801824063,
          .pick 307013413924456877993731,
          .pick 221419635890184801824063,
          .pick 221419635890184801824063,
          .pick 221419635890184801824063,
          .pick 221419635890184801824063],
        .split 7 (.pick 0) [
          .pick 258756017026540625789833,
          .split 11 (.pick 302807861395058491077151) [
            .pick 3474858603081564255,
            .pick 3474858603081564255,
            .pick 3474858603081564255,
            .pick 3474858603081564255,
            .pick 830643827624052539,
            .pick 3474858603081564255,
            .pick 3474858603081564255,
            .pick 3474858603081564255,
            .pick 1831573715377916007,
            .pick 3537912004410671199,
            .pick 3474858603081564255],
          .pick 258756017026540625789833,
          .split 11 (.pick 73990654693784399054651) [
            .pick 3948295132789408649,
            .pick 627416635277510459,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 3948295132789408649,
            .pick 4267502368112837513,
            .pick 3948295132789408649,
            .pick 1129007792568731675,
            .pick 627416635277510459,
            .pick 3948295132789408649],
          .split 11 (.pick 279675035204992972686217) [
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 4267502368112837513,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3537912004410671199,
            .pick 3277821609629122655],
          .split 11 (.pick 73990654693784399054651) [
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3196182698990962491,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3277821609629122655,
            .pick 3537912004410671199,
            .pick 3277821609629122655],
          .pick 258756017026540625789833],
        .split 7 (.pick 0) [
          .pick 221419635890184801824063,
          .pick 221419635890184801824063,
          .pick 307899121097893078053217,
          .pick 221419635890184801824063,
          .pick 221419635890184801824063,
          .pick 221419635890184801824063,
          .pick 221419635890184801824063],
        .split 7 (.pick 0) [
          .pick 258756017009841506288521,
          .pick 252410177755965870386495,
          .pick 258756017009841506288521,
          .pick 252410177755965870386495,
          .pick 252410177755965870386495,
          .pick 252410177755965870386495,
          .pick 258756017009841506288521]]],
    .split 3 (.pick 0) [
      .split 5 (.pick 0) [
        .split 7 (.pick 0) [
          .pick 108947849183358417504082,
          .pick 108947849183358417504082,
          .split 11 (.pick 308949601745812317279310) [
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 4431023605149992654,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534],
          .pick 154991627214729575012860,
          .pick 108947849183358417504082,
          .pick 108947849183358417504082,
          .pick 108947849183358417504082],
        .split 7 (.pick 0) [
          .pick 156467579537856156275834,
          .pick 156467579540020918884098,
          .split 11 (.pick 308949601745812317279310) [
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1942768078030898222,
            .pick 4592611545674810414,
            .pick 1821165089726792750,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 1821165089726792750],
          .pick 156467579537856156275834,
          .split 11 (.pick 308949601745812317279310) [
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 1838051990640921218,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534,
            .pick 3962646667403068534],
          .pick 156467579537856156275834,
          .pick 156467579537856156275834],
        .split 7 (.pick 0) [
          .pick 272905042698687581139950,
          .pick 154991627214729575012860,
          .split 11 (.pick 264381959547630368069900) [
            .pick 1821165089726792750,
            .pick 1475513921412006328,
            .pick 1821165089726792750,
            .pick 1475513921412006328,
            .pick 1821165089726792750,
            .pick 1942768078030898222,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328],
          .pick 154991627214729575012860,
          .split 11 (.pick 125476415600178700093266) [
            .pick 3091762548298090024,
            .pick 1475513921412006328,
            .pick 3091762548298090024,
            .pick 1475513921412006328,
            .pick 3091762548298090024,
            .pick 2364982398623155828,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328],
          .pick 272905042698687581139950,
          .pick 154991627214729575012860],
        .split 7 (.pick 0) [
          .pick 272905042698687581139950,
          .split 11 (.pick 285153825437233011892770) [
            .pick 3091762548298090024,
            .pick 2838431478545909348,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 4055552144317744912,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 3741969203135644846],
          .split 11 (.pick 308949601745812317279310) [
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 4055552144317744912,
            .pick 3741969203135644846,
            .pick 1821165089726792750,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 1821165089726792750],
          .pick 272905042698687581139950,
          .split 11 (.pick 308949601745812317279310) [
            .pick 3091762548298090024,
            .pick 2838431478545909348,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 4055552144317744912,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 3741969203135644846,
            .pick 3741969203135644846],
          .pick 272905042698687581139950,
          .split 11 (.pick 308949601745812317279310) [
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 1821165089726792750,
            .pick 4055552144317744912,
            .pick 2838431478545909348,
            .pick 1821165089726792750,
            .pick 2838431478545909348,
            .pick 2838431478545909348,
            .pick 1821165089726792750]],
        .split 7 (.pick 0) [
          .pick 156467579537856156275834,
          .pick 154991627214729575012860,
          .split 11 (.pick 308949601745812317279310) [
            .pick 1821165089726792750,
            .pick 1475513921412006328,
            .pick 1821165089726792750,
            .pick 1475513921412006328,
            .pick 1821165089726792750,
            .pick 1942768078030898222,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328],
          .pick 156467579537856156275834,
          .split 11 (.pick 96330360681238070956834) [
            .pick 2364982398623155828,
            .pick 1475513921412006328,
            .pick 3741969203135644846,
            .pick 1475513921412006328,
            .pick 3741969203135644846,
            .pick 2364982398623155828,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328,
            .pick 1475513921412006328],
          .pick 156467579537856156275834,
          .pick 156467579537856156275834]],
      .split 5 (.pick 0) [
        .split 7 (.pick 0) [
          .pick 272905042698687581139950,
          .pick 280467938111456936472342,
          .pick 280467938111456936472342,
          .pick 280467938111456936472342,
          .pick 280467938111456936472342,
          .pick 296738001851398170095382,
          .pick 280467938111456936472342],
        .split 7 (.pick 0) [
          .pick 261761696607169057653696,
          .pick 156467579540020918884098,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 156467579537856156275834],
        .split 7 (.pick 0) [
          .pick 261761696607169057653696,
          .pick 296738108249480532602304,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 280467938111456936472342],
        .split 7 (.pick 0) [
          .pick 261761696607169057653696,
          .pick 280467938111456936472342,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 280467938111456936472342],
        .split 7 (.pick 0) [
          .pick 156467579537856156275834,
          .split 11 (.pick 119721178947772854439330) [
            .pick 2241133090895168916,
            .pick 3994166512914924480,
            .pick 3994166512914924480,
            .pick 3994166512914924480,
            .pick 3741969203135644846,
            .pick 4703507806690345920,
            .pick 3994166512914924480,
            .pick 3994166512914924480,
            .pick 3741969203135644846,
            .pick 3994166512914924480,
            .pick 3994166512914924480],
          .split 11 (.pick 119721178947772854439330) [
            .pick 2732595667515999168,
            .pick 3994166512914924480,
            .pick 3994166512914924480,
            .pick 3994166512914924480,
            .pick 2732595667515999168,
            .pick 4703507806690345920,
            .pick 3994166512914924480,
            .pick 3994166512914924480,
            .pick 3741969203135644846,
            .pick 3994166512914924480,
            .pick 3994166512914924480],
          .pick 156467579537856156275834,
          .split 11 (.pick 288289279348322661706706) [
            .pick 2732595667515999168,
            .pick 3994166512914924480,
            .pick 3994166512914924480,
            .pick 3994166512914924480,
            .pick 2732595667515999168,
            .pick 4703507806690345920,
            .pick 3994166512914924480,
            .pick 3994166512914924480,
            .pick 3741969203135644846,
            .pick 3994166512914924480,
            .pick 3994166512914924480],
          .pick 156467579537856156275834,
          .pick 156467579537856156275834]],
      .split 5 (.pick 0) [
        .split 7 (.pick 0) [
          .pick 108947849183358417504082,
          .pick 108947849183358417504082,
          .pick 280467938111456936472342,
          .pick 280467938111456936472342,
          .pick 108947849183358417504082,
          .pick 108947849183358417504082,
          .pick 108947849183358417504082],
        .split 7 (.pick 0) [
          .pick 261761696607169057653696,
          .pick 95887554379970976289070,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 95887554379970976289070],
        .split 7 (.pick 0) [
          .pick 261761696607169057653696,
          .pick 296738108249480532602304,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 280467938111456936472342],
        .split 7 (.pick 0) [
          .pick 261761696607169057653696,
          .pick 95887554379970976289070,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 261761696607169057653696,
          .pick 95887554379970976289070],
        .split 7 (.pick 0) [
          .pick 95887554379970976289070,
          .pick 95887554379970976289070,
          .split 11 (.pick 308949601745812317279310) [
            .pick 2704422605869810312,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 2704422605869810312,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 2704422605869810312],
          .split 11 (.pick 280467867178989693579030) [
            .pick 4703466016658555840,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 4703466016658555840,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994166512914924480],
          .pick 95887554379970976289070,
          .split 11 (.pick 96330360681238070956834) [
            .pick 2704422605869810312,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 2704422605869810312,
            .pick 3994174759470367160,
            .pick 3994174759470367160,
            .pick 2704422605869810312],
          .pick 95887554379970976289070]]]]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem terminal8Check : checkCover 0x8000008000000000100000000040000800000000000800400000000000000000000000020000040000800000010000000000800010000000080000000000100000020000004000000008000000008000000080000000000000000040000000000800000000100000004000000800000000000400000000000000008000000000004000080000400000000000200002000000000010000000100000200000200000020000000000000004000000000020000000080000000000004000008000000040000040000000001000004000020000000004000800000000000002000000200040000000020000000000200000000000004000008000000000000400000001000000000800000000040000000000008000002000000000800000100000002000000000000000004002000100000001000100000010000000400000000000020000000040000040000080000000010000000800004000000000000800040000000000000002000000000000400000000000000000000000000020000000000000800400080008000000000000010000000000000000080000000000000000004000000001000000200000000000000400000000000000400002000200000010000000000000800000000000200000000000200040000000000000000080040008000001000000200000020000000000008004000800002000000000000000000020001000000400020000000010000000020000100000400001000000400000000800000008000200002000000200000002000000000000040000040020000004000000000040000010000000000000000040000800000008000080000200100020000080000000000000008000000001000200100000000100000001000000000000000020000000000000008000000000008000000400000100000010000000000000800000000008000000000000000000000001000004000400000000002000000000008000000000000008000000000000000000010000100000000000000001000000100004000000000000000000002000000400000000000200000000020000020000000800000080000000000000000040000000400001000000000000000000400000000000004000000008000100000000080000000200000020000002000000000010000002000000000001000800080000000000000000000000010000008001000000000040000000400000000000001000020000000000010000000100000000000080000000000400000000000004000200000000080000800000000000040000000200000020000002000000000004000040000080000000200000002000000000000004000000000800000020000000000000000200000000000000040000100000010000000004000000000800008000000000000000000000000000040000000001000000000400000000000000008004000000000000000010000000000200000000000000200008000000200000400000010000200000000000000000000001000008000000040000000000000400000200000000000000002000000008000000000000000004000010000000000000000000000001000000002000004000000080000000000001000000000400000000400000000000000400000000080000800004000000000008000000000100080000000000000000000100080000010002000000000000000000004000000200000000001000000400000000004000020000000001000000200010000000000000000000000000000004000008000400004000200000400010000000000040020000000000000000400000080000080000000001000000000020000000000000000000000080000000000800000000400000020000000004000400000100000000000000000800100000000200000000002000002000000000002000080000020000000000000000000000000000000000000400000000008000000000000000000000000000080000000400004000004000000800000100000100000000000000000000000010000000004000000000004000000004000800000000000000800000000000400000100000000000000000008000000080000200000400000004000000100000000000004000100000000000000040000000080000000000800000000000000000800000000200000010000000001000000040000010000000000000000008001000000004000000040000000080000100000000200000000001000000000000008000000000000000000000000002000004000020000080000000000080000400000000000040000200000000000040000008000002000004000002000000200000000000000080000008000000000040000000000000000000000004000000004000800000800080000000000000000008000000000100000000000000000008000004000002000000000000000200000001000000000080000000000000002000000000200100000000000800000000000000000000000080000000200000040000000000008000400000000000000800000000000008000000080000000000000400000100000004000008000000000100000000000000004000000000000000040000100010000000000000010008000000000000002000000000000000001000000010000000000002000000000000000000000000000000000000400001000000004000000000000000004000000000000000000000000001000000000000020000000000000000000000000800000000000080000020000200000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800008000000000000000000000000000000000000800000000000000000000000 210 7 8 1 [] terminal8Plan = true := by
  decide +kernel

theorem terminal8Hits {L : ℕ} [NeZero L] (hw : 210 ∣ 2*L)
    (hk : (2*L).primeFactors.card ≤ 8) : Hits L 0x8000008000000000100000000040000800000000000800400000000000000000000000020000040000800000010000000000800010000000080000000000100000020000004000000008000000008000000080000000000000000040000000000800000000100000004000000800000000000400000000000000008000000000004000080000400000000000200002000000000010000000100000200000200000020000000000000004000000000020000000080000000000004000008000000040000040000000001000004000020000000004000800000000000002000000200040000000020000000000200000000000004000008000000000000400000001000000000800000000040000000000008000002000000000800000100000002000000000000000004002000100000001000100000010000000400000000000020000000040000040000080000000010000000800004000000000000800040000000000000002000000000000400000000000000000000000000020000000000000800400080008000000000000010000000000000000080000000000000000004000000001000000200000000000000400000000000000400002000200000010000000000000800000000000200000000000200040000000000000000080040008000001000000200000020000000000008004000800002000000000000000000020001000000400020000000010000000020000100000400001000000400000000800000008000200002000000200000002000000000000040000040020000004000000000040000010000000000000000040000800000008000080000200100020000080000000000000008000000001000200100000000100000001000000000000000020000000000000008000000000008000000400000100000010000000000000800000000008000000000000000000000001000004000400000000002000000000008000000000000008000000000000000000010000100000000000000001000000100004000000000000000000002000000400000000000200000000020000020000000800000080000000000000000040000000400001000000000000000000400000000000004000000008000100000000080000000200000020000002000000000010000002000000000001000800080000000000000000000000010000008001000000000040000000400000000000001000020000000000010000000100000000000080000000000400000000000004000200000000080000800000000000040000000200000020000002000000000004000040000080000000200000002000000000000004000000000800000020000000000000000200000000000000040000100000010000000004000000000800008000000000000000000000000000040000000001000000000400000000000000008004000000000000000010000000000200000000000000200008000000200000400000010000200000000000000000000001000008000000040000000000000400000200000000000000002000000008000000000000000004000010000000000000000000000001000000002000004000000080000000000001000000000400000000400000000000000400000000080000800004000000000008000000000100080000000000000000000100080000010002000000000000000000004000000200000000001000000400000000004000020000000001000000200010000000000000000000000000000004000008000400004000200000400010000000000040020000000000000000400000080000080000000001000000000020000000000000000000000080000000000800000000400000020000000004000400000100000000000000000800100000000200000000002000002000000000002000080000020000000000000000000000000000000000000400000000008000000000000000000000000000080000000400004000004000000800000100000100000000000000000000000010000000004000000000004000000004000800000000000000800000000000400000100000000000000000008000000080000200000400000004000000100000000000004000100000000000000040000000080000000000800000000000000000800000000200000010000000001000000040000010000000000000000008001000000004000000040000000080000100000000200000000001000000000000008000000000000000000000000002000004000020000080000000000080000400000000000040000200000000000040000008000002000004000002000000200000000000000080000008000000000040000000000000000000000004000000004000800000800080000000000000000008000000000100000000000000000008000004000002000000000000000200000001000000000080000000000000002000000000200100000000000800000000000000000000000080000000200000040000000000008000400000000000000800000000000008000000080000000000000400000100000004000008000000000100000000000000004000000000000000040000100010000000000000010008000000000000002000000000000000001000000010000000000002000000000000000000000000000000000000400001000000004000000000000000004000000000000000000000000001000000000000020000000000000000000000000800000000000080000020000200000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800008000000000000000000000000000000000000800000000000000000000000 :=
  certifiedHits 7 terminal8Plan hw hk terminal8Check

end Phase327

namespace Phase327
open Finset OMA.S_oeis_a327701 OMA.R_oeis_a327701_R2

/-- Every residue is the rank of exactly one allowed nonprime. -/
lemma decode_total {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hL : L = nrank (n-1)) (hg : Decode n L g) :
    ∀ r : ZMod L, 0 < g r ∧ g r < n ∧ ¬ (g r).Prime ∧ (↑(nrank (g r)) : ZMod L) = r := by
  let S := (Icc 1 (n-1)).filter fun i => ¬ i.Prime
  let f := fun x : ℕ => (nrank x : ZMod L)
  have inv : ∀ x ∈ S, g (f x) = x := by
    intro x hx
    obtain ⟨h, hnp⟩ := mem_filter.mp hx
    obtain ⟨hpos, hsm⟩ := mem_Icc.mp h
    exact hg x hpos (by omega) hnp
  have hcard : (S.image f).card = L := by
    have hinj : Set.InjOn f S := by
      intro x hx y hy he
      exact (inv x hx).symm.trans ((congrArg g he).trans (inv y hy))
    rw [card_image_of_injOn hinj]
    exact hL.symm
  have hfull : S.image f = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, ZMod.card, hcard]
  intro r
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (show r ∈ S.image f from hfull.symm ▸ mem_univ r)
  rw [inv x hx]
  obtain ⟨h, hnp⟩ := mem_filter.mp hx
  obtain ⟨hpos, hsm⟩ := mem_Icc.mp h
  exact ⟨hpos, by omega, hnp, rfl⟩

/-- The mask lists ranks just before primes with a specified gap on the left. -/
def Endpoints (n m mask : ℕ) : Prop :=
  ∀ x : ℕ, mask.testBit x = true → ∃ p : ℕ, p < n ∧ p.Prime ∧ m+2 < p ∧
    nrank p = x+1 ∧ ∀ i : ℕ, 0 < i → i ≤ m+2 → ¬ (p-i).Prime

lemma gap_ranks {p d m : ℕ} (hp : p.Prime) (hp' : m+2 < p)
    (hg : ∀ i : ℕ, 0 < i → i ≤ m+2 → ¬ (p-i).Prime) (hd : d ≤ m) :
    let z := p - (d+2)
    0 < z ∧ ¬ z.Prime ∧ nextPrime z = p ∧ nrank z + d + 1 = nrank p := by
  let z := p - (d+2)
  have hz : 0 < z := by dsimp [z]; omega
  have hnz : ¬ z.Prime := hg _ (by omega) (by omega)
  have hzp : z < p := by dsimp [z]; omega
  have no : ∀ q : ℕ, z < q → q < p → ¬ q.Prime := by
    intro q hq hqp
    have hz' : p - (d+2) < q := hq
    have hh := hg (p-q) (by omega) (by omega)
    rwa [Nat.sub_sub_self hqp.le] at hh
  have hn : nextPrime z = p := by
    apply le_antisymm (Nat.sInf_le (s := {q : ℕ | q.Prime ∧ z < q}) ⟨hp,hzp⟩)
    obtain ⟨hpr, hlt⟩ := center_next z
    exact le_of_not_gt (fun h => no _ hlt h hpr)
  have hset : p.primesLE = insert p z.primesLE := by
    ext q
    rw [Nat.mem_primesLE, mem_insert, Nat.mem_primesLE]
    constructor
    · rintro ⟨hl, h⟩
      rcases hl.eq_or_lt with he|ht
      · exact Or.inl he
      · exact Or.inr ⟨le_of_not_gt (fun h' => no _ h' ht h), h⟩
    · rintro (rfl | ⟨hl, h⟩)
      · exact ⟨le_rfl,hp⟩
      · exact ⟨hl.trans hzp.le,h⟩
  have hnmem : p ∉ z.primesLE := fun h => hzp.not_ge (Nat.mem_primesLE.mp h).1
  have hc := congrArg Finset.card hset
  rw [card_insert_of_notMem hnmem, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting] at hc
  have h1 := count_rank_add z
  have h2 := count_rank_add p
  refine ⟨hz, hnz, hn, ?_⟩
  change nrank z + d + 1 = nrank p
  have hz' : z = p - (d+2) := rfl
  omega

/-- Any prescribed backwards step of size at most m can be taken.
The unit is chosen after fixing the target phase. -/
lemma step_back {n L m mask : ℕ} {g : ZMod L → ℕ} (hg : Decode n L g)
    (he : Endpoints n m mask) (hh : Hits L mask)
    (t : ZMod L) (d : ℕ) (hd : d ≤ m) :
    ∃ u : (ZMod L)ˣ, dest L g t u = t - d := by
  obtain ⟨x, hx, hu⟩ := hh (t - d)
  obtain ⟨p,hpn,hp,hp',hr,hgap⟩ := he x hx
  let z := p - (d+2)
  obtain ⟨hz, hnz, hnext, hcount⟩ := gap_ranks hp hp' hgap hd
  have hzd : nrank z + d = x := Nat.add_right_cancel (hcount.trans hr)
  have hzlt : z < n := by dsimp [z]; omega
  have hcode : (↑hu.unit : ZMod L) - t = ↑(nrank z) := by
    rw [hu.unit_spec, ← hzd, Nat.cast_add]
    abel
  have hpp : pp L g t hu.unit = p := by
    rw [pp, hcode, hg z hz hzlt hnz]
    exact hnext
  refine ⟨hu.unit, ?_⟩
  rw [dest, hpp, hr, hu.unit_spec, Nat.cast_add, Nat.cast_one]
  abel

lemma step_repeat {n L m : ℕ} {g : ZMod L → ℕ}
    (finish : ∀ t : ZMod L, IsUnit t → Escape n L g 1 t)
    (step : ∀ t : ZMod L, ∀ d : ℕ, d ≤ m → ∃ u : (ZMod L)ˣ, dest L g t u = t - d)
    (k : ℕ) (t : ZMod L) (d : ℕ) (hd : d ≤ k*m) (h : IsUnit (t - d)) :
    Escape n L g (k+1) t := by
  induction k generalizing t d with
  | zero =>
    have : d = 0 := by simpa using hd
    exact finish t (by simpa [this] using h)
  | succ k ih =>
    let e := min d m
    have he : e ≤ m := min_le_right _ _
    have he' : e ≤ d := min_le_left _ _
    have hd' : d-e ≤ k*m := by
      rw [Nat.succ_mul] at hd
      dsimp [e]
      omega
    obtain ⟨u, hu⟩ := step t e he
    rw [Escape]
    refine ⟨u, Or.inr ?_⟩
    rw [hu]
    apply ih (t-e) (d-e) hd'
    rw [Nat.cast_sub he', show t - (e : ZMod L) - ((d : ZMod L) - e) = t - d by abel]
    exact h

lemma reach_mask {n L m mask : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hn : 2 < n) (hq : ¬ (n-1).Prime)
    (hL : L = nrank (n-1)) (hg : Decode n L g)
    (he : Endpoints n m mask)
    (hnear : Hits L (2^(3*m+1) - 1)) (hh : Hits L mask) :
    ∀ t, Escape n L g 4 t := by
  intro t
  obtain ⟨x, hx, hu⟩ := hnear (t - ↑(3*m : ℕ))
  rw [Nat.testBit_two_pow_sub_one] at hx
  have hxl : x ≤ 3*m := Nat.le_of_lt_succ (of_decide_eq_true hx)
  apply step_repeat (fun s hs => unitExit hn hq hL hg hs)
    (step_back hg he hh) 3 t (3*m - x) (Nat.sub_le _ _)
  rw [Nat.cast_sub hxl, show t - (↑(3*m : ℕ) - (x : ZMod L)) = t - ↑(3*m : ℕ) + x by abel]
  exact hu

end Phase327

namespace Phase327
open Finset OMA.S_oeis_a327701 OMA.R_oeis_a327701_R2

lemma from_mask {n B m : ℕ} (hB : B ≤ n) : Endpoints n m (endpointMask B m) := by
  intro x hx
  obtain ⟨p,hp,hp',hw⟩ := endpointSound hx
  exact ⟨p,hp.trans_le hB,hp',hw⟩

/- The small-prime cases use three steps to reach a unit and a fourth to exit.
When there are many distinct prime divisors, the global drift test applies. -/
set_option maxHeartbeats 1200000 in
theorem all_phases {n L : ℕ} [NeZero L] {g : ZMod L → ℕ}
    (hn : 2 < n) (hp : ¬ n.Prime) (hq : ¬ (n-1).Prime)
    (hL : L = nrank (n-1)) (hg : Decode n L g) : Good n L g := by
  by_cases hs : n < 270
  · exact weightsByReach (tinyReach hn hp hq hL hg hs)
  by_cases hbig : 3 * (n-1).primeCounting < (2*L).totient
  · have gd := decode_total hL hg
    obtain ⟨a, G, he, ht⟩ := center hn hq hL hg gd
    exact weightsByDrift (countDrift hn hp gd hbig) a G he ht
  apply weightsByReach
  have hmax : (2*L).primeFactors.card < 9 :=
    Nat.lt_of_not_ge (fun hr => hbig (analyticGate hn hL hr))
  have hpos := NeZero.pos L
  have hprod := (gateLower (2*L) (by omega)).1
  have hsize := count_rank_add (n-1)
  rw [← hL] at hsize
  have htwo : 2 ∣ 2*L := dvd_mul_right _ _
  by_cases h4 : (2*L).primeFactors.card ≤ 4
  · apply reach_mask hn hq hL hg (from_mask (m := 3) (show 270 ≤ n by omega))
      (interval4Hits htwo h4)
    rw [endpointMask270]
    exact terminal4Hits htwo h4
  by_cases h5 : (2*L).primeFactors.card = 5
  · rw [h5, show gateProd 5 = 2310 by decide +kernel] at hprod
    apply reach_mask hn hq hL hg (from_mask (m := 5) (show 1062 ≤ n by omega))
      (interval5Hits htwo h5.le)
    rw [endpointMask1062]
    exact terminal5Hits htwo h5.le
  by_cases h6 : (2*L).primeFactors.card = 6
  · rw [h6, show gateProd 6 = 30030 by decide +kernel] at hprod
    apply reach_mask hn hq hL hg (from_mask (m := 7) (show 6000 ≤ n by omega))
      (interval6Hits htwo h6.le)
    rw [endpointMask6000]
    exact terminal6Hits htwo h6.le
  by_cases h7 : (2*L).primeFactors.card = 7
  · rw [h7, show gateProd 7 = 510510 by decide +kernel] at hprod
    have h3 : 3 ∣ 2*L := Classical.byContradiction fun h => hbig (analyticGate7 hn hL h7 h)
    have h6' : 6 ∣ 2*L :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) htwo h3
    apply reach_mask hn hq hL hg (from_mask (m := 9) (show 13000 ≤ n by omega))
      (interval7Hits h6' h7.le)
    rw [endpointMask13000]
    exact terminal7Hits h6' h7.le
  have h8 : (2*L).primeFactors.card = 8 := by omega
  rw [h8, show gateProd 8 = 9699690 by decide +kernel] at hprod
  have hsmall : ¬ (¬ 3 ∣ 2*L ∨ ¬ 5 ∣ 2*L ∨ ¬ 7 ∣ 2*L) :=
    fun h => hbig (analyticGate8 hn hL h8 h)
  simp only [not_or, not_not] at hsmall
  obtain ⟨hd3, hd5, hd7⟩ := hsmall
  have h6' : 6 ∣ 2*L :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) htwo hd3
  have h30 : 30 ∣ 2*L :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 6 5) h6' hd5
  have h210 : 210 ∣ 2*L :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 30 7) h30 hd7
  apply reach_mask hn hq hL hg (from_mask (m := 11) (show 19000 ≤ n by omega))
    (interval8Hits h210 h8.le)
  rw [endpointMask19000]
  exact terminal8Hits h210 h8.le

end Phase327

theorem OMA.solution : OMA.R_oeis_a327701_R2.H1 := by
  intro n hn hp hq R L inst g hg
  exact Phase327.all_phases (L := L) (g := g) hn hp hq rfl hg
