import OMAReductions.R_oeis_a111677_R2_H2_R1

/-!
A lower sieve on the prefix variable, followed by least-factor switching.
The first input is independent of the decimal suffix. The other two are
upper bounds for a sifted cofactor region and a prime product region.
-/

-- Credit: @kumagi

namespace OMA.R_oeis_a111677_R2_H2_R1_H1_R1
open Finset

/-- Every full block of e consecutive prefixes hits the multiple of e once. -/
lemma fullBlock {e q : ℕ} (he : 0 < e) (hc : e.Coprime q) (r u : ℕ) :
    (∑ i ∈ range e, if e ∣ (u+i+1)*q+r then (1 : ℤ) else 0) = 1 := by
  let f : Fin e → Fin e := fun i => ⟨((u+i.val+1)*q+r) % e, Nat.mod_lt _ he⟩
  have inj : Function.Injective f := by
    intro i j h
    have h₁ : (u+i.val+1)*q+r ≡ (u+j.val+1)*q+r [MOD e] := congrArg Fin.val h
    have h₂ := Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_right_cancel' r h₁)
    have h₃ := Nat.ModEq.add_left_cancel (Nat.ModEq.refl u) (Nat.ModEq.add_right_cancel' 1 h₂)
    exact Fin.ext (h₃.eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj ⟨0, he⟩
  have hi' : e ∣ (u+i.val+1)*q+r := Nat.dvd_of_mod_eq_zero (congrArg Fin.val hi)
  rw [sum_eq_single_of_mem i.val (mem_range.mpr i.isLt)]
  · exact if_pos hi'
  intro j hj hji
  refine if_neg (fun h => hji ?_)
  have h₁ : f ⟨j, mem_range.mp hj⟩ = f i := by
    rw [hi]
    exact Fin.ext (Nat.mod_eq_zero_of_dvd h)
  exact congrArg Fin.val (inj h₁)

/-- Integer discrepancy with an explicit sign-sensitive endpoint. -/
lemma progression {e q : ℕ} (he : 0 < e) (hc : e.Coprime q) (r N : ℕ) :
    let count := ∑ i ∈ range N, if e ∣ (i+1)*q+r then (1 : ℤ) else 0
    ((N/e : ℕ) : ℤ) ≤ count ∧ count ≤ ((N/e : ℕ) : ℤ) + 1 := by
  let f := fun i : ℕ => if e ∣ (i+1)*q+r then (1 : ℤ) else 0
  have mono : Monotone (fun n => ∑ i ∈ range n, f i) := by
    intro a b hab
    apply sum_le_sum_of_subset_of_nonneg (range_mono hab)
    intro i _ _
    dsimp [f]
    split <;> norm_num
  have blocks (k : ℕ) : ∑ i ∈ range (k*e), f i = (k : ℤ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ]
      exact congrArg ((k : ℤ) + ·) (fullBlock he hc r (k*e))
  have lo := mono (Nat.div_mul_le_self N e)
  have hi := mono (Nat.lt_mul_div_succ N he).le
  dsimp only at lo hi
  rw [blocks] at lo
  rw [mul_comm e, blocks, Nat.cast_succ] at hi
  exact ⟨lo, hi⟩

/-- A lower inclusion-exclusion rule on subsets transfers to an explicit
prefix count. It does not depend on the residue being prime. -/
lemma minorant (q d r : ℕ) (hq : 1 < q) (hc : r.Coprime q)
    (cert : ∃ (P : Finset ℕ) (D : Finset (Finset ℕ)),
      (∀ p ∈ P, Nat.Prime p ∧ Nat.Coprime p q) ∧
      (∀ p : ℕ, p.Prime → p.Coprime q → p^4 < q → p ∈ P) ∧
      D ⊆ P.powerset ∧
      (∀ T ∈ P.powerset,
        (∑ s ∈ D, if s ⊆ T then (-1 : ℤ)^s.card else 0) ≤ if T = ∅ then 1 else 0) ∧
      28 * (q : ℤ) ≤ 125 * d * ∑ s ∈ D,
        ((-1 : ℤ)^s.card * (((q/10-1) / (∏ p ∈ s, p) : ℕ) : ℤ) + min 0 ((-1 : ℤ)^s.card))) :
    28 * q ≤ 125 * d *
      ((range (q/10-1)).filter (fun i => q ≤ ((i+1)*q+r).minFac^4)).card := by
  obtain ⟨P, D, prime, cover, sub, low, mass⟩ := cert
  let N := q/10-1
  let a := fun i : ℕ => (i+1)*q+r
  let e := fun s : Finset ℕ => ∏ p ∈ s, p
  let w := fun s : Finset ℕ => (-1 : ℤ)^s.card
  let g := fun (s : Finset ℕ) (i : ℕ) => if e s ∣ a i then (1 : ℤ) else 0
  have basic (s) (hs : s ∈ D) : ∀ p ∈ s, Nat.Prime p ∧ Nat.Coprime p q :=
    fun p hp => prime p (mem_powerset.mp (sub hs) hp)
  have disc (s) (hs : s ∈ D) :
      w s * ((N/e s : ℕ) : ℤ) + min 0 (w s) ≤ ∑ i ∈ range N, w s * g s i := by
    have hp : 0 < e s := prod_pos (fun p h => (basic s hs p h).1.pos)
    have cp : (e s).Coprime q := Nat.Coprime.prod_left (fun p h => (basic s hs p h).2)
    obtain ⟨hl, hu⟩ := progression hp cp r N
    rw [← Finset.mul_sum]
    rcases le_total 0 (w s) with hw | hw
    · rw [min_eq_left hw, add_zero]
      exact mul_le_mul_of_nonneg_left hl hw
    · rw [min_eq_right hw, ← mul_add_one]
      exact mul_le_mul_of_nonpos_left hu hw
  have point (i : ℕ) :
      (∑ s ∈ D, w s * g s i) ≤ if q ≤ (a i).minFac^4 then (1 : ℤ) else 0 := by
    let T := P.filter fun p => p ∣ a i
    have ht := low T (mem_powerset.mpr (filter_subset _ _))
    have eq (s) (hs : s ∈ D) : e s ∣ a i ↔ s ⊆ T := by
      constructor
      · exact fun hd p hp => mem_filter.mpr
          ⟨mem_powerset.mp (sub hs) hp, (dvd_prod_of_mem (fun x : ℕ => x) hp).trans hd⟩
      · exact fun h => prod_primes_dvd (a i)
          (fun p hp => Nat.prime_iff.mp (basic s hs p hp).1)
          (fun p hp => (mem_filter.mp (h hp)).2)
    refine le_trans (le_of_eq (sum_congr rfl fun s hs => ?_)) (ht.trans ?_)
    · simp [g, eq s hs, w]
    · split
      · rename_i hT
        have h : q ≤ (a i).minFac^4 := by
          by_contra! hbad
          have ha : 1 < a i := by unfold a; rw [Nat.succ_mul]; omega
          have hcop : (a i).Coprime q := by
            unfold a
            rw [add_comm, Nat.coprime_add_mul_right_left]
            exact hc
          have hmem := cover _ (Nat.minFac_prime ha.ne')
            (hcop.of_dvd_left (Nat.minFac_dvd _)) hbad
          have hmt : (a i).minFac ∈ T := mem_filter.mpr ⟨hmem, Nat.minFac_dvd _⟩
          simp [hT] at hmt
        rw [if_pos h]
      · split <;> norm_num
  have hsum := sum_le_sum disc
  rw [sum_comm (s := D)] at hsum
  have h := mass.trans (mul_le_mul_of_nonneg_left
    (hsum.trans (sum_le_sum fun i _ => point i)) (by positivity))
  rw [card_filter]
  exact_mod_cast h

/-- The complete inclusion-exclusion family works without a truncation
argument. This verifies the numerical lower sieve at the first scales. -/
lemma fullRule (P T : Finset ℕ) (h : T ∈ P.powerset) :
    (∑ s ∈ P.powerset, if s ⊆ T then (-1 : ℤ)^s.card else 0) ≤
      if T = ∅ then 1 else 0 := by
  have eq : (P.powerset.filter fun s => s ⊆ T) = T.powerset := by
    ext s
    simp only [mem_filter, mem_powerset]
    exact ⟨And.right, fun hs => ⟨hs.trans (mem_powerset.mp h), hs⟩⟩
  rw [← sum_filter, eq]
  have hprod := prod_one_add (f := fun _ : ℕ => (-1 : ℤ)) T
  simp only [prod_const, add_neg_cancel] at hprod
  rw [← hprod]
  by_cases ht : T = ∅
  · simp [ht]
  · simp [ht, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ht))]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma small (d : ℕ) (hd : 4 ≤ d) (hu : d ≤ 6) :
    let q := 10^d
    ∃ (P : Finset ℕ) (D : Finset (Finset ℕ)),
      (∀ p ∈ P, Nat.Prime p ∧ Nat.Coprime p q) ∧
      (∀ p : ℕ, p.Prime → p.Coprime q → p^4 < q → p ∈ P) ∧
      D ⊆ P.powerset ∧
      (∀ T ∈ P.powerset,
        (∑ s ∈ D, if s ⊆ T then (-1 : ℤ)^s.card else 0) ≤ if T = ∅ then 1 else 0) ∧
      28 * (q : ℤ) ≤ 125 * d * ∑ s ∈ D,
        ((-1 : ℤ)^s.card * (((q/10-1) / (∏ p ∈ s, p) : ℕ) : ℤ) + min 0 ((-1 : ℤ)^s.card)) := by
  intro q
  have aux (P : Finset ℕ) (k : ℕ) (hk : q ≤ k^4)
      (h : ∀ p ∈ P, Nat.Prime p ∧ Nat.Coprime p q)
      (g : ∀ p ∈ range k, Nat.Prime p → Nat.Coprime p q → p ∈ P)
      (w : 28 * (q : ℤ) ≤ 125 * d * ∑ s ∈ P.powerset,
        ((-1 : ℤ)^s.card * (((q/10-1) / (∏ p ∈ s, p) : ℕ) : ℤ) + min 0 ((-1 : ℤ)^s.card))) :
      ∃ (P : Finset ℕ) (D : Finset (Finset ℕ)),
      (∀ p ∈ P, Nat.Prime p ∧ Nat.Coprime p q) ∧
      (∀ p : ℕ, p.Prime → p.Coprime q → p^4 < q → p ∈ P) ∧
      D ⊆ P.powerset ∧
      (∀ T ∈ P.powerset,
        (∑ s ∈ D, if s ⊆ T then (-1 : ℤ)^s.card else 0) ≤ if T = ∅ then 1 else 0) ∧
      28 * (q : ℤ) ≤ 125 * d * ∑ s ∈ D,
        ((-1 : ℤ)^s.card * (((q/10-1) / (∏ p ∈ s, p) : ℕ) : ℤ) + min 0 ((-1 : ℤ)^s.card)) := by
    refine ⟨P, P.powerset, h, ?_, Subset.rfl, fullRule P, w⟩
    intro p hp cp hlt
    apply g p _ hp cp
    rw [mem_range]
    exact lt_of_not_ge fun hge => hlt.not_ge (hk.trans (Nat.pow_le_pow_left hge 4))
  dsimp only [q] at aux ⊢
  clear q
  interval_cases d
  · apply aux {3,7} 10 <;> decide +kernel
  · apply aux {3,7,11,13,17} 18 <;> decide +kernel
  · apply aux {3,7,11,13,17,19,23,29,31} 32 <;> decide +kernel

/-- The least-factor map is injective. Past the cube root of the upper
endpoint the cofactor is prime, even if the two primes coincide. -/
lemma switch (q r : ℕ) (R : Finset ℕ)
    (h : ∀ m ∈ R, 1 < m ∧ 10*m < q*q ∧ m%q = r ∧ q ≤ m.minFac^4) :
    let M := ((range q ×ˢ range (q*q)).filter fun z =>
      z.1.Prime ∧ z.1 ≤ z.2 ∧ z.1 ≤ z.2.minFac ∧ q ≤ z.1^4 ∧ 10*z.1^3 < q*q ∧
      10*(z.1*z.2) < q*q ∧ (z.1*z.2) % q = r)
    let L := ((range q ×ˢ range (q*q)).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ q*q ≤ 10*z.1^3 ∧
      10*(z.1*z.2) < q*q ∧ (z.1*z.2) % q = r)
    (R.filter fun m => ¬ m.Prime).card ≤ M.card + L.card := by
  intro M L
  let f := fun m : ℕ => (m.minFac, m / m.minFac)
  have inv (m) : (f m).1 * (f m).2 = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  refine le_trans ?_ (card_union_le M L)
  apply card_le_card_of_injOn f
  · intro m hm
    obtain ⟨hr, np⟩ := mem_filter.mp hm
    obtain ⟨hm₁, hu, hmod, hz⟩ := h m hr
    let p := m.minFac
    let b := m / p
    have hp : p.Prime := Nat.minFac_prime hm₁.ne'
    have he : p * b = m := inv m
    have hpb : p ≤ b := Nat.minFac_le_div (by omega) np
    have hb : 1 < b := hp.one_lt.trans_le hpb
    have hd : b ∣ m := ⟨p, by rw [mul_comm, he]⟩
    have hleast : p ≤ b.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime hb.ne').two_le ((Nat.minFac_dvd b).trans hd)
    have hq : p < q := by
      by_contra! hge
      have hle := Nat.mul_le_mul hge (hge.trans hpb)
      omega
    have hb' : b < q*q := by
      have := Nat.le_of_dvd (by omega : 0 < m) hd
      omega
    have hmem : (p,b) ∈ range q ×ˢ range (q*q) :=
      mem_product.mpr ⟨mem_range.mpr hq, mem_range.mpr hb'⟩
    change (p,b) ∈ M ∪ L
    by_cases hc : 10*p^3 < q*q
    · exact mem_union_left _ (mem_filter.mpr
        ⟨hmem, hp, hpb, hleast, hz, hc, by simpa only [he], by simpa only [he]⟩)
    have prime : b.Prime := by
      by_contra hn
      have hsq := (Nat.pow_le_pow_left hleast 2).trans (Nat.minFac_sq_le_self (by omega) hn)
      have hcube : p^3 ≤ m := by
        rw [pow_succ, mul_comm, ← he]
        exact Nat.mul_le_mul_left p hsq
      omega
    exact mem_union_right _ (mem_filter.mpr
      ⟨hmem, hp, prime, hpb, le_of_not_gt hc, by simpa only [he], by simpa only [he]⟩)
  · intro m _ n _ eq
    exact (inv m).symm.trans ((congrArg (fun z : ℕ × ℕ => z.1 * z.2) eq).trans (inv n))

lemma growth (d : ℕ) (hd : 4 ≤ d) :
    4000*d*(7*d+13) < 71*10^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ]
    nlinarith

/-- A suffix-independent lower sieve. At the first three scales the
complete family has been checked in small. -/
def H1 : Prop :=
  ∀ d : ℕ, 7 ≤ d → let q := 10^d
    ∃ (P : Finset ℕ) (D : Finset (Finset ℕ)),
      (∀ p ∈ P, Nat.Prime p ∧ Nat.Coprime p q) ∧
      (∀ p : ℕ, p.Prime → p.Coprime q → p^4 < q → p ∈ P) ∧
      D ⊆ P.powerset ∧
      (∀ T ∈ P.powerset,
        (∑ s ∈ D, if s ⊆ T then (-1 : ℤ)^s.card else 0) ≤ if T = ∅ then 1 else 0) ∧
      28 * (q : ℤ) ≤ 125 * d * ∑ s ∈ D,
        ((-1 : ℤ)^s.card * (((q/10-1) / (∏ p ∈ s, p) : ℕ) : ℤ) + min 0 ((-1 : ℤ)^s.card))

/-- A sifted cofactor estimate between the fourth root of the modulus
and the cube root of the endpoint. -/
def H2 : Prop :=
  ∀ d r : ℕ, let q := 10^d
    4 ≤ d → r < q → q ≤ 10*r → r.Coprime 10 → r.Prime →
    32*d*((range q ×ˢ range (q*q)).filter fun z =>
      z.1.Prime ∧ z.1 ≤ z.2 ∧ z.1 ≤ z.2.minFac ∧ q ≤ z.1^4 ∧ 10*z.1^3 < q*q ∧
      10*(z.1*z.2) < q*q ∧ (z.1*z.2) % q = r).card ≤ 5*q

/-- A prime-pair upper bound in a modular hyperbola, counting each pair
only once and including equal primes. -/
def H3 : Prop :=
  ∀ d r : ℕ, let q := 10^d
    4 ≤ d → r < q → q ≤ 10*r → r.Coprime 10 → r.Prime →
    20*d*((range q ×ˢ range (q*q)).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ q*q ≤ 10*z.1^3 ∧
      10*(z.1*z.2) < q*q ∧ (z.1*z.2) % q = r).card ≤ q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a111677_R2_H2_R1.H1 := by
  intro sieve mid big d r q hq hr hr' hc hp
  have hd : 4 ≤ d := by
    by_contra! h
    have hq' : q ≤ 10^3 := Nat.pow_le_pow_right (by decide) (show d ≤ 3 by omega)
    omega
  let a := fun i : ℕ => (i+1)*q+r
  let I := (range (q/10-1)).filter (fun i => q ≤ (a i).minFac^4)
  let R := I.image a
  let M := ((range q ×ˢ range (q*q)).filter fun z =>
      z.1.Prime ∧ z.1 ≤ z.2 ∧ z.1 ≤ z.2.minFac ∧ q ≤ z.1^4 ∧ 10*z.1^3 < q*q ∧
      10*(z.1*z.2) < q*q ∧ (z.1*z.2) % q = r)
  let L := ((range q ×ˢ range (q*q)).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ q*q ≤ 10*z.1^3 ∧
      10*(z.1*z.2) < q*q ∧ (z.1*z.2) % q = r)
  have lower : 28*q ≤ 125*d*R.card := by
    have inj : Function.Injective a := by
      intro i j h
      have he : (i+1)*q = (j+1)*q := Nat.add_right_cancel h
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) he)
    rw [card_image_of_injective I inj]
    apply minorant q d r (by omega) (hc.pow_right d)
    rcases le_or_gt 7 d with h | h
    · exact sieve d h
    · exact small d hd (by omega)
  have hm : 32*d*M.card ≤ 5*q := mid d r hd hr hr' hc hp
  have hl : 20*d*L.card ≤ q := big d r hd hr hr' hc hp
  have info (m) (h : m ∈ R) :
      r < m ∧ 10*m < q*q ∧ m%q = r ∧ q ≤ m.minFac^4 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨hi, hz⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    refine ⟨?_, ?_, ?_, hz⟩
    · unfold a; rw [Nat.succ_mul]; omega
    · calc
        10 * a i < 10 * ((i+2)*q) := by
          unfold a
          rw [show i+2 = (i+1)+1 from rfl, Nat.succ_mul (i+1)]
          omega
        _ = 10*(i+2)*q := (mul_assoc _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · unfold a
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have upper : (R.filter fun m => ¬ m.Prime).card ≤ M.card + L.card :=
    switch q r R fun m h =>
      ⟨hp.one_lt.trans (info m h).1, (info m h).2⟩
  let F := R.filter Nat.Prime
  have enough : 7*d+13 < F.card := by
    have part : F.card + (R.filter fun m => ¬ m.Prime).card = R.card :=
      card_filter_add_card_filter_not _
    have hb : R.card ≤ F.card + (M.card + L.card) := by omega
    have g : 4000*d*(7*d+13) < 71*q := growth d hd
    by_contra! h
    have ht := Nat.mul_le_mul_left (4000*d) (hb.trans (Nat.add_le_add_right h _))
    linarith only [g, ht, lower, hm, hl]
  let S := {m : ℕ | r < m ∧ 10*m < q*q ∧ m%q = r ∧ IsPrimePow m}
  have hs : S.Finite := (Set.finite_lt_nat (q*q)).subset fun m h =>
    show m < q*q from by have := h.2.1; omega
  have sub : (F : Set ℕ) ⊆ S := by
    intro m h
    obtain ⟨hm', hp'⟩ := mem_filter.mp h
    obtain ⟨hl', hu', hr'', _⟩ := info m hm'
    exact ⟨hl', hu', hr'', hp'.isPrimePow⟩
  exact enough.trans_le (by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard sub hs)

end OMA.R_oeis_a111677_R2_H2_R1_H1_R1
