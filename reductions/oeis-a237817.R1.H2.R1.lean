import OMAReductions.R_oeis_a237817_R1

-- Reduction oeis-a237817.R1.H2.R1 of step oeis-a237817.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a237817_R1_H2_R1

open OMA.S_oeis_a237817

-- The parent reduction by @ToshikiShimizu separates the tail of Sun's
-- conjecture, formalized by @JeremyDevs. The finite proof in
-- proofs/oeis-a237817.R1.H1.lean uses constant values of r on short bands.
-- Here we use all bands at once. Put X = 2^k and h = floor(k^2 / 5) + 2.
-- The two estimates below were tested by sieve for 13 ≤ k ≤ 29.

-- Count x below 2X for which there is no prime in [x-h,x].
-- This includes x = 0,1 and only the excess over h in each run of nonprimes.
def H1 : Prop :=
  ∀ k : ℕ, 13 ≤ k →
    {x : ℕ | x < 2 * 2^k ∧
      ∀ p : ℕ, p.Prime → p ≤ x → p + (k^2 / 5 + 2) < x}.ncard ≤ 2^k / k^2

-- For each rank q starting a twin pair take the length of the interval
-- on which r = q, clipped to [0,X]. Sum its excess over h, discarding
-- negative contributions individually by natural subtraction.
def H2 : Prop :=
  ∀ k : ℕ, 13 ≤ k →
    2^k / k^2 <
      ∑ q ∈ (Finset.range (r (2^k)+1)).filter (fun q => q.Prime ∧ (q+2).Prime),
        ({m : ℕ | m ≤ 2^k ∧ r m = q}.ncard - (k^2 / 5 + 2))

lemma r_mono : Monotone r := by
  intro u v huv
  unfold r
  refine Set.ncard_le_ncard ?_ ((Set.finite_Iic v).subset fun _ h => h.1)
  exact fun q h => ⟨h.1.trans huv, h.2⟩

lemma r_zero : r 0 = 0 := by
  have he : {q : ℕ | q ≤ 0 ∧ q.Prime ∧ (q+2).Prime} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro q h
    exact h.2.1.ne_zero (Nat.eq_zero_of_le_zero h.1)
  rw [r, he, Set.ncard_empty]

-- Only the last h points of any one rank can change rank within h steps.
-- Distinct points lost this way have distinct residues modulo h.
lemma trim_rank (q X h : ℕ) (hh : 0 < h) :
    {m : ℕ | m ≤ X ∧ r m = q}.ncard - h ≤
      {m : ℕ | m ≤ X ∧ r m = q ∧ r (m+h) = q}.ncard := by
  let E := {m : ℕ | m ≤ X ∧ r m = q ∧ q < r (m+h)}
  let D := {m : ℕ | m ≤ X ∧ r m = q ∧ r (m+h) = q}
  have fe : E.Finite := (Set.finite_Iic X).subset fun _ e => e.1
  have fd : D.Finite := (Set.finite_Iic X).subset fun _ e => e.1
  have lost : E.ncard ≤ h := by
    have him : Set.MapsTo (fun m => m % h) E (Set.Iio h) := fun m _ => Nat.mod_lt m hh
    have inj : Set.InjOn (fun m => m % h) E := by
      intro m hm n hn he
      have em : m ≡ n [MOD h] := he
      have upper : m < n + h := by
        by_contra! hc
        exact (hn.2.2.trans_le ((r_mono hc).trans_eq hm.2.1)).false
      have lower : n < m + h := by
        by_contra! hc
        exact (hm.2.2.trans_le ((r_mono hc).trans_eq hn.2.1)).false
      exact le_antisymm (em.le_of_lt_add upper) (em.symm.le_of_lt_add lower)
    simpa using Set.ncard_le_ncard_of_injOn _ him inj (Set.finite_Iio h)
  have sub : {m : ℕ | m ≤ X ∧ r m = q} ⊆ D ∪ E := by
    rintro m ⟨hm,he⟩
    rcases (he ▸ r_mono (Nat.le_add_right m h) : q ≤ r (m+h)).eq_or_lt with e|e
    · exact Or.inl ⟨hm,he,e.symm⟩
    · exact Or.inr ⟨hm,he,e⟩
  exact Nat.sub_le_iff_le_add.mpr ((Set.ncard_le_ncard sub (fd.union fe)).trans
    ((Set.ncard_union_le D E).trans (Nat.add_le_add_left lost _)))

-- Sum over the admissible ranks. Every point counted on the right has
-- constant rank on the entire forward interval of length h.
lemma trim_sum (X h : ℕ) (hh : 0 < h) :
    (∑ q ∈ (Finset.range (r X+1)).filter (fun q => q.Prime ∧ (q+2).Prime),
      ({m : ℕ | m ≤ X ∧ r m = q}.ncard - h)) ≤
    {m : ℕ | m ≤ X ∧ (r m).Prime ∧ (r m+2).Prime ∧ r (m+h) = r m}.ncard := by
  let D := {m : ℕ | m ≤ X ∧ (r m).Prime ∧ (r m+2).Prime ∧ r (m+h) = r m}
  let I := (Finset.range (r X+1)).filter (fun q => q.Prime ∧ (q+2).Prime)
  have fd : D.Finite := (Set.finite_Iic X).subset fun _ e => e.1
  have image : Set.MapsTo r ↑fd.toFinset ↑I := by
    intro m hm
    have h : m ∈ D := fd.mem_toFinset.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (r_mono h.1)),
      h.2.1, h.2.2.1⟩
  rw [Set.ncard_eq_toFinset_card D fd, Finset.card_eq_sum_card_fiberwise image]
  apply Finset.sum_le_sum
  intro q hq
  have hprime := (Finset.mem_filter.mp hq).2
  refine (trim_rank q X h hh).trans ?_
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro m ⟨hm,he,hf⟩
  refine Finset.mem_filter.mpr ⟨fd.mem_toFinset.mpr ?_,he⟩
  exact ⟨hm,he.symm ▸ hprime.1, by rw [he]; exact hprime.2, hf.trans he.symm⟩

-- Reflect a stable point m to x = n-m. If x is not exceptional in H1,
-- a nearby prime p gives a witness since m ≤ n-p ≤ m+h. A single
-- witness can account for at most h+1 different values of m.
lemma weighted_bound (X h n : ℕ) (hh : 0 < h) (hlo : X ≤ n) (hhi : n < 2*X) :
    (∑ q ∈ (Finset.range (r X+1)).filter (fun q => q.Prime ∧ (q+2).Prime),
      ({m : ℕ | m ≤ X ∧ r m = q}.ncard - h)) ≤
      {x : ℕ | x < 2*X ∧ ∀ p : ℕ, p.Prime → p ≤ x → p+h < x}.ncard +
       a n * (h+1) := by
  let A := {m : ℕ | m ≤ X ∧ (r m).Prime ∧ (r m+2).Prime ∧ r (m+h) = r m}
  let B := {x : ℕ | x < 2*X ∧ ∀ p : ℕ, p.Prime → p ≤ x → p+h < x}
  let W := {p : ℕ | p.Prime ∧ p < n ∧ (r (n-p)).Prime ∧ (r (n-p)+2).Prime}
  let back : ℕ → ℕ := fun x => n-x
  let window : ℕ × ℕ → ℕ := fun v => n-v.1-v.2
  have fb : B.Finite := (Set.finite_Iio (2*X)).subset fun _ v => v.1
  have fw : W.Finite := (Set.finite_Iio n).subset fun _ v => v.2.1
  have ft := fw.prod (Set.finite_Iic h)
  have hs : A ⊆ back '' B ∪ window '' (W ×ˢ Set.Iic h) := by
    rintro m ⟨hm,hp,hp',e⟩
    by_cases hg : ∀ p : ℕ, p.Prime → p ≤ n-m → p+h < n-m
    · exact Or.inl ⟨n-m, ⟨by omega,hg⟩, by dsimp [back]; omega⟩
    push Not at hg
    obtain ⟨q,hq,hqn,hqa⟩ := hg
    have hmp : 0 < m := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, r_zero] at hp
      exact Nat.not_prime_zero hp
    have er : r (n-q) = r m :=
      le_antisymm ((r_mono (by omega : n-q ≤ m+h)).trans_eq e)
        (r_mono (by omega : m ≤ n-q))
    have hqw : q ∈ W := by
      exact ⟨hq,by omega,by rw [er]; exact hp, by rw [er]; exact hp'⟩
    exact Or.inr ⟨(q,n-q-m), ⟨hqw, show n-q-m ≤ h by omega⟩, by dsimp [window]; omega⟩
  have hcard : (W ×ˢ Set.Iic h).ncard = a n * (h+1) := by
    rw [Set.ncard_prod, Set.ncard_Iic_nat]
    rfl
  refine (trim_sum X h hh).trans ?_
  refine (Set.ncard_le_ncard hs ((fb.image back).union (ft.image window))).trans ?_
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_image_le fb) ?_)
  exact (Set.ncard_image_le ft).trans_eq hcard

theorem main : H1 → H2 → OMA.R_oeis_a237817_R1.H2 := by
  intro h₁ h₂ n hn
  let k := Nat.log 2 n
  have hk : 13 ≤ k := by
    have hh := Nat.log_mono_right (b:=2) (show 2^13 ≤ n by omega)
    rwa [Nat.log_pow (by decide : 1 < 2)] at hh
  have hlo : 2^k ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhi : n < 2 * 2^k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rwa [pow_succ, Nat.mul_comm] at h
  have bound := weighted_bound (2^k) (k^2 / 5 + 2) n (by omega) hlo hhi
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, zero_mul, add_zero] at bound
  exact (h₂ k hk).not_ge (bound.trans (h₁ k hk))

end OMA.R_oeis_a237817_R1_H2_R1
