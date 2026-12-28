import OMAReductions.R_oeis_a280074_R2_H3_R1

-- Reduction oeis-a280074.R2.H3.R1.H2.R1 of step oeis-a280074.R2.H3.R1.H2
-- Credit: @Cameron-Lyons

/-!
# Fourth powers in an interval of eight integers

Credit to @Cameron-Lyons. This continues the reduction of @William7743
for the fourth powers in @ddanila's R2 for https://oeis.org/A280074.
We use the parent reduction's sorting and size lemmas.

Selecting one fourth power per position gives distinct prime bases.
For a large second-largest base p we keep only two positions, together
with evidence of three other primes at least 7 near the largest
multiple. This allows a pair sieve and a gcd filter. For smaller p
we instead enumerate the six lower bases by lifting congruences
and leave the largest base for a final divisibility test. We divide
that finite verification into three intervals to bound checking time.
-/

namespace OMA.R_oeis_a280074_R2_H3_R1_H2_R1

open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2_H3_R1 (lower sorted cap)
open OMA.R_oeis_a280074_R2 (member)

/-- Above the cutoff it suffices to use only five of the eight prime powers. -/
def H1 : Prop :=
  ∀ p q x y : ℕ, p.Prime → q.Prime → 313 ≤ p → p < q → q ≤ 250018 →
    0 < x → x ≤ 15629706728408103441375 → 7 ≤ y → y ≤ 15629706728408103441375 →
    p^4 ∣ x → q^4 ∣ y → x ≤ y+7 → y ≤ x+7 → x ≠ y →
    (∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 7 ≤ a ∧ 11 ≤ b ∧ 13 ≤ c ∧
      a < b ∧ b < c ∧ c < p ∧
      (∃ w, a^4 ∣ w ∧ w ≠ y ∧ w ≤ y+7 ∧ y ≤ w+7) ∧
      (∃ w, b^4 ∣ w ∧ w ≠ y ∧ w ≤ y+7 ∧ y ≤ w+7) ∧
      (∃ w, c^4 ∣ w ∧ w ≠ y ∧ w ≤ y+7 ∧ y ≤ w+7)) → False

/-- The second-largest selected prime is in [17, 83). -/
def H2 : Prop :=
  ∀ (k : ℕ) (v : Fin 8 → ℕ) (f : Fin 8 → Fin 8),
    k + 7 ≤ 15629706728408103441375 →
    StrictMono v → Function.Injective f → (∀ i, (v i).Prime) →
    (∀ i, v i ^ 4 ∣ k + (f i).val) →
    17 ≤ v 6 → v 6 < 83 → v 7 ≤ 250018 → False

/-- The second-largest selected prime is in [83, 173). -/
def H3 : Prop :=
  ∀ (k : ℕ) (v : Fin 8 → ℕ) (f : Fin 8 → Fin 8),
    k + 7 ≤ 15629706728408103441375 →
    StrictMono v → Function.Injective f → (∀ i, (v i).Prime) →
    (∀ i, v i ^ 4 ∣ k + (f i).val) →
    83 ≤ v 6 → v 6 < 173 → v 7 ≤ 250018 → False

/-- The second-largest selected prime is in [173, 313). -/
def H4 : Prop :=
  ∀ (k : ℕ) (v : Fin 8 → ℕ) (f : Fin 8 → Fin 8),
    k + 7 ≤ 15629706728408103441375 →
    StrictMono v → Function.Injective f → (∀ i, (v i).Prime) →
    (∀ i, v i ^ 4 ∣ k + (f i).val) →
    173 ≤ v 6 → v 6 < 313 → v 7 ≤ 250018 → False

lemma distinct {x y m : ℕ} (hm : 7 < m) (h1 : x ≤ y+7) (h2 : y ≤ x+7)
    (ne : x ≠ y) (hy : m ∣ y) : ¬ m ∣ x := by
  intro hx
  rcases lt_or_gt_of_ne ne with h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hx hy)
    omega

lemma big {p : ℕ} (hp : p.Prime) : 7 < p^4 :=
  lt_of_lt_of_le (by decide : 7 < 2^4) (Nat.pow_le_pow_left hp.two_le 4)

set_option maxHeartbeats 1800000 in
lemma no_run (large : H1) (s₁ : H2) (s₂ : H3) (s₃ : H4)
    {k : ℕ} (pos : 1 ≤ k) (hi : k+7 ≤ 15629706728408103441375)
    (data : ∀ i : Fin 8, ∃ p : ℕ, p.Prime ∧ p^4 ∣ k+i.val ∧
      4*p^4 ≤ 15629706728408103441375) : False := by
  choose p hp hd hc using data
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    have h := hd i
    rw [eq] at h
    apply distinct (big (hp j)) (x:=k+i.val) (y:=k+j.val)
      (by omega) (by omega) _ (hd j) h
    intro hne
    exact ne (Fin.ext (by omega))
  obtain ⟨u,inc⟩ := sorted p inj
  let v := fun i => p (u i)
  let x := fun i => k+(u i).val
  have strict : StrictMono v := inc
  have ui : Function.Injective u := fun _ _ h => strict.injective (congrArg p h)
  have prime (i) : Nat.Prime (v i) := hp (u i)
  have div (i) : v i ^ 4 ∣ x i := hd (u i)
  have capx (i) : x i ≤ 15629706728408103441375 := by unfold x; omega
  have near (i j) : x i ≤ x j + 7 := by unfold x; omega
  have diff (i j) (h : i < j) : x i ≠ x j := by
    intro eq
    exact h.ne (ui (Fin.ext (Nat.add_left_cancel eq)))
  have last : v 7 ≤ 250018 := by
    by_contra! bad
    have lo := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left bad 4)
    exact (by decide : ¬ (4*250019^4 ≤ 15629706728408103441375)) (lo.trans (hc (u 7)))
  have l6 : 17 ≤ v 6 := lower v strict prime 6
  by_cases low : v 6 < 83
  · exact s₁ k v u hi strict ui prime div l6 low last
  by_cases mid : v 6 < 173
  · exact s₂ k v u hi strict ui prime div (by omega) mid last
  by_cases endSmall : v 6 < 313
  · exact s₃ k v u hi strict ui prime div (by omega) endSmall last
  have strong := Nat.le_of_dvd (by unfold x;omega : 0 < x 7) (div 7)
  have ylo := (big (prime 7)).le.trans strong
  apply large (v 6) (v 7) (x 6) (x 7) (prime 6) (prime 7) (by omega)
    (strict (by decide)) last (by unfold x;omega) (capx 6) ylo (capx 7)
    (div 6) (div 7) (near 6 7) (near 7 6) (diff 6 7 (by decide))
  exact ⟨v 3,v 4,v 5,prime 3,prime 4,prime 5,lower v strict prime 3,
    lower v strict prime 4,lower v strict prime 5,strict (by decide),
    strict (by decide),strict (by decide),
    ⟨x 3,div 3,diff 3 7 (by decide),near 3 7,near 7 3⟩,
    ⟨x 4,div 4,diff 4 7 (by decide),near 4 7,near 7 4⟩,
    ⟨x 5,div 5,diff 5 7 (by decide),near 5 7,near 7 5⟩⟩

lemma no_orders (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4)
    {k : ℕ} (pos : 1 ≤ k) (hi : k < 15629706728408103441368)
    (orders : ∀ i : Fin 8, 2 ∈ sig (k+i.val) ∧ 4 ∈ sig (k+i.val)) : False := by
  apply no_run h₁ h₂ h₃ h₄ pos (by omega)
  intro i
  obtain ⟨r,hr,eq⟩ := member (orders i).2
  have b := cap (by omega : 0 < k + i.val) (by decide : 3 ≤ 4) hr eq (member (orders i).1)
  exact ⟨r,hr,(hr.pow_dvd_iff_le_factorization (by omega)).mpr eq.ge,b.trans (by omega)⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a280074_R2_H3_R1.H2 := by
  intro h₁ h₂ h₃ h₄ p f _ _ _ co l _
  dsimp only
  intro positive upper _ orders
  exact (no_orders h₁ h₂ h₃ h₄ positive upper orders).elim

end OMA.R_oeis_a280074_R2_H3_R1_H2_R1
