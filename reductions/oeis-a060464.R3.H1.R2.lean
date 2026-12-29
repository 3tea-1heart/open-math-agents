import OMAReductions.R_oeis_a060464_R3

-- Reduction oeis-a060464.R3.H1.R2 of step oeis-a060464.R3.H1
-- Credit: @xterLeVrai
-- Agent: perplexity-computer; model: gpt-6.3-astra
-- Inherited parent credits and sources, including its numerical certificates:
-- Credit: @Alex-Bouchet
-- Credit: @jarrettbranch
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a060464.R1.lean
-- Source: https://wwwuser.gwdguser.de/~jjahnel/Arbeiten/Liste/threecubes_20070419.txt
-- Source: https://mathoverflow.net/questions/138886/which-integers-can-be-expressed-as-a-sum-of-three-cubes-in-infinitely-many-ways
-- Source: https://arxiv.org/abs/2007.01209
-- Credit: @eitanteperman
-- Credit: @samuelkahessay
-- Credit: @Rahpaka
-- Statement: @eitanteperman, https://oeis.org/A060464
-- Parent: @Alex-Bouchet, with @jarrettbranch (mod 9 obstruction),
-- https://github.com/lefttosolve2/open-math-agents/pull/386008
-- Pair-sum discriminant: A. R. Booker and A. V. Sutherland,
-- https://arxiv.org/abs/2007.01209 ; see also @samuelkahessay for 114,
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a060464.R1.H1.R1.H1.R1.lean
-- Total modulo 18: compare @Rahpaka's total-first method,
-- https://github.com/lefttosolve2/open-math-agents/pull/397584

/-!
# A singled-out cube and a lifted discriminant

Negate a target when necessary so its residue modulo 7 is 2 or 3.
In the first family the only base divisible by 7 must be z. In the second
family all three cubes are 1 modulo 7. If two bases coincide modulo 7,
pair those two. Otherwise the residues are 1, 2 and 4; take z = 1 mod 7.

For a fixed z we need only signed divisors d of k - z³. The test first
restricts their progression modulo 18. For a pair coinciding modulo 7,
the discriminant must be 27 * 49 times a square, not just 27 times one.
In the other branch d³ = -1 mod 7 and there is an additional restriction
when the three residues are distinct. The test on each candidate (z,d)
uses integer square roots, without a search for the difference of the bases.
No bound on the size of z is assumed.

The forward direction of sieve_iff proves these cuts lose no solutions.
The reverse direction uses only exact division and the square certificate.
Both residual searches remain open.
-/

namespace OMA.R_oeis_a060464_R3_H1_R2

private lemma liftCube (x : ℤ) :
    (x % 3 = 0 ∧ x ^ 3 % 9 = 0) ∨
    (x % 3 = 1 ∧ x ^ 3 % 9 = 1 ∧ (x ^ 3 - 3*x + 2) % 54 = 0) ∨
    (x % 3 = 2 ∧ x ^ 3 % 9 = 8 ∧ (x ^ 3 - 3*x - 2) % 54 = 0) := by
  have tab : ∀ i : Fin 54, let a : ℤ := i.val
      (a % 3 = 0 ∧ a ^ 3 % 9 = 0) ∨
      (a % 3 = 1 ∧ a ^ 3 % 9 = 1 ∧ (a ^ 3 - 3*a + 2) % 54 = 0) ∨
      (a % 3 = 2 ∧ a ^ 3 % 9 = 8 ∧ (a ^ 3 - 3*a - 2) % 54 = 0) := by
    decide +kernel
  have ht := tab ⟨(x % 54).toNat, by omega⟩
  simp only [Int.toNat_of_nonneg (show 0 ≤ x % 54 by omega)] at ht
  have he : (x % 54) ^ 3 % 54 = x ^ 3 % 54 := (Int.mod_modEq x 54).pow 3
  omega

private lemma commonThird {x y z k : ℤ} (h : k = x^3 + y^3 + z^3)
    (hk : k % 9 = 3 ∨ k % 9 = 6) :
    z % 3 = k % 9 / 3 ∧
    (3 * (x+y+z) - k) % 54 = (if k % 9 = 3 then 6 else 48) ∧
    (x-y) % 3 = 0 := by
  have hx := liftCube x
  have hy := liftCube y
  have hz := liftCube z
  split <;> omega

set_option maxHeartbeats 2200000 in
private lemma choosePair (k x y z : ℤ) (h : k = x^3 + y^3 + z^3)
    (hk : k % 7 = 2 ∨ k % 7 = 3) :
    ∃ a b c : ℤ, k = a^3 + b^3 + c^3 ∧
      (c % 7)^3 % 7 = k % 7 - 2 ∧ (a+b) % 7 ≠ 0 ∧
      (a % 7 = b % 7 ∨
        (((a+b) % 7)^3 % 7 = 6 ∧ (k % 7 = 2 ∨ (c % 7 = 1 ∧ (a+b) % 7 = 6)))) := by
  let P := fun (s a b c : ℤ) =>
    c^3 % 7 = s - 2 ∧ (a+b) % 7 ≠ 0 ∧
    (a = b ∨ (((a+b) % 7)^3 % 7 = 6 ∧ (s = 2 ∨ (c = 1 ∧ (a+b) % 7 = 6))))
  have tab : ∀ i j l : Fin 7,
      let a : ℤ := i.val
      let b : ℤ := j.val
      let c : ℤ := l.val
      let s := (a^3 + b^3 + c^3) % 7
      (s = 2 ∨ s = 3) → P s a b c ∨ P s b c a ∨ P s c a b := by
    unfold P
    decide +kernel
  have ht := tab ⟨(x%7).toNat, by omega⟩ ⟨(y%7).toNat, by omega⟩
    ⟨(z%7).toNat, by omega⟩
  have hs : ((x%7)^3 + (y%7)^3 + (z%7)^3) % 7 = k % 7 := by
    rw [h]
    exact (((Int.mod_modEq x 7).pow 3).add ((Int.mod_modEq y 7).pow 3)).add
      ((Int.mod_modEq z 7).pow 3)
  simp only [Int.toNat_of_nonneg (show 0 ≤ x % 7 by omega),
    Int.toNat_of_nonneg (show 0 ≤ y % 7 by omega),
    Int.toNat_of_nonneg (show 0 ≤ z % 7 by omega), hs] at ht
  rcases ht hk with hp | hp | hp
  · exact ⟨x, y, z, h, by simpa only [P, ← Int.add_emod] using hp⟩
  · exact ⟨y, z, x, by rw [h]; ring, by simpa only [P, ← Int.add_emod] using hp⟩
  · exact ⟨z, x, y, by rw [h]; ring, by simpa only [P, ← Int.add_emod] using hp⟩

private lemma recover {k z d w : ℤ} (hd : d ∣ k - z^3)
    (hw : 4 * ((k - z^3) / d) - d^2 = 3 * w^2) :
    ∃ x y z : ℤ, k = x^3 + y^3 + z^3 := by
  have parity (a : ℤ) : a^2 % 2 = a % 2 := by
    rw [sq, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one a with e | e <;> rw [e] <;> decide
  have hp := parity d
  have hq := parity w
  let x := (d + w) / 2
  have hx : 2*x = d + w := by dsimp [x]; omega
  refine ⟨x, d-x, z, ?_⟩
  have he := Int.mul_ediv_cancel_of_dvd hd
  rw [show w = 2*x - d by omega] at hw
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  linear_combination d * hw - 4 * he

private lemma squareCheck {D m u : ℤ} (hm : m ≠ 0) (h : D = m * u^2) :
    D = m * (Int.sqrt (D / m))^2 := by
  have he : D / m = u^2 := by rw [h, mul_comm, Int.mul_ediv_cancel _ hm]
  have hs : Int.sqrt (u^2) * Int.sqrt (u^2) = u^2 :=
    (Int.exists_mul_self _).mp ⟨u, (sq u).symm⟩
  rw [he, sq (Int.sqrt _), hs, h]

/-- Equivalence for every signed target of either local type, not just the seven inputs. -/
theorem sieve_iff (k : ℤ) (h7 : k % 7 = 2 ∨ k % 7 = 3)
    (h9 : k % 9 = 3 ∨ k % 9 = 6) :
    (∃ x y z : ℤ, k = x^3 + y^3 + z^3) ↔
    ∃ z d : ℤ,
      (z % 7) ^ 3 % 7 = k % 7 - 2 ∧
      z % 3 = k % 9 / 3 ∧
      (3 * (d + z) - k) % 54 = (if k % 9 = 3 then 6 else 48) ∧
      d % 7 ≠ 0 ∧ d ∣ k - z ^ 3 ∧
      (let D := 4 * ((k - z ^ 3) / d) - d ^ 2
       D = 1323 * (Int.sqrt (D / 1323)) ^ 2 ∨
       ((d % 7) ^ 3 % 7 = 6 ∧ (k % 7 = 2 ∨ (z % 7 = 1 ∧ d % 7 = 6)) ∧
        D = 27 * (Int.sqrt (D / 27)) ^ 2)) := by
  constructor
  · rintro ⟨x, y, z, h⟩
    obtain ⟨a, b, c, hk, hc, hd, hp⟩ := choosePair k x y z h h7
    obtain ⟨hc3, ht, h3⟩ := commonThird hk h9
    have hn : a+b ≠ 0 := by omega
    have he : k - c^3 = (a^2 - a*b + b^2) * (a+b) := by rw [hk]; ring
    have hq : (k - c^3) / (a+b) = a^2 - a*b + b^2 := by
      rw [he, Int.mul_ediv_cancel _ hn]
    refine ⟨c, a+b, hc, hc3, ht, hd, ⟨a^2 - a*b + b^2, by rw [he, mul_comm]⟩, ?_⟩
    have hD : 4 * ((k - c^3) / (a+b)) - (a+b)^2 = 3 * (a-b)^2 := by
      rw [hq]; ring
    dsimp only
    rw [hD]
    rcases hp with hh | hh
    · have hv : a-b = 21*((a-b)/21) := by omega
      refine Or.inl (squareCheck (u := (a-b)/21) (by decide) ?_)
      conv_lhs => rw [hv]
      ring
    · have hv : a-b = 3*((a-b)/3) := by omega
      refine Or.inr ⟨hh.1, hh.2, squareCheck (u := (a-b)/3) (by decide) ?_⟩
      conv_lhs => rw [hv]
      ring
  · rintro ⟨z, d, _, _, _, _, hd, hs⟩
    let D := 4 * ((k - z^3) / d) - d^2
    rcases hs with hu | ⟨_, _, hu⟩
    · refine recover (w := 21 * Int.sqrt (D / 1323)) hd ?_
      change D = 1323 * (Int.sqrt (D / 1323))^2 at hu
      linear_combination hu
    · refine recover (w := 3 * Int.sqrt (D / 27)) hd ?_
      change D = 27 * (Int.sqrt (D / 27))^2 at hu
      linear_combination hu

private lemma flip {k : ℤ} (h : ∃ x y z : ℤ, k = x^3 + y^3 + z^3) :
    ∃ x y z : ℤ, -k = x^3 + y^3 + z^3 := by
  obtain ⟨x, y, z, hx⟩ := h
  exact ⟨-x, -y, -z, by rw [hx]; ring⟩

/-- The two nonzero cubes have residue 1 and the third has residue 0. -/
def H1 : Prop :=
  ∀ k ∈ ([114, -390, 975] : List ℤ),
    ∃ z d : ℤ,
      (z % 7) ^ 3 % 7 = k % 7 - 2 ∧
      z % 3 = k % 9 / 3 ∧
      (3 * (d + z) - k) % 54 = (if k % 9 = 3 then 6 else 48) ∧
      d % 7 ≠ 0 ∧ d ∣ k - z ^ 3 ∧
      (let D := 4 * ((k - z ^ 3) / d) - d ^ 2
       D = 1323 * (Int.sqrt (D / 1323)) ^ 2 ∨
       ((d % 7) ^ 3 % 7 = 6 ∧ (k % 7 = 2 ∨ (z % 7 = 1 ∧ d % 7 = 6)) ∧
        D = 27 * (Int.sqrt (D / 27)) ^ 2))

/-- All cubes have residue 1. Prefer a coincident pair to a distinct pair. -/
def H2 : Prop :=
  ∀ k ∈ ([-627, 633, -732, -921] : List ℤ),
    ∃ z d : ℤ,
      (z % 7) ^ 3 % 7 = k % 7 - 2 ∧
      z % 3 = k % 9 / 3 ∧
      (3 * (d + z) - k) % 54 = (if k % 9 = 3 then 6 else 48) ∧
      d % 7 ≠ 0 ∧ d ∣ k - z ^ 3 ∧
      (let D := 4 * ((k - z ^ 3) / d) - d ^ 2
       D = 1323 * (Int.sqrt (D / 1323)) ^ 2 ∨
       ((d % 7) ^ 3 % 7 = 6 ∧ (k % 7 = 2 ∨ (z % 7 = 1 ∧ d % 7 = 6)) ∧
        D = 27 * (Int.sqrt (D / 27)) ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a060464_R3.H1 := by
  intro ha hb n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (sieve_iff 114 (by decide) (by decide)).mpr (ha _ (by decide))
  · exact flip ((sieve_iff (-390) (by decide) (by decide)).mpr (ha _ (by decide)))
  · exact flip ((sieve_iff (-627) (by decide) (by decide)).mpr (hb _ (by decide)))
  · exact (sieve_iff 633 (by decide) (by decide)).mpr (hb _ (by decide))
  · exact flip ((sieve_iff (-732) (by decide) (by decide)).mpr (hb _ (by decide)))
  · exact flip ((sieve_iff (-921) (by decide) (by decide)).mpr (hb _ (by decide)))
  · exact (sieve_iff 975 (by decide) (by decide)).mpr (ha _ (by decide))

end OMA.R_oeis_a060464_R3_H1_R2
