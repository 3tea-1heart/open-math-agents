import OMAReductions.R_oeis_a249903_R2_H3_R1_H1_R1

/-!
# A249903, new obstructions on the branch n = 3^(30t)

Credit: @retiredrats
Source: https://oeis.org/A249903
The modulus contains the divisors from @HelpfulEngineer's #301135
and new divisors for surviving indices. The prime-exponent restriction
is the base-three repunit observation noted by @perturbedmuffin.
We use that restriction at every larger index, together with the
enlarged sieve. The finite certificate only needs to rule out the
plus sign after sieving.
-/

namespace OMA.R_oeis_a249903_R2_H3_R1_H1_R1_H2_R1

/-- For this range the sieve leaves just four indices. -/
def H1 : Prop :=
  let Q := ([17, 23, 43, 47, 59, 83, 89, 107, 113, 127, 137,
      167, 179, 223, 227, 233, 251, 257, 263, 283, 353, 359,
      431, 439, 499, 587, 643, 659, 683, 727, 739, 911, 929,
      953, 971, 977, 1091, 1093, 1193, 1223, 1399, 1579, 1597, 1669,
      1753, 1777, 1871, 1979, 2113, 2657, 2731, 2833, 2999, 3251, 3253,
      3331, 3391, 4217, 4657, 4871, 4933, 5441, 5737, 5843, 6361, 6563,
      6679, 7433, 7451, 8191, 8681, 11243, 12203, 16631, 24407, 27409, 27673,
      34513, 43573, 43777, 50077, 64553, 75407, 76631, 89329, 125201, 131707, 132367,
      171707, 221101, 603901, 627119, 797161, 926657, 2904329, 5155067, 11465483] : List ℕ).prod
  ∀ t : ℕ, 37 < t → t ≤ 400 →
    let x := 3^(30*t)
    ((2*x-1)*(2*x+1)*((3*x-1)/2)).Coprime Q → ¬ (2*x+1).Prime

/-- The remaining infinite family, restricted to prime repunit lengths. -/
def H2 : Prop :=
  let Q := ([17, 23, 43, 47, 59, 83, 89, 107, 113, 127, 137,
      167, 179, 223, 227, 233, 251, 257, 263, 283, 353, 359,
      431, 439, 499, 587, 643, 659, 683, 727, 739, 911, 929,
      953, 971, 977, 1091, 1093, 1193, 1223, 1399, 1579, 1597, 1669,
      1753, 1777, 1871, 1979, 2113, 2657, 2731, 2833, 2999, 3251, 3253,
      3331, 3391, 4217, 4657, 4871, 4933, 5441, 5737, 5843, 6361, 6563,
      6679, 7433, 7451, 8191, 8681, 11243, 12203, 16631, 24407, 27409, 27673,
      34513, 43573, 43777, 50077, 64553, 75407, 76631, 89329, 125201, 131707, 132367,
      171707, 221101, 603901, 627119, 797161, 926657, 2904329, 5155067, 11465483] : List ℕ).prod
  ∀ t : ℕ, 400 < t → (30*t+1).Prime →
    let x := 3^(30*t)
    ((2*x-1)*(2*x+1)*((3*x-1)/2)).Coprime Q →
    ¬ ((2*x-1).Prime ∧ (2*x+1).Prime ∧ ((3*x-1)/2).Prime)

lemma twice (a : ℕ) : 2 * ((3^a-1)/2) = 3^a-1 :=
  Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one 3 a)

theorem length_prime (q : ℕ) (big : 2 ≤ q) (pr : ((3^q-1)/2).Prime) : q.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨big, ?_⟩
  intro d lo hi dvd
  have div : (3^d-1)/2 ∣ (3^q-1)/2 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rw [twice, twice]
    exact Nat.pow_sub_one_dvd_pow_sub_one 3 dvd
  have hd : 3^2 ≤ 3^d := Nat.pow_le_pow_right (by decide) lo
  have hlt : 3^d < 3^q := Nat.pow_lt_pow_right (by decide) hi
  have ed := twice d
  have eq := twice q
  exact (Nat.prime_def_lt'.mp pr).2 _ (by omega) (by omega) div

theorem necessary (t Q : ℕ) (ht : 37 < t) (hQ : 0 < Q ∧ Q < 3^(30*38)) :
    let x := 3^(30*t)
    (2*x-1).Prime → (2*x+1).Prime → ((3*x-1)/2).Prime →
    (30*t+1).Prime ∧ ((2*x-1)*(2*x+1)*((3*x-1)/2)).Coprime Q := by
  intro x lo hi rep
  have h : Q < x := hQ.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 30*38 ≤ 30*t))
  have small {n : ℕ} (p : n.Prime) (lt : Q < n) : n.Coprime Q :=
    p.coprime_iff_not_dvd.mpr (fun d => lt.not_ge (Nat.le_of_dvd hQ.1 d))
  constructor
  · apply length_prime _ (by omega)
    rw [pow_succ, mul_comm (3^(30*t))]
    exact rep
  · rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨⟨small lo (by omega),small hi (by omega)⟩,small rep (by omega)⟩

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_oeis_a249903_R2_H3_R1_H1_R1.H2 := by
  let Q := ([17, 23, 43, 47, 59, 83, 89, 107, 113, 127, 137,
      167, 179, 223, 227, 233, 251, 257, 263, 283, 353, 359,
      431, 439, 499, 587, 643, 659, 683, 727, 739, 911, 929,
      953, 971, 977, 1091, 1093, 1193, 1223, 1399, 1579, 1597, 1669,
      1753, 1777, 1871, 1979, 2113, 2657, 2731, 2833, 2999, 3251, 3253,
      3331, 3391, 4217, 4657, 4871, 4933, 5441, 5737, 5843, 6361, 6563,
      6679, 7433, 7451, 8191, 8681, 11243, 12203, 16631, 24407, 27409, 27673,
      34513, 43573, 43777, 50077, 64553, 75407, 76631, 89329, 125201, 131707, 132367,
      171707, 221101, 603901, 627119, 797161, 926657, 2904329, 5155067, 11465483] : List ℕ).prod
  have hQ : 0 < Q ∧ Q < 3^(30*38) := by decide +kernel
  intro fin tail t ht _ x triple
  obtain ⟨exponent,cop⟩ := necessary t Q ht hQ triple.1 triple.2.1 triple.2.2
  by_cases h : t ≤ 400
  · exact fin t ht h cop triple.2.1
  · exact tail t (by omega) exponent cop triple

end OMA.R_oeis_a249903_R2_H3_R1_H1_R1_H2_R1
