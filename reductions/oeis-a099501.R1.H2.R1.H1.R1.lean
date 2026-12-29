import OMAReductions.R_oeis_a099501_R1_H2_R1
import Mathlib

-- Reduction oeis-a099501.R1.H2.R1.H1.R1 of step oeis-a099501.R1.H2.R1.H1
-- Credit: @minimumnz

namespace OMA.R_oeis_a099501_R1_H2_R1_H1_R1

/-!
# Three factor tests and a Pell test for the lower strip

For the question of Granville and Selfridge (https://oeis.org/A099501).
The parent reduction uses three corners of a multiplication table,
in particular the ratio 8:9. Allow arbitrary factors at 2a² and
2(a+1)², with the exact available slack. A third construction uses
opposite signs at the half-integral center (2a+1)²/2.

There is also a test with two numbers. If U(U+1) is twice a square,
multiply both U and U+1 by floor(n²/U)+1. Failure of the upper bound
forces (n-U)² into [jU,j(U+1)] for some nonnegative integer j.

Only simultaneous misses remain. We split by whether the discrepancy
n²-2a² is at most sqrt(n), separating small and large norm errors.
The remaining goals are arithmetic searches. For a positive kernel k,
its first square multiple strictly above n² is k*(sqrt(n²/k)+1)².
The first kernel may instead be 1, used as a dummy for a two-term
witness. Both unrestricted-range searches are still conjectural.
-/

open OMA.R_oeis_a099501_R1_H2_R1

private lemma down (n a u v : ℕ) (hn : 30 < n) (hl : 2*a^2 ≤ n^2)
    (hh : n^2+2*n ≤ 2*a^2+3*a) (hp : u*v = 2*a^2)
    (hu : 2*a^2 + u + v + 1 ≤ n^2+2*n) (huv : u < v) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  have hna : a < n := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have hau : a ≤ u := by
    by_contra! h
    have hb : u+v+1 ≤ 3*a := by omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ a by omega)
    rw [hr] at hp hb
    nlinarith [Nat.mul_le_mul_left u hb]
  apply triple (x := u*(v+1)) (y := (u+1)*v)
    (z := (u+1)*(v+1)) (m := a*(u+1)*(v+1))
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · calc
      _ = u*v * ((u+1)*(v+1))^2 := by ring
      _ = _ := by rw [hp]; ring

private lemma up (n a u v : ℕ) (hn : 30 < n) (hl : 2*a^2 ≤ n^2)
    (hh : n^2+2*n ≤ 2*a^2+3*a) (hp : u*v = 2*(a+1)^2)
    (hu : 2*(a+1)^2 ≤ n^2+2*n+u) (huv : u < v) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  have hna : a < n := by
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  have hau : a + 1 ≤ u := by nlinarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hau
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ v by omega)
  have hrs : r + s ≤ a + 1 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (a+1) (show a + 2 ≤ r + s by omega),
      Nat.zero_le (r*s)]
  apply triple (x := (a+r)*(a+s)) (y := (a+r)*(a+1+s))
    (z := (a+1+r)*(a+s)) (m := (a+1)*(a+r)*(a+s))
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · calc
      _ = (a+1+r)*(a+1+s) * ((a+r)*(a+s))^2 := by ring
      _ = _ := by rw [hp]; ring

private lemma mid (n a u v : ℕ) (hn : 30 < n) (hl : 2*a^2 ≤ n^2)
    (hh : n^2+2*n ≤ 2*a^2+3*a) (hp : u*v = (2*a+1)^2)
    (hu : (2*a+1)^2+u ≤ 2*(n^2+2*n)) (hv : 2*n^2+v < (2*a+1)^2) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  have ha : 0 < a := by nlinarith only [hn, hh]
  have ho : Odd (u*v) := by
    rw [hp]
    exact (show Odd (2*a+1) from ⟨a, rfl⟩).pow
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := Nat.odd_mul.mp ho
  have hlow : n^2 < s*v := by
    rw [hs] at hp
    nlinarith only [hp, hv]
  have hspos : 0 < s := Nat.pos_of_mul_pos_right ((show 0 < 2*a^2 by positivity).trans (hl.trans_lt hlow))
  refine triple (x := s*v) (y := s*(v+1)) (z := u*(t+1))
    (m := s*(t+1)*(2*a+1)) hlow ?_ ?_ ?_ ?_
  · exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self v) hspos
  · rw [hs, ht]
    nlinarith
  · rw [ht] at hp
    nlinarith only [hp, hu]
  · calc
      s*v * (s*(v+1)) * (u*(t+1)) = 2 * (s*(t+1))^2 * (u*v) := by rw [ht]; ring
      _ = 2 * (s*(t+1)*(2*a+1))^2 := by rw [hp]; ring

private lemma pell (n U b : ℕ) (_hn : 30 < n) (hu : 0 < U) (hp : U*(U+1) = 2*b^2)
    (h : ¬ ∃ j : ℕ, j*U ≤ (Nat.dist n U)^2 ∧ (Nat.dist n U)^2 ≤ j*(U+1)) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  let q := n ^ 2 / U
  have hq : q * U ≤ n ^ 2 := Nat.div_mul_le_self _ _
  have lo : n ^ 2 < U * (q + 1) := by
    rw [mul_add, mul_one]
    exact (Nat.div_add_mod (n ^ 2) U).symm.trans_lt
      (Nat.add_lt_add_left (Nat.mod_lt _ hu) _)
  have hd : (Nat.dist n U) ^ 2 + 2 * n * U = n ^ 2 + U ^ 2 := by
    rcases le_total n U with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]
      zify [hle]
      ring
    · rw [Nat.dist_eq_sub_of_le_right hle]
      zify [hle]
      ring
  have hqU : 2 * n ≤ q + U := by
    by_contra! hlt
    have hm := Nat.mul_le_mul_left U (show q + U + 1 ≤ 2 * n by omega)
    nlinarith
  have hi : (U + 1) * (q + 1) < (n + 1) ^ 2 := by
    by_contra! hge
    let j := q + U - 2 * n
    have hj : j + 2 * n = q + U := Nat.sub_add_cancel hqU
    have hm := congrArg (fun z : ℕ => z * U) hj
    exact h ⟨j, by nlinarith, by nlinarith⟩
  have hxy : U * (q + 1) < (U + 1) * (q + 1) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
  refine ⟨{U * (q + 1), (U + 1) * (q + 1)}, ⟨_, Finset.mem_insert_self _ _⟩,
    ?_, ?_, b * (q + 1), ?_⟩
  · intro i hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    rw [Finset.mem_Icc]
    omega
  · simp [hxy.ne]
  · rw [Finset.prod_insert (by simp [hxy.ne]), Finset.prod_singleton]
    calc
      _ = (U * (U + 1)) * (q + 1) ^ 2 := by ring
      _ = _ := by rw [hp]; ring

private lemma from_kernels (n : ℕ) (h :
    let f := fun k : ℕ => k * (Nat.sqrt (n^2 / k) + 1)^2
    ∃ r s t b : ℕ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r*s*t = 2*b^2 ∧
      (r = 1 ∨ f r < f s) ∧ f s < f t ∧ f t ≤ n^2+2*n) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  let g := fun k : ℕ => Nat.sqrt (n^2 / k) + 1
  let f := fun k : ℕ => k * (g k)^2
  have lo (k : ℕ) (hk : 0 < k) : n^2 < f k := by
    change n^2 < k * (Nat.sqrt (n^2 / k) + 1)^2
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_sqrt' _)
  obtain ⟨r,s,t,b,hr,hs,ht,hprod,hrs,hst,htop⟩ := h
  change f s < f t at hst
  change f t ≤ n^2+2*n at htop
  have hi : f t < (n+1)^2 := by nlinarith
  rcases hrs with rfl | hls
  · rw [one_mul] at hprod
    refine ⟨{f s,f t}, ⟨_,Finset.mem_insert_self _ _⟩, ?_, ?_, b*g s*g t, ?_⟩
    · have := lo s hs
      intro i hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rw [Finset.mem_Icc]
      omega
    · simp [hst.ne]
    · rw [Finset.prod_insert (by simp [hst.ne]), Finset.prod_singleton]
      calc
        _ = s*t * (g s*g t)^2 := by unfold f; ring
        _ = _ := by rw [hprod]; ring
  · apply triple (lo r hr) (show f r < f s from hls) hst hi (m := b*g r*g s*g t)
    calc
      _ = r*s*t * (g r*g s*g t)^2 := by unfold f; ring
      _ = _ := by rw [hprod]; ring

/-- Small discrepancy, after all four tests. -/
def H1 : Prop :=
  ∀ n a : ℕ, 30 < n → 2*a^2 ≤ n^2 → n^2+2*n ≤ 2*a^2+3*a → a % 6 ≠ 5 →
    (n^2 - 2*a^2)^2 ≤ n →
    (¬ ∃ u v : ℕ, u*v = 2*a^2 ∧ 2*a^2+u+v+1 ≤ n^2+2*n ∧ u < v) →
    (¬ ∃ u v : ℕ, u*v = 2*(a+1)^2 ∧ 2*(a+1)^2 ≤ n^2+2*n+u ∧ u < v) →
    (¬ ∃ u v : ℕ, u*v = (2*a+1)^2 ∧ (2*a+1)^2+u ≤ 2*(n^2+2*n) ∧
      2*n^2+v < (2*a+1)^2) →
    (∀ U b : ℕ, 0 < U → U*(U+1) = 2*b^2 →
      ∃ j : ℕ, j*U ≤ (Nat.dist n U)^2 ∧ (Nat.dist n U)^2 ≤ j*(U+1)) →
    let f := fun k : ℕ => k * (Nat.sqrt (n^2 / k) + 1)^2
    ∃ r s t b : ℕ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r*s*t = 2*b^2 ∧
      (r = 1 ∨ f r < f s) ∧ f s < f t ∧ f t ≤ n^2+2*n

/-- Large discrepancy, after all four tests. -/
def H2 : Prop :=
  ∀ n a : ℕ, 30 < n → 2*a^2 ≤ n^2 → n^2+2*n ≤ 2*a^2+3*a → a % 6 ≠ 5 →
    (n^2 - 2*a^2)^2 > n →
    (¬ ∃ u v : ℕ, u*v = 2*a^2 ∧ 2*a^2+u+v+1 ≤ n^2+2*n ∧ u < v) →
    (¬ ∃ u v : ℕ, u*v = 2*(a+1)^2 ∧ 2*(a+1)^2 ≤ n^2+2*n+u ∧ u < v) →
    (¬ ∃ u v : ℕ, u*v = (2*a+1)^2 ∧ (2*a+1)^2+u ≤ 2*(n^2+2*n) ∧
      2*n^2+v < (2*a+1)^2) →
    (∀ U b : ℕ, 0 < U → U*(U+1) = 2*b^2 →
      ∃ j : ℕ, j*U ≤ (Nat.dist n U)^2 ∧ (Nat.dist n U)^2 ≤ j*(U+1)) →
    let f := fun k : ℕ => k * (Nat.sqrt (n^2 / k) + 1)^2
    ∃ r s t b : ℕ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r*s*t = 2*b^2 ∧
      (r = 1 ∨ f r < f s) ∧ f s < f t ∧ f t ≤ n^2+2*n

theorem main : H1 → H2 → OMA.R_oeis_a099501_R1_H2_R1.H1 := by
  intro h₁ h₂ n a hn hl hh hr
  by_cases hd : ∃ u v : ℕ, u*v = 2*a^2 ∧ 2*a^2+u+v+1 ≤ n^2+2*n ∧ u < v
  · obtain ⟨u,v,hp,hu,hv⟩ := hd
    exact down n a u v hn hl hh hp hu hv
  by_cases ha : ∃ u v : ℕ, u*v = 2*(a+1)^2 ∧ 2*(a+1)^2 ≤ n^2+2*n+u ∧ u < v
  · obtain ⟨u,v,hp,hu,hv⟩ := ha
    exact up n a u v hn hl hh hp hu hv
  by_cases hm : ∃ u v : ℕ, u*v = (2*a+1)^2 ∧ (2*a+1)^2+u ≤ 2*(n^2+2*n) ∧
      2*n^2+v < (2*a+1)^2
  · obtain ⟨u,v,hp,hu,hv⟩ := hm
    exact mid n a u v hn hl hh hp hu hv
  by_cases he : ∀ U b : ℕ, 0 < U → U*(U+1) = 2*b^2 →
      ∃ j : ℕ, j*U ≤ (Nat.dist n U)^2 ∧ (Nat.dist n U)^2 ≤ j*(U+1)
  · apply from_kernels
    rcases le_or_gt ((n^2-2*a^2)^2) n with h | h
    · exact h₁ n a hn hl hh hr h hd ha hm he
    · exact h₂ n a hn hl hh hr h hd ha hm he
  · classical
    simp only [not_forall] at he
    obtain ⟨U,b,hU,hb,hmss⟩ := he
    exact pell n U b hn hU hb hmss

end OMA.R_oeis_a099501_R1_H2_R1_H1_R1
