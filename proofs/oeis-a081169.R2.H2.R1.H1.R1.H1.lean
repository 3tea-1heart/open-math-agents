import OMAReductions.R_oeis_a081169_R2_H2_R1_H1_R1

-- Step oeis-a081169.R2.H2.R1.H1.R1.H1: for each n in [20000, 21000] (residue condition as stated) the orbit of n
-- under tmap enters a cycle after a steps with period p (found offline); the first a + p iterates are bounded
-- by B, checked in one pass by the kernel, so the whole orbit is.

private def allLe (f : ℕ → ℕ) (B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, x => decide (x ≤ B) && allLe f B n (f x)

private theorem allLe_spec (f : ℕ → ℕ) (B : ℕ) :
    ∀ n x, allLe f B n x = true → ∀ i < n, f^[i] x ≤ B
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, h, i, hi => by
    simp only [allLe, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact allLe_spec f B n (f x) h.2 i (by omega)

private theorem bounded_of_cycle (f : ℕ → ℕ) (x a p B : ℕ) (hp : 0 < p)
    (hcyc : f^[a + p] x = f^[a] x) (hB : ∀ i < a + p, f^[i] x ≤ B) : ∀ k, f^[k] x ≤ B := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < a + p
    · exact hB k hk
    · have h1 : f^[k] x = f^[k - p] x := by
        have e : k = (k - (a + p)) + (a + p) := by omega
        have e2 : k - p = (k - (a + p)) + a := by omega
        rw [e2, Function.iterate_add_apply, ← hcyc, ← Function.iterate_add_apply, ← e]
      rw [h1]
      exact ih (k - p) (by omega)

set_option maxRecDepth 100000 in
private theorem block0 (n : ℕ) (h1 : 20000 ≤ n) (h2 : n ≤ 20099) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨20000, bounded_of_cycle _ _ 21 18 20000 (by norm_num) (by decide +kernel) (allLe_spec _ 20000 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨384428, bounded_of_cycle _ _ 127 2 384428 (by norm_num) (by decide +kernel) (allLe_spec _ 384428 _ _ (by decide +kernel))⟩
  · exact ⟨60008, bounded_of_cycle _ _ 57 5 60008 (by norm_num) (by decide +kernel) (allLe_spec _ 60008 _ _ (by decide +kernel))⟩
  · exact ⟨33752, bounded_of_cycle _ _ 57 5 33752 (by norm_num) (by decide +kernel) (allLe_spec _ 33752 _ _ (by decide +kernel))⟩
  · exact ⟨151904, bounded_of_cycle _ _ 44 5 151904 (by norm_num) (by decide +kernel) (allLe_spec _ 151904 _ _ (by decide +kernel))⟩
  · exact ⟨30008, bounded_of_cycle _ _ 57 5 30008 (by norm_num) (by decide +kernel) (allLe_spec _ 30008 _ _ (by decide +kernel))⟩
  · exact ⟨67520, bounded_of_cycle _ _ 57 5 67520 (by norm_num) (by decide +kernel) (allLe_spec _ 67520 _ _ (by decide +kernel))⟩
  · exact ⟨20008, bounded_of_cycle _ _ 57 5 20008 (by norm_num) (by decide +kernel) (allLe_spec _ 20008 _ _ (by decide +kernel))⟩
  · exact ⟨135056, bounded_of_cycle _ _ 52 2 135056 (by norm_num) (by decide +kernel) (allLe_spec _ 135056 _ _ (by decide +kernel))⟩
  · exact ⟨56972, bounded_of_cycle _ _ 52 2 56972 (by norm_num) (by decide +kernel) (allLe_spec _ 56972 _ _ (by decide +kernel))⟩
  · exact ⟨60032, bounded_of_cycle _ _ 21 18 60032 (by norm_num) (by decide +kernel) (allLe_spec _ 60032 _ _ (by decide +kernel))⟩
  · exact ⟨20012, bounded_of_cycle _ _ 21 18 20012 (by norm_num) (by decide +kernel) (allLe_spec _ 20012 _ _ (by decide +kernel))⟩
  · exact ⟨90056, bounded_of_cycle _ _ 52 2 90056 (by norm_num) (by decide +kernel) (allLe_spec _ 90056 _ _ (by decide +kernel))⟩
  · exact ⟨75980, bounded_of_cycle _ _ 52 2 75980 (by norm_num) (by decide +kernel) (allLe_spec _ 75980 _ _ (by decide +kernel))⟩
  · exact ⟨60044, bounded_of_cycle _ _ 44 5 60044 (by norm_num) (by decide +kernel) (allLe_spec _ 60044 _ _ (by decide +kernel))⟩
  · exact ⟨20016, bounded_of_cycle _ _ 21 18 20016 (by norm_num) (by decide +kernel) (allLe_spec _ 20016 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨113996, bounded_of_cycle _ _ 75 5 113996 (by norm_num) (by decide +kernel) (allLe_spec _ 113996 _ _ (by decide +kernel))⟩
  · exact ⟨60056, bounded_of_cycle _ _ 44 5 60056 (by norm_num) (by decide +kernel) (allLe_spec _ 60056 _ _ (by decide +kernel))⟩
  · exact ⟨22520, bounded_of_cycle _ _ 44 5 22520 (by norm_num) (by decide +kernel) (allLe_spec _ 22520 _ _ (by decide +kernel))⟩
  · exact ⟨90092, bounded_of_cycle _ _ 52 2 90092 (by norm_num) (by decide +kernel) (allLe_spec _ 90092 _ _ (by decide +kernel))⟩
  · exact ⟨30032, bounded_of_cycle _ _ 44 5 30032 (by norm_num) (by decide +kernel) (allLe_spec _ 30032 _ _ (by decide +kernel))⟩
  · exact ⟨101360, bounded_of_cycle _ _ 44 5 101360 (by norm_num) (by decide +kernel) (allLe_spec _ 101360 _ _ (by decide +kernel))⟩
  · exact ⟨20024, bounded_of_cycle _ _ 44 5 20024 (by norm_num) (by decide +kernel) (allLe_spec _ 20024 _ _ (by decide +kernel))⟩
  · exact ⟨135164, bounded_of_cycle _ _ 75 5 135164 (by norm_num) (by decide +kernel) (allLe_spec _ 135164 _ _ (by decide +kernel))⟩
  · exact ⟨45056, bounded_of_cycle _ _ 21 2 45056 (by norm_num) (by decide +kernel) (allLe_spec _ 45056 _ _ (by decide +kernel))⟩
  · exact ⟨60080, bounded_of_cycle _ _ 21 2 60080 (by norm_num) (by decide +kernel) (allLe_spec _ 60080 _ _ (by decide +kernel))⟩
  · exact ⟨20028, bounded_of_cycle _ _ 21 2 20028 (by norm_num) (by decide +kernel) (allLe_spec _ 20028 _ _ (by decide +kernel))⟩
  · exact ⟨1666496, bounded_of_cycle _ _ 165 18 1666496 (by norm_num) (by decide +kernel) (allLe_spec _ 1666496 _ _ (by decide +kernel))⟩
  · exact ⟨1666496, bounded_of_cycle _ _ 165 18 1666496 (by norm_num) (by decide +kernel) (allLe_spec _ 1666496 _ _ (by decide +kernel))⟩
  · exact ⟨144344, bounded_of_cycle _ _ 72 5 144344 (by norm_num) (by decide +kernel) (allLe_spec _ 144344 _ _ (by decide +kernel))⟩
  · exact ⟨20032, bounded_of_cycle _ _ 21 18 20032 (by norm_num) (by decide +kernel) (allLe_spec _ 20032 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨152120, bounded_of_cycle _ _ 44 5 152120 (by norm_num) (by decide +kernel) (allLe_spec _ 152120 _ _ (by decide +kernel))⟩
  · exact ⟨64172, bounded_of_cycle _ _ 44 5 64172 (by norm_num) (by decide +kernel) (allLe_spec _ 64172 _ _ (by decide +kernel))⟩
  · exact ⟨64172, bounded_of_cycle _ _ 44 5 64172 (by norm_num) (by decide +kernel) (allLe_spec _ 64172 _ _ (by decide +kernel))⟩
  · exact ⟨205580, bounded_of_cycle _ _ 127 2 205580 (by norm_num) (by decide +kernel) (allLe_spec _ 205580 _ _ (by decide +kernel))⟩
  · exact ⟨54128, bounded_of_cycle _ _ 72 5 54128 (by norm_num) (by decide +kernel) (allLe_spec _ 54128 _ _ (by decide +kernel))⟩
  · exact ⟨67628, bounded_of_cycle _ _ 75 5 67628 (by norm_num) (by decide +kernel) (allLe_spec _ 67628 _ _ (by decide +kernel))⟩
  · exact ⟨54128, bounded_of_cycle _ _ 72 5 54128 (by norm_num) (by decide +kernel) (allLe_spec _ 54128 _ _ (by decide +kernel))⟩
  · exact ⟨135272, bounded_of_cycle _ _ 44 5 135272 (by norm_num) (by decide +kernel) (allLe_spec _ 135272 _ _ (by decide +kernel))⟩
  · exact ⟨76088, bounded_of_cycle _ _ 44 5 76088 (by norm_num) (by decide +kernel) (allLe_spec _ 76088 _ _ (by decide +kernel))⟩
  · exact ⟨60128, bounded_of_cycle _ _ 72 5 60128 (by norm_num) (by decide +kernel) (allLe_spec _ 60128 _ _ (by decide +kernel))⟩
  · exact ⟨54128, bounded_of_cycle _ _ 72 5 54128 (by norm_num) (by decide +kernel) (allLe_spec _ 54128 _ _ (by decide +kernel))⟩
  · exact ⟨90200, bounded_of_cycle _ _ 75 5 90200 (by norm_num) (by decide +kernel) (allLe_spec _ 90200 _ _ (by decide +kernel))⟩
  · exact ⟨33824, bounded_of_cycle _ _ 75 5 33824 (by norm_num) (by decide +kernel) (allLe_spec _ 33824 _ _ (by decide +kernel))⟩
  · exact ⟨60140, bounded_of_cycle _ _ 75 5 60140 (by norm_num) (by decide +kernel) (allLe_spec _ 60140 _ _ (by decide +kernel))⟩
  · exact ⟨54128, bounded_of_cycle _ _ 72 5 54128 (by norm_num) (by decide +kernel) (allLe_spec _ 54128 _ _ (by decide +kernel))⟩
  · exact ⟨202988, bounded_of_cycle _ _ 44 5 202988 (by norm_num) (by decide +kernel) (allLe_spec _ 202988 _ _ (by decide +kernel))⟩
  · exact ⟨67664, bounded_of_cycle _ _ 83 2 67664 (by norm_num) (by decide +kernel) (allLe_spec _ 67664 _ _ (by decide +kernel))⟩
  · exact ⟨60152, bounded_of_cycle _ _ 83 2 60152 (by norm_num) (by decide +kernel) (allLe_spec _ 60152 _ _ (by decide +kernel))⟩
  · exact ⟨22844, bounded_of_cycle _ _ 83 2 22844 (by norm_num) (by decide +kernel) (allLe_spec _ 22844 _ _ (by decide +kernel))⟩
  · exact ⟨144524, bounded_of_cycle _ _ 83 2 144524 (by norm_num) (by decide +kernel) (allLe_spec _ 144524 _ _ (by decide +kernel))⟩
  · exact ⟨30080, bounded_of_cycle _ _ 21 2 30080 (by norm_num) (by decide +kernel) (allLe_spec _ 30080 _ _ (by decide +kernel))⟩
  · exact ⟨342632, bounded_of_cycle _ _ 83 2 342632 (by norm_num) (by decide +kernel) (allLe_spec _ 342632 _ _ (by decide +kernel))⟩
  · exact ⟨20056, bounded_of_cycle _ _ 21 2 20056 (by norm_num) (by decide +kernel) (allLe_spec _ 20056 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨45128, bounded_of_cycle _ _ 75 5 45128 (by norm_num) (by decide +kernel) (allLe_spec _ 45128 _ _ (by decide +kernel))⟩
  · exact ⟨60176, bounded_of_cycle _ _ 75 5 60176 (by norm_num) (by decide +kernel) (allLe_spec _ 60176 _ _ (by decide +kernel))⟩
  · exact ⟨38072, bounded_of_cycle _ _ 75 5 38072 (by norm_num) (by decide +kernel) (allLe_spec _ 38072 _ _ (by decide +kernel))⟩
  · exact ⟨90272, bounded_of_cycle _ _ 75 5 90272 (by norm_num) (by decide +kernel) (allLe_spec _ 90272 _ _ (by decide +kernel))⟩
  · exact ⟨36128, bounded_of_cycle _ _ 75 5 36128 (by norm_num) (by decide +kernel) (allLe_spec _ 36128 _ _ (by decide +kernel))⟩
  · exact ⟨463160, bounded_of_cycle _ _ 88 5 463160 (by norm_num) (by decide +kernel) (allLe_spec _ 463160 _ _ (by decide +kernel))⟩
  · exact ⟨20064, bounded_of_cycle _ _ 21 2 20064 (by norm_num) (by decide +kernel) (allLe_spec _ 20064 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨216920, bounded_of_cycle _ _ 83 2 216920 (by norm_num) (by decide +kernel) (allLe_spec _ 216920 _ _ (by decide +kernel))⟩
  · exact ⟨216920, bounded_of_cycle _ _ 83 2 216920 (by norm_num) (by decide +kernel) (allLe_spec _ 216920 _ _ (by decide +kernel))⟩
  · exact ⟨216920, bounded_of_cycle _ _ 83 2 216920 (by norm_num) (by decide +kernel) (allLe_spec _ 216920 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨30104, bounded_of_cycle _ _ 75 5 30104 (by norm_num) (by decide +kernel) (allLe_spec _ 30104 _ _ (by decide +kernel))⟩
  · exact ⟨67736, bounded_of_cycle _ _ 44 5 67736 (by norm_num) (by decide +kernel) (allLe_spec _ 67736 _ _ (by decide +kernel))⟩
  · exact ⟨20072, bounded_of_cycle _ _ 75 5 20072 (by norm_num) (by decide +kernel) (allLe_spec _ 20072 _ _ (by decide +kernel))⟩
  · exact ⟨135488, bounded_of_cycle _ _ 44 5 135488 (by norm_num) (by decide +kernel) (allLe_spec _ 135488 _ _ (by decide +kernel))⟩
  · exact ⟨45164, bounded_of_cycle _ _ 44 5 45164 (by norm_num) (by decide +kernel) (allLe_spec _ 45164 _ _ (by decide +kernel))⟩
  · exact ⟨60224, bounded_of_cycle _ _ 75 5 60224 (by norm_num) (by decide +kernel) (allLe_spec _ 60224 _ _ (by decide +kernel))⟩
  · exact ⟨20076, bounded_of_cycle _ _ 75 5 20076 (by norm_num) (by decide +kernel) (allLe_spec _ 20076 _ _ (by decide +kernel))⟩
  · exact ⟨90344, bounded_of_cycle _ _ 44 5 90344 (by norm_num) (by decide +kernel) (allLe_spec _ 90344 _ _ (by decide +kernel))⟩
  · exact ⟨50816, bounded_of_cycle _ _ 44 5 50816 (by norm_num) (by decide +kernel) (allLe_spec _ 50816 _ _ (by decide +kernel))⟩
  · exact ⟨60236, bounded_of_cycle _ _ 44 5 60236 (by norm_num) (by decide +kernel) (allLe_spec _ 60236 _ _ (by decide +kernel))⟩
  · exact ⟨20080, bounded_of_cycle _ _ 75 5 20080 (by norm_num) (by decide +kernel) (allLe_spec _ 20080 _ _ (by decide +kernel))⟩
  · exact ⟨203312, bounded_of_cycle _ _ 44 5 203312 (by norm_num) (by decide +kernel) (allLe_spec _ 203312 _ _ (by decide +kernel))⟩
  · exact ⟨67772, bounded_of_cycle _ _ 44 5 67772 (by norm_num) (by decide +kernel) (allLe_spec _ 67772 _ _ (by decide +kernel))⟩
  · exact ⟨60248, bounded_of_cycle _ _ 75 5 60248 (by norm_num) (by decide +kernel) (allLe_spec _ 60248 _ _ (by decide +kernel))⟩
  · exact ⟨22592, bounded_of_cycle _ _ 75 5 22592 (by norm_num) (by decide +kernel) (allLe_spec _ 22592 _ _ (by decide +kernel))⟩
  · exact ⟨835436, bounded_of_cycle _ _ 127 2 835436 (by norm_num) (by decide +kernel) (allLe_spec _ 835436 _ _ (by decide +kernel))⟩
  · exact ⟨30128, bounded_of_cycle _ _ 75 5 30128 (by norm_num) (by decide +kernel) (allLe_spec _ 30128 _ _ (by decide +kernel))⟩
  · exact ⟨114392, bounded_of_cycle _ _ 52 2 114392 (by norm_num) (by decide +kernel) (allLe_spec _ 114392 _ _ (by decide +kernel))⟩
  · exact ⟨20088, bounded_of_cycle _ _ 75 5 20088 (by norm_num) (by decide +kernel) (allLe_spec _ 20088 _ _ (by decide +kernel))⟩
  · exact ⟨135596, bounded_of_cycle _ _ 44 5 135596 (by norm_num) (by decide +kernel) (allLe_spec _ 135596 _ _ (by decide +kernel))⟩
  · exact ⟨45200, bounded_of_cycle _ _ 44 5 45200 (by norm_num) (by decide +kernel) (allLe_spec _ 45200 _ _ (by decide +kernel))⟩
  · exact ⟨60272, bounded_of_cycle _ _ 44 5 60272 (by norm_num) (by decide +kernel) (allLe_spec _ 60272 _ _ (by decide +kernel))⟩
  · exact ⟨20092, bounded_of_cycle _ _ 44 5 20092 (by norm_num) (by decide +kernel) (allLe_spec _ 20092 _ _ (by decide +kernel))⟩
  · exact ⟨90416, bounded_of_cycle _ _ 44 5 90416 (by norm_num) (by decide +kernel) (allLe_spec _ 90416 _ _ (by decide +kernel))⟩
  · exact ⟨30140, bounded_of_cycle _ _ 44 5 30140 (by norm_num) (by decide +kernel) (allLe_spec _ 30140 _ _ (by decide +kernel))⟩
  · exact ⟨60284, bounded_of_cycle _ _ 44 5 60284 (by norm_num) (by decide +kernel) (allLe_spec _ 60284 _ _ (by decide +kernel))⟩
  · exact ⟨20096, bounded_of_cycle _ _ 21 2 20096 (by norm_num) (by decide +kernel) (allLe_spec _ 20096 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨228908, bounded_of_cycle _ _ 72 5 228908 (by norm_num) (by decide +kernel) (allLe_spec _ 228908 _ _ (by decide +kernel))⟩
  · exact ⟨76304, bounded_of_cycle _ _ 72 5 76304 (by norm_num) (by decide +kernel) (allLe_spec _ 76304 _ _ (by decide +kernel))⟩

set_option maxRecDepth 100000 in
private theorem block1 (n : ℕ) (h1 : 20100 ≤ n) (h2 : n ≤ 20199) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨76304, bounded_of_cycle _ _ 72 5 76304 (by norm_num) (by decide +kernel) (allLe_spec _ 76304 _ _ (by decide +kernel))⟩
  · exact ⟨244460, bounded_of_cycle _ _ 165 18 244460 (by norm_num) (by decide +kernel) (allLe_spec _ 244460 _ _ (by decide +kernel))⟩
  · exact ⟨72416, bounded_of_cycle _ _ 72 5 72416 (by norm_num) (by decide +kernel) (allLe_spec _ 72416 _ _ (by decide +kernel))⟩
  · exact ⟨977996, bounded_of_cycle _ _ 165 18 977996 (by norm_num) (by decide +kernel) (allLe_spec _ 977996 _ _ (by decide +kernel))⟩
  · exact ⟨72416, bounded_of_cycle _ _ 72 5 72416 (by norm_num) (by decide +kernel) (allLe_spec _ 72416 _ _ (by decide +kernel))⟩
  · exact ⟨135704, bounded_of_cycle _ _ 127 2 135704 (by norm_num) (by decide +kernel) (allLe_spec _ 135704 _ _ (by decide +kernel))⟩
  · exact ⟨104492, bounded_of_cycle _ _ 127 2 104492 (by norm_num) (by decide +kernel) (allLe_spec _ 104492 _ _ (by decide +kernel))⟩
  · exact ⟨60320, bounded_of_cycle _ _ 44 5 60320 (by norm_num) (by decide +kernel) (allLe_spec _ 60320 _ _ (by decide +kernel))⟩
  · exact ⟨20108, bounded_of_cycle _ _ 44 5 20108 (by norm_num) (by decide +kernel) (allLe_spec _ 20108 _ _ (by decide +kernel))⟩
  · exact ⟨90488, bounded_of_cycle _ _ 75 5 90488 (by norm_num) (by decide +kernel) (allLe_spec _ 90488 _ _ (by decide +kernel))⟩
  · exact ⟨33932, bounded_of_cycle _ _ 75 5 33932 (by norm_num) (by decide +kernel) (allLe_spec _ 33932 _ _ (by decide +kernel))⟩
  · exact ⟨60332, bounded_of_cycle _ _ 44 5 60332 (by norm_num) (by decide +kernel) (allLe_spec _ 60332 _ _ (by decide +kernel))⟩
  · exact ⟨20112, bounded_of_cycle _ _ 44 5 20112 (by norm_num) (by decide +kernel) (allLe_spec _ 20112 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨67880, bounded_of_cycle _ _ 165 18 67880 (by norm_num) (by decide +kernel) (allLe_spec _ 67880 _ _ (by decide +kernel))⟩
  · exact ⟨64424, bounded_of_cycle _ _ 165 18 64424 (by norm_num) (by decide +kernel) (allLe_spec _ 64424 _ _ (by decide +kernel))⟩
  · exact ⟨64424, bounded_of_cycle _ _ 165 18 64424 (by norm_num) (by decide +kernel) (allLe_spec _ 64424 _ _ (by decide +kernel))⟩
  · exact ⟨90524, bounded_of_cycle _ _ 75 5 90524 (by norm_num) (by decide +kernel) (allLe_spec _ 90524 _ _ (by decide +kernel))⟩
  · exact ⟨30176, bounded_of_cycle _ _ 44 5 30176 (by norm_num) (by decide +kernel) (allLe_spec _ 30176 _ _ (by decide +kernel))⟩
  · exact ⟨152768, bounded_of_cycle _ _ 75 5 152768 (by norm_num) (by decide +kernel) (allLe_spec _ 152768 _ _ (by decide +kernel))⟩
  · exact ⟨20120, bounded_of_cycle _ _ 44 5 20120 (by norm_num) (by decide +kernel) (allLe_spec _ 20120 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨45272, bounded_of_cycle _ _ 75 5 45272 (by norm_num) (by decide +kernel) (allLe_spec _ 45272 _ _ (by decide +kernel))⟩
  · exact ⟨60368, bounded_of_cycle _ _ 75 5 60368 (by norm_num) (by decide +kernel) (allLe_spec _ 60368 _ _ (by decide +kernel))⟩
  · exact ⟨20124, bounded_of_cycle _ _ 75 5 20124 (by norm_num) (by decide +kernel) (allLe_spec _ 20124 _ _ (by decide +kernel))⟩
  · exact ⟨90560, bounded_of_cycle _ _ 75 5 90560 (by norm_num) (by decide +kernel) (allLe_spec _ 90560 _ _ (by decide +kernel))⟩
  · exact ⟨30188, bounded_of_cycle _ _ 75 5 30188 (by norm_num) (by decide +kernel) (allLe_spec _ 30188 _ _ (by decide +kernel))⟩
  · exact ⟨76412, bounded_of_cycle _ _ 50 18 76412 (by norm_num) (by decide +kernel) (allLe_spec _ 76412 _ _ (by decide +kernel))⟩
  · exact ⟨20128, bounded_of_cycle _ _ 44 5 20128 (by norm_num) (by decide +kernel) (allLe_spec _ 20128 _ _ (by decide +kernel))⟩
  · exact ⟨305696, bounded_of_cycle _ _ 50 18 305696 (by norm_num) (by decide +kernel) (allLe_spec _ 305696 _ _ (by decide +kernel))⟩
  · exact ⟨101900, bounded_of_cycle _ _ 50 18 101900 (by norm_num) (by decide +kernel) (allLe_spec _ 101900 _ _ (by decide +kernel))⟩
  · exact ⟨60392, bounded_of_cycle _ _ 44 5 60392 (by norm_num) (by decide +kernel) (allLe_spec _ 60392 _ _ (by decide +kernel))⟩
  · exact ⟨33968, bounded_of_cycle _ _ 44 5 33968 (by norm_num) (by decide +kernel) (allLe_spec _ 33968 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨30200, bounded_of_cycle _ _ 44 5 30200 (by norm_num) (by decide +kernel) (allLe_spec _ 30200 _ _ (by decide +kernel))⟩
  · exact ⟨67952, bounded_of_cycle _ _ 50 18 67952 (by norm_num) (by decide +kernel) (allLe_spec _ 67952 _ _ (by decide +kernel))⟩
  · exact ⟨20136, bounded_of_cycle _ _ 44 5 20136 (by norm_num) (by decide +kernel) (allLe_spec _ 20136 _ _ (by decide +kernel))⟩
  · exact ⟨135920, bounded_of_cycle _ _ 50 18 135920 (by norm_num) (by decide +kernel) (allLe_spec _ 135920 _ _ (by decide +kernel))⟩
  · exact ⟨45308, bounded_of_cycle _ _ 50 18 45308 (by norm_num) (by decide +kernel) (allLe_spec _ 45308 _ _ (by decide +kernel))⟩
  · exact ⟨60416, bounded_of_cycle _ _ 21 2 60416 (by norm_num) (by decide +kernel) (allLe_spec _ 60416 _ _ (by decide +kernel))⟩
  · exact ⟨20140, bounded_of_cycle _ _ 21 2 20140 (by norm_num) (by decide +kernel) (allLe_spec _ 20140 _ _ (by decide +kernel))⟩
  · exact ⟨367436, bounded_of_cycle _ _ 83 2 367436 (by norm_num) (by decide +kernel) (allLe_spec _ 367436 _ _ (by decide +kernel))⟩
  · exact ⟨367436, bounded_of_cycle _ _ 83 2 367436 (by norm_num) (by decide +kernel) (allLe_spec _ 367436 _ _ (by decide +kernel))⟩
  · exact ⟨826688, bounded_of_cycle _ _ 127 2 826688 (by norm_num) (by decide +kernel) (allLe_spec _ 826688 _ _ (by decide +kernel))⟩
  · exact ⟨20144, bounded_of_cycle _ _ 21 2 20144 (by norm_num) (by decide +kernel) (allLe_spec _ 20144 _ _ (by decide +kernel))⟩
  · exact ⟨465104, bounded_of_cycle _ _ 127 2 465104 (by norm_num) (by decide +kernel) (allLe_spec _ 465104 _ _ (by decide +kernel))⟩
  · exact ⟨465104, bounded_of_cycle _ _ 127 2 465104 (by norm_num) (by decide +kernel) (allLe_spec _ 465104 _ _ (by decide +kernel))⟩
  · exact ⟨826688, bounded_of_cycle _ _ 127 2 826688 (by norm_num) (by decide +kernel) (allLe_spec _ 826688 _ _ (by decide +kernel))⟩
  · exact ⟨826688, bounded_of_cycle _ _ 127 2 826688 (by norm_num) (by decide +kernel) (allLe_spec _ 826688 _ _ (by decide +kernel))⟩
  · exact ⟨90668, bounded_of_cycle _ _ 26 5 90668 (by norm_num) (by decide +kernel) (allLe_spec _ 90668 _ _ (by decide +kernel))⟩
  · exact ⟨826688, bounded_of_cycle _ _ 127 2 826688 (by norm_num) (by decide +kernel) (allLe_spec _ 826688 _ _ (by decide +kernel))⟩
  · exact ⟨102008, bounded_of_cycle _ _ 83 2 102008 (by norm_num) (by decide +kernel) (allLe_spec _ 102008 _ _ (by decide +kernel))⟩
  · exact ⟨826688, bounded_of_cycle _ _ 127 2 826688 (by norm_num) (by decide +kernel) (allLe_spec _ 826688 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨45344, bounded_of_cycle _ _ 26 5 45344 (by norm_num) (by decide +kernel) (allLe_spec _ 45344 _ _ (by decide +kernel))⟩
  · exact ⟨60464, bounded_of_cycle _ _ 26 5 60464 (by norm_num) (by decide +kernel) (allLe_spec _ 60464 _ _ (by decide +kernel))⟩
  · exact ⟨20156, bounded_of_cycle _ _ 26 5 20156 (by norm_num) (by decide +kernel) (allLe_spec _ 20156 _ _ (by decide +kernel))⟩
  · exact ⟨90704, bounded_of_cycle _ _ 83 2 90704 (by norm_num) (by decide +kernel) (allLe_spec _ 90704 _ _ (by decide +kernel))⟩
  · exact ⟨43040, bounded_of_cycle _ _ 83 2 43040 (by norm_num) (by decide +kernel) (allLe_spec _ 43040 _ _ (by decide +kernel))⟩
  · exact ⟨60476, bounded_of_cycle _ _ 26 5 60476 (by norm_num) (by decide +kernel) (allLe_spec _ 60476 _ _ (by decide +kernel))⟩
  · exact ⟨20160, bounded_of_cycle _ _ 21 2 20160 (by norm_num) (by decide +kernel) (allLe_spec _ 20160 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨1471304, bounded_of_cycle _ _ 74 18 1471304 (by norm_num) (by decide +kernel) (allLe_spec _ 1471304 _ _ (by decide +kernel))⟩
  · exact ⟨60488, bounded_of_cycle _ _ 26 5 60488 (by norm_num) (by decide +kernel) (allLe_spec _ 60488 _ _ (by decide +kernel))⟩
  · exact ⟨51032, bounded_of_cycle _ _ 26 5 51032 (by norm_num) (by decide +kernel) (allLe_spec _ 51032 _ _ (by decide +kernel))⟩
  · exact ⟨102080, bounded_of_cycle _ _ 26 5 102080 (by norm_num) (by decide +kernel) (allLe_spec _ 102080 _ _ (by decide +kernel))⟩
  · exact ⟨30248, bounded_of_cycle _ _ 26 5 30248 (by norm_num) (by decide +kernel) (allLe_spec _ 30248 _ _ (by decide +kernel))⟩
  · exact ⟨96896, bounded_of_cycle _ _ 50 18 96896 (by norm_num) (by decide +kernel) (allLe_spec _ 96896 _ _ (by decide +kernel))⟩
  · exact ⟨20168, bounded_of_cycle _ _ 26 5 20168 (by norm_num) (by decide +kernel) (allLe_spec _ 20168 _ _ (by decide +kernel))⟩
  · exact ⟨136136, bounded_of_cycle _ _ 50 18 136136 (by norm_num) (by decide +kernel) (allLe_spec _ 136136 _ _ (by decide +kernel))⟩
  · exact ⟨114860, bounded_of_cycle _ _ 50 18 114860 (by norm_num) (by decide +kernel) (allLe_spec _ 114860 _ _ (by decide +kernel))⟩
  · exact ⟨60512, bounded_of_cycle _ _ 26 5 60512 (by norm_num) (by decide +kernel) (allLe_spec _ 60512 _ _ (by decide +kernel))⟩
  · exact ⟨20172, bounded_of_cycle _ _ 26 5 20172 (by norm_num) (by decide +kernel) (allLe_spec _ 20172 _ _ (by decide +kernel))⟩
  · exact ⟨90776, bounded_of_cycle _ _ 83 2 90776 (by norm_num) (by decide +kernel) (allLe_spec _ 90776 _ _ (by decide +kernel))⟩
  · exact ⟨34040, bounded_of_cycle _ _ 83 2 34040 (by norm_num) (by decide +kernel) (allLe_spec _ 34040 _ _ (by decide +kernel))⟩
  · exact ⟨60524, bounded_of_cycle _ _ 83 2 60524 (by norm_num) (by decide +kernel) (allLe_spec _ 60524 _ _ (by decide +kernel))⟩
  · exact ⟨20176, bounded_of_cycle _ _ 26 5 20176 (by norm_num) (by decide +kernel) (allLe_spec _ 20176 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨68096, bounded_of_cycle _ _ 44 5 68096 (by norm_num) (by decide +kernel) (allLe_spec _ 68096 _ _ (by decide +kernel))⟩
  · exact ⟨60536, bounded_of_cycle _ _ 44 5 60536 (by norm_num) (by decide +kernel) (allLe_spec _ 60536 _ _ (by decide +kernel))⟩
  · exact ⟨22700, bounded_of_cycle _ _ 44 5 22700 (by norm_num) (by decide +kernel) (allLe_spec _ 22700 _ _ (by decide +kernel))⟩
  · exact ⟨90812, bounded_of_cycle _ _ 50 18 90812 (by norm_num) (by decide +kernel) (allLe_spec _ 90812 _ _ (by decide +kernel))⟩
  · exact ⟨30272, bounded_of_cycle _ _ 26 5 30272 (by norm_num) (by decide +kernel) (allLe_spec _ 30272 _ _ (by decide +kernel))⟩
  · exact ⟨229880, bounded_of_cycle _ _ 88 5 229880 (by norm_num) (by decide +kernel) (allLe_spec _ 229880 _ _ (by decide +kernel))⟩
  · exact ⟨20184, bounded_of_cycle _ _ 26 5 20184 (by norm_num) (by decide +kernel) (allLe_spec _ 20184 _ _ (by decide +kernel))⟩
  · exact ⟨218216, bounded_of_cycle _ _ 88 5 218216 (by norm_num) (by decide +kernel) (allLe_spec _ 218216 _ _ (by decide +kernel))⟩
  · exact ⟨45416, bounded_of_cycle _ _ 50 18 45416 (by norm_num) (by decide +kernel) (allLe_spec _ 45416 _ _ (by decide +kernel))⟩
  · exact ⟨60560, bounded_of_cycle _ _ 50 18 60560 (by norm_num) (by decide +kernel) (allLe_spec _ 60560 _ _ (by decide +kernel))⟩
  · exact ⟨25544, bounded_of_cycle _ _ 50 18 25544 (by norm_num) (by decide +kernel) (allLe_spec _ 25544 _ _ (by decide +kernel))⟩
  · exact ⟨90848, bounded_of_cycle _ _ 50 18 90848 (by norm_num) (by decide +kernel) (allLe_spec _ 90848 _ _ (by decide +kernel))⟩
  · exact ⟨30284, bounded_of_cycle _ _ 50 18 30284 (by norm_num) (by decide +kernel) (allLe_spec _ 30284 _ _ (by decide +kernel))⟩
  · exact ⟨60572, bounded_of_cycle _ _ 50 18 60572 (by norm_num) (by decide +kernel) (allLe_spec _ 60572 _ _ (by decide +kernel))⟩
  · exact ⟨20192, bounded_of_cycle _ _ 26 5 20192 (by norm_num) (by decide +kernel) (allLe_spec _ 20192 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨102224, bounded_of_cycle _ _ 88 5 102224 (by norm_num) (by decide +kernel) (allLe_spec _ 102224 _ _ (by decide +kernel))⟩
  · exact ⟨60584, bounded_of_cycle _ _ 88 5 60584 (by norm_num) (by decide +kernel) (allLe_spec _ 60584 _ _ (by decide +kernel))⟩
  · exact ⟨34508, bounded_of_cycle _ _ 88 5 34508 (by norm_num) (by decide +kernel) (allLe_spec _ 34508 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨30296, bounded_of_cycle _ _ 44 5 30296 (by norm_num) (by decide +kernel) (allLe_spec _ 30296 _ _ (by decide +kernel))⟩
  · exact ⟨68168, bounded_of_cycle _ _ 88 5 68168 (by norm_num) (by decide +kernel) (allLe_spec _ 68168 _ _ (by decide +kernel))⟩

set_option maxRecDepth 100000 in
private theorem block2 (n : ℕ) (h1 : 20200 ≤ n) (h2 : n ≤ 20299) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨20200, bounded_of_cycle _ _ 44 5 20200 (by norm_num) (by decide +kernel) (allLe_spec _ 20200 _ _ (by decide +kernel))⟩
  · exact ⟨136352, bounded_of_cycle _ _ 88 5 136352 (by norm_num) (by decide +kernel) (allLe_spec _ 136352 _ _ (by decide +kernel))⟩
  · exact ⟨61400, bounded_of_cycle _ _ 88 5 61400 (by norm_num) (by decide +kernel) (allLe_spec _ 61400 _ _ (by decide +kernel))⟩
  · exact ⟨60608, bounded_of_cycle _ _ 44 5 60608 (by norm_num) (by decide +kernel) (allLe_spec _ 60608 _ _ (by decide +kernel))⟩
  · exact ⟨20204, bounded_of_cycle _ _ 44 5 20204 (by norm_num) (by decide +kernel) (allLe_spec _ 20204 _ _ (by decide +kernel))⟩
  · exact ⟨129440, bounded_of_cycle _ _ 83 2 129440 (by norm_num) (by decide +kernel) (allLe_spec _ 129440 _ _ (by decide +kernel))⟩
  · exact ⟨129440, bounded_of_cycle _ _ 83 2 129440 (by norm_num) (by decide +kernel) (allLe_spec _ 129440 _ _ (by decide +kernel))⟩
  · exact ⟨60620, bounded_of_cycle _ _ 50 18 60620 (by norm_num) (by decide +kernel) (allLe_spec _ 60620 _ _ (by decide +kernel))⟩
  · exact ⟨20208, bounded_of_cycle _ _ 44 5 20208 (by norm_num) (by decide +kernel) (allLe_spec _ 20208 _ _ (by decide +kernel))⟩
  · exact ⟨204608, bounded_of_cycle _ _ 50 18 204608 (by norm_num) (by decide +kernel) (allLe_spec _ 204608 _ _ (by decide +kernel))⟩
  · exact ⟨68204, bounded_of_cycle _ _ 50 18 68204 (by norm_num) (by decide +kernel) (allLe_spec _ 68204 _ _ (by decide +kernel))⟩
  · exact ⟨60632, bounded_of_cycle _ _ 50 18 60632 (by norm_num) (by decide +kernel) (allLe_spec _ 60632 _ _ (by decide +kernel))⟩
  · exact ⟨22736, bounded_of_cycle _ _ 50 18 22736 (by norm_num) (by decide +kernel) (allLe_spec _ 22736 _ _ (by decide +kernel))⟩
  · exact ⟨90956, bounded_of_cycle _ _ 50 18 90956 (by norm_num) (by decide +kernel) (allLe_spec _ 90956 _ _ (by decide +kernel))⟩
  · exact ⟨30320, bounded_of_cycle _ _ 50 18 30320 (by norm_num) (by decide +kernel) (allLe_spec _ 30320 _ _ (by decide +kernel))⟩
  · exact ⟨102332, bounded_of_cycle _ _ 83 2 102332 (by norm_num) (by decide +kernel) (allLe_spec _ 102332 _ _ (by decide +kernel))⟩
  · exact ⟨20216, bounded_of_cycle _ _ 50 18 20216 (by norm_num) (by decide +kernel) (allLe_spec _ 20216 _ _ (by decide +kernel))⟩
  · exact ⟨196832, bounded_of_cycle _ _ 127 2 196832 (by norm_num) (by decide +kernel) (allLe_spec _ 196832 _ _ (by decide +kernel))⟩
  · exact ⟨45488, bounded_of_cycle _ _ 50 18 45488 (by norm_num) (by decide +kernel) (allLe_spec _ 45488 _ _ (by decide +kernel))⟩
  · exact ⟨60656, bounded_of_cycle _ _ 50 18 60656 (by norm_num) (by decide +kernel) (allLe_spec _ 60656 _ _ (by decide +kernel))⟩
  · exact ⟨20220, bounded_of_cycle _ _ 50 18 20220 (by norm_num) (by decide +kernel) (allLe_spec _ 20220 _ _ (by decide +kernel))⟩
  · exact ⟨90992, bounded_of_cycle _ _ 83 2 90992 (by norm_num) (by decide +kernel) (allLe_spec _ 90992 _ _ (by decide +kernel))⟩
  · exact ⟨30332, bounded_of_cycle _ _ 83 2 30332 (by norm_num) (by decide +kernel) (allLe_spec _ 30332 _ _ (by decide +kernel))⟩
  · exact ⟨60668, bounded_of_cycle _ _ 83 2 60668 (by norm_num) (by decide +kernel) (allLe_spec _ 60668 _ _ (by decide +kernel))⟩
  · exact ⟨20224, bounded_of_cycle _ _ 21 2 20224 (by norm_num) (by decide +kernel) (allLe_spec _ 20224 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨345548, bounded_of_cycle _ _ 41 5 345548 (by norm_num) (by decide +kernel) (allLe_spec _ 345548 _ _ (by decide +kernel))⟩
  · exact ⟨115184, bounded_of_cycle _ _ 134 18 115184 (by norm_num) (by decide +kernel) (allLe_spec _ 115184 _ _ (by decide +kernel))⟩
  · exact ⟨115184, bounded_of_cycle _ _ 134 18 115184 (by norm_num) (by decide +kernel) (allLe_spec _ 115184 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨43760, bounded_of_cycle _ _ 134 18 43760 (by norm_num) (by decide +kernel) (allLe_spec _ 43760 _ _ (by decide +kernel))⟩
  · exact ⟨369056, bounded_of_cycle _ _ 134 18 369056 (by norm_num) (by decide +kernel) (allLe_spec _ 369056 _ _ (by decide +kernel))⟩
  · exact ⟨43760, bounded_of_cycle _ _ 134 18 43760 (by norm_num) (by decide +kernel) (allLe_spec _ 43760 _ _ (by decide +kernel))⟩
  · exact ⟨262712, bounded_of_cycle _ _ 96 2 262712 (by norm_num) (by decide +kernel) (allLe_spec _ 262712 _ _ (by decide +kernel))⟩
  · exact ⟨262712, bounded_of_cycle _ _ 96 2 262712 (by norm_num) (by decide +kernel) (allLe_spec _ 262712 _ _ (by decide +kernel))⟩
  · exact ⟨60704, bounded_of_cycle _ _ 19 18 60704 (by norm_num) (by decide +kernel) (allLe_spec _ 60704 _ _ (by decide +kernel))⟩
  · exact ⟨20236, bounded_of_cycle _ _ 19 18 20236 (by norm_num) (by decide +kernel) (allLe_spec _ 20236 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 134 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 134 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨60716, bounded_of_cycle _ _ 19 18 60716 (by norm_num) (by decide +kernel) (allLe_spec _ 60716 _ _ (by decide +kernel))⟩
  · exact ⟨20240, bounded_of_cycle _ _ 19 18 20240 (by norm_num) (by decide +kernel) (allLe_spec _ 20240 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨262712, bounded_of_cycle _ _ 96 2 262712 (by norm_num) (by decide +kernel) (allLe_spec _ 262712 _ _ (by decide +kernel))⟩
  · exact ⟨262712, bounded_of_cycle _ _ 96 2 262712 (by norm_num) (by decide +kernel) (allLe_spec _ 262712 _ _ (by decide +kernel))⟩
  · exact ⟨262712, bounded_of_cycle _ _ 96 2 262712 (by norm_num) (by decide +kernel) (allLe_spec _ 262712 _ _ (by decide +kernel))⟩
  · exact ⟨218864, bounded_of_cycle _ _ 96 2 218864 (by norm_num) (by decide +kernel) (allLe_spec _ 218864 _ _ (by decide +kernel))⟩
  · exact ⟨30368, bounded_of_cycle _ _ 19 18 30368 (by norm_num) (by decide +kernel) (allLe_spec _ 30368 _ _ (by decide +kernel))⟩
  · exact ⟨153740, bounded_of_cycle _ _ 52 2 153740 (by norm_num) (by decide +kernel) (allLe_spec _ 153740 _ _ (by decide +kernel))⟩
  · exact ⟨20248, bounded_of_cycle _ _ 19 18 20248 (by norm_num) (by decide +kernel) (allLe_spec _ 20248 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨45560, bounded_of_cycle _ _ 41 5 45560 (by norm_num) (by decide +kernel) (allLe_spec _ 45560 _ _ (by decide +kernel))⟩
  · exact ⟨60752, bounded_of_cycle _ _ 41 5 60752 (by norm_num) (by decide +kernel) (allLe_spec _ 60752 _ _ (by decide +kernel))⟩
  · exact ⟨20252, bounded_of_cycle _ _ 41 5 20252 (by norm_num) (by decide +kernel) (allLe_spec _ 20252 _ _ (by decide +kernel))⟩
  · exact ⟨91136, bounded_of_cycle _ _ 44 5 91136 (by norm_num) (by decide +kernel) (allLe_spec _ 91136 _ _ (by decide +kernel))⟩
  · exact ⟨30380, bounded_of_cycle _ _ 44 5 30380 (by norm_num) (by decide +kernel) (allLe_spec _ 30380 _ _ (by decide +kernel))⟩
  · exact ⟨711020, bounded_of_cycle _ _ 181 5 711020 (by norm_num) (by decide +kernel) (allLe_spec _ 711020 _ _ (by decide +kernel))⟩
  · exact ⟨20256, bounded_of_cycle _ _ 19 18 20256 (by norm_num) (by decide +kernel) (allLe_spec _ 20256 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨194672, bounded_of_cycle _ _ 134 18 194672 (by norm_num) (by decide +kernel) (allLe_spec _ 194672 _ _ (by decide +kernel))⟩
  · exact ⟨166376, bounded_of_cycle _ _ 163 5 166376 (by norm_num) (by decide +kernel) (allLe_spec _ 166376 _ _ (by decide +kernel))⟩
  · exact ⟨166376, bounded_of_cycle _ _ 163 5 166376 (by norm_num) (by decide +kernel) (allLe_spec _ 166376 _ _ (by decide +kernel))⟩
  · exact ⟨935552, bounded_of_cycle _ _ 96 2 935552 (by norm_num) (by decide +kernel) (allLe_spec _ 935552 _ _ (by decide +kernel))⟩
  · exact ⟨166376, bounded_of_cycle _ _ 163 5 166376 (by norm_num) (by decide +kernel) (allLe_spec _ 166376 _ _ (by decide +kernel))⟩
  · exact ⟨166376, bounded_of_cycle _ _ 163 5 166376 (by norm_num) (by decide +kernel) (allLe_spec _ 166376 _ _ (by decide +kernel))⟩
  · exact ⟨166376, bounded_of_cycle _ _ 163 5 166376 (by norm_num) (by decide +kernel) (allLe_spec _ 166376 _ _ (by decide +kernel))⟩
  · exact ⟨148016, bounded_of_cycle _ _ 127 2 148016 (by norm_num) (by decide +kernel) (allLe_spec _ 148016 _ _ (by decide +kernel))⟩
  · exact ⟨148016, bounded_of_cycle _ _ 127 2 148016 (by norm_num) (by decide +kernel) (allLe_spec _ 148016 _ _ (by decide +kernel))⟩
  · exact ⟨60800, bounded_of_cycle _ _ 44 5 60800 (by norm_num) (by decide +kernel) (allLe_spec _ 60800 _ _ (by decide +kernel))⟩
  · exact ⟨20268, bounded_of_cycle _ _ 44 5 20268 (by norm_num) (by decide +kernel) (allLe_spec _ 20268 _ _ (by decide +kernel))⟩
  · exact ⟨91208, bounded_of_cycle _ _ 96 2 91208 (by norm_num) (by decide +kernel) (allLe_spec _ 91208 _ _ (by decide +kernel))⟩
  · exact ⟨76952, bounded_of_cycle _ _ 96 2 76952 (by norm_num) (by decide +kernel) (allLe_spec _ 76952 _ _ (by decide +kernel))⟩
  · exact ⟨60812, bounded_of_cycle _ _ 96 2 60812 (by norm_num) (by decide +kernel) (allLe_spec _ 60812 _ _ (by decide +kernel))⟩
  · exact ⟨20272, bounded_of_cycle _ _ 44 5 20272 (by norm_num) (by decide +kernel) (allLe_spec _ 20272 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨369848, bounded_of_cycle _ _ 127 2 369848 (by norm_num) (by decide +kernel) (allLe_spec _ 369848 _ _ (by decide +kernel))⟩
  · exact ⟨60824, bounded_of_cycle _ _ 41 5 60824 (by norm_num) (by decide +kernel) (allLe_spec _ 60824 _ _ (by decide +kernel))⟩
  · exact ⟨22808, bounded_of_cycle _ _ 41 5 22808 (by norm_num) (by decide +kernel) (allLe_spec _ 22808 _ _ (by decide +kernel))⟩
  · exact ⟨91244, bounded_of_cycle _ _ 52 2 91244 (by norm_num) (by decide +kernel) (allLe_spec _ 91244 _ _ (by decide +kernel))⟩
  · exact ⟨30416, bounded_of_cycle _ _ 41 5 30416 (by norm_num) (by decide +kernel) (allLe_spec _ 30416 _ _ (by decide +kernel))⟩
  · exact ⟨102656, bounded_of_cycle _ _ 41 5 102656 (by norm_num) (by decide +kernel) (allLe_spec _ 102656 _ _ (by decide +kernel))⟩
  · exact ⟨20280, bounded_of_cycle _ _ 41 5 20280 (by norm_num) (by decide +kernel) (allLe_spec _ 20280 _ _ (by decide +kernel))⟩
  · exact ⟨164432, bounded_of_cycle _ _ 127 2 164432 (by norm_num) (by decide +kernel) (allLe_spec _ 164432 _ _ (by decide +kernel))⟩
  · exact ⟨45632, bounded_of_cycle _ _ 41 5 45632 (by norm_num) (by decide +kernel) (allLe_spec _ 45632 _ _ (by decide +kernel))⟩
  · exact ⟨60848, bounded_of_cycle _ _ 41 5 60848 (by norm_num) (by decide +kernel) (allLe_spec _ 60848 _ _ (by decide +kernel))⟩
  · exact ⟨20284, bounded_of_cycle _ _ 41 5 20284 (by norm_num) (by decide +kernel) (allLe_spec _ 20284 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 134 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 134 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 134 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨20288, bounded_of_cycle _ _ 44 5 20288 (by norm_num) (by decide +kernel) (allLe_spec _ 20288 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨154064, bounded_of_cycle _ _ 134 18 154064 (by norm_num) (by decide +kernel) (allLe_spec _ 154064 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 134 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 134 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨102728, bounded_of_cycle _ _ 96 2 102728 (by norm_num) (by decide +kernel) (allLe_spec _ 102728 _ _ (by decide +kernel))⟩
  · exact ⟨30440, bounded_of_cycle _ _ 41 5 30440 (by norm_num) (by decide +kernel) (allLe_spec _ 30440 _ _ (by decide +kernel))⟩
  · exact ⟨68492, bounded_of_cycle _ _ 96 2 68492 (by norm_num) (by decide +kernel) (allLe_spec _ 68492 _ _ (by decide +kernel))⟩
  · exact ⟨20296, bounded_of_cycle _ _ 41 5 20296 (by norm_num) (by decide +kernel) (allLe_spec _ 20296 _ _ (by decide +kernel))⟩
  · exact ⟨438860, bounded_of_cycle _ _ 96 2 438860 (by norm_num) (by decide +kernel) (allLe_spec _ 438860 _ _ (by decide +kernel))⟩
  · exact ⟨438860, bounded_of_cycle _ _ 96 2 438860 (by norm_num) (by decide +kernel) (allLe_spec _ 438860 _ _ (by decide +kernel))⟩
  · exact ⟨60896, bounded_of_cycle _ _ 41 5 60896 (by norm_num) (by decide +kernel) (allLe_spec _ 60896 _ _ (by decide +kernel))⟩

set_option maxRecDepth 100000 in
private theorem block3 (n : ℕ) (h1 : 20300 ≤ n) (h2 : n ≤ 20399) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨20300, bounded_of_cycle _ _ 41 5 20300 (by norm_num) (by decide +kernel) (allLe_spec _ 20300 _ _ (by decide +kernel))⟩
  · exact ⟨91352, bounded_of_cycle _ _ 52 2 91352 (by norm_num) (by decide +kernel) (allLe_spec _ 91352 _ _ (by decide +kernel))⟩
  · exact ⟨34256, bounded_of_cycle _ _ 52 2 34256 (by norm_num) (by decide +kernel) (allLe_spec _ 34256 _ _ (by decide +kernel))⟩
  · exact ⟨60908, bounded_of_cycle _ _ 52 2 60908 (by norm_num) (by decide +kernel) (allLe_spec _ 60908 _ _ (by decide +kernel))⟩
  · exact ⟨20304, bounded_of_cycle _ _ 41 5 20304 (by norm_num) (by decide +kernel) (allLe_spec _ 20304 _ _ (by decide +kernel))⟩
  · exact ⟨205580, bounded_of_cycle _ _ 96 2 205580 (by norm_num) (by decide +kernel) (allLe_spec _ 205580 _ _ (by decide +kernel))⟩
  · exact ⟨68528, bounded_of_cycle _ _ 52 2 68528 (by norm_num) (by decide +kernel) (allLe_spec _ 68528 _ _ (by decide +kernel))⟩
  · exact ⟨60920, bounded_of_cycle _ _ 52 2 60920 (by norm_num) (by decide +kernel) (allLe_spec _ 60920 _ _ (by decide +kernel))⟩
  · exact ⟨22844, bounded_of_cycle _ _ 52 2 22844 (by norm_num) (by decide +kernel) (allLe_spec _ 22844 _ _ (by decide +kernel))⟩
  · exact ⟨91388, bounded_of_cycle _ _ 52 2 91388 (by norm_num) (by decide +kernel) (allLe_spec _ 91388 _ _ (by decide +kernel))⟩
  · exact ⟨30464, bounded_of_cycle _ _ 44 5 30464 (by norm_num) (by decide +kernel) (allLe_spec _ 30464 _ _ (by decide +kernel))⟩
  · exact ⟨520508, bounded_of_cycle _ _ 134 18 520508 (by norm_num) (by decide +kernel) (allLe_spec _ 520508 _ _ (by decide +kernel))⟩
  · exact ⟨20312, bounded_of_cycle _ _ 44 5 20312 (by norm_num) (by decide +kernel) (allLe_spec _ 20312 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨57836, bounded_of_cycle _ _ 57 5 57836 (by norm_num) (by decide +kernel) (allLe_spec _ 57836 _ _ (by decide +kernel))⟩
  · exact ⟨60944, bounded_of_cycle _ _ 57 5 60944 (by norm_num) (by decide +kernel) (allLe_spec _ 60944 _ _ (by decide +kernel))⟩
  · exact ⟨57836, bounded_of_cycle _ _ 57 5 57836 (by norm_num) (by decide +kernel) (allLe_spec _ 57836 _ _ (by decide +kernel))⟩
  · exact ⟨91424, bounded_of_cycle _ _ 52 2 91424 (by norm_num) (by decide +kernel) (allLe_spec _ 91424 _ _ (by decide +kernel))⟩
  · exact ⟨30476, bounded_of_cycle _ _ 52 2 30476 (by norm_num) (by decide +kernel) (allLe_spec _ 30476 _ _ (by decide +kernel))⟩
  · exact ⟨86780, bounded_of_cycle _ _ 41 5 86780 (by norm_num) (by decide +kernel) (allLe_spec _ 86780 _ _ (by decide +kernel))⟩
  · exact ⟨20320, bounded_of_cycle _ _ 44 5 20320 (by norm_num) (by decide +kernel) (allLe_spec _ 20320 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨102872, bounded_of_cycle _ _ 52 2 102872 (by norm_num) (by decide +kernel) (allLe_spec _ 102872 _ _ (by decide +kernel))⟩
  · exact ⟨60968, bounded_of_cycle _ _ 52 2 60968 (by norm_num) (by decide +kernel) (allLe_spec _ 60968 _ _ (by decide +kernel))⟩
  · exact ⟨38576, bounded_of_cycle _ _ 52 2 38576 (by norm_num) (by decide +kernel) (allLe_spec _ 38576 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨30488, bounded_of_cycle _ _ 52 2 30488 (by norm_num) (by decide +kernel) (allLe_spec _ 30488 _ _ (by decide +kernel))⟩
  · exact ⟨69500, bounded_of_cycle _ _ 72 18 69500 (by norm_num) (by decide +kernel) (allLe_spec _ 69500 _ _ (by decide +kernel))⟩
  · exact ⟨20328, bounded_of_cycle _ _ 52 2 20328 (by norm_num) (by decide +kernel) (allLe_spec _ 20328 _ _ (by decide +kernel))⟩
  · exact ⟨137216, bounded_of_cycle _ _ 19 18 137216 (by norm_num) (by decide +kernel) (allLe_spec _ 137216 _ _ (by decide +kernel))⟩
  · exact ⟨45740, bounded_of_cycle _ _ 19 18 45740 (by norm_num) (by decide +kernel) (allLe_spec _ 45740 _ _ (by decide +kernel))⟩
  · exact ⟨60992, bounded_of_cycle _ _ 52 2 60992 (by norm_num) (by decide +kernel) (allLe_spec _ 60992 _ _ (by decide +kernel))⟩
  · exact ⟨20332, bounded_of_cycle _ _ 52 2 20332 (by norm_num) (by decide +kernel) (allLe_spec _ 20332 _ _ (by decide +kernel))⟩
  · exact ⟨97688, bounded_of_cycle _ _ 57 5 97688 (by norm_num) (by decide +kernel) (allLe_spec _ 97688 _ _ (by decide +kernel))⟩
  · exact ⟨97688, bounded_of_cycle _ _ 57 5 97688 (by norm_num) (by decide +kernel) (allLe_spec _ 97688 _ _ (by decide +kernel))⟩
  · exact ⟨97688, bounded_of_cycle _ _ 57 5 97688 (by norm_num) (by decide +kernel) (allLe_spec _ 97688 _ _ (by decide +kernel))⟩
  · exact ⟨20336, bounded_of_cycle _ _ 52 2 20336 (by norm_num) (by decide +kernel) (allLe_spec _ 20336 _ _ (by decide +kernel))⟩
  · exact ⟨205904, bounded_of_cycle _ _ 57 5 205904 (by norm_num) (by decide +kernel) (allLe_spec _ 205904 _ _ (by decide +kernel))⟩
  · exact ⟨68636, bounded_of_cycle _ _ 57 5 68636 (by norm_num) (by decide +kernel) (allLe_spec _ 68636 _ _ (by decide +kernel))⟩
  · exact ⟨61016, bounded_of_cycle _ _ 19 18 61016 (by norm_num) (by decide +kernel) (allLe_spec _ 61016 _ _ (by decide +kernel))⟩
  · exact ⟨22880, bounded_of_cycle _ _ 19 18 22880 (by norm_num) (by decide +kernel) (allLe_spec _ 22880 _ _ (by decide +kernel))⟩
  · exact ⟨91532, bounded_of_cycle _ _ 41 5 91532 (by norm_num) (by decide +kernel) (allLe_spec _ 91532 _ _ (by decide +kernel))⟩
  · exact ⟨30512, bounded_of_cycle _ _ 19 18 30512 (by norm_num) (by decide +kernel) (allLe_spec _ 30512 _ _ (by decide +kernel))⟩
  · exact ⟨293240, bounded_of_cycle _ _ 134 18 293240 (by norm_num) (by decide +kernel) (allLe_spec _ 293240 _ _ (by decide +kernel))⟩
  · exact ⟨20344, bounded_of_cycle _ _ 19 18 20344 (by norm_num) (by decide +kernel) (allLe_spec _ 20344 _ _ (by decide +kernel))⟩
  · exact ⟨137324, bounded_of_cycle _ _ 57 5 137324 (by norm_num) (by decide +kernel) (allLe_spec _ 137324 _ _ (by decide +kernel))⟩
  · exact ⟨45776, bounded_of_cycle _ _ 41 5 45776 (by norm_num) (by decide +kernel) (allLe_spec _ 45776 _ _ (by decide +kernel))⟩
  · exact ⟨61040, bounded_of_cycle _ _ 41 5 61040 (by norm_num) (by decide +kernel) (allLe_spec _ 61040 _ _ (by decide +kernel))⟩
  · exact ⟨20348, bounded_of_cycle _ _ 41 5 20348 (by norm_num) (by decide +kernel) (allLe_spec _ 20348 _ _ (by decide +kernel))⟩
  · exact ⟨91568, bounded_of_cycle _ _ 41 5 91568 (by norm_num) (by decide +kernel) (allLe_spec _ 91568 _ _ (by decide +kernel))⟩
  · exact ⟨30524, bounded_of_cycle _ _ 41 5 30524 (by norm_num) (by decide +kernel) (allLe_spec _ 30524 _ _ (by decide +kernel))⟩
  · exact ⟨61052, bounded_of_cycle _ _ 41 5 61052 (by norm_num) (by decide +kernel) (allLe_spec _ 61052 _ _ (by decide +kernel))⟩
  · exact ⟨20352, bounded_of_cycle _ _ 44 5 20352 (by norm_num) (by decide +kernel) (allLe_spec _ 20352 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨835436, bounded_of_cycle _ _ 96 2 835436 (by norm_num) (by decide +kernel) (allLe_spec _ 835436 _ _ (by decide +kernel))⟩
  · exact ⟨835436, bounded_of_cycle _ _ 96 2 835436 (by norm_num) (by decide +kernel) (allLe_spec _ 835436 _ _ (by decide +kernel))⟩
  · exact ⟨835436, bounded_of_cycle _ _ 96 2 835436 (by norm_num) (by decide +kernel) (allLe_spec _ 835436 _ _ (by decide +kernel))⟩
  · exact ⟨103052, bounded_of_cycle _ _ 41 5 103052 (by norm_num) (by decide +kernel) (allLe_spec _ 103052 _ _ (by decide +kernel))⟩
  · exact ⟨30536, bounded_of_cycle _ _ 41 5 30536 (by norm_num) (by decide +kernel) (allLe_spec _ 30536 _ _ (by decide +kernel))⟩
  · exact ⟨195644, bounded_of_cycle _ _ 134 18 195644 (by norm_num) (by decide +kernel) (allLe_spec _ 195644 _ _ (by decide +kernel))⟩
  · exact ⟨25760, bounded_of_cycle _ _ 41 5 25760 (by norm_num) (by decide +kernel) (allLe_spec _ 25760 _ _ (by decide +kernel))⟩
  · exact ⟨137432, bounded_of_cycle _ _ 41 5 137432 (by norm_num) (by decide +kernel) (allLe_spec _ 137432 _ _ (by decide +kernel))⟩
  · exact ⟨51536, bounded_of_cycle _ _ 41 5 51536 (by norm_num) (by decide +kernel) (allLe_spec _ 51536 _ _ (by decide +kernel))⟩
  · exact ⟨61088, bounded_of_cycle _ _ 41 5 61088 (by norm_num) (by decide +kernel) (allLe_spec _ 61088 _ _ (by decide +kernel))⟩
  · exact ⟨20364, bounded_of_cycle _ _ 41 5 20364 (by norm_num) (by decide +kernel) (allLe_spec _ 20364 _ _ (by decide +kernel))⟩
  · exact ⟨91640, bounded_of_cycle _ _ 52 2 91640 (by norm_num) (by decide +kernel) (allLe_spec _ 91640 _ _ (by decide +kernel))⟩
  · exact ⟨34364, bounded_of_cycle _ _ 52 2 34364 (by norm_num) (by decide +kernel) (allLe_spec _ 34364 _ _ (by decide +kernel))⟩
  · exact ⟨61100, bounded_of_cycle _ _ 19 18 61100 (by norm_num) (by decide +kernel) (allLe_spec _ 61100 _ _ (by decide +kernel))⟩
  · exact ⟨20368, bounded_of_cycle _ _ 41 5 20368 (by norm_num) (by decide +kernel) (allLe_spec _ 20368 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨104492, bounded_of_cycle _ _ 96 2 104492 (by norm_num) (by decide +kernel) (allLe_spec _ 104492 _ _ (by decide +kernel))⟩
  · exact ⟨104492, bounded_of_cycle _ _ 96 2 104492 (by norm_num) (by decide +kernel) (allLe_spec _ 104492 _ _ (by decide +kernel))⟩
  · exact ⟨104492, bounded_of_cycle _ _ 96 2 104492 (by norm_num) (by decide +kernel) (allLe_spec _ 104492 _ _ (by decide +kernel))⟩
  · exact ⟨130520, bounded_of_cycle _ _ 57 5 130520 (by norm_num) (by decide +kernel) (allLe_spec _ 130520 _ _ (by decide +kernel))⟩
  · exact ⟨30560, bounded_of_cycle _ _ 19 18 30560 (by norm_num) (by decide +kernel) (allLe_spec _ 30560 _ _ (by decide +kernel))⟩
  · exact ⟨154712, bounded_of_cycle _ _ 134 18 154712 (by norm_num) (by decide +kernel) (allLe_spec _ 154712 _ _ (by decide +kernel))⟩
  · exact ⟨20376, bounded_of_cycle _ _ 19 18 20376 (by norm_num) (by decide +kernel) (allLe_spec _ 20376 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨45848, bounded_of_cycle _ _ 134 18 45848 (by norm_num) (by decide +kernel) (allLe_spec _ 45848 _ _ (by decide +kernel))⟩
  · exact ⟨61136, bounded_of_cycle _ _ 134 18 61136 (by norm_num) (by decide +kernel) (allLe_spec _ 61136 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 134 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨91712, bounded_of_cycle _ _ 134 18 91712 (by norm_num) (by decide +kernel) (allLe_spec _ 91712 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 134 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨123932, bounded_of_cycle _ _ 96 2 123932 (by norm_num) (by decide +kernel) (allLe_spec _ 123932 _ _ (by decide +kernel))⟩
  · exact ⟨20384, bounded_of_cycle _ _ 19 18 20384 (by norm_num) (by decide +kernel) (allLe_spec _ 20384 _ _ (by decide +kernel))⟩
  · exact ⟨309584, bounded_of_cycle _ _ 72 18 309584 (by norm_num) (by decide +kernel) (allLe_spec _ 309584 _ _ (by decide +kernel))⟩
  · exact ⟨103196, bounded_of_cycle _ _ 72 18 103196 (by norm_num) (by decide +kernel) (allLe_spec _ 103196 _ _ (by decide +kernel))⟩
  · exact ⟨61160, bounded_of_cycle _ _ 52 2 61160 (by norm_num) (by decide +kernel) (allLe_spec _ 61160 _ _ (by decide +kernel))⟩
  · exact ⟨34400, bounded_of_cycle _ _ 52 2 34400 (by norm_num) (by decide +kernel) (allLe_spec _ 34400 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨30584, bounded_of_cycle _ _ 52 2 30584 (by norm_num) (by decide +kernel) (allLe_spec _ 30584 _ _ (by decide +kernel))⟩
  · exact ⟨68816, bounded_of_cycle _ _ 52 2 68816 (by norm_num) (by decide +kernel) (allLe_spec _ 68816 _ _ (by decide +kernel))⟩
  · exact ⟨20392, bounded_of_cycle _ _ 52 2 20392 (by norm_num) (by decide +kernel) (allLe_spec _ 20392 _ _ (by decide +kernel))⟩
  · exact ⟨137648, bounded_of_cycle _ _ 52 2 137648 (by norm_num) (by decide +kernel) (allLe_spec _ 137648 _ _ (by decide +kernel))⟩
  · exact ⟨45884, bounded_of_cycle _ _ 52 2 45884 (by norm_num) (by decide +kernel) (allLe_spec _ 45884 _ _ (by decide +kernel))⟩
  · exact ⟨61184, bounded_of_cycle _ _ 19 18 61184 (by norm_num) (by decide +kernel) (allLe_spec _ 61184 _ _ (by decide +kernel))⟩
  · exact ⟨20396, bounded_of_cycle _ _ 19 18 20396 (by norm_num) (by decide +kernel) (allLe_spec _ 20396 _ _ (by decide +kernel))⟩
  · exact ⟨116156, bounded_of_cycle _ _ 96 2 116156 (by norm_num) (by decide +kernel) (allLe_spec _ 116156 _ _ (by decide +kernel))⟩
  · exact ⟨116156, bounded_of_cycle _ _ 96 2 116156 (by norm_num) (by decide +kernel) (allLe_spec _ 116156 _ _ (by decide +kernel))⟩
  · exact ⟨61196, bounded_of_cycle _ _ 52 2 61196 (by norm_num) (by decide +kernel) (allLe_spec _ 61196 _ _ (by decide +kernel))⟩

set_option maxRecDepth 100000 in
private theorem block4 (n : ℕ) (h1 : 20400 ≤ n) (h2 : n ≤ 20499) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨20400, bounded_of_cycle _ _ 19 18 20400 (by norm_num) (by decide +kernel) (allLe_spec _ 20400 _ _ (by decide +kernel))⟩
  · exact ⟨206552, bounded_of_cycle _ _ 57 5 206552 (by norm_num) (by decide +kernel) (allLe_spec _ 206552 _ _ (by decide +kernel))⟩
  · exact ⟨77456, bounded_of_cycle _ _ 57 5 77456 (by norm_num) (by decide +kernel) (allLe_spec _ 77456 _ _ (by decide +kernel))⟩
  · exact ⟨61208, bounded_of_cycle _ _ 52 2 61208 (by norm_num) (by decide +kernel) (allLe_spec _ 61208 _ _ (by decide +kernel))⟩
  · exact ⟨22952, bounded_of_cycle _ _ 52 2 22952 (by norm_num) (by decide +kernel) (allLe_spec _ 22952 _ _ (by decide +kernel))⟩
  · exact ⟨91820, bounded_of_cycle _ _ 52 2 91820 (by norm_num) (by decide +kernel) (allLe_spec _ 91820 _ _ (by decide +kernel))⟩
  · exact ⟨30608, bounded_of_cycle _ _ 52 2 30608 (by norm_num) (by decide +kernel) (allLe_spec _ 30608 _ _ (by decide +kernel))⟩
  · exact ⟨130736, bounded_of_cycle _ _ 57 5 130736 (by norm_num) (by decide +kernel) (allLe_spec _ 130736 _ _ (by decide +kernel))⟩
  · exact ⟨20408, bounded_of_cycle _ _ 52 2 20408 (by norm_num) (by decide +kernel) (allLe_spec _ 20408 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨45920, bounded_of_cycle _ _ 52 2 45920 (by norm_num) (by decide +kernel) (allLe_spec _ 45920 _ _ (by decide +kernel))⟩
  · exact ⟨61232, bounded_of_cycle _ _ 52 2 61232 (by norm_num) (by decide +kernel) (allLe_spec _ 61232 _ _ (by decide +kernel))⟩
  · exact ⟨20412, bounded_of_cycle _ _ 52 2 20412 (by norm_num) (by decide +kernel) (allLe_spec _ 20412 _ _ (by decide +kernel))⟩
  · exact ⟨91856, bounded_of_cycle _ _ 52 2 91856 (by norm_num) (by decide +kernel) (allLe_spec _ 91856 _ _ (by decide +kernel))⟩
  · exact ⟨30620, bounded_of_cycle _ _ 52 2 30620 (by norm_num) (by decide +kernel) (allLe_spec _ 30620 _ _ (by decide +kernel))⟩
  · exact ⟨61244, bounded_of_cycle _ _ 52 2 61244 (by norm_num) (by decide +kernel) (allLe_spec _ 61244 _ _ (by decide +kernel))⟩
  · exact ⟨20416, bounded_of_cycle _ _ 19 18 20416 (by norm_num) (by decide +kernel) (allLe_spec _ 20416 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨155036, bounded_of_cycle _ _ 96 2 155036 (by norm_num) (by decide +kernel) (allLe_spec _ 155036 _ _ (by decide +kernel))⟩
  · exact ⟨61256, bounded_of_cycle _ _ 52 2 61256 (by norm_num) (by decide +kernel) (allLe_spec _ 61256 _ _ (by decide +kernel))⟩
  · exact ⟨51680, bounded_of_cycle _ _ 52 2 51680 (by norm_num) (by decide +kernel) (allLe_spec _ 51680 _ _ (by decide +kernel))⟩
  · exact ⟨103376, bounded_of_cycle _ _ 96 2 103376 (by norm_num) (by decide +kernel) (allLe_spec _ 103376 _ _ (by decide +kernel))⟩
  · exact ⟨30632, bounded_of_cycle _ _ 52 2 30632 (by norm_num) (by decide +kernel) (allLe_spec _ 30632 _ _ (by decide +kernel))⟩
  · exact ⟨68924, bounded_of_cycle _ _ 96 2 68924 (by norm_num) (by decide +kernel) (allLe_spec _ 68924 _ _ (by decide +kernel))⟩
  · exact ⟨20424, bounded_of_cycle _ _ 52 2 20424 (by norm_num) (by decide +kernel) (allLe_spec _ 20424 _ _ (by decide +kernel))⟩
  · exact ⟨447608, bounded_of_cycle _ _ 103 18 447608 (by norm_num) (by decide +kernel) (allLe_spec _ 447608 _ _ (by decide +kernel))⟩
  · exact ⟨447608, bounded_of_cycle _ _ 103 18 447608 (by norm_num) (by decide +kernel) (allLe_spec _ 447608 _ _ (by decide +kernel))⟩
  · exact ⟨61280, bounded_of_cycle _ _ 52 2 61280 (by norm_num) (by decide +kernel) (allLe_spec _ 61280 _ _ (by decide +kernel))⟩
  · exact ⟨20428, bounded_of_cycle _ _ 52 2 20428 (by norm_num) (by decide +kernel) (allLe_spec _ 20428 _ _ (by decide +kernel))⟩
  · exact ⟨91928, bounded_of_cycle _ _ 57 5 91928 (by norm_num) (by decide +kernel) (allLe_spec _ 91928 _ _ (by decide +kernel))⟩
  · exact ⟨34472, bounded_of_cycle _ _ 57 5 34472 (by norm_num) (by decide +kernel) (allLe_spec _ 34472 _ _ (by decide +kernel))⟩
  · exact ⟨61292, bounded_of_cycle _ _ 57 5 61292 (by norm_num) (by decide +kernel) (allLe_spec _ 61292 _ _ (by decide +kernel))⟩
  · exact ⟨20432, bounded_of_cycle _ _ 52 2 20432 (by norm_num) (by decide +kernel) (allLe_spec _ 20432 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨68960, bounded_of_cycle _ _ 52 2 68960 (by norm_num) (by decide +kernel) (allLe_spec _ 68960 _ _ (by decide +kernel))⟩
  · exact ⟨61304, bounded_of_cycle _ _ 52 2 61304 (by norm_num) (by decide +kernel) (allLe_spec _ 61304 _ _ (by decide +kernel))⟩
  · exact ⟨22988, bounded_of_cycle _ _ 52 2 22988 (by norm_num) (by decide +kernel) (allLe_spec _ 22988 _ _ (by decide +kernel))⟩
  · exact ⟨91964, bounded_of_cycle _ _ 57 5 91964 (by norm_num) (by decide +kernel) (allLe_spec _ 91964 _ _ (by decide +kernel))⟩
  · exact ⟨30656, bounded_of_cycle _ _ 52 2 30656 (by norm_num) (by decide +kernel) (allLe_spec _ 30656 _ _ (by decide +kernel))⟩
  · exact ⟨1491536, bounded_of_cycle _ _ 69 18 1491536 (by norm_num) (by decide +kernel) (allLe_spec _ 1491536 _ _ (by decide +kernel))⟩
  · exact ⟨20440, bounded_of_cycle _ _ 52 2 20440 (by norm_num) (by decide +kernel) (allLe_spec _ 20440 _ _ (by decide +kernel))⟩
  · exact ⟨165728, bounded_of_cycle _ _ 43 18 165728 (by norm_num) (by decide +kernel) (allLe_spec _ 165728 _ _ (by decide +kernel))⟩
  · exact ⟨45992, bounded_of_cycle _ _ 57 5 45992 (by norm_num) (by decide +kernel) (allLe_spec _ 45992 _ _ (by decide +kernel))⟩
  · exact ⟨61328, bounded_of_cycle _ _ 57 5 61328 (by norm_num) (by decide +kernel) (allLe_spec _ 61328 _ _ (by decide +kernel))⟩
  · exact ⟨25868, bounded_of_cycle _ _ 57 5 25868 (by norm_num) (by decide +kernel) (allLe_spec _ 25868 _ _ (by decide +kernel))⟩
  · exact ⟨92000, bounded_of_cycle _ _ 52 2 92000 (by norm_num) (by decide +kernel) (allLe_spec _ 92000 _ _ (by decide +kernel))⟩
  · exact ⟨30668, bounded_of_cycle _ _ 52 2 30668 (by norm_num) (by decide +kernel) (allLe_spec _ 30668 _ _ (by decide +kernel))⟩
  · exact ⟨61340, bounded_of_cycle _ _ 96 2 61340 (by norm_num) (by decide +kernel) (allLe_spec _ 61340 _ _ (by decide +kernel))⟩
  · exact ⟨20448, bounded_of_cycle _ _ 52 2 20448 (by norm_num) (by decide +kernel) (allLe_spec _ 20448 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨103520, bounded_of_cycle _ _ 57 5 103520 (by norm_num) (by decide +kernel) (allLe_spec _ 103520 _ _ (by decide +kernel))⟩
  · exact ⟨61352, bounded_of_cycle _ _ 57 5 61352 (by norm_num) (by decide +kernel) (allLe_spec _ 61352 _ _ (by decide +kernel))⟩
  · exact ⟨34508, bounded_of_cycle _ _ 57 5 34508 (by norm_num) (by decide +kernel) (allLe_spec _ 34508 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨30680, bounded_of_cycle _ _ 52 2 30680 (by norm_num) (by decide +kernel) (allLe_spec _ 30680 _ _ (by decide +kernel))⟩
  · exact ⟨69032, bounded_of_cycle _ _ 57 5 69032 (by norm_num) (by decide +kernel) (allLe_spec _ 69032 _ _ (by decide +kernel))⟩
  · exact ⟨20456, bounded_of_cycle _ _ 52 2 20456 (by norm_num) (by decide +kernel) (allLe_spec _ 20456 _ _ (by decide +kernel))⟩
  · exact ⟨138080, bounded_of_cycle _ _ 57 5 138080 (by norm_num) (by decide +kernel) (allLe_spec _ 138080 _ _ (by decide +kernel))⟩
  · exact ⟨46028, bounded_of_cycle _ _ 57 5 46028 (by norm_num) (by decide +kernel) (allLe_spec _ 46028 _ _ (by decide +kernel))⟩
  · exact ⟨61376, bounded_of_cycle _ _ 52 2 61376 (by norm_num) (by decide +kernel) (allLe_spec _ 61376 _ _ (by decide +kernel))⟩
  · exact ⟨20460, bounded_of_cycle _ _ 52 2 20460 (by norm_num) (by decide +kernel) (allLe_spec _ 20460 _ _ (by decide +kernel))⟩
  · exact ⟨92072, bounded_of_cycle _ _ 96 2 92072 (by norm_num) (by decide +kernel) (allLe_spec _ 92072 _ _ (by decide +kernel))⟩
  · exact ⟨51788, bounded_of_cycle _ _ 96 2 51788 (by norm_num) (by decide +kernel) (allLe_spec _ 51788 _ _ (by decide +kernel))⟩
  · exact ⟨61388, bounded_of_cycle _ _ 57 5 61388 (by norm_num) (by decide +kernel) (allLe_spec _ 61388 _ _ (by decide +kernel))⟩
  · exact ⟨20464, bounded_of_cycle _ _ 52 2 20464 (by norm_num) (by decide +kernel) (allLe_spec _ 20464 _ _ (by decide +kernel))⟩
  · exact ⟨207200, bounded_of_cycle _ _ 57 5 207200 (by norm_num) (by decide +kernel) (allLe_spec _ 207200 _ _ (by decide +kernel))⟩
  · exact ⟨69068, bounded_of_cycle _ _ 57 5 69068 (by norm_num) (by decide +kernel) (allLe_spec _ 69068 _ _ (by decide +kernel))⟩
  · exact ⟨61400, bounded_of_cycle _ _ 57 5 61400 (by norm_num) (by decide +kernel) (allLe_spec _ 61400 _ _ (by decide +kernel))⟩
  · exact ⟨23024, bounded_of_cycle _ _ 57 5 23024 (by norm_num) (by decide +kernel) (allLe_spec _ 23024 _ _ (by decide +kernel))⟩
  · exact ⟨92108, bounded_of_cycle _ _ 57 5 92108 (by norm_num) (by decide +kernel) (allLe_spec _ 92108 _ _ (by decide +kernel))⟩
  · exact ⟨30704, bounded_of_cycle _ _ 57 5 30704 (by norm_num) (by decide +kernel) (allLe_spec _ 30704 _ _ (by decide +kernel))⟩
  · exact ⟨103628, bounded_of_cycle _ _ 34 2 103628 (by norm_num) (by decide +kernel) (allLe_spec _ 103628 _ _ (by decide +kernel))⟩
  · exact ⟨20472, bounded_of_cycle _ _ 57 5 20472 (by norm_num) (by decide +kernel) (allLe_spec _ 20472 _ _ (by decide +kernel))⟩
  · exact ⟨138188, bounded_of_cycle _ _ 34 2 138188 (by norm_num) (by decide +kernel) (allLe_spec _ 138188 _ _ (by decide +kernel))⟩
  · exact ⟨46064, bounded_of_cycle _ _ 57 5 46064 (by norm_num) (by decide +kernel) (allLe_spec _ 46064 _ _ (by decide +kernel))⟩
  · exact ⟨61424, bounded_of_cycle _ _ 57 5 61424 (by norm_num) (by decide +kernel) (allLe_spec _ 61424 _ _ (by decide +kernel))⟩
  · exact ⟨20476, bounded_of_cycle _ _ 57 5 20476 (by norm_num) (by decide +kernel) (allLe_spec _ 20476 _ _ (by decide +kernel))⟩
  · exact ⟨92144, bounded_of_cycle _ _ 34 2 92144 (by norm_num) (by decide +kernel) (allLe_spec _ 92144 _ _ (by decide +kernel))⟩
  · exact ⟨30716, bounded_of_cycle _ _ 34 2 30716 (by norm_num) (by decide +kernel) (allLe_spec _ 30716 _ _ (by decide +kernel))⟩
  · exact ⟨61436, bounded_of_cycle _ _ 34 2 61436 (by norm_num) (by decide +kernel) (allLe_spec _ 61436 _ _ (by decide +kernel))⟩
  · exact ⟨20480, bounded_of_cycle _ _ 10 5 20480 (by norm_num) (by decide +kernel) (allLe_spec _ 20480 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨1771472, bounded_of_cycle _ _ 96 2 1771472 (by norm_num) (by decide +kernel) (allLe_spec _ 1771472 _ _ (by decide +kernel))⟩
  · exact ⟨590492, bounded_of_cycle _ _ 96 2 590492 (by norm_num) (by decide +kernel) (allLe_spec _ 590492 _ _ (by decide +kernel))⟩
  · exact ⟨590492, bounded_of_cycle _ _ 96 2 590492 (by norm_num) (by decide +kernel) (allLe_spec _ 590492 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨196832, bounded_of_cycle _ _ 96 2 196832 (by norm_num) (by decide +kernel) (allLe_spec _ 196832 _ _ (by decide +kernel))⟩
  · exact ⟨87500, bounded_of_cycle _ _ 103 18 87500 (by norm_num) (by decide +kernel) (allLe_spec _ 87500 _ _ (by decide +kernel))⟩
  · exact ⟨196832, bounded_of_cycle _ _ 96 2 196832 (by norm_num) (by decide +kernel) (allLe_spec _ 196832 _ _ (by decide +kernel))⟩
  · exact ⟨138296, bounded_of_cycle _ _ 96 2 138296 (by norm_num) (by decide +kernel) (allLe_spec _ 138296 _ _ (by decide +kernel))⟩
  · exact ⟨98444, bounded_of_cycle _ _ 96 2 98444 (by norm_num) (by decide +kernel) (allLe_spec _ 98444 _ _ (by decide +kernel))⟩
  · exact ⟨65612, bounded_of_cycle _ _ 96 2 65612 (by norm_num) (by decide +kernel) (allLe_spec _ 65612 _ _ (by decide +kernel))⟩
  · exact ⟨65612, bounded_of_cycle _ _ 96 2 65612 (by norm_num) (by decide +kernel) (allLe_spec _ 65612 _ _ (by decide +kernel))⟩
  · exact ⟨92216, bounded_of_cycle _ _ 103 18 92216 (by norm_num) (by decide +kernel) (allLe_spec _ 92216 _ _ (by decide +kernel))⟩
  · exact ⟨43760, bounded_of_cycle _ _ 103 18 43760 (by norm_num) (by decide +kernel) (allLe_spec _ 43760 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨65612, bounded_of_cycle _ _ 96 2 65612 (by norm_num) (by decide +kernel) (allLe_spec _ 65612 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨69176, bounded_of_cycle _ _ 96 2 69176 (by norm_num) (by decide +kernel) (allLe_spec _ 69176 _ _ (by decide +kernel))⟩
  · exact ⟨61496, bounded_of_cycle _ _ 96 2 61496 (by norm_num) (by decide +kernel) (allLe_spec _ 61496 _ _ (by decide +kernel))⟩

set_option maxRecDepth 100000 in
private theorem block5 (n : ℕ) (h1 : 20500 ≤ n) (h2 : n ≤ 20599) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨29180, bounded_of_cycle _ _ 96 2 29180 (by norm_num) (by decide +kernel) (allLe_spec _ 29180 _ _ (by decide +kernel))⟩
  · exact ⟨2558792, bounded_of_cycle _ _ 119 5 2558792 (by norm_num) (by decide +kernel) (allLe_spec _ 2558792 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨262712, bounded_of_cycle _ _ 65 2 262712 (by norm_num) (by decide +kernel) (allLe_spec _ 262712 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨249320, bounded_of_cycle _ _ 103 18 249320 (by norm_num) (by decide +kernel) (allLe_spec _ 249320 _ _ (by decide +kernel))⟩
  · exact ⟨249320, bounded_of_cycle _ _ 103 18 249320 (by norm_num) (by decide +kernel) (allLe_spec _ 249320 _ _ (by decide +kernel))⟩
  · exact ⟨249320, bounded_of_cycle _ _ 103 18 249320 (by norm_num) (by decide +kernel) (allLe_spec _ 249320 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨631424, bounded_of_cycle _ _ 132 5 631424 (by norm_num) (by decide +kernel) (allLe_spec _ 631424 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨175232, bounded_of_cycle _ _ 65 2 175232 (by norm_num) (by decide +kernel) (allLe_spec _ 175232 _ _ (by decide +kernel))⟩
  · exact ⟨61544, bounded_of_cycle _ _ 65 2 61544 (by norm_num) (by decide +kernel) (allLe_spec _ 61544 _ _ (by decide +kernel))⟩
  · exact ⟨34616, bounded_of_cycle _ _ 65 2 34616 (by norm_num) (by decide +kernel) (allLe_spec _ 34616 _ _ (by decide +kernel))⟩
  · exact ⟨155792, bounded_of_cycle _ _ 132 5 155792 (by norm_num) (by decide +kernel) (allLe_spec _ 155792 _ _ (by decide +kernel))⟩
  · exact ⟨30776, bounded_of_cycle _ _ 65 2 30776 (by norm_num) (by decide +kernel) (allLe_spec _ 30776 _ _ (by decide +kernel))⟩
  · exact ⟨69248, bounded_of_cycle _ _ 26 5 69248 (by norm_num) (by decide +kernel) (allLe_spec _ 69248 _ _ (by decide +kernel))⟩
  · exact ⟨27704, bounded_of_cycle _ _ 65 2 27704 (by norm_num) (by decide +kernel) (allLe_spec _ 27704 _ _ (by decide +kernel))⟩
  · exact ⟨166376, bounded_of_cycle _ _ 132 5 166376 (by norm_num) (by decide +kernel) (allLe_spec _ 166376 _ _ (by decide +kernel))⟩
  · exact ⟨166376, bounded_of_cycle _ _ 132 5 166376 (by norm_num) (by decide +kernel) (allLe_spec _ 166376 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨221888, bounded_of_cycle _ _ 65 2 221888 (by norm_num) (by decide +kernel) (allLe_spec _ 221888 _ _ (by decide +kernel))⟩
  · exact ⟨221888, bounded_of_cycle _ _ 65 2 221888 (by norm_num) (by decide +kernel) (allLe_spec _ 221888 _ _ (by decide +kernel))⟩
  · exact ⟨61580, bounded_of_cycle _ _ 65 2 61580 (by norm_num) (by decide +kernel) (allLe_spec _ 61580 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨116912, bounded_of_cycle _ _ 103 18 116912 (by norm_num) (by decide +kernel) (allLe_spec _ 116912 _ _ (by decide +kernel))⟩
  · exact ⟨61592, bounded_of_cycle _ _ 65 2 61592 (by norm_num) (by decide +kernel) (allLe_spec _ 61592 _ _ (by decide +kernel))⟩
  · exact ⟨23096, bounded_of_cycle _ _ 65 2 23096 (by norm_num) (by decide +kernel) (allLe_spec _ 23096 _ _ (by decide +kernel))⟩
  · exact ⟨92396, bounded_of_cycle _ _ 26 5 92396 (by norm_num) (by decide +kernel) (allLe_spec _ 92396 _ _ (by decide +kernel))⟩
  · exact ⟨30800, bounded_of_cycle _ _ 65 2 30800 (by norm_num) (by decide +kernel) (allLe_spec _ 30800 _ _ (by decide +kernel))⟩
  · exact ⟨187292, bounded_of_cycle _ _ 103 18 187292 (by norm_num) (by decide +kernel) (allLe_spec _ 187292 _ _ (by decide +kernel))⟩
  · exact ⟨20536, bounded_of_cycle _ _ 65 2 20536 (by norm_num) (by decide +kernel) (allLe_spec _ 20536 _ _ (by decide +kernel))⟩
  · exact ⟨148016, bounded_of_cycle _ _ 96 2 148016 (by norm_num) (by decide +kernel) (allLe_spec _ 148016 _ _ (by decide +kernel))⟩
  · exact ⟨46208, bounded_of_cycle _ _ 26 5 46208 (by norm_num) (by decide +kernel) (allLe_spec _ 46208 _ _ (by decide +kernel))⟩
  · exact ⟨61616, bounded_of_cycle _ _ 26 5 61616 (by norm_num) (by decide +kernel) (allLe_spec _ 61616 _ _ (by decide +kernel))⟩
  · exact ⟨20540, bounded_of_cycle _ _ 26 5 20540 (by norm_num) (by decide +kernel) (allLe_spec _ 20540 _ _ (by decide +kernel))⟩
  · exact ⟨92432, bounded_of_cycle _ _ 103 18 92432 (by norm_num) (by decide +kernel) (allLe_spec _ 92432 _ _ (by decide +kernel))⟩
  · exact ⟨65792, bounded_of_cycle _ _ 103 18 65792 (by norm_num) (by decide +kernel) (allLe_spec _ 65792 _ _ (by decide +kernel))⟩
  · exact ⟨61628, bounded_of_cycle _ _ 65 2 61628 (by norm_num) (by decide +kernel) (allLe_spec _ 61628 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 103 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨156008, bounded_of_cycle _ _ 41 18 156008 (by norm_num) (by decide +kernel) (allLe_spec _ 156008 _ _ (by decide +kernel))⟩
  · exact ⟨87752, bounded_of_cycle _ _ 41 18 87752 (by norm_num) (by decide +kernel) (allLe_spec _ 87752 _ _ (by decide +kernel))⟩
  · exact ⟨87752, bounded_of_cycle _ _ 41 18 87752 (by norm_num) (by decide +kernel) (allLe_spec _ 87752 _ _ (by decide +kernel))⟩
  · exact ⟨104024, bounded_of_cycle _ _ 103 18 104024 (by norm_num) (by decide +kernel) (allLe_spec _ 104024 _ _ (by decide +kernel))⟩
  · exact ⟨30824, bounded_of_cycle _ _ 65 2 30824 (by norm_num) (by decide +kernel) (allLe_spec _ 30824 _ _ (by decide +kernel))⟩
  · exact ⟨69356, bounded_of_cycle _ _ 103 18 69356 (by norm_num) (by decide +kernel) (allLe_spec _ 69356 _ _ (by decide +kernel))⟩
  · exact ⟨20552, bounded_of_cycle _ _ 65 2 20552 (by norm_num) (by decide +kernel) (allLe_spec _ 20552 _ _ (by decide +kernel))⟩
  · exact ⟨138728, bounded_of_cycle _ _ 96 2 138728 (by norm_num) (by decide +kernel) (allLe_spec _ 138728 _ _ (by decide +kernel))⟩
  · exact ⟨78032, bounded_of_cycle _ _ 96 2 78032 (by norm_num) (by decide +kernel) (allLe_spec _ 78032 _ _ (by decide +kernel))⟩
  · exact ⟨61664, bounded_of_cycle _ _ 65 2 61664 (by norm_num) (by decide +kernel) (allLe_spec _ 61664 _ _ (by decide +kernel))⟩
  · exact ⟨20556, bounded_of_cycle _ _ 65 2 20556 (by norm_num) (by decide +kernel) (allLe_spec _ 20556 _ _ (by decide +kernel))⟩
  · exact ⟨92504, bounded_of_cycle _ _ 26 5 92504 (by norm_num) (by decide +kernel) (allLe_spec _ 92504 _ _ (by decide +kernel))⟩
  · exact ⟨34688, bounded_of_cycle _ _ 26 5 34688 (by norm_num) (by decide +kernel) (allLe_spec _ 34688 _ _ (by decide +kernel))⟩
  · exact ⟨61676, bounded_of_cycle _ _ 26 5 61676 (by norm_num) (by decide +kernel) (allLe_spec _ 61676 _ _ (by decide +kernel))⟩
  · exact ⟨20560, bounded_of_cycle _ _ 65 2 20560 (by norm_num) (by decide +kernel) (allLe_spec _ 20560 _ _ (by decide +kernel))⟩
  · exact ⟨208172, bounded_of_cycle _ _ 103 18 208172 (by norm_num) (by decide +kernel) (allLe_spec _ 208172 _ _ (by decide +kernel))⟩
  · exact ⟨69392, bounded_of_cycle _ _ 103 18 69392 (by norm_num) (by decide +kernel) (allLe_spec _ 69392 _ _ (by decide +kernel))⟩
  · exact ⟨61688, bounded_of_cycle _ _ 103 18 61688 (by norm_num) (by decide +kernel) (allLe_spec _ 61688 _ _ (by decide +kernel))⟩
  · exact ⟨43904, bounded_of_cycle _ _ 103 18 43904 (by norm_num) (by decide +kernel) (allLe_spec _ 43904 _ _ (by decide +kernel))⟩
  · exact ⟨92540, bounded_of_cycle _ _ 88 5 92540 (by norm_num) (by decide +kernel) (allLe_spec _ 92540 _ _ (by decide +kernel))⟩
  · exact ⟨30848, bounded_of_cycle _ _ 26 5 30848 (by norm_num) (by decide +kernel) (allLe_spec _ 30848 _ _ (by decide +kernel))⟩
  · exact ⟨667064, bounded_of_cycle _ _ 103 18 667064 (by norm_num) (by decide +kernel) (allLe_spec _ 667064 _ _ (by decide +kernel))⟩
  · exact ⟨20568, bounded_of_cycle _ _ 26 5 20568 (by norm_num) (by decide +kernel) (allLe_spec _ 20568 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨316568, bounded_of_cycle _ _ 147 5 316568 (by norm_num) (by decide +kernel) (allLe_spec _ 316568 _ _ (by decide +kernel))⟩
  · exact ⟨316568, bounded_of_cycle _ _ 147 5 316568 (by norm_num) (by decide +kernel) (allLe_spec _ 316568 _ _ (by decide +kernel))⟩
  · exact ⟨316568, bounded_of_cycle _ _ 147 5 316568 (by norm_num) (by decide +kernel) (allLe_spec _ 316568 _ _ (by decide +kernel))⟩
  · exact ⟨92576, bounded_of_cycle _ _ 103 18 92576 (by norm_num) (by decide +kernel) (allLe_spec _ 92576 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨61724, bounded_of_cycle _ _ 65 2 61724 (by norm_num) (by decide +kernel) (allLe_spec _ 61724 _ _ (by decide +kernel))⟩
  · exact ⟨20576, bounded_of_cycle _ _ 26 5 20576 (by norm_num) (by decide +kernel) (allLe_spec _ 20576 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨104168, bounded_of_cycle _ _ 65 2 104168 (by norm_num) (by decide +kernel) (allLe_spec _ 104168 _ _ (by decide +kernel))⟩
  · exact ⟨61736, bounded_of_cycle _ _ 65 2 61736 (by norm_num) (by decide +kernel) (allLe_spec _ 61736 _ _ (by decide +kernel))⟩
  · exact ⟨58592, bounded_of_cycle _ _ 65 2 58592 (by norm_num) (by decide +kernel) (allLe_spec _ 58592 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨69464, bounded_of_cycle _ _ 103 18 69464 (by norm_num) (by decide +kernel) (allLe_spec _ 69464 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨138944, bounded_of_cycle _ _ 103 18 138944 (by norm_num) (by decide +kernel) (allLe_spec _ 138944 _ _ (by decide +kernel))⟩
  · exact ⟨46316, bounded_of_cycle _ _ 103 18 46316 (by norm_num) (by decide +kernel) (allLe_spec _ 46316 _ _ (by decide +kernel))⟩
  · exact ⟨61760, bounded_of_cycle _ _ 103 18 61760 (by norm_num) (by decide +kernel) (allLe_spec _ 61760 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨92648, bounded_of_cycle _ _ 103 18 92648 (by norm_num) (by decide +kernel) (allLe_spec _ 92648 _ _ (by decide +kernel))⟩
  · exact ⟨52112, bounded_of_cycle _ _ 103 18 52112 (by norm_num) (by decide +kernel) (allLe_spec _ 52112 _ _ (by decide +kernel))⟩
  · exact ⟨61772, bounded_of_cycle _ _ 103 18 61772 (by norm_num) (by decide +kernel) (allLe_spec _ 61772 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨208496, bounded_of_cycle _ _ 41 18 208496 (by norm_num) (by decide +kernel) (allLe_spec _ 208496 _ _ (by decide +kernel))⟩
  · exact ⟨69500, bounded_of_cycle _ _ 41 18 69500 (by norm_num) (by decide +kernel) (allLe_spec _ 69500 _ _ (by decide +kernel))⟩
  · exact ⟨61784, bounded_of_cycle _ _ 26 5 61784 (by norm_num) (by decide +kernel) (allLe_spec _ 61784 _ _ (by decide +kernel))⟩
  · exact ⟨23168, bounded_of_cycle _ _ 26 5 23168 (by norm_num) (by decide +kernel) (allLe_spec _ 23168 _ _ (by decide +kernel))⟩
  · exact ⟨92684, bounded_of_cycle _ _ 103 18 92684 (by norm_num) (by decide +kernel) (allLe_spec _ 92684 _ _ (by decide +kernel))⟩
  · exact ⟨30896, bounded_of_cycle _ _ 26 5 30896 (by norm_num) (by decide +kernel) (allLe_spec _ 30896 _ _ (by decide +kernel))⟩
  · exact ⟨117308, bounded_of_cycle _ _ 103 18 117308 (by norm_num) (by decide +kernel) (allLe_spec _ 117308 _ _ (by decide +kernel))⟩

set_option maxRecDepth 100000 in
private theorem block6 (n : ℕ) (h1 : 20600 ≤ n) (h2 : n ≤ 20699) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨20600, bounded_of_cycle _ _ 26 5 20600 (by norm_num) (by decide +kernel) (allLe_spec _ 20600 _ _ (by decide +kernel))⟩
  · exact ⟨139052, bounded_of_cycle _ _ 103 18 139052 (by norm_num) (by decide +kernel) (allLe_spec _ 139052 _ _ (by decide +kernel))⟩
  · exact ⟨46352, bounded_of_cycle _ _ 103 18 46352 (by norm_num) (by decide +kernel) (allLe_spec _ 46352 _ _ (by decide +kernel))⟩
  · exact ⟨61808, bounded_of_cycle _ _ 103 18 61808 (by norm_num) (by decide +kernel) (allLe_spec _ 61808 _ _ (by decide +kernel))⟩
  · exact ⟨29324, bounded_of_cycle _ _ 103 18 29324 (by norm_num) (by decide +kernel) (allLe_spec _ 29324 _ _ (by decide +kernel))⟩
  · exact ⟨92720, bounded_of_cycle _ _ 103 18 92720 (by norm_num) (by decide +kernel) (allLe_spec _ 92720 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨61820, bounded_of_cycle _ _ 103 18 61820 (by norm_num) (by decide +kernel) (allLe_spec _ 61820 _ _ (by decide +kernel))⟩
  · exact ⟨20608, bounded_of_cycle _ _ 26 5 20608 (by norm_num) (by decide +kernel) (allLe_spec _ 20608 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨264080, bounded_of_cycle _ _ 65 2 264080 (by norm_num) (by decide +kernel) (allLe_spec _ 264080 _ _ (by decide +kernel))⟩
  · exact ⟨78248, bounded_of_cycle _ _ 65 2 78248 (by norm_num) (by decide +kernel) (allLe_spec _ 78248 _ _ (by decide +kernel))⟩
  · exact ⟨78248, bounded_of_cycle _ _ 65 2 78248 (by norm_num) (by decide +kernel) (allLe_spec _ 78248 _ _ (by decide +kernel))⟩
  · exact ⟨104348, bounded_of_cycle _ _ 96 18 104348 (by norm_num) (by decide +kernel) (allLe_spec _ 104348 _ _ (by decide +kernel))⟩
  · exact ⟨44012, bounded_of_cycle _ _ 65 2 44012 (by norm_num) (by decide +kernel) (allLe_spec _ 44012 _ _ (by decide +kernel))⟩
  · exact ⟨176096, bounded_of_cycle _ _ 96 18 176096 (by norm_num) (by decide +kernel) (allLe_spec _ 176096 _ _ (by decide +kernel))⟩
  · exact ⟨44012, bounded_of_cycle _ _ 65 2 44012 (by norm_num) (by decide +kernel) (allLe_spec _ 44012 _ _ (by decide +kernel))⟩
  · exact ⟨139160, bounded_of_cycle _ _ 103 18 139160 (by norm_num) (by decide +kernel) (allLe_spec _ 139160 _ _ (by decide +kernel))⟩
  · exact ⟨52184, bounded_of_cycle _ _ 103 18 52184 (by norm_num) (by decide +kernel) (allLe_spec _ 52184 _ _ (by decide +kernel))⟩
  · exact ⟨61856, bounded_of_cycle _ _ 103 18 61856 (by norm_num) (by decide +kernel) (allLe_spec _ 61856 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨92792, bounded_of_cycle _ _ 103 18 92792 (by norm_num) (by decide +kernel) (allLe_spec _ 92792 _ _ (by decide +kernel))⟩
  · exact ⟨34796, bounded_of_cycle _ _ 103 18 34796 (by norm_num) (by decide +kernel) (allLe_spec _ 34796 _ _ (by decide +kernel))⟩
  · exact ⟨61868, bounded_of_cycle _ _ 103 18 61868 (by norm_num) (by decide +kernel) (allLe_spec _ 61868 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨69608, bounded_of_cycle _ _ 34 2 69608 (by norm_num) (by decide +kernel) (allLe_spec _ 69608 _ _ (by decide +kernel))⟩
  · exact ⟨61880, bounded_of_cycle _ _ 34 2 61880 (by norm_num) (by decide +kernel) (allLe_spec _ 61880 _ _ (by decide +kernel))⟩
  · exact ⟨39152, bounded_of_cycle _ _ 34 2 39152 (by norm_num) (by decide +kernel) (allLe_spec _ 39152 _ _ (by decide +kernel))⟩
  · exact ⟨92828, bounded_of_cycle _ _ 65 2 92828 (by norm_num) (by decide +kernel) (allLe_spec _ 92828 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨156656, bounded_of_cycle _ _ 65 2 156656 (by norm_num) (by decide +kernel) (allLe_spec _ 156656 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨46424, bounded_of_cycle _ _ 14 18 46424 (by norm_num) (by decide +kernel) (allLe_spec _ 46424 _ _ (by decide +kernel))⟩
  · exact ⟨61904, bounded_of_cycle _ _ 14 18 61904 (by norm_num) (by decide +kernel) (allLe_spec _ 61904 _ _ (by decide +kernel))⟩
  · exact ⟨20636, bounded_of_cycle _ _ 14 18 20636 (by norm_num) (by decide +kernel) (allLe_spec _ 20636 _ _ (by decide +kernel))⟩
  · exact ⟨92864, bounded_of_cycle _ _ 14 18 92864 (by norm_num) (by decide +kernel) (allLe_spec _ 92864 _ _ (by decide +kernel))⟩
  · exact ⟨30956, bounded_of_cycle _ _ 14 18 30956 (by norm_num) (by decide +kernel) (allLe_spec _ 30956 _ _ (by decide +kernel))⟩
  · exact ⟨282368, bounded_of_cycle _ _ 65 2 282368 (by norm_num) (by decide +kernel) (allLe_spec _ 282368 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 103 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨313472, bounded_of_cycle _ _ 65 2 313472 (by norm_num) (by decide +kernel) (allLe_spec _ 313472 _ _ (by decide +kernel))⟩
  · exact ⟨104492, bounded_of_cycle _ _ 65 2 104492 (by norm_num) (by decide +kernel) (allLe_spec _ 104492 _ _ (by decide +kernel))⟩
  · exact ⟨74360, bounded_of_cycle _ _ 65 2 74360 (by norm_num) (by decide +kernel) (allLe_spec _ 74360 _ _ (by decide +kernel))⟩
  · exact ⟨74360, bounded_of_cycle _ _ 65 2 74360 (by norm_num) (by decide +kernel) (allLe_spec _ 74360 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨74360, bounded_of_cycle _ _ 65 2 74360 (by norm_num) (by decide +kernel) (allLe_spec _ 74360 _ _ (by decide +kernel))⟩
  · exact ⟨69680, bounded_of_cycle _ _ 65 2 69680 (by norm_num) (by decide +kernel) (allLe_spec _ 69680 _ _ (by decide +kernel))⟩
  · exact ⟨74360, bounded_of_cycle _ _ 65 2 74360 (by norm_num) (by decide +kernel) (allLe_spec _ 74360 _ _ (by decide +kernel))⟩
  · exact ⟨139376, bounded_of_cycle _ _ 65 2 139376 (by norm_num) (by decide +kernel) (allLe_spec _ 139376 _ _ (by decide +kernel))⟩
  · exact ⟨46460, bounded_of_cycle _ _ 65 2 46460 (by norm_num) (by decide +kernel) (allLe_spec _ 46460 _ _ (by decide +kernel))⟩
  · exact ⟨61952, bounded_of_cycle _ _ 26 5 61952 (by norm_num) (by decide +kernel) (allLe_spec _ 61952 _ _ (by decide +kernel))⟩
  · exact ⟨20652, bounded_of_cycle _ _ 26 5 20652 (by norm_num) (by decide +kernel) (allLe_spec _ 20652 _ _ (by decide +kernel))⟩
  · exact ⟨297704, bounded_of_cycle _ _ 72 18 297704 (by norm_num) (by decide +kernel) (allLe_spec _ 297704 _ _ (by decide +kernel))⟩
  · exact ⟨297704, bounded_of_cycle _ _ 72 18 297704 (by norm_num) (by decide +kernel) (allLe_spec _ 297704 _ _ (by decide +kernel))⟩
  · exact ⟨61964, bounded_of_cycle _ _ 41 18 61964 (by norm_num) (by decide +kernel) (allLe_spec _ 61964 _ _ (by decide +kernel))⟩
  · exact ⟨20656, bounded_of_cycle _ _ 26 5 20656 (by norm_num) (by decide +kernel) (allLe_spec _ 20656 _ _ (by decide +kernel))⟩
  · exact ⟨209144, bounded_of_cycle _ _ 78 18 209144 (by norm_num) (by decide +kernel) (allLe_spec _ 209144 _ _ (by decide +kernel))⟩
  · exact ⟨148880, bounded_of_cycle _ _ 78 18 148880 (by norm_num) (by decide +kernel) (allLe_spec _ 148880 _ _ (by decide +kernel))⟩
  · exact ⟨61976, bounded_of_cycle _ _ 41 18 61976 (by norm_num) (by decide +kernel) (allLe_spec _ 61976 _ _ (by decide +kernel))⟩
  · exact ⟨37208, bounded_of_cycle _ _ 41 18 37208 (by norm_num) (by decide +kernel) (allLe_spec _ 37208 _ _ (by decide +kernel))⟩
  · exact ⟨92972, bounded_of_cycle _ _ 65 2 92972 (by norm_num) (by decide +kernel) (allLe_spec _ 92972 _ _ (by decide +kernel))⟩
  · exact ⟨37208, bounded_of_cycle _ _ 41 18 37208 (by norm_num) (by decide +kernel) (allLe_spec _ 37208 _ _ (by decide +kernel))⟩
  · exact ⟨104600, bounded_of_cycle _ _ 65 2 104600 (by norm_num) (by decide +kernel) (allLe_spec _ 104600 _ _ (by decide +kernel))⟩
  · exact ⟨37208, bounded_of_cycle _ _ 41 18 37208 (by norm_num) (by decide +kernel) (allLe_spec _ 37208 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨46496, bounded_of_cycle _ _ 65 2 46496 (by norm_num) (by decide +kernel) (allLe_spec _ 46496 _ _ (by decide +kernel))⟩
  · exact ⟨62000, bounded_of_cycle _ _ 65 2 62000 (by norm_num) (by decide +kernel) (allLe_spec _ 62000 _ _ (by decide +kernel))⟩
  · exact ⟨20668, bounded_of_cycle _ _ 65 2 20668 (by norm_num) (by decide +kernel) (allLe_spec _ 20668 _ _ (by decide +kernel))⟩
  · exact ⟨93008, bounded_of_cycle _ _ 65 2 93008 (by norm_num) (by decide +kernel) (allLe_spec _ 93008 _ _ (by decide +kernel))⟩
  · exact ⟨31004, bounded_of_cycle _ _ 65 2 31004 (by norm_num) (by decide +kernel) (allLe_spec _ 31004 _ _ (by decide +kernel))⟩
  · exact ⟨62012, bounded_of_cycle _ _ 65 2 62012 (by norm_num) (by decide +kernel) (allLe_spec _ 62012 _ _ (by decide +kernel))⟩
  · exact ⟨20672, bounded_of_cycle _ _ 26 5 20672 (by norm_num) (by decide +kernel) (allLe_spec _ 20672 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨176600, bounded_of_cycle _ _ 65 2 176600 (by norm_num) (by decide +kernel) (allLe_spec _ 176600 _ _ (by decide +kernel))⟩
  · exact ⟨62024, bounded_of_cycle _ _ 72 18 62024 (by norm_num) (by decide +kernel) (allLe_spec _ 62024 _ _ (by decide +kernel))⟩
  · exact ⟨52328, bounded_of_cycle _ _ 72 18 52328 (by norm_num) (by decide +kernel) (allLe_spec _ 52328 _ _ (by decide +kernel))⟩
  · exact ⟨104672, bounded_of_cycle _ _ 72 18 104672 (by norm_num) (by decide +kernel) (allLe_spec _ 104672 _ _ (by decide +kernel))⟩
  · exact ⟨31016, bounded_of_cycle _ _ 72 18 31016 (by norm_num) (by decide +kernel) (allLe_spec _ 31016 _ _ (by decide +kernel))⟩
  · exact ⟨69788, bounded_of_cycle _ _ 34 2 69788 (by norm_num) (by decide +kernel) (allLe_spec _ 69788 _ _ (by decide +kernel))⟩
  · exact ⟨29432, bounded_of_cycle _ _ 72 18 29432 (by norm_num) (by decide +kernel) (allLe_spec _ 29432 _ _ (by decide +kernel))⟩
  · exact ⟨167672, bounded_of_cycle _ _ 96 2 167672 (by norm_num) (by decide +kernel) (allLe_spec _ 167672 _ _ (by decide +kernel))⟩
  · exact ⟨167672, bounded_of_cycle _ _ 96 2 167672 (by norm_num) (by decide +kernel) (allLe_spec _ 167672 _ _ (by decide +kernel))⟩
  · exact ⟨62048, bounded_of_cycle _ _ 65 2 62048 (by norm_num) (by decide +kernel) (allLe_spec _ 62048 _ _ (by decide +kernel))⟩
  · exact ⟨20684, bounded_of_cycle _ _ 65 2 20684 (by norm_num) (by decide +kernel) (allLe_spec _ 20684 _ _ (by decide +kernel))⟩
  · exact ⟨93080, bounded_of_cycle _ _ 65 2 93080 (by norm_num) (by decide +kernel) (allLe_spec _ 93080 _ _ (by decide +kernel))⟩
  · exact ⟨34904, bounded_of_cycle _ _ 65 2 34904 (by norm_num) (by decide +kernel) (allLe_spec _ 34904 _ _ (by decide +kernel))⟩
  · exact ⟨62060, bounded_of_cycle _ _ 65 2 62060 (by norm_num) (by decide +kernel) (allLe_spec _ 62060 _ _ (by decide +kernel))⟩
  · exact ⟨20688, bounded_of_cycle _ _ 65 2 20688 (by norm_num) (by decide +kernel) (allLe_spec _ 20688 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨69824, bounded_of_cycle _ _ 65 2 69824 (by norm_num) (by decide +kernel) (allLe_spec _ 69824 _ _ (by decide +kernel))⟩
  · exact ⟨62072, bounded_of_cycle _ _ 65 2 62072 (by norm_num) (by decide +kernel) (allLe_spec _ 62072 _ _ (by decide +kernel))⟩
  · exact ⟨23276, bounded_of_cycle _ _ 65 2 23276 (by norm_num) (by decide +kernel) (allLe_spec _ 23276 _ _ (by decide +kernel))⟩
  · exact ⟨113240, bounded_of_cycle _ _ 96 2 113240 (by norm_num) (by decide +kernel) (allLe_spec _ 113240 _ _ (by decide +kernel))⟩
  · exact ⟨31040, bounded_of_cycle _ _ 65 2 31040 (by norm_num) (by decide +kernel) (allLe_spec _ 31040 _ _ (by decide +kernel))⟩
  · exact ⟨235712, bounded_of_cycle _ _ 96 2 235712 (by norm_num) (by decide +kernel) (allLe_spec _ 235712 _ _ (by decide +kernel))⟩
  · exact ⟨20696, bounded_of_cycle _ _ 65 2 20696 (by norm_num) (by decide +kernel) (allLe_spec _ 20696 _ _ (by decide +kernel))⟩
  · exact ⟨157160, bounded_of_cycle _ _ 72 18 157160 (by norm_num) (by decide +kernel) (allLe_spec _ 157160 _ _ (by decide +kernel))⟩
  · exact ⟨113240, bounded_of_cycle _ _ 96 2 113240 (by norm_num) (by decide +kernel) (allLe_spec _ 113240 _ _ (by decide +kernel))⟩
  · exact ⟨113240, bounded_of_cycle _ _ 96 2 113240 (by norm_num) (by decide +kernel) (allLe_spec _ 113240 _ _ (by decide +kernel))⟩

set_option maxRecDepth 100000 in
private theorem block7 (n : ℕ) (h1 : 20700 ≤ n) (h2 : n ≤ 20799) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨113240, bounded_of_cycle _ _ 96 2 113240 (by norm_num) (by decide +kernel) (allLe_spec _ 113240 _ _ (by decide +kernel))⟩
  · exact ⟨113240, bounded_of_cycle _ _ 96 2 113240 (by norm_num) (by decide +kernel) (allLe_spec _ 113240 _ _ (by decide +kernel))⟩
  · exact ⟨113240, bounded_of_cycle _ _ 96 2 113240 (by norm_num) (by decide +kernel) (allLe_spec _ 113240 _ _ (by decide +kernel))⟩
  · exact ⟨62108, bounded_of_cycle _ _ 34 2 62108 (by norm_num) (by decide +kernel) (allLe_spec _ 62108 _ _ (by decide +kernel))⟩
  · exact ⟨20704, bounded_of_cycle _ _ 65 2 20704 (by norm_num) (by decide +kernel) (allLe_spec _ 20704 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨104816, bounded_of_cycle _ _ 72 18 104816 (by norm_num) (by decide +kernel) (allLe_spec _ 104816 _ _ (by decide +kernel))⟩
  · exact ⟨62120, bounded_of_cycle _ _ 72 18 62120 (by norm_num) (by decide +kernel) (allLe_spec _ 62120 _ _ (by decide +kernel))⟩
  · exact ⟨49736, bounded_of_cycle _ _ 72 18 49736 (by norm_num) (by decide +kernel) (allLe_spec _ 49736 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨31064, bounded_of_cycle _ _ 12 18 31064 (by norm_num) (by decide +kernel) (allLe_spec _ 31064 _ _ (by decide +kernel))⟩
  · exact ⟨132680, bounded_of_cycle _ _ 72 18 132680 (by norm_num) (by decide +kernel) (allLe_spec _ 132680 _ _ (by decide +kernel))⟩
  · exact ⟨20712, bounded_of_cycle _ _ 12 18 20712 (by norm_num) (by decide +kernel) (allLe_spec _ 20712 _ _ (by decide +kernel))⟩
  · exact ⟨139808, bounded_of_cycle _ _ 72 18 139808 (by norm_num) (by decide +kernel) (allLe_spec _ 139808 _ _ (by decide +kernel))⟩
  · exact ⟨111944, bounded_of_cycle _ _ 72 18 111944 (by norm_num) (by decide +kernel) (allLe_spec _ 111944 _ _ (by decide +kernel))⟩
  · exact ⟨62144, bounded_of_cycle _ _ 12 18 62144 (by norm_num) (by decide +kernel) (allLe_spec _ 62144 _ _ (by decide +kernel))⟩
  · exact ⟨20716, bounded_of_cycle _ _ 12 18 20716 (by norm_num) (by decide +kernel) (allLe_spec _ 20716 _ _ (by decide +kernel))⟩
  · exact ⟨93224, bounded_of_cycle _ _ 47 18 93224 (by norm_num) (by decide +kernel) (allLe_spec _ 93224 _ _ (by decide +kernel))⟩
  · exact ⟨58988, bounded_of_cycle _ _ 47 18 58988 (by norm_num) (by decide +kernel) (allLe_spec _ 58988 _ _ (by decide +kernel))⟩
  · exact ⟨62156, bounded_of_cycle _ _ 65 2 62156 (by norm_num) (by decide +kernel) (allLe_spec _ 62156 _ _ (by decide +kernel))⟩
  · exact ⟨20720, bounded_of_cycle _ _ 12 18 20720 (by norm_num) (by decide +kernel) (allLe_spec _ 20720 _ _ (by decide +kernel))⟩
  · exact ⟨209792, bounded_of_cycle _ _ 65 2 209792 (by norm_num) (by decide +kernel) (allLe_spec _ 209792 _ _ (by decide +kernel))⟩
  · exact ⟨69932, bounded_of_cycle _ _ 65 2 69932 (by norm_num) (by decide +kernel) (allLe_spec _ 69932 _ _ (by decide +kernel))⟩
  · exact ⟨62168, bounded_of_cycle _ _ 65 2 62168 (by norm_num) (by decide +kernel) (allLe_spec _ 62168 _ _ (by decide +kernel))⟩
  · exact ⟨23312, bounded_of_cycle _ _ 65 2 23312 (by norm_num) (by decide +kernel) (allLe_spec _ 23312 _ _ (by decide +kernel))⟩
  · exact ⟨93260, bounded_of_cycle _ _ 65 2 93260 (by norm_num) (by decide +kernel) (allLe_spec _ 93260 _ _ (by decide +kernel))⟩
  · exact ⟨31088, bounded_of_cycle _ _ 65 2 31088 (by norm_num) (by decide +kernel) (allLe_spec _ 31088 _ _ (by decide +kernel))⟩
  · exact ⟨189056, bounded_of_cycle _ _ 72 18 189056 (by norm_num) (by decide +kernel) (allLe_spec _ 189056 _ _ (by decide +kernel))⟩
  · exact ⟨20728, bounded_of_cycle _ _ 65 2 20728 (by norm_num) (by decide +kernel) (allLe_spec _ 20728 _ _ (by decide +kernel))⟩
  · exact ⟨139916, bounded_of_cycle _ _ 47 18 139916 (by norm_num) (by decide +kernel) (allLe_spec _ 139916 _ _ (by decide +kernel))⟩
  · exact ⟨46640, bounded_of_cycle _ _ 65 2 46640 (by norm_num) (by decide +kernel) (allLe_spec _ 46640 _ _ (by decide +kernel))⟩
  · exact ⟨62192, bounded_of_cycle _ _ 65 2 62192 (by norm_num) (by decide +kernel) (allLe_spec _ 62192 _ _ (by decide +kernel))⟩
  · exact ⟨20732, bounded_of_cycle _ _ 65 2 20732 (by norm_num) (by decide +kernel) (allLe_spec _ 20732 _ _ (by decide +kernel))⟩
  · exact ⟨93296, bounded_of_cycle _ _ 47 18 93296 (by norm_num) (by decide +kernel) (allLe_spec _ 93296 _ _ (by decide +kernel))⟩
  · exact ⟨31100, bounded_of_cycle _ _ 47 18 31100 (by norm_num) (by decide +kernel) (allLe_spec _ 31100 _ _ (by decide +kernel))⟩
  · exact ⟨62204, bounded_of_cycle _ _ 34 2 62204 (by norm_num) (by decide +kernel) (allLe_spec _ 62204 _ _ (by decide +kernel))⟩
  · exact ⟨20736, bounded_of_cycle _ _ 26 5 20736 (by norm_num) (by decide +kernel) (allLe_spec _ 20736 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨354296, bounded_of_cycle _ _ 72 18 354296 (by norm_num) (by decide +kernel) (allLe_spec _ 354296 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 72 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact ⟨132860, bounded_of_cycle _ _ 72 18 132860 (by norm_num) (by decide +kernel) (allLe_spec _ 132860 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨39368, bounded_of_cycle _ _ 72 18 39368 (by norm_num) (by decide +kernel) (allLe_spec _ 39368 _ _ (by decide +kernel))⟩
  · exact ⟨78752, bounded_of_cycle _ _ 65 2 78752 (by norm_num) (by decide +kernel) (allLe_spec _ 78752 _ _ (by decide +kernel))⟩
  · exact ⟨39368, bounded_of_cycle _ _ 72 18 39368 (by norm_num) (by decide +kernel) (allLe_spec _ 39368 _ _ (by decide +kernel))⟩
  · exact ⟨140024, bounded_of_cycle _ _ 101 5 140024 (by norm_num) (by decide +kernel) (allLe_spec _ 140024 _ _ (by decide +kernel))⟩
  · exact ⟨52508, bounded_of_cycle _ _ 101 5 52508 (by norm_num) (by decide +kernel) (allLe_spec _ 52508 _ _ (by decide +kernel))⟩
  · exact ⟨62240, bounded_of_cycle _ _ 72 18 62240 (by norm_num) (by decide +kernel) (allLe_spec _ 62240 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 72 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact ⟨269408, bounded_of_cycle _ _ 101 5 269408 (by norm_num) (by decide +kernel) (allLe_spec _ 269408 _ _ (by decide +kernel))⟩
  · exact ⟨269408, bounded_of_cycle _ _ 101 5 269408 (by norm_num) (by decide +kernel) (allLe_spec _ 269408 _ _ (by decide +kernel))⟩
  · exact ⟨62252, bounded_of_cycle _ _ 34 2 62252 (by norm_num) (by decide +kernel) (allLe_spec _ 62252 _ _ (by decide +kernel))⟩
  · exact ⟨33212, bounded_of_cycle _ _ 72 18 33212 (by norm_num) (by decide +kernel) (allLe_spec _ 33212 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨70040, bounded_of_cycle _ _ 65 2 70040 (by norm_num) (by decide +kernel) (allLe_spec _ 70040 _ _ (by decide +kernel))⟩
  · exact ⟨62264, bounded_of_cycle _ _ 65 2 62264 (by norm_num) (by decide +kernel) (allLe_spec _ 62264 _ _ (by decide +kernel))⟩
  · exact ⟨26264, bounded_of_cycle _ _ 65 2 26264 (by norm_num) (by decide +kernel) (allLe_spec _ 26264 _ _ (by decide +kernel))⟩
  · exact ⟨118208, bounded_of_cycle _ _ 41 18 118208 (by norm_num) (by decide +kernel) (allLe_spec _ 118208 _ _ (by decide +kernel))⟩
  · exact ⟨31136, bounded_of_cycle _ _ 34 2 31136 (by norm_num) (by decide +kernel) (allLe_spec _ 31136 _ _ (by decide +kernel))⟩
  · exact ⟨157628, bounded_of_cycle _ _ 41 18 157628 (by norm_num) (by decide +kernel) (allLe_spec _ 157628 _ _ (by decide +kernel))⟩
  · exact ⟨20760, bounded_of_cycle _ _ 34 2 20760 (by norm_num) (by decide +kernel) (allLe_spec _ 20760 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨46712, bounded_of_cycle _ _ 65 2 46712 (by norm_num) (by decide +kernel) (allLe_spec _ 46712 _ _ (by decide +kernel))⟩
  · exact ⟨62288, bounded_of_cycle _ _ 65 2 62288 (by norm_num) (by decide +kernel) (allLe_spec _ 62288 _ _ (by decide +kernel))⟩
  · exact ⟨20764, bounded_of_cycle _ _ 65 2 20764 (by norm_num) (by decide +kernel) (allLe_spec _ 20764 _ _ (by decide +kernel))⟩
  · exact ⟨93440, bounded_of_cycle _ _ 34 2 93440 (by norm_num) (by decide +kernel) (allLe_spec _ 93440 _ _ (by decide +kernel))⟩
  · exact ⟨31148, bounded_of_cycle _ _ 34 2 31148 (by norm_num) (by decide +kernel) (allLe_spec _ 31148 _ _ (by decide +kernel))⟩
  · exact ⟨177392, bounded_of_cycle _ _ 78 18 177392 (by norm_num) (by decide +kernel) (allLe_spec _ 177392 _ _ (by decide +kernel))⟩
  · exact ⟨20768, bounded_of_cycle _ _ 34 2 20768 (by norm_num) (by decide +kernel) (allLe_spec _ 20768 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨336800, bounded_of_cycle _ _ 72 18 336800 (by norm_num) (by decide +kernel) (allLe_spec _ 336800 _ _ (by decide +kernel))⟩
  · exact ⟨62312, bounded_of_cycle _ _ 34 2 62312 (by norm_num) (by decide +kernel) (allLe_spec _ 62312 _ _ (by decide +kernel))⟩
  · exact ⟨35048, bounded_of_cycle _ _ 34 2 35048 (by norm_num) (by decide +kernel) (allLe_spec _ 35048 _ _ (by decide +kernel))⟩
  · exact ⟨168428, bounded_of_cycle _ _ 94 18 168428 (by norm_num) (by decide +kernel) (allLe_spec _ 168428 _ _ (by decide +kernel))⟩
  · exact ⟨31160, bounded_of_cycle _ _ 34 2 31160 (by norm_num) (by decide +kernel) (allLe_spec _ 31160 _ _ (by decide +kernel))⟩
  · exact ⟨70112, bounded_of_cycle _ _ 34 2 70112 (by norm_num) (by decide +kernel) (allLe_spec _ 70112 _ _ (by decide +kernel))⟩
  · exact ⟨20776, bounded_of_cycle _ _ 34 2 20776 (by norm_num) (by decide +kernel) (allLe_spec _ 20776 _ _ (by decide +kernel))⟩
  · exact ⟨140240, bounded_of_cycle _ _ 72 18 140240 (by norm_num) (by decide +kernel) (allLe_spec _ 140240 _ _ (by decide +kernel))⟩
  · exact ⟨46748, bounded_of_cycle _ _ 72 18 46748 (by norm_num) (by decide +kernel) (allLe_spec _ 46748 _ _ (by decide +kernel))⟩
  · exact ⟨62336, bounded_of_cycle _ _ 34 2 62336 (by norm_num) (by decide +kernel) (allLe_spec _ 62336 _ _ (by decide +kernel))⟩
  · exact ⟨20780, bounded_of_cycle _ _ 34 2 20780 (by norm_num) (by decide +kernel) (allLe_spec _ 20780 _ _ (by decide +kernel))⟩
  · exact ⟨93512, bounded_of_cycle _ _ 72 18 93512 (by norm_num) (by decide +kernel) (allLe_spec _ 93512 _ _ (by decide +kernel))⟩
  · exact ⟨78896, bounded_of_cycle _ _ 72 18 78896 (by norm_num) (by decide +kernel) (allLe_spec _ 78896 _ _ (by decide +kernel))⟩
  · exact ⟨62348, bounded_of_cycle _ _ 72 18 62348 (by norm_num) (by decide +kernel) (allLe_spec _ 62348 _ _ (by decide +kernel))⟩
  · exact ⟨20784, bounded_of_cycle _ _ 34 2 20784 (by norm_num) (by decide +kernel) (allLe_spec _ 20784 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨2879552, bounded_of_cycle _ _ 209 18 2879552 (by norm_num) (by decide +kernel) (allLe_spec _ 2879552 _ _ (by decide +kernel))⟩
  · exact ⟨62360, bounded_of_cycle _ _ 34 2 62360 (by norm_num) (by decide +kernel) (allLe_spec _ 62360 _ _ (by decide +kernel))⟩
  · exact ⟨23384, bounded_of_cycle _ _ 34 2 23384 (by norm_num) (by decide +kernel) (allLe_spec _ 23384 _ _ (by decide +kernel))⟩
  · exact ⟨93548, bounded_of_cycle _ _ 101 5 93548 (by norm_num) (by decide +kernel) (allLe_spec _ 93548 _ _ (by decide +kernel))⟩
  · exact ⟨31184, bounded_of_cycle _ _ 34 2 31184 (by norm_num) (by decide +kernel) (allLe_spec _ 31184 _ _ (by decide +kernel))⟩
  · exact ⟨105248, bounded_of_cycle _ _ 101 5 105248 (by norm_num) (by decide +kernel) (allLe_spec _ 105248 _ _ (by decide +kernel))⟩
  · exact ⟨20792, bounded_of_cycle _ _ 34 2 20792 (by norm_num) (by decide +kernel) (allLe_spec _ 20792 _ _ (by decide +kernel))⟩
  · exact ⟨140348, bounded_of_cycle _ _ 65 2 140348 (by norm_num) (by decide +kernel) (allLe_spec _ 140348 _ _ (by decide +kernel))⟩
  · exact ⟨46784, bounded_of_cycle _ _ 34 2 46784 (by norm_num) (by decide +kernel) (allLe_spec _ 46784 _ _ (by decide +kernel))⟩
  · exact ⟨62384, bounded_of_cycle _ _ 34 2 62384 (by norm_num) (by decide +kernel) (allLe_spec _ 62384 _ _ (by decide +kernel))⟩
  · exact ⟨20796, bounded_of_cycle _ _ 34 2 20796 (by norm_num) (by decide +kernel) (allLe_spec _ 20796 _ _ (by decide +kernel))⟩
  · exact ⟨93584, bounded_of_cycle _ _ 101 5 93584 (by norm_num) (by decide +kernel) (allLe_spec _ 93584 _ _ (by decide +kernel))⟩
  · exact ⟨44408, bounded_of_cycle _ _ 101 5 44408 (by norm_num) (by decide +kernel) (allLe_spec _ 44408 _ _ (by decide +kernel))⟩
  · exact ⟨62396, bounded_of_cycle _ _ 65 2 62396 (by norm_num) (by decide +kernel) (allLe_spec _ 62396 _ _ (by decide +kernel))⟩

set_option maxRecDepth 100000 in
private theorem block8 (n : ℕ) (h1 : 20800 ≤ n) (h2 : n ≤ 20899) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨20800, bounded_of_cycle _ _ 34 2 20800 (by norm_num) (by decide +kernel) (allLe_spec _ 20800 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨157952, bounded_of_cycle _ _ 65 2 157952 (by norm_num) (by decide +kernel) (allLe_spec _ 157952 _ _ (by decide +kernel))⟩
  · exact ⟨62408, bounded_of_cycle _ _ 65 2 62408 (by norm_num) (by decide +kernel) (allLe_spec _ 62408 _ _ (by decide +kernel))⟩
  · exact ⟨52652, bounded_of_cycle _ _ 65 2 52652 (by norm_num) (by decide +kernel) (allLe_spec _ 52652 _ _ (by decide +kernel))⟩
  · exact ⟨105320, bounded_of_cycle _ _ 72 18 105320 (by norm_num) (by decide +kernel) (allLe_spec _ 105320 _ _ (by decide +kernel))⟩
  · exact ⟨31208, bounded_of_cycle _ _ 65 2 31208 (by norm_num) (by decide +kernel) (allLe_spec _ 31208 _ _ (by decide +kernel))⟩
  · exact ⟨70220, bounded_of_cycle _ _ 72 18 70220 (by norm_num) (by decide +kernel) (allLe_spec _ 70220 _ _ (by decide +kernel))⟩
  · exact ⟨20808, bounded_of_cycle _ _ 65 2 20808 (by norm_num) (by decide +kernel) (allLe_spec _ 20808 _ _ (by decide +kernel))⟩
  · exact ⟨140456, bounded_of_cycle _ _ 72 18 140456 (by norm_num) (by decide +kernel) (allLe_spec _ 140456 _ _ (by decide +kernel))⟩
  · exact ⟨79004, bounded_of_cycle _ _ 72 18 79004 (by norm_num) (by decide +kernel) (allLe_spec _ 79004 _ _ (by decide +kernel))⟩
  · exact ⟨62432, bounded_of_cycle _ _ 65 2 62432 (by norm_num) (by decide +kernel) (allLe_spec _ 62432 _ _ (by decide +kernel))⟩
  · exact ⟨20812, bounded_of_cycle _ _ 65 2 20812 (by norm_num) (by decide +kernel) (allLe_spec _ 20812 _ _ (by decide +kernel))⟩
  · exact ⟨93656, bounded_of_cycle _ _ 65 2 93656 (by norm_num) (by decide +kernel) (allLe_spec _ 93656 _ _ (by decide +kernel))⟩
  · exact ⟨35120, bounded_of_cycle _ _ 65 2 35120 (by norm_num) (by decide +kernel) (allLe_spec _ 35120 _ _ (by decide +kernel))⟩
  · exact ⟨62444, bounded_of_cycle _ _ 65 2 62444 (by norm_num) (by decide +kernel) (allLe_spec _ 62444 _ _ (by decide +kernel))⟩
  · exact ⟨20816, bounded_of_cycle _ _ 65 2 20816 (by norm_num) (by decide +kernel) (allLe_spec _ 20816 _ _ (by decide +kernel))⟩
  · exact ⟨210764, bounded_of_cycle _ _ 72 18 210764 (by norm_num) (by decide +kernel) (allLe_spec _ 210764 _ _ (by decide +kernel))⟩
  · exact ⟨70256, bounded_of_cycle _ _ 65 2 70256 (by norm_num) (by decide +kernel) (allLe_spec _ 70256 _ _ (by decide +kernel))⟩
  · exact ⟨62456, bounded_of_cycle _ _ 65 2 62456 (by norm_num) (by decide +kernel) (allLe_spec _ 62456 _ _ (by decide +kernel))⟩
  · exact ⟨23420, bounded_of_cycle _ _ 65 2 23420 (by norm_num) (by decide +kernel) (allLe_spec _ 23420 _ _ (by decide +kernel))⟩
  · exact ⟨253208, bounded_of_cycle _ _ 88 5 253208 (by norm_num) (by decide +kernel) (allLe_spec _ 253208 _ _ (by decide +kernel))⟩
  · exact ⟨31232, bounded_of_cycle _ _ 10 18 31232 (by norm_num) (by decide +kernel) (allLe_spec _ 31232 _ _ (by decide +kernel))⟩
  · exact ⟨800444, bounded_of_cycle _ _ 171 2 800444 (by norm_num) (by decide +kernel) (allLe_spec _ 800444 _ _ (by decide +kernel))⟩
  · exact ⟨20824, bounded_of_cycle _ _ 10 18 20824 (by norm_num) (by decide +kernel) (allLe_spec _ 20824 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨88940, bounded_of_cycle _ _ 57 5 88940 (by norm_num) (by decide +kernel) (allLe_spec _ 88940 _ _ (by decide +kernel))⟩
  · exact ⟨88940, bounded_of_cycle _ _ 57 5 88940 (by norm_num) (by decide +kernel) (allLe_spec _ 88940 _ _ (by decide +kernel))⟩
  · exact ⟨88940, bounded_of_cycle _ _ 57 5 88940 (by norm_num) (by decide +kernel) (allLe_spec _ 88940 _ _ (by decide +kernel))⟩
  · exact ⟨93728, bounded_of_cycle _ _ 72 18 93728 (by norm_num) (by decide +kernel) (allLe_spec _ 93728 _ _ (by decide +kernel))⟩
  · exact ⟨31244, bounded_of_cycle _ _ 72 18 31244 (by norm_num) (by decide +kernel) (allLe_spec _ 31244 _ _ (by decide +kernel))⟩
  · exact ⟨62492, bounded_of_cycle _ _ 72 18 62492 (by norm_num) (by decide +kernel) (allLe_spec _ 62492 _ _ (by decide +kernel))⟩
  · exact ⟨20832, bounded_of_cycle _ _ 10 18 20832 (by norm_num) (by decide +kernel) (allLe_spec _ 20832 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨105464, bounded_of_cycle _ _ 57 5 105464 (by norm_num) (by decide +kernel) (allLe_spec _ 105464 _ _ (by decide +kernel))⟩
  · exact ⟨62504, bounded_of_cycle _ _ 57 5 62504 (by norm_num) (by decide +kernel) (allLe_spec _ 62504 _ _ (by decide +kernel))⟩
  · exact ⟨39548, bounded_of_cycle _ _ 57 5 39548 (by norm_num) (by decide +kernel) (allLe_spec _ 39548 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨31256, bounded_of_cycle _ _ 72 18 31256 (by norm_num) (by decide +kernel) (allLe_spec _ 31256 _ _ (by decide +kernel))⟩
  · exact ⟨150176, bounded_of_cycle _ _ 88 5 150176 (by norm_num) (by decide +kernel) (allLe_spec _ 150176 _ _ (by decide +kernel))⟩
  · exact ⟨20840, bounded_of_cycle _ _ 72 18 20840 (by norm_num) (by decide +kernel) (allLe_spec _ 20840 _ _ (by decide +kernel))⟩
  · exact ⟨140672, bounded_of_cycle _ _ 34 2 140672 (by norm_num) (by decide +kernel) (allLe_spec _ 140672 _ _ (by decide +kernel))⟩
  · exact ⟨46892, bounded_of_cycle _ _ 34 2 46892 (by norm_num) (by decide +kernel) (allLe_spec _ 46892 _ _ (by decide +kernel))⟩
  · exact ⟨62528, bounded_of_cycle _ _ 72 18 62528 (by norm_num) (by decide +kernel) (allLe_spec _ 62528 _ _ (by decide +kernel))⟩
  · exact ⟨20844, bounded_of_cycle _ _ 72 18 20844 (by norm_num) (by decide +kernel) (allLe_spec _ 20844 _ _ (by decide +kernel))⟩
  · exact ⟨93800, bounded_of_cycle _ _ 72 18 93800 (by norm_num) (by decide +kernel) (allLe_spec _ 93800 _ _ (by decide +kernel))⟩
  · exact ⟨52760, bounded_of_cycle _ _ 72 18 52760 (by norm_num) (by decide +kernel) (allLe_spec _ 52760 _ _ (by decide +kernel))⟩
  · exact ⟨62540, bounded_of_cycle _ _ 72 18 62540 (by norm_num) (by decide +kernel) (allLe_spec _ 62540 _ _ (by decide +kernel))⟩
  · exact ⟨20848, bounded_of_cycle _ _ 72 18 20848 (by norm_num) (by decide +kernel) (allLe_spec _ 20848 _ _ (by decide +kernel))⟩
  · exact ⟨211088, bounded_of_cycle _ _ 36 18 211088 (by norm_num) (by decide +kernel) (allLe_spec _ 211088 _ _ (by decide +kernel))⟩
  · exact ⟨89048, bounded_of_cycle _ _ 36 18 89048 (by norm_num) (by decide +kernel) (allLe_spec _ 89048 _ _ (by decide +kernel))⟩
  · exact ⟨62552, bounded_of_cycle _ _ 34 2 62552 (by norm_num) (by decide +kernel) (allLe_spec _ 62552 _ _ (by decide +kernel))⟩
  · exact ⟨23456, bounded_of_cycle _ _ 34 2 23456 (by norm_num) (by decide +kernel) (allLe_spec _ 23456 _ _ (by decide +kernel))⟩
  · exact ⟨93836, bounded_of_cycle _ _ 72 18 93836 (by norm_num) (by decide +kernel) (allLe_spec _ 93836 _ _ (by decide +kernel))⟩
  · exact ⟨31280, bounded_of_cycle _ _ 34 2 31280 (by norm_num) (by decide +kernel) (allLe_spec _ 31280 _ _ (by decide +kernel))⟩
  · exact ⟨463160, bounded_of_cycle _ _ 132 5 463160 (by norm_num) (by decide +kernel) (allLe_spec _ 463160 _ _ (by decide +kernel))⟩
  · exact ⟨20856, bounded_of_cycle _ _ 34 2 20856 (by norm_num) (by decide +kernel) (allLe_spec _ 20856 _ _ (by decide +kernel))⟩
  · exact ⟨140780, bounded_of_cycle _ _ 36 18 140780 (by norm_num) (by decide +kernel) (allLe_spec _ 140780 _ _ (by decide +kernel))⟩
  · exact ⟨46928, bounded_of_cycle _ _ 72 18 46928 (by norm_num) (by decide +kernel) (allLe_spec _ 46928 _ _ (by decide +kernel))⟩
  · exact ⟨62576, bounded_of_cycle _ _ 72 18 62576 (by norm_num) (by decide +kernel) (allLe_spec _ 62576 _ _ (by decide +kernel))⟩
  · exact ⟨20860, bounded_of_cycle _ _ 72 18 20860 (by norm_num) (by decide +kernel) (allLe_spec _ 20860 _ _ (by decide +kernel))⟩
  · exact ⟨93872, bounded_of_cycle _ _ 34 2 93872 (by norm_num) (by decide +kernel) (allLe_spec _ 93872 _ _ (by decide +kernel))⟩
  · exact ⟨31292, bounded_of_cycle _ _ 34 2 31292 (by norm_num) (by decide +kernel) (allLe_spec _ 31292 _ _ (by decide +kernel))⟩
  · exact ⟨216920, bounded_of_cycle _ _ 127 2 216920 (by norm_num) (by decide +kernel) (allLe_spec _ 216920 _ _ (by decide +kernel))⟩
  · exact ⟨20864, bounded_of_cycle _ _ 10 18 20864 (by norm_num) (by decide +kernel) (allLe_spec _ 20864 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨237656, bounded_of_cycle _ _ 65 18 237656 (by norm_num) (by decide +kernel) (allLe_spec _ 237656 _ _ (by decide +kernel))⟩
  · exact ⟨89120, bounded_of_cycle _ _ 65 18 89120 (by norm_num) (by decide +kernel) (allLe_spec _ 89120 _ _ (by decide +kernel))⟩
  · exact ⟨89120, bounded_of_cycle _ _ 65 18 89120 (by norm_num) (by decide +kernel) (allLe_spec _ 89120 _ _ (by decide +kernel))⟩
  · exact ⟨105644, bounded_of_cycle _ _ 34 2 105644 (by norm_num) (by decide +kernel) (allLe_spec _ 105644 _ _ (by decide +kernel))⟩
  · exact ⟨126848, bounded_of_cycle _ _ 65 18 126848 (by norm_num) (by decide +kernel) (allLe_spec _ 126848 _ _ (by decide +kernel))⟩
  · exact ⟨118856, bounded_of_cycle _ _ 119 5 118856 (by norm_num) (by decide +kernel) (allLe_spec _ 118856 _ _ (by decide +kernel))⟩
  · exact ⟨126848, bounded_of_cycle _ _ 65 18 126848 (by norm_num) (by decide +kernel) (allLe_spec _ 126848 _ _ (by decide +kernel))⟩
  · exact ⟨140888, bounded_of_cycle _ _ 34 2 140888 (by norm_num) (by decide +kernel) (allLe_spec _ 140888 _ _ (by decide +kernel))⟩
  · exact ⟨52832, bounded_of_cycle _ _ 34 2 52832 (by norm_num) (by decide +kernel) (allLe_spec _ 52832 _ _ (by decide +kernel))⟩
  · exact ⟨126848, bounded_of_cycle _ _ 65 18 126848 (by norm_num) (by decide +kernel) (allLe_spec _ 126848 _ _ (by decide +kernel))⟩
  · exact ⟨126848, bounded_of_cycle _ _ 65 18 126848 (by norm_num) (by decide +kernel) (allLe_spec _ 126848 _ _ (by decide +kernel))⟩
  · exact ⟨93944, bounded_of_cycle _ _ 65 18 93944 (by norm_num) (by decide +kernel) (allLe_spec _ 93944 _ _ (by decide +kernel))⟩
  · exact ⟨35228, bounded_of_cycle _ _ 65 18 35228 (by norm_num) (by decide +kernel) (allLe_spec _ 35228 _ _ (by decide +kernel))⟩
  · exact ⟨62636, bounded_of_cycle _ _ 34 2 62636 (by norm_num) (by decide +kernel) (allLe_spec _ 62636 _ _ (by decide +kernel))⟩
  · exact ⟨126848, bounded_of_cycle _ _ 65 18 126848 (by norm_num) (by decide +kernel) (allLe_spec _ 126848 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨70472, bounded_of_cycle _ _ 65 18 70472 (by norm_num) (by decide +kernel) (allLe_spec _ 70472 _ _ (by decide +kernel))⟩
  · exact ⟨62648, bounded_of_cycle _ _ 65 18 62648 (by norm_num) (by decide +kernel) (allLe_spec _ 62648 _ _ (by decide +kernel))⟩
  · exact ⟨59456, bounded_of_cycle _ _ 65 18 59456 (by norm_num) (by decide +kernel) (allLe_spec _ 59456 _ _ (by decide +kernel))⟩
  · exact ⟨93980, bounded_of_cycle _ _ 119 5 93980 (by norm_num) (by decide +kernel) (allLe_spec _ 93980 _ _ (by decide +kernel))⟩
  · exact ⟨31328, bounded_of_cycle _ _ 34 2 31328 (by norm_num) (by decide +kernel) (allLe_spec _ 31328 _ _ (by decide +kernel))⟩
  · exact ⟨1085024, bounded_of_cycle _ _ 88 5 1085024 (by norm_num) (by decide +kernel) (allLe_spec _ 1085024 _ _ (by decide +kernel))⟩
  · exact ⟨20888, bounded_of_cycle _ _ 34 2 20888 (by norm_num) (by decide +kernel) (allLe_spec _ 20888 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨47000, bounded_of_cycle _ _ 34 2 47000 (by norm_num) (by decide +kernel) (allLe_spec _ 47000 _ _ (by decide +kernel))⟩
  · exact ⟨62672, bounded_of_cycle _ _ 34 2 62672 (by norm_num) (by decide +kernel) (allLe_spec _ 62672 _ _ (by decide +kernel))⟩
  · exact ⟨20892, bounded_of_cycle _ _ 34 2 20892 (by norm_num) (by decide +kernel) (allLe_spec _ 20892 _ _ (by decide +kernel))⟩
  · exact ⟨94016, bounded_of_cycle _ _ 34 2 94016 (by norm_num) (by decide +kernel) (allLe_spec _ 94016 _ _ (by decide +kernel))⟩
  · exact ⟨31340, bounded_of_cycle _ _ 34 2 31340 (by norm_num) (by decide +kernel) (allLe_spec _ 31340 _ _ (by decide +kernel))⟩
  · exact ⟨79328, bounded_of_cycle _ _ 65 18 79328 (by norm_num) (by decide +kernel) (allLe_spec _ 79328 _ _ (by decide +kernel))⟩
  · exact ⟨20896, bounded_of_cycle _ _ 34 2 20896 (by norm_num) (by decide +kernel) (allLe_spec _ 20896 _ _ (by decide +kernel))⟩
  · exact ⟨317360, bounded_of_cycle _ _ 88 5 317360 (by norm_num) (by decide +kernel) (allLe_spec _ 317360 _ _ (by decide +kernel))⟩
  · exact ⟨105788, bounded_of_cycle _ _ 88 5 105788 (by norm_num) (by decide +kernel) (allLe_spec _ 105788 _ _ (by decide +kernel))⟩
  · exact ⟨62696, bounded_of_cycle _ _ 34 2 62696 (by norm_num) (by decide +kernel) (allLe_spec _ 62696 _ _ (by decide +kernel))⟩

set_option maxRecDepth 100000 in
private theorem block9 (n : ℕ) (h1 : 20900 ≤ n) (h2 : n ≤ 21000) (h3 : n % 256 ∉ [1, 5, 17, 25, 33, 49, 65, 89, 97, 101, 129, 145, 153, 165, 185, 193, 209, 225, 229]) :
    ∃ B : ℕ, ∀ k : ℕ, (OMA.S_oeis_a081169.tmap^[k]) n ≤ B := by
  interval_cases n
  · exact ⟨35264, bounded_of_cycle _ _ 34 2 35264 (by norm_num) (by decide +kernel) (allLe_spec _ 35264 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨31352, bounded_of_cycle _ _ 34 2 31352 (by norm_num) (by decide +kernel) (allLe_spec _ 31352 _ _ (by decide +kernel))⟩
  · exact ⟨70544, bounded_of_cycle _ _ 41 18 70544 (by norm_num) (by decide +kernel) (allLe_spec _ 70544 _ _ (by decide +kernel))⟩
  · exact ⟨20904, bounded_of_cycle _ _ 34 2 20904 (by norm_num) (by decide +kernel) (allLe_spec _ 20904 _ _ (by decide +kernel))⟩
  · exact ⟨141104, bounded_of_cycle _ _ 34 2 141104 (by norm_num) (by decide +kernel) (allLe_spec _ 141104 _ _ (by decide +kernel))⟩
  · exact ⟨47036, bounded_of_cycle _ _ 34 2 47036 (by norm_num) (by decide +kernel) (allLe_spec _ 47036 _ _ (by decide +kernel))⟩
  · exact ⟨62720, bounded_of_cycle _ _ 34 2 62720 (by norm_num) (by decide +kernel) (allLe_spec _ 62720 _ _ (by decide +kernel))⟩
  · exact ⟨20908, bounded_of_cycle _ _ 34 2 20908 (by norm_num) (by decide +kernel) (allLe_spec _ 20908 _ _ (by decide +kernel))⟩
  · exact ⟨119072, bounded_of_cycle _ _ 88 5 119072 (by norm_num) (by decide +kernel) (allLe_spec _ 119072 _ _ (by decide +kernel))⟩
  · exact ⟨119072, bounded_of_cycle _ _ 88 5 119072 (by norm_num) (by decide +kernel) (allLe_spec _ 119072 _ _ (by decide +kernel))⟩
  · exact ⟨62732, bounded_of_cycle _ _ 88 5 62732 (by norm_num) (by decide +kernel) (allLe_spec _ 62732 _ _ (by decide +kernel))⟩
  · exact ⟨20912, bounded_of_cycle _ _ 34 2 20912 (by norm_num) (by decide +kernel) (allLe_spec _ 20912 _ _ (by decide +kernel))⟩
  · exact ⟨211736, bounded_of_cycle _ _ 88 5 211736 (by norm_num) (by decide +kernel) (allLe_spec _ 211736 _ _ (by decide +kernel))⟩
  · exact ⟨79400, bounded_of_cycle _ _ 88 5 79400 (by norm_num) (by decide +kernel) (allLe_spec _ 79400 _ _ (by decide +kernel))⟩
  · exact ⟨62744, bounded_of_cycle _ _ 34 2 62744 (by norm_num) (by decide +kernel) (allLe_spec _ 62744 _ _ (by decide +kernel))⟩
  · exact ⟨23528, bounded_of_cycle _ _ 34 2 23528 (by norm_num) (by decide +kernel) (allLe_spec _ 23528 _ _ (by decide +kernel))⟩
  · exact ⟨94124, bounded_of_cycle _ _ 34 2 94124 (by norm_num) (by decide +kernel) (allLe_spec _ 94124 _ _ (by decide +kernel))⟩
  · exact ⟨31376, bounded_of_cycle _ _ 34 2 31376 (by norm_num) (by decide +kernel) (allLe_spec _ 31376 _ _ (by decide +kernel))⟩
  · exact ⟨105896, bounded_of_cycle _ _ 41 18 105896 (by norm_num) (by decide +kernel) (allLe_spec _ 105896 _ _ (by decide +kernel))⟩
  · exact ⟨20920, bounded_of_cycle _ _ 34 2 20920 (by norm_num) (by decide +kernel) (allLe_spec _ 20920 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨47072, bounded_of_cycle _ _ 34 2 47072 (by norm_num) (by decide +kernel) (allLe_spec _ 47072 _ _ (by decide +kernel))⟩
  · exact ⟨62768, bounded_of_cycle _ _ 34 2 62768 (by norm_num) (by decide +kernel) (allLe_spec _ 62768 _ _ (by decide +kernel))⟩
  · exact ⟨20924, bounded_of_cycle _ _ 34 2 20924 (by norm_num) (by decide +kernel) (allLe_spec _ 20924 _ _ (by decide +kernel))⟩
  · exact ⟨94160, bounded_of_cycle _ _ 88 5 94160 (by norm_num) (by decide +kernel) (allLe_spec _ 94160 _ _ (by decide +kernel))⟩
  · exact ⟨45200, bounded_of_cycle _ _ 88 5 45200 (by norm_num) (by decide +kernel) (allLe_spec _ 45200 _ _ (by decide +kernel))⟩
  · exact ⟨62780, bounded_of_cycle _ _ 88 5 62780 (by norm_num) (by decide +kernel) (allLe_spec _ 62780 _ _ (by decide +kernel))⟩
  · exact ⟨20928, bounded_of_cycle _ _ 34 2 20928 (by norm_num) (by decide +kernel) (allLe_spec _ 20928 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨158924, bounded_of_cycle _ _ 47 18 158924 (by norm_num) (by decide +kernel) (allLe_spec _ 158924 _ _ (by decide +kernel))⟩
  · exact ⟨62792, bounded_of_cycle _ _ 41 18 62792 (by norm_num) (by decide +kernel) (allLe_spec _ 62792 _ _ (by decide +kernel))⟩
  · exact ⟨52976, bounded_of_cycle _ _ 41 18 52976 (by norm_num) (by decide +kernel) (allLe_spec _ 52976 _ _ (by decide +kernel))⟩
  · exact ⟨105968, bounded_of_cycle _ _ 47 18 105968 (by norm_num) (by decide +kernel) (allLe_spec _ 105968 _ _ (by decide +kernel))⟩
  · exact ⟨31400, bounded_of_cycle _ _ 41 18 31400 (by norm_num) (by decide +kernel) (allLe_spec _ 31400 _ _ (by decide +kernel))⟩
  · exact ⟨70652, bounded_of_cycle _ _ 47 18 70652 (by norm_num) (by decide +kernel) (allLe_spec _ 70652 _ _ (by decide +kernel))⟩
  · exact ⟨20936, bounded_of_cycle _ _ 41 18 20936 (by norm_num) (by decide +kernel) (allLe_spec _ 20936 _ _ (by decide +kernel))⟩
  · exact ⟨1032428, bounded_of_cycle _ _ 127 2 1032428 (by norm_num) (by decide +kernel) (allLe_spec _ 1032428 _ _ (by decide +kernel))⟩
  · exact ⟨1032428, bounded_of_cycle _ _ 127 2 1032428 (by norm_num) (by decide +kernel) (allLe_spec _ 1032428 _ _ (by decide +kernel))⟩
  · exact ⟨62816, bounded_of_cycle _ _ 16 18 62816 (by norm_num) (by decide +kernel) (allLe_spec _ 62816 _ _ (by decide +kernel))⟩
  · exact ⟨20940, bounded_of_cycle _ _ 16 18 20940 (by norm_num) (by decide +kernel) (allLe_spec _ 20940 _ _ (by decide +kernel))⟩
  · exact ⟨100604, bounded_of_cycle _ _ 94 18 100604 (by norm_num) (by decide +kernel) (allLe_spec _ 100604 _ _ (by decide +kernel))⟩
  · exact ⟨100604, bounded_of_cycle _ _ 94 18 100604 (by norm_num) (by decide +kernel) (allLe_spec _ 100604 _ _ (by decide +kernel))⟩
  · exact ⟨100604, bounded_of_cycle _ _ 94 18 100604 (by norm_num) (by decide +kernel) (allLe_spec _ 100604 _ _ (by decide +kernel))⟩
  · exact ⟨20944, bounded_of_cycle _ _ 16 18 20944 (by norm_num) (by decide +kernel) (allLe_spec _ 20944 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨70688, bounded_of_cycle _ _ 41 18 70688 (by norm_num) (by decide +kernel) (allLe_spec _ 70688 _ _ (by decide +kernel))⟩
  · exact ⟨62840, bounded_of_cycle _ _ 41 18 62840 (by norm_num) (by decide +kernel) (allLe_spec _ 62840 _ _ (by decide +kernel))⟩
  · exact ⟨33536, bounded_of_cycle _ _ 41 18 33536 (by norm_num) (by decide +kernel) (allLe_spec _ 33536 _ _ (by decide +kernel))⟩
  · exact ⟨94268, bounded_of_cycle _ _ 41 18 94268 (by norm_num) (by decide +kernel) (allLe_spec _ 94268 _ _ (by decide +kernel))⟩
  · exact ⟨31424, bounded_of_cycle _ _ 16 18 31424 (by norm_num) (by decide +kernel) (allLe_spec _ 31424 _ _ (by decide +kernel))⟩
  · exact ⟨725600, bounded_of_cycle _ _ 127 2 725600 (by norm_num) (by decide +kernel) (allLe_spec _ 725600 _ _ (by decide +kernel))⟩
  · exact ⟨20952, bounded_of_cycle _ _ 16 18 20952 (by norm_num) (by decide +kernel) (allLe_spec _ 20952 _ _ (by decide +kernel))⟩
  · exact ⟨159104, bounded_of_cycle _ _ 41 18 159104 (by norm_num) (by decide +kernel) (allLe_spec _ 159104 _ _ (by decide +kernel))⟩
  · exact ⟨113240, bounded_of_cycle _ _ 65 2 113240 (by norm_num) (by decide +kernel) (allLe_spec _ 113240 _ _ (by decide +kernel))⟩
  · exact ⟨113240, bounded_of_cycle _ _ 65 2 113240 (by norm_num) (by decide +kernel) (allLe_spec _ 113240 _ _ (by decide +kernel))⟩
  · exact ⟨113240, bounded_of_cycle _ _ 65 2 113240 (by norm_num) (by decide +kernel) (allLe_spec _ 113240 _ _ (by decide +kernel))⟩
  · exact ⟨94304, bounded_of_cycle _ _ 41 18 94304 (by norm_num) (by decide +kernel) (allLe_spec _ 94304 _ _ (by decide +kernel))⟩
  · exact ⟨31436, bounded_of_cycle _ _ 41 18 31436 (by norm_num) (by decide +kernel) (allLe_spec _ 31436 _ _ (by decide +kernel))⟩
  · exact ⟨62876, bounded_of_cycle _ _ 65 2 62876 (by norm_num) (by decide +kernel) (allLe_spec _ 62876 _ _ (by decide +kernel))⟩
  · exact ⟨20960, bounded_of_cycle _ _ 16 18 20960 (by norm_num) (by decide +kernel) (allLe_spec _ 20960 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨106112, bounded_of_cycle _ _ 41 18 106112 (by norm_num) (by decide +kernel) (allLe_spec _ 106112 _ _ (by decide +kernel))⟩
  · exact ⟨62888, bounded_of_cycle _ _ 41 18 62888 (by norm_num) (by decide +kernel) (allLe_spec _ 62888 _ _ (by decide +kernel))⟩
  · exact ⟨35372, bounded_of_cycle _ _ 41 18 35372 (by norm_num) (by decide +kernel) (allLe_spec _ 35372 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨31448, bounded_of_cycle _ _ 41 18 31448 (by norm_num) (by decide +kernel) (allLe_spec _ 31448 _ _ (by decide +kernel))⟩
  · exact ⟨70760, bounded_of_cycle _ _ 65 2 70760 (by norm_num) (by decide +kernel) (allLe_spec _ 70760 _ _ (by decide +kernel))⟩
  · exact ⟨20968, bounded_of_cycle _ _ 41 18 20968 (by norm_num) (by decide +kernel) (allLe_spec _ 20968 _ _ (by decide +kernel))⟩
  · exact ⟨141536, bounded_of_cycle _ _ 65 2 141536 (by norm_num) (by decide +kernel) (allLe_spec _ 141536 _ _ (by decide +kernel))⟩
  · exact ⟨47180, bounded_of_cycle _ _ 65 2 47180 (by norm_num) (by decide +kernel) (allLe_spec _ 47180 _ _ (by decide +kernel))⟩
  · exact ⟨62912, bounded_of_cycle _ _ 41 18 62912 (by norm_num) (by decide +kernel) (allLe_spec _ 62912 _ _ (by decide +kernel))⟩
  · exact ⟨20972, bounded_of_cycle _ _ 41 18 20972 (by norm_num) (by decide +kernel) (allLe_spec _ 20972 _ _ (by decide +kernel))⟩
  · exact ⟨151148, bounded_of_cycle _ _ 94 18 151148 (by norm_num) (by decide +kernel) (allLe_spec _ 151148 _ _ (by decide +kernel))⟩
  · exact ⟨151148, bounded_of_cycle _ _ 94 18 151148 (by norm_num) (by decide +kernel) (allLe_spec _ 151148 _ _ (by decide +kernel))⟩
  · exact ⟨62924, bounded_of_cycle _ _ 41 18 62924 (by norm_num) (by decide +kernel) (allLe_spec _ 62924 _ _ (by decide +kernel))⟩
  · exact ⟨20976, bounded_of_cycle _ _ 41 18 20976 (by norm_num) (by decide +kernel) (allLe_spec _ 20976 _ _ (by decide +kernel))⟩
  · exact ⟨212384, bounded_of_cycle _ _ 47 18 212384 (by norm_num) (by decide +kernel) (allLe_spec _ 212384 _ _ (by decide +kernel))⟩
  · exact ⟨70796, bounded_of_cycle _ _ 47 18 70796 (by norm_num) (by decide +kernel) (allLe_spec _ 70796 _ _ (by decide +kernel))⟩
  · exact ⟨62936, bounded_of_cycle _ _ 41 18 62936 (by norm_num) (by decide +kernel) (allLe_spec _ 62936 _ _ (by decide +kernel))⟩
  · exact ⟨23600, bounded_of_cycle _ _ 41 18 23600 (by norm_num) (by decide +kernel) (allLe_spec _ 23600 _ _ (by decide +kernel))⟩
  · exact ⟨94412, bounded_of_cycle _ _ 47 18 94412 (by norm_num) (by decide +kernel) (allLe_spec _ 94412 _ _ (by decide +kernel))⟩
  · exact ⟨31472, bounded_of_cycle _ _ 41 18 31472 (by norm_num) (by decide +kernel) (allLe_spec _ 31472 _ _ (by decide +kernel))⟩
  · exact ⟨106220, bounded_of_cycle _ _ 41 18 106220 (by norm_num) (by decide +kernel) (allLe_spec _ 106220 _ _ (by decide +kernel))⟩
  · exact ⟨20984, bounded_of_cycle _ _ 41 18 20984 (by norm_num) (by decide +kernel) (allLe_spec _ 20984 _ _ (by decide +kernel))⟩
  · exact ⟨141644, bounded_of_cycle _ _ 47 18 141644 (by norm_num) (by decide +kernel) (allLe_spec _ 141644 _ _ (by decide +kernel))⟩
  · exact ⟨47216, bounded_of_cycle _ _ 47 18 47216 (by norm_num) (by decide +kernel) (allLe_spec _ 47216 _ _ (by decide +kernel))⟩
  · exact ⟨62960, bounded_of_cycle _ _ 47 18 62960 (by norm_num) (by decide +kernel) (allLe_spec _ 62960 _ _ (by decide +kernel))⟩
  · exact ⟨20988, bounded_of_cycle _ _ 47 18 20988 (by norm_num) (by decide +kernel) (allLe_spec _ 20988 _ _ (by decide +kernel))⟩
  · exact ⟨94448, bounded_of_cycle _ _ 41 18 94448 (by norm_num) (by decide +kernel) (allLe_spec _ 94448 _ _ (by decide +kernel))⟩
  · exact ⟨31484, bounded_of_cycle _ _ 41 18 31484 (by norm_num) (by decide +kernel) (allLe_spec _ 31484 _ _ (by decide +kernel))⟩
  · exact ⟨67232, bounded_of_cycle _ _ 47 18 67232 (by norm_num) (by decide +kernel) (allLe_spec _ 67232 _ _ (by decide +kernel))⟩
  · exact ⟨20992, bounded_of_cycle _ _ 7 18 20992 (by norm_num) (by decide +kernel) (allLe_spec _ 20992 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨5816936, bounded_of_cycle _ _ 132 5 5816936 (by norm_num) (by decide +kernel) (allLe_spec _ 5816936 _ _ (by decide +kernel))⟩
  · exact ⟨545312, bounded_of_cycle _ _ 132 5 545312 (by norm_num) (by decide +kernel) (allLe_spec _ 545312 _ _ (by decide +kernel))⟩
  · exact ⟨545312, bounded_of_cycle _ _ 132 5 545312 (by norm_num) (by decide +kernel) (allLe_spec _ 545312 _ _ (by decide +kernel))⟩
  · exact absurd h3 (by decide)
  · exact ⟨545312, bounded_of_cycle _ _ 132 5 545312 (by norm_num) (by decide +kernel) (allLe_spec _ 545312 _ _ (by decide +kernel))⟩
  · exact ⟨95744, bounded_of_cycle _ _ 57 5 95744 (by norm_num) (by decide +kernel) (allLe_spec _ 95744 _ _ (by decide +kernel))⟩
  · exact ⟨545312, bounded_of_cycle _ _ 132 5 545312 (by norm_num) (by decide +kernel) (allLe_spec _ 545312 _ _ (by decide +kernel))⟩

theorem OMA.solution : OMA.R_oeis_a081169_R2_H2_R1_H1_R1.H1 := by
  intro n h1 h2 h3
  by_cases b0 : n ≤ 20099
  · exact block0 n (by omega) b0 h3
  by_cases b1 : n ≤ 20199
  · exact block1 n (by omega) b1 h3
  by_cases b2 : n ≤ 20299
  · exact block2 n (by omega) b2 h3
  by_cases b3 : n ≤ 20399
  · exact block3 n (by omega) b3 h3
  by_cases b4 : n ≤ 20499
  · exact block4 n (by omega) b4 h3
  by_cases b5 : n ≤ 20599
  · exact block5 n (by omega) b5 h3
  by_cases b6 : n ≤ 20699
  · exact block6 n (by omega) b6 h3
  by_cases b7 : n ≤ 20799
  · exact block7 n (by omega) b7 h3
  by_cases b8 : n ≤ 20899
  · exact block8 n (by omega) b8 h3
  exact block9 n (by omega) h2 h3
