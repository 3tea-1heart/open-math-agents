import OMAReductions.R_oeis_a241492_R1_H2_R1_H2_R1

-- A finite cover for all three exceptional cases in @William7743’s reduction.
namespace PronicCover

private def test (p r x : ℕ) : Prop := (x : ZMod p)^((p-1)/r) = 1

private def product : List ℕ → List ℕ → ℕ
  | x :: xs, n :: ns => x^n * product xs ns
  | _, _ => 1

private lemma product_test {p r : ℕ} (xs ns : List ℕ)
    (h : ∀ x ∈ xs, test p r x) : test p r (product xs ns) := by
  induction xs generalizing ns with
  | nil => simp [test, product]
  | cons x xs ih =>
    cases ns with
    | nil => simp [test, product]
    | cons n ns =>
      have hx := h x (by simp)
      have hy := ih ns (fun y hy => h y (by simp [hy]))
      unfold test at hx hy ⊢
      rw [product, Nat.cast_mul, Nat.cast_pow, mul_pow, hy, mul_one,
        ← pow_mul, mul_comm n, pow_mul, hx, one_pow]

private lemma strip_power {p r x y : ℕ} [Fact p.Prime]
    (hd : r ∣ p-1) (h : test p r (x*y^r)) : test p r x := by
  have h1 : 0 < p-1 := by have := (Fact.out : p.Prime).two_le; omega
  have he : 0 < (p-1)/r := Nat.div_pos (Nat.le_of_dvd h1 hd) (Nat.pos_of_dvd_of_pos hd h1)
  unfold test at h ⊢
  rw [Nat.cast_mul,Nat.cast_pow,mul_pow,← pow_mul,Nat.mul_div_cancel' hd] at h
  have hy : (y : ZMod p) ≠ 0 := by
    intro h0
    simp [h0, zero_pow h1.ne'] at h
  rwa [ZMod.pow_card_sub_one_eq_one hy, mul_one] at h

-- The vectors at a leaf refer to the most recently inserted number first.
private inductive Certificate where
  | finish (side a b : ℕ) (us vs : List ℕ)
  | choose (k : ℕ) (first second third : Certificate)

private def leaf (r : ℕ) (xs : List ℕ) (a b : ℕ) (us vs : List ℕ) : Bool :=
  (product xs us == 2 * a^r) && (product xs vs == 3 * b^r)

private def check (s : ℕ) : Certificate → List ℕ → List ℕ → List ℕ → Bool
  | .finish i a b us vs, A, B, C =>
    if i = 0 then leaf 2 A a b us vs
    else if i = 1 then leaf 3 B a b us vs
    else leaf s C a b us vs
  | .choose k t u v, A, B, C =>
    decide (0 < k ∧ k*(k+1) ≤ 15750) &&
    check s t (k*(k+1)::A) B C &&
    check s u A (k*(k+1)::B) C &&
    check s v A B (k*(k+1)::C)

private lemma leaf_false {p r : ℕ} [Fact p.Prime] (hd : r ∣ p-1)
    (proper : ¬ (test p r 2 ∧ test p r 3))
    {xs : List ℕ} (hs : ∀ x ∈ xs, test p r x)
    {a b : ℕ} {us vs : List ℕ} (ok : leaf r xs a b us vs = true) : False := by
  simp only [leaf, Bool.and_eq_true, beq_iff_eq] at ok
  have hu := product_test xs us hs
  have hv := product_test xs vs hs
  rw [ok.1] at hu
  rw [ok.2] at hv
  exact proper ⟨strip_power hd hu, strip_power hd hv⟩

private lemma sound {p s : ℕ} [Fact p.Prime]
    (d2 : 2 ∣ p-1) (d3 : 3 ∣ p-1) (ds : s ∣ p-1)
    (good : ∀ r : ℕ, r = 2 ∨ r = 3 ∨ r = s → ¬ (test p r 2 ∧ test p r 3))
    (bad : ∀ k : ℕ, 0 < k → k*(k+1) ≤ 15750 →
      test p 2 (k*(k+1)) ∨ test p 3 (k*(k+1)) ∨ test p s (k*(k+1)))
    (t : Certificate) (A B C : List ℕ)
    (ha : ∀ x ∈ A, test p 2 x) (hb : ∀ x ∈ B, test p 3 x) (hc : ∀ x ∈ C, test p s x)
    (ok : check s t A B C = true) : False := by
  induction t generalizing A B C with
  | finish i a b us vs =>
    simp only [check] at ok
    split at ok
    · exact leaf_false d2 (good 2 (Or.inl rfl)) ha ok
    split at ok
    · exact leaf_false d3 (good 3 (Or.inr (Or.inl rfl))) hb ok
    · exact leaf_false ds (good s (Or.inr (Or.inr rfl))) hc ok
  | choose k t u v ht hu hv =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hk,le⟩,ct⟩,cu⟩,cv⟩ := ok
    rcases bad k hk le with h | h | h
    · exact ht _ _ _ (List.forall_mem_cons.mpr ⟨h,ha⟩) hb hc ct
    · exact hu _ _ _ ha (List.forall_mem_cons.mpr ⟨h,hb⟩) hc cu
    · exact hv _ _ _ ha hb (List.forall_mem_cons.mpr ⟨h,hc⟩) cv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private def tree5 : Certificate :=
  (.choose 1
  (.choose 2
    (.finish 0 1 2 [0,1] [1,1])
    (.choose 3
      (.finish 0 1 2 [0,1] [1])
      (.finish 1 6 12 [1,2] [2,2])
      (.choose 24
        (.finish 0 1 20 [0,1] [1,1])
        (.choose 4
          (.choose 5
            (.finish 0 1 20 [0,0,1] [1,1,1])
            (.finish 1 1800 60 [2,2,2] [1,1,2])
            (.choose 15
              (.finish 0 1 40 [0,0,1] [1,1])
              (.finish 1 7200 120 [2,2,2] [1,1,2])
              (.finish 2 60 60 [2,3] [1,4,1])))
          (.finish 1 60 1200 [1,1,2] [2,2,2])
          (.choose 5
            (.choose 80
              (.finish 0 1 360 [0,0,1] [1,1,1])
              (.finish 1 64800 360 [2,2,2] [1,1,2])
              (.finish 2 12960 720 [4,1,4] [2,3,3]))
            (.finish 1 1800 60 [2,2,2] [1,1,2])
            (.finish 2 60 60 [3,2,2] [4,1,2])))
        (.choose 4
          (.choose 5
            (.finish 0 1 20 [0,0,1] [1,1,1])
            (.choose 48
              (.finish 0 1 28 [0,0,1] [1])
              (.choose 20
                (.choose 125
                  (.finish 0 1 2100 [0,0,0,1] [1,1,0,1])
                  (.finish 1 88200 420 [2,2] [1,1,0,1])
                  (.choose 63
                    (.finish 0 1 3360 [0,0,0,1] [1,1,1])
                    (.finish 1 168 56448 [1,1] [2,2,0,1])
                    (.finish 2 120960 1512000 [4,1,1,4] [2,3,3,3])))
                (.finish 1 2520 70560 [1,1,2,2] [2,2,1,2])
                (.choose 27
                  (.choose 125
                    (.finish 0 1 12600 [0,0,0,1] [1,1,1,1])
                    (.finish 1 88200 420 [2,2] [1,1,0,1])
                    (.finish 2 126000 63000 [1,4,4] [3,2,2,1]))
                  (.finish 1 21168 84 [2,2,0,1] [1,1])
                  (.finish 2 7560 2520 [4,1,2] [2,3,1,1])))
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.choose 63
                    (.finish 0 1 336 [0,0,0,1] [1,1,0,1])
                    (.finish 1 336 672 [1,2,0,1] [2,1])
                    (.finish 2 168 4032 [1,2,0,1] [3,1,0,4]))
                  (.finish 2 336 9408 [3,1,0,4] [4,3,0,3]))
                (.choose 20
                  (.choose 63
                    (.finish 0 1 3360 [0,0,0,1] [1,1,1])
                    (.finish 1 504 2016 [1,2,0,2] [2,1,0,2])
                    (.finish 2 168 4032 [1,2,0,1] [3,1,0,4]))
                  (.finish 1 1260 420 [1,2,2,1] [2,1,1])
                  (.finish 2 840 840 [1,2,2] [3,1,1,1]))
                (.finish 2 14112 168 [2,4,0,4] [1,2,0,3])))
            (.finish 2 60 60 [1,2,2] [3,1,2]))
          (.choose 5
            (.choose 80
              (.finish 0 1 360 [0,0,1] [1,1,1])
              (.finish 1 360 2160 [1,2,2] [2,1,2])
              (.finish 2 21600 60 [2,4,3] [1,2]))
            (.finish 1 60 60 [1,2,2] [2,1,2])
            (.finish 2 60 60 [1,2,2] [3,1,2]))
          (.finish 2 1200 1200 [4,3,2] [2,4,2]))))
    (.choose 3
      (.finish 0 1 2 [0,1] [1])
      (.choose 24
        (.finish 0 1 20 [0,1] [1,1])
        (.choose 9
          (.choose 48
            (.finish 0 1 28 [0,0,1] [1])
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,0,1] [1,1])
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.choose 63
                  (.finish 0 1 336 [0,0,0,1] [1,1,0,1])
                  (.finish 1 168 336 [1,1] [1,1,0,1])
                  (.finish 2 336 4032 [1,4,3] [4,1,3])))
              (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
              (.choose 7
                (.choose 27
                  (.finish 0 1 168 [0,0,0,1] [1,1,0,1])
                  (.finish 1 504 84 [1,1,0,2] [1,1])
                  (.finish 2 756 252 [4,1,2] [1,4,4]))
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.finish 2 84 168 [2,3,2] [3,2,4])))
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,0,1] [1,1])
                (.choose 35
                  (.finish 0 1 1260 [0,0,0,1] [1,1,1])
                  (.finish 1 25200 50400 [2,1,2] [2,1,2,1])
                  (.choose 120
                    (.finish 0 1 660 [0,0,0,1] [1,0,1])
                    (.choose 10
                      (.choose 11
                        (.finish 0 1 660 [0,0,0,0,1] [1,1,0,1])
                        (.finish 1 871200 1742400 [2,2,0,2] [2,2,0,2,1])
                        (.choose 32
                          (.finish 0 1 2640 [0,0,0,0,1] [1,1,0,1,1])
                          (.finish 1 3484800 6969600 [2,2,0,2] [2,2,0,2,1])
                          (.finish 2 264 528 [2,3] [3,2,0,0,1])))
                      (.finish 1 6600 13200 [1,1,0,2] [1,1,0,2,1])
                      (.choose 11
                        (.choose 21
                          (.finish 0 1 924 [0,0,0,0,1] [1,1,1])
                          (.finish 1 18480 36960 [1,1,2,1] [1,1,2,1,1])
                          (.finish 2 776160 1164240 [1,4,1,4,3] [4,1,4,1,3]))
                        (.finish 1 871200 1742400 [2,2,0,2] [2,2,0,2,1])
                        (.finish 2 9240 4656960 [1,4,1,2] [4,1,4,3,1])))
                    (.choose 10
                      (.choose 11
                        (.finish 0 1 660 [0,0,0,0,1] [1,1,0,1])
                        (.choose 54
                          (.finish 0 1 330 [0,0,0,0,1] [1,1])
                          (.finish 1 59400 118800 [2,1,0,2] [2,1,0,2,1])
                          (.finish 2 164656800 4656960 [4,3,3,1,3] [1,2,2,4,3]))
                        (.finish 2 1219680 4656960 [2,4,1,2] [3,1,4,3,1]))
                      (.choose 11
                        (.choose 98
                          (.finish 0 1 924 [0,0,0,0,1] [1,1,0,0,1])
                          (.finish 1 554400 92400 [1,2,1,2,2] [1,2,1,2])
                          (.finish 2 304920 582120 [2,4,1] [3,1,4,0,1]))
                        (.finish 1 6600 13200 [1,2,0,2] [1,2,0,2,1])
                        (.finish 2 1219680 4656960 [2,4,1,2] [3,1,4,3,1]))
                      (.finish 2 9240 512265600 [3,1,1,2] [2,4,4,3,1]))))
                (.finish 2 4704 168 [4,3,2] [1,2,4]))
              (.choose 7
                (.choose 14
                  (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                  (.finish 1 2520 420 [1,2,1,2] [1,2,1])
                  (.choose 20
                    (.finish 0 1 840 [0,0,0,1] [1,1,1])
                    (.finish 1 25200 50400 [2,1,2,1] [2,1,2,2])
                    (.finish 2 210 420 [1,4] [4,1,0,1])))
                (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                (.finish 2 4704 168 [4,3,2] [1,2,4]))
              (.finish 2 84 7056 [1,2,2] [4,3,4])))
          (.finish 1 30 60 [1,1] [1,1,1])
          (.choose 48
            (.finish 0 1 28 [0,1] [1])
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,1] [1,1])
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.choose 63
                  (.finish 0 1 336 [0,0,1] [1,1,1])
                  (.finish 1 168 336 [1,1] [1,1,0,1])
                  (.finish 2 336 4032 [1,4,0,3] [4,1,0,3])))
              (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
              (.choose 7
                (.choose 27
                  (.finish 0 1 168 [0,0,1] [1,1,1])
                  (.finish 1 504 84 [1,1,0,2] [1,1])
                  (.finish 2 756 252 [4,1,0,2] [1,4,0,4]))
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.finish 2 84 168 [2,3,0,2] [3,2,0,4])))
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,1] [1,1])
                (.choose 20
                  (.choose 35
                    (.finish 0 1 420 [0,0,0,1] [1,1])
                    (.finish 1 25200 50400 [2,1,2] [2,1,2,1])
                    (.finish 2 7560 211680 [3,1,2,4] [2,4,3,2]))
                  (.finish 1 1680 3360 [1,2,1,1] [1,2,1,2])
                  (.finish 2 211680 2520 [2,4,3,3] [3,1,2,3]))
                (.finish 2 4704 168 [4,3,0,2] [1,2,0,4]))
              (.choose 7
                (.choose 14
                  (.choose 125
                    (.finish 0 1 1050 [0,0,0,1] [1,1])
                    (.finish 1 1260 210 [1,2,0,2] [1,2])
                    (.finish 2 3175200 6300 [2,4,4,4] [3,1,1,2]))
                  (.finish 1 2520 420 [1,2,1,2] [1,2,1])
                  (.finish 2 1260 211680 [3,1,2,2] [2,4,3,4]))
                (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                (.finish 2 4704 168 [4,3,0,2] [1,2,0,4]))
              (.finish 2 84 7056 [1,2,0,2] [4,3,0,4]))))
        (.choose 4
          (.choose 5
            (.finish 0 1 20 [0,0,1] [1,1,1])
            (.choose 48
              (.finish 0 1 28 [0,0,1] [1])
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.choose 35
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 2520 5040 [1,1,2,1] [1,1,2,2])
                    (.finish 2 1680 25200 [1,4,2,1] [4,1,3])))
                (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
                (.choose 7
                  (.choose 14
                    (.finish 0 1 280 [0,0,0,1] [1,1,1])
                    (.finish 1 35280 70560 [2,2,1,1] [2,2,1,2])
                    (.finish 2 12600 2520 [4,1,3,2] [1,4,2,4]))
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.finish 2 84 168 [2,3,0,2] [3,2,0,4])))
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.choose 120
                    (.finish 0 1 440 [0,0,0,1] [1,0,1,1])
                    (.choose 10
                      (.choose 11
                        (.finish 0 1 440 [0,0,0,0,1] [1,1,0,1,1])
                        (.finish 1 87120 174240 [2,2,0,1,1] [2,2,0,1,2])
                        (.choose 32
                          (.finish 0 1 880 [0,0,0,0,1] [1,1,0,1])
                          (.finish 1 348480 696960 [2,2,0,1,1] [2,2,0,1,2])
                          (.finish 2 264 528 [2,3] [3,2,0,0,1])))
                      (.finish 1 660 1320 [1,1,0,1,1] [1,1,0,1,2])
                      (.choose 11
                        (.choose 21
                          (.finish 0 1 924 [0,0,0,0,1] [1,1,1])
                          (.finish 1 110880 18480 [1,1,2,2,2] [1,1,2,2])
                          (.finish 2 554400 776160 [1,4,2,3,4] [4,1,3,2,2]))
                        (.finish 1 87120 174240 [2,2,0,1,1] [2,2,0,1,2])
                        (.finish 2 6600 1320 [1,4,0,3,1] [4,1,0,2])))
                    (.choose 10
                      (.choose 11
                        (.finish 0 1 440 [0,0,0,0,1] [1,1,0,1,1])
                        (.choose 54
                          (.finish 0 1 330 [0,0,0,0,1] [1,1])
                          (.finish 1 5940 11880 [2,1,0,1,1] [2,1,0,1,2])
                          (.finish 2 39204000 660 [4,3,0,4,1] [1,2,0,1]))
                        (.finish 2 871200 1320 [2,4,0,3,1] [3,1,0,2]))
                      (.choose 11
                        (.choose 98
                          (.finish 0 1 924 [0,0,0,0,1] [1,1,0,0,1])
                          (.finish 1 4620 9240 [1,2,1,1] [1,2,1,1,1])
                          (.finish 2 512265600 388080 [2,4,3,3,1] [3,1,2,2]))
                        (.finish 1 660 1320 [1,2,0,1,1] [1,2,0,1,2])
                        (.finish 2 871200 1320 [2,4,0,3,1] [3,1,0,2]))
                      (.finish 2 6600 145200 [3,1,0,3,1] [2,4,0,2])))
                  (.finish 2 4704 168 [4,3,0,2] [1,2,0,4]))
                (.choose 7
                  (.choose 20
                    (.finish 0 1 560 [0,0,0,1] [1,1,1,1])
                    (.finish 1 2520 420 [2,1,1,2] [2,1,1])
                    (.finish 2 840 705600 [1,2,2] [4,3,3,1]))
                  (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                  (.finish 2 4704 168 [4,3,0,2] [1,2,0,4]))
                (.finish 2 84 7056 [1,2,0,2] [4,3,0,4])))
            (.finish 2 1800 60 [4,3,3] [1,2,3]))
          (.choose 9
            (.choose 48
              (.finish 0 1 28 [0,0,1] [1])
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.choose 35
                    (.finish 0 1 1260 [0,0,0,1] [1,1,1])
                    (.finish 1 840 1680 [1,1,2] [1,1,2,1])
                    (.finish 2 1680 25200 [1,4,2,1] [4,1,3])))
                (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
                (.choose 7
                  (.choose 14
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 70560 11760 [2,2,1,2] [2,2,1])
                    (.finish 2 12600 2520 [4,1,3,2] [1,4,2,4]))
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.finish 2 84 168 [2,3,0,2] [3,2,0,4])))
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.choose 120
                    (.finish 0 1 660 [0,0,0,1] [1,0,1])
                    (.choose 10
                      (.choose 11
                        (.finish 0 1 660 [0,0,0,0,1] [1,1,0,1])
                        (.finish 1 174240 29040 [2,2,0,1,2] [2,2,0,1])
                        (.choose 32
                          (.finish 0 1 2640 [0,0,0,0,1] [1,1,0,1,1])
                          (.finish 1 696960 116160 [2,2,0,1,2] [2,2,0,1])
                          (.finish 2 264 528 [2,3] [3,2,0,0,1])))
                      (.finish 1 1320 220 [1,1,0,1,2] [1,1,0,1])
                      (.choose 11
                        (.choose 21
                          (.finish 0 1 924 [0,0,0,0,1] [1,1,1])
                          (.finish 1 36960 73920 [1,1,2,2,1] [1,1,2,2,2])
                          (.finish 2 554400 776160 [1,4,2,3,4] [4,1,3,2,2]))
                        (.finish 1 174240 29040 [2,2,0,1,2] [2,2,0,1])
                        (.finish 2 6600 1320 [1,4,0,3,1] [4,1,0,2])))
                    (.choose 10
                      (.choose 11
                        (.finish 0 1 660 [0,0,0,0,1] [1,1,0,1])
                        (.choose 54
                          (.finish 0 1 330 [0,0,0,0,1] [1,1])
                          (.finish 1 11880 1980 [2,1,0,1,2] [2,1,0,1])
                          (.finish 2 39204000 660 [4,3,0,4,1] [1,2,0,1]))
                        (.finish 2 871200 1320 [2,4,0,3,1] [3,1,0,2]))
                      (.choose 11
                        (.choose 98
                          (.finish 0 1 924 [0,0,0,0,1] [1,1,0,0,1])
                          (.finish 1 9240 18480 [1,2,1,1,1] [1,2,1,1,2])
                          (.finish 2 512265600 388080 [2,4,3,3,1] [3,1,2,2]))
                        (.finish 1 1320 220 [1,2,0,1,2] [1,2,0,1])
                        (.finish 2 871200 1320 [2,4,0,3,1] [3,1,0,2]))
                      (.finish 2 6600 145200 [3,1,0,3,1] [2,4,0,2])))
                  (.finish 2 4704 168 [4,3,0,2] [1,2,0,4]))
                (.choose 7
                  (.choose 20
                    (.finish 0 1 840 [0,0,0,1] [1,1,1])
                    (.finish 1 420 840 [2,1,1] [2,1,1,1])
                    (.finish 2 840 705600 [1,2,2] [4,3,3,1]))
                  (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                  (.finish 2 4704 168 [4,3,0,2] [1,2,0,4]))
                (.finish 2 84 7056 [1,2,0,2] [4,3,0,4])))
            (.finish 1 60 120 [1,2,1] [1,2,2])
            (.finish 2 1800 180 [2,4,2] [3,1,4]))
          (.finish 2 60 1200 [1,2,3] [4,3,3])))
      (.finish 2 6 12 [1,4] [4,2])))
  (.choose 2
    (.choose 3
      (.finish 0 6 2 [1,1] [1])
      (.finish 1 1 2 [0,1] [1,1])
      (.choose 8
        (.finish 0 6 12 [1] [1,1])
        (.finish 1 1 12 [0,1] [2])
        (.finish 2 72 12 [4,2] [2,2])))
    (.finish 1 1 2 [0,1] [1,2])
    (.choose 3
      (.choose 8
        (.finish 0 6 2 [1] [0,1])
        (.finish 1 1 12 [0,1] [2])
        (.finish 2 6 72 [1,3] [4,3]))
      (.finish 1 1 2 [0,1] [1,1])
      (.finish 2 6 12 [1,4] [4,2])))
  (.choose 2
    (.choose 3
      (.finish 0 6 2 [1,1] [1])
      (.choose 8
        (.finish 0 6 12 [1] [1,1])
        (.finish 1 72 12 [2,2] [2])
        (.finish 2 1 12 [0,1] [3,1]))
      (.finish 2 1 2 [0,1] [1,3]))
    (.choose 3
      (.choose 8
        (.finish 0 6 2 [1] [0,1])
        (.finish 1 6 12 [1,1] [2])
        (.finish 2 1 12 [0,1] [3,1]))
      (.finish 1 6 12 [1,2] [2,2])
      (.finish 2 1 2 [0,1] [1,3]))
    (.finish 2 1 2 [0,1] [1,4])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem tree5_ok : check 5 tree5 [] [] [] = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private def tree7 : Certificate :=
  (.choose 1
  (.choose 2
    (.finish 0 1 2 [0,1] [1,1])
    (.choose 3
      (.finish 0 1 2 [0,1] [1])
      (.finish 1 6 12 [1,2] [2,2])
      (.choose 24
        (.finish 0 1 20 [0,1] [1,1])
        (.choose 4
          (.choose 5
            (.finish 0 1 20 [0,0,1] [1,1,1])
            (.finish 1 1800 60 [2,2,2] [1,1,2])
            (.choose 15
              (.finish 0 1 40 [0,0,1] [1,1])
              (.finish 1 7200 120 [2,2,2] [1,1,2])
              (.finish 2 120 120 [5,2] [4,3,1])))
          (.finish 1 60 1200 [1,1,2] [2,2,2])
          (.choose 5
            (.choose 9
              (.finish 0 1 30 [0,0,1] [1,1])
              (.finish 1 30 1800 [1,1] [2,2,1])
              (.finish 2 360 180 [4,3,6] [6,1,3]))
            (.finish 1 1800 60 [2,2,2] [1,1,2])
            (.finish 2 120 120 [2,5,5] [3,4,5])))
        (.choose 4
          (.choose 5
            (.finish 0 1 20 [0,0,1] [1,1,1])
            (.choose 48
              (.finish 0 1 28 [0,0,1] [1])
              (.choose 20
                (.choose 125
                  (.finish 0 1 2100 [0,0,0,1] [1,1,0,1])
                  (.finish 1 88200 420 [2,2] [1,1,0,1])
                  (.choose 63
                    (.finish 0 1 3360 [0,0,0,1] [1,1,1])
                    (.finish 1 168 56448 [1,1] [2,2,0,1])
                    (.finish 2 604800 3024000 [5,2,4,3] [4,3,6,2])))
                (.finish 1 2520 70560 [1,1,2,2] [2,2,1,2])
                (.choose 125
                  (.choose 120
                    (.finish 0 1 440 [0,0,0,1] [1,0,1,1])
                    (.choose 21
                      (.choose 44
                        (.finish 0 1 69300 [0,0,0,0,1] [1,1,1])
                        (.finish 1 1306800 660 [2,2,0,2,1] [1,1,0,1])
                        (.choose 55
                          (.finish 0 1 3080 [0,0,0,0,1] [1,1,0,1])
                          (.finish 1 170755200 18480 [2,2,2,2] [1,1,1,1,1])
                          (.finish 2 554400 184800 [4,3,3,2,3] [6,1,1,3,2])))
                      (.finish 1 51226560 55440 [2,2,2,1,2] [1,1,1,2,2])
                      (.choose 44
                        (.choose 13
                          (.choose 12
                            (.finish 0 1 54600 [0,0,0,0,0,1] [1,1,0,1,1])
                            (.choose 65
                              (.finish 0 1 18018000 [0,0,0,0,0,1] [1,1,1,1,1,1])
                              (.finish 1 51480 5662800 [1,2,1,0,1,1] [2,1,2,0,2])
                              (.choose 39
                                (.finish 0 1 54600 [0,0,0,0,0,1] [1,1,0,1,0,1])
                                (.finish 1 4680 1560 [1,2,0,0,2,1] [2,1,0,0,1])
                                (.finish 2 216216000 216216000 [3,4,3,4,5,2] [1,6,1,6,4,4])))
                            (.choose 26
                              (.finish 0 1 163800 [0,0,0,0,0,1] [1,1,0,1,1,1])
                              (.choose 39
                                (.finish 0 1 54600 [0,0,0,0,0,1] [1,1,0,1,0,1])
                                (.finish 1 7020 4680 [1,2,0,0,2] [2,1,0,0,1,1])
                                (.finish 2 93600 18720 [2,5,0,0,6,1] [3,4,0,0,2,6]))
                              (.finish 2 2808 1404 [4,3,0,0,0,6] [6,1,0,0,0,3])))
                          (.choose 65
                            (.choose 90
                              (.finish 0 1 27027000 [0,0,0,0,0,1] [1,1,1,1,0,1])
                              (.finish 1 16380 16380 [1,2,0,0,2,2] [2,1,0,0,1,2])
                              (.choose 64
                                (.finish 0 1 686400 [0,0,0,0,0,1] [1,1,1,0,1,1])
                                (.finish 1 87360 611520 [2,1,0,1,1,1] [1,2,0,2,2])
                                (.finish 2 655200 1965600 [3,4,0,3,2,1] [1,6,0,1,3,6])))
                            (.finish 1 10090080 79279200 [1,2,1,2,1,1] [2,1,2,1,2])
                            (.choose 77
                              (.choose 64
                                (.finish 0 1 72072000 [0,0,0,0,0,1] [1,1,1,1,1])
                                (.finish 1 87360 611520 [2,1,0,1,1,1] [1,2,0,2,2])
                                (.finish 2 3459456000 28828800 [5,2,5,2,6,6] [4,3,4,3,2,3]))
                              (.finish 1 360360 7927920 [1,2,1,0,2,2] [2,1,2,0,1,2])
                              (.finish 2 1801800 3603600 [1,6,0,6,1] [5,2,0,2,5,1])))
                          (.choose 12
                            (.choose 25
                              (.finish 0 1 260 [0,0,0,0,0,1] [1,1,0,0,0,1])
                              (.choose 64
                                (.finish 0 1 2080 [0,0,0,0,0,1] [1,1,0,0,1])
                                (.finish 1 31200 2600 [2,1,0,0,2,1] [1,2,0,0,1])
                                (.finish 2 218400 436800 [2,5,0,2,5] [3,4,0,3,4,1]))
                              (.finish 2 54600 32760000 [4,3,0,4,1,2] [6,1,0,6,5,4]))
                            (.choose 65
                              (.choose 64
                                (.finish 0 1 686400 [0,0,0,0,0,1] [1,1,1,0,1,1])
                                (.finish 1 6240 3120 [2,1,0,0,1,1] [1,2,0,0,2])
                                (.finish 2 218400 436800 [2,5,0,2,5] [3,4,0,3,4,1]))
                              (.finish 1 51480 5662800 [1,2,1,0,1,1] [2,1,2,0,2])
                              (.finish 2 5045040 3603600 [1,6,6,2,2,3] [5,2,2,3,3,2]))
                            (.finish 2 655200 7862400 [4,3,0,4,5,1] [6,1,0,6,4,6])))
                        (.finish 1 1306800 660 [2,2,0,2,1] [1,1,0,1])
                        (.finish 2 1663200 277200 [3,4,3,4,4] [1,6,1,6])))
                    (.choose 10
                      (.choose 11
                        (.finish 0 1 440 [0,0,0,0,1] [1,1,0,1,1])
                        (.choose 21
                          (.finish 0 1 23100 [0,0,0,0,1] [1,1,1,0,1])
                          (.finish 1 77616 1848 [2,1,2,0,1] [1,2,1])
                          (.finish 2 33264000 55440 [1,3,6,6,5] [5,1,2,2,5]))
                        (.finish 2 79200 1320 [3,2,0,6,3] [1,3,0,2,2]))
                      (.choose 21
                        (.choose 44
                          (.finish 0 1 69300 [0,0,0,0,1] [1,1,1])
                          (.finish 1 1980 660 [2,1,0,0,2] [1,2,0,0,2])
                          (.finish 2 2613600 871200 [6,4,0,2,3] [2,6,0,3,2]))
                        (.finish 1 388080 9240 [2,1,2,2] [1,2,1,1,1])
                        (.finish 2 33264000 55440 [1,3,6,6,5] [5,1,2,2,5]))
                      (.finish 2 8712000 145200 [4,5,0,6,3] [6,4,0,2,2])))
                  (.finish 1 88200 420 [2,2] [1,1,0,1])
                  (.finish 2 31500 63000 [5,2,2] [4,3,3,1])))
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.choose 63
                    (.finish 0 1 336 [0,0,0,1] [1,1,0,1])
                    (.finish 1 336 672 [1,2,0,1] [2,1])
                    (.finish 2 168 4032 [1,3,0,2] [5,1,0,4]))
                  (.finish 2 4704 9408 [4,5,0,2] [6,4,0,4]))
                (.choose 20
                  (.choose 63
                    (.finish 0 1 3360 [0,0,0,1] [1,1,1])
                    (.finish 1 504 2016 [1,2,0,2] [2,1,0,2])
                    (.finish 2 168 4032 [1,3,0,2] [5,1,0,4]))
                  (.finish 1 1260 420 [1,2,2,1] [2,1,1])
                  (.finish 2 705600 705600 [4,5,5] [6,4,4,1]))
                (.finish 2 84 168 [3,2,0,2] [1,3,0,4])))
            (.finish 2 3600 3600 [4,5,5] [6,4,5]))
          (.choose 5
            (.choose 80
              (.finish 0 1 360 [0,0,1] [1,1,1])
              (.finish 1 360 2160 [1,2,2] [2,1,2])
              (.finish 2 64800 3600 [6,4] [2,6,1]))
            (.finish 1 60 60 [1,2,2] [2,1,2])
            (.finish 2 3600 3600 [4,5,5] [6,4,5]))
          (.finish 2 120 120 [3,2,5] [1,3,5]))))
    (.choose 3
      (.finish 0 1 2 [0,1] [1])
      (.choose 24
        (.finish 0 1 20 [0,1] [1,1])
        (.choose 9
          (.choose 48
            (.finish 0 1 28 [0,0,1] [1])
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,0,1] [1,1])
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.choose 63
                  (.finish 0 1 336 [0,0,0,1] [1,1,0,1])
                  (.finish 1 168 336 [1,1] [1,1,0,1])
                  (.finish 2 336 4032 [1,6,5] [6,1,3])))
              (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
              (.choose 7
                (.choose 27
                  (.finish 0 1 168 [0,0,0,1] [1,1,0,1])
                  (.finish 1 504 84 [1,1,0,2] [1,1])
                  (.finish 2 756 252 [6,1,2] [1,6,6]))
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.finish 2 168 84 [5,2,5] [2,5,3])))
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,0,1] [1,1])
                (.choose 63
                  (.finish 0 1 336 [0,0,0,1] [1,1,0,1])
                  (.finish 1 4032 672 [2,1,0,2] [2,1])
                  (.finish 2 338688 168 [6,4,5] [1,3,3]))
                (.finish 2 168 4704 [3,2,5] [4,5,3]))
              (.choose 7
                (.choose 14
                  (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                  (.finish 1 2520 420 [1,2,1,2] [1,2,1])
                  (.choose 20
                    (.finish 0 1 840 [0,0,0,1] [1,1,1])
                    (.finish 1 25200 50400 [2,1,2,1] [2,1,2,2])
                    (.finish 2 210 420 [1,6] [6,1,0,1])))
                (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                (.finish 2 168 4704 [3,2,5] [4,5,3]))
              (.finish 2 7056 84 [4,5,5] [3,2,3])))
          (.finish 1 30 60 [1,1] [1,1,1])
          (.choose 48
            (.finish 0 1 28 [0,1] [1])
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,1] [1,1])
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.choose 63
                  (.finish 0 1 336 [0,0,1] [1,1,1])
                  (.finish 1 168 336 [1,1] [1,1,0,1])
                  (.finish 2 336 4032 [1,6,0,5] [6,1,0,3])))
              (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
              (.choose 7
                (.choose 27
                  (.finish 0 1 168 [0,0,1] [1,1,1])
                  (.finish 1 504 84 [1,1,0,2] [1,1])
                  (.finish 2 756 252 [6,1,0,2] [1,6,0,6]))
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.finish 2 168 84 [5,2,0,5] [2,5,0,3])))
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,1] [1,1])
                (.choose 63
                  (.finish 0 1 336 [0,0,1] [1,1,1])
                  (.finish 1 4032 672 [2,1,0,2] [2,1])
                  (.finish 2 338688 168 [6,4,0,5] [1,3,0,3]))
                (.finish 2 168 4704 [3,2,0,5] [4,5,0,3]))
              (.choose 7
                (.choose 14
                  (.choose 125
                    (.finish 0 1 1050 [0,0,0,1] [1,1])
                    (.finish 1 1260 210 [1,2,0,2] [1,2])
                    (.finish 2 35280 567000 [2,6,1,2] [5,1,6,6]))
                  (.finish 1 2520 420 [1,2,1,2] [1,2,1])
                  (.finish 2 1260 211680 [5,1,2,4] [2,6,5,4]))
                (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                (.finish 2 168 4704 [3,2,0,5] [4,5,0,3]))
              (.finish 2 7056 84 [4,5,0,5] [3,2,0,3]))))
        (.choose 4
          (.choose 5
            (.finish 0 1 20 [0,0,1] [1,1,1])
            (.choose 48
              (.finish 0 1 28 [0,0,1] [1])
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.choose 35
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 2520 5040 [1,1,2,1] [1,1,2,2])
                    (.finish 2 2520 100800 [5,2,1,3] [2,5,6,5])))
                (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
                (.choose 7
                  (.choose 14
                    (.finish 0 1 280 [0,0,0,1] [1,1,1])
                    (.finish 1 35280 70560 [2,2,1,1] [2,2,1,2])
                    (.finish 2 12600 2520 [6,1,4,3] [1,6,3,5]))
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.finish 2 168 84 [5,2,0,5] [2,5,0,3])))
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.choose 35
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 2520 5040 [2,1,1,1] [2,1,1,2])
                    (.finish 2 5040 2116800 [1,3,3,6] [6,4,4,2]))
                  (.finish 2 168 4704 [3,2,0,5] [4,5,0,3]))
                (.choose 7
                  (.choose 14
                    (.finish 0 1 280 [0,0,0,1] [1,1,1])
                    (.finish 1 1260 2520 [1,2,2,1] [1,2,2,2])
                    (.finish 2 840 352800 [1,3,3] [6,4,4,1]))
                  (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                  (.finish 2 168 4704 [3,2,0,5] [4,5,0,3]))
                (.finish 2 7056 84 [4,5,0,5] [3,2,0,3])))
            (.finish 2 1800 60 [6,4,4] [1,3,4]))
          (.choose 9
            (.choose 48
              (.finish 0 1 28 [0,0,1] [1])
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.choose 35
                    (.finish 0 1 1260 [0,0,0,1] [1,1,1])
                    (.finish 1 840 1680 [1,1,2] [1,1,2,1])
                    (.finish 2 2520 100800 [5,2,1,3] [2,5,6,5])))
                (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
                (.choose 7
                  (.choose 14
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 70560 11760 [2,2,1,2] [2,2,1])
                    (.finish 2 12600 2520 [6,1,4,3] [1,6,3,5]))
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.finish 2 168 84 [5,2,0,5] [2,5,0,3])))
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.choose 35
                    (.finish 0 1 1260 [0,0,0,1] [1,1,1])
                    (.finish 1 5040 840 [2,1,1,2] [2,1,1])
                    (.finish 2 5040 2116800 [1,3,3,6] [6,4,4,2]))
                  (.finish 2 168 4704 [3,2,0,5] [4,5,0,3]))
                (.choose 7
                  (.choose 14
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 420 840 [1,2,2] [1,2,2,1])
                    (.finish 2 840 352800 [1,3,3] [6,4,4,1]))
                  (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                  (.finish 2 168 4704 [3,2,0,5] [4,5,0,3]))
                (.finish 2 7056 84 [4,5,0,5] [3,2,0,3])))
            (.finish 1 60 120 [1,2,1] [1,2,2])
            (.finish 2 180 1800 [3,2,6] [4,5,2]))
          (.finish 2 60 1200 [1,3,4] [6,4,4])))
      (.finish 2 6 12 [1,6] [6,2])))
  (.choose 2
    (.choose 3
      (.finish 0 6 2 [1,1] [1])
      (.finish 1 1 2 [0,1] [1,1])
      (.choose 8
        (.finish 0 6 12 [1] [1,1])
        (.finish 1 1 12 [0,1] [2])
        (.finish 2 72 12 [6,2] [2,4])))
    (.finish 1 1 2 [0,1] [1,2])
    (.choose 3
      (.choose 8
        (.finish 0 6 2 [1] [0,1])
        (.finish 1 1 12 [0,1] [2])
        (.finish 2 6 72 [1,5] [6,3]))
      (.finish 1 1 2 [0,1] [1,1])
      (.finish 2 6 12 [1,6] [6,2])))
  (.choose 2
    (.choose 3
      (.finish 0 6 2 [1,1] [1])
      (.choose 8
        (.finish 0 6 12 [1] [1,1])
        (.finish 1 72 12 [2,2] [2])
        (.finish 2 1 12 [0,1] [4,2]))
      (.finish 2 1 2 [0,1] [1,5]))
    (.choose 3
      (.choose 8
        (.finish 0 6 2 [1] [0,1])
        (.finish 1 6 12 [1,1] [2])
        (.finish 2 1 12 [0,1] [4,2]))
      (.finish 1 6 12 [1,2] [2,2])
      (.finish 2 1 2 [0,1] [1,5]))
    (.finish 2 1 2 [0,1] [1,6])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem tree7_ok : check 7 tree7 [] [] [] = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private def tree13 : Certificate :=
  (.choose 1
  (.choose 2
    (.finish 0 1 2 [0,1] [1,1])
    (.choose 3
      (.finish 0 1 2 [0,1] [1])
      (.finish 1 6 12 [1,2] [2,2])
      (.choose 24
        (.finish 0 1 20 [0,1] [1,1])
        (.choose 4
          (.choose 5
            (.finish 0 1 20 [0,0,1] [1,1,1])
            (.finish 1 1800 60 [2,2,2] [1,1,2])
            (.choose 15
              (.finish 0 1 40 [0,0,1] [1,1])
              (.finish 1 7200 120 [2,2,2] [1,1,2])
              (.finish 2 120 120 [9,4] [8,5,1])))
          (.finish 1 60 1200 [1,1,2] [2,2,2])
          (.choose 5
            (.choose 9
              (.finish 0 1 30 [0,0,1] [1,1])
              (.finish 1 30 1800 [1,1] [2,2,1])
              (.finish 2 60 120 [5,8,3] [3,10,8]))
            (.finish 1 1800 60 [2,2,2] [1,1,2])
            (.finish 2 120 120 [4,9,9] [5,8,9])))
        (.choose 4
          (.choose 5
            (.finish 0 1 20 [0,0,1] [1,1,1])
            (.choose 48
              (.finish 0 1 28 [0,0,1] [1])
              (.choose 20
                (.choose 125
                  (.finish 0 1 2100 [0,0,0,1] [1,1,0,1])
                  (.finish 1 88200 420 [2,2] [1,1,0,1])
                  (.choose 120
                    (.finish 0 1 440 [0,0,0,1] [1,0,1,1])
                    (.choose 21
                      (.choose 55
                        (.finish 0 1 3080 [0,0,0,0,1] [1,1,0,1])
                        (.finish 1 170755200 18480 [2,2,2,2] [1,1,1,1,1])
                        (.choose 13
                          (.choose 25
                            (.finish 0 1 18200 [0,0,0,0,0,1] [1,1,0,1,1])
                            (.choose 77
                              (.finish 0 1 1681680 [0,0,0,0,0,1] [1,1,1,1,1,1])
                              (.finish 1 3603600 6659452800 [1,2,1,1,1,2] [2,1,2,2,2,2])
                              (.choose 64
                                (.finish 0 1 14560 [0,0,0,0,0,1] [1,1,0,1,0,1])
                                (.finish 1 31200 2600 [2,1,0,0,2,1] [1,2,0,0,1])
                                (.finish 2 14414400 9609600 [3,10,3,0,10,6] [7,6,7,0,6,2])))
                            (.choose 77
                              (.finish 0 1 1681680 [0,0,0,0,0,1] [1,1,1,1,1,1])
                              (.choose 64
                                (.finish 0 1 14560 [0,0,0,0,0,1] [1,1,0,1,0,1])
                                (.finish 1 443963520 1921920 [1,2,2,2] [2,1,1,1,0,1])
                                (.finish 2 249600 1300 [12,1,0,0,6,7] [2,11,0,0,1]))
                              (.finish 2 7207200 72072000 [9,4,4,0,7,10] [8,5,5,0,12,7])))
                          (.choose 65
                            (.choose 77
                              (.finish 0 1 60060 [0,0,0,0,0,1] [1,1,0,1])
                              (.finish 1 360360 7927920 [1,2,1,0,2,2] [2,1,2,0,1,2])
                              (.choose 64
                                (.finish 0 1 4804800 [0,0,0,0,0,1] [1,1,1,1,1])
                                (.finish 1 87360 611520 [2,1,0,1,1,1] [1,2,0,2,2])
                                (.finish 2 14414400 9609600 [3,10,3,0,10,6] [7,6,7,0,6,2])))
                            (.finish 1 10090080 79279200 [1,2,1,2,1,1] [2,1,2,1,2])
                            (.choose 77
                              (.choose 39
                                (.finish 0 1 240240 [0,0,0,0,0,1] [1,1,1,0,1,1])
                                (.finish 1 917280 21840 [1,2,0,2,2,1] [2,1,0,1,1])
                                (.finish 2 270270000 2162160000 [3,10,3,10,3,3] [7,6,7,6,7,8]))
                              (.finish 1 360360 7927920 [1,2,1,0,2,2] [2,1,2,0,1,2])
                              (.finish 2 900900 1801800 [8,5,0,5,3] [10,3,0,3,7,1])))
                          (.choose 12
                            (.choose 25
                              (.finish 0 1 260 [0,0,0,0,0,1] [1,1,0,0,0,1])
                              (.choose 77
                                (.finish 0 1 12012 [0,0,0,0,0,1] [1,1,1])
                                (.finish 1 3603600 6659452800 [1,2,1,1,1,2] [2,1,2,2,2,2])
                                (.finish 2 378378000 252252000 [10,3,3,10,3,6] [6,7,7,6,7,2]))
                              (.finish 2 10920 20475000 [1,12,0,1,4,7] [11,2,0,11,5]))
                            (.choose 65
                              (.choose 77
                                (.finish 0 1 60060 [0,0,0,0,0,1] [1,1,0,1])
                                (.finish 1 4324320 1331890560 [1,2,1,1,2,2] [2,1,2,2,1,2])
                                (.finish 2 378378000 252252000 [10,3,3,10,3,6] [6,7,7,6,7,2]))
                              (.finish 1 51480 5662800 [1,2,1,0,1,1] [2,1,2,0,2])
                              (.finish 2 135135000 1009008000 [12,1,1,11,3,2] [2,11,11,4,7,10]))
                            (.finish 2 10920 4914000 [1,12,0,1,5,5] [11,2,0,11,3,4]))))
                      (.finish 1 51226560 55440 [2,2,2,1,2] [1,1,1,2,2])
                      (.choose 44
                        (.choose 55
                          (.finish 0 1 184800 [0,0,0,0,1] [1,1,1,1,1])
                          (.finish 1 170755200 18480 [2,2,2,2] [1,1,1,1,1])
                          (.finish 2 554400 9240 [4,9,0,11,6] [5,8,0,4,2]))
                        (.finish 1 1306800 660 [2,2,0,2,1] [1,1,0,1])
                        (.finish 2 1663200 124740000 [2,11,2,9,11] [9,4,9,8,5])))
                    (.choose 10
                      (.choose 11
                        (.finish 0 1 440 [0,0,0,0,1] [1,1,0,1,1])
                        (.choose 55
                          (.finish 0 1 30800 [0,0,0,0,1] [1,1,1,1])
                          (.finish 1 1552320 110880 [2,1,2,1,2] [1,2,1,2,2])
                          (.finish 2 914760000 1386000 [4,11,9,5,5] [5,4,8,3,4]))
                        (.finish 2 79200 174240 [9,2,0,12,3] [8,9,0,2,8]))
                      (.choose 44
                        (.choose 55
                          (.finish 0 1 184800 [0,0,0,0,1] [1,1,1,1,1])
                          (.finish 1 258720 3080 [2,1,2,0,1] [1,2,1])
                          (.finish 2 914760000 1386000 [4,11,9,5,5] [5,4,8,3,4]))
                        (.finish 1 1980 660 [2,1,0,0,2] [1,2,0,0,2])
                        (.finish 2 871200 3960 [2,12,0,6,4] [9,2,0,1,6]))
                      (.finish 2 8712000 1320 [4,11,0,12,3] [5,4,0,2,8]))))
                (.finish 1 2520 70560 [1,1,2,2] [2,2,1,2])
                (.choose 27
                  (.choose 63
                    (.finish 0 1 1008 [0,0,0,1] [1,1])
                    (.finish 1 168 56448 [1,1] [2,2,0,1])
                    (.finish 2 50400 1209600 [3,10,8,2] [7,6,10,10]))
                  (.finish 1 21168 84 [2,2,0,1] [1,1])
                  (.finish 2 907200 15120 [9,4,11,10] [8,5,4,7])))
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.choose 63
                    (.finish 0 1 336 [0,0,0,1] [1,1,0,1])
                    (.finish 1 336 672 [1,2,0,1] [2,1])
                    (.finish 2 168 4032 [1,6,0,5] [11,1,0,4]))
                  (.finish 2 336 9408 [7,3,0,10] [12,7,0,7]))
                (.choose 20
                  (.choose 63
                    (.finish 0 1 3360 [0,0,0,1] [1,1,1])
                    (.finish 1 504 2016 [1,2,0,2] [2,1,0,2])
                    (.finish 2 168 4032 [1,6,0,5] [11,1,0,4]))
                  (.finish 1 1260 420 [1,2,2,1] [2,1,1])
                  (.finish 2 705600 705600 [8,9,9] [10,8,8,1]))
                (.finish 2 14112 168 [6,10,0,10] [1,6,0,7])))
            (.finish 2 3600 3600 [8,9,9] [10,8,9]))
          (.choose 5
            (.choose 80
              (.finish 0 1 360 [0,0,1] [1,1,1])
              (.finish 1 360 2160 [1,2,2] [2,1,2])
              (.finish 2 2160 777600 [7,3,8] [12,7,11]))
            (.finish 1 60 60 [1,2,2] [2,1,2])
            (.finish 2 3600 3600 [8,9,9] [10,8,9]))
          (.finish 2 120 120 [5,4,9] [3,5,9]))))
    (.choose 3
      (.finish 0 1 2 [0,1] [1])
      (.choose 24
        (.finish 0 1 20 [0,1] [1,1])
        (.choose 9
          (.choose 48
            (.finish 0 1 28 [0,0,1] [1])
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,0,1] [1,1])
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.choose 63
                  (.finish 0 1 336 [0,0,0,1] [1,1,0,1])
                  (.finish 1 168 336 [1,1] [1,1,0,1])
                  (.finish 2 336 4032 [1,12,11] [12,1,3])))
              (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
              (.choose 7
                (.choose 27
                  (.finish 0 1 168 [0,0,0,1] [1,1,0,1])
                  (.finish 1 504 84 [1,1,0,2] [1,1])
                  (.finish 2 756 252 [12,1,2] [1,12,12]))
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.finish 2 168 84 [9,4,9] [4,9,5])))
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,0,1] [1,1])
                (.choose 63
                  (.finish 0 1 336 [0,0,0,1] [1,1,0,1])
                  (.finish 1 4032 672 [2,1,0,2] [2,1])
                  (.finish 2 168 338688 [3,5,2] [10,8,12]))
                (.finish 2 168 4704 [5,4,9] [8,9,5]))
              (.choose 7
                (.choose 14
                  (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                  (.finish 1 2520 420 [1,2,1,2] [1,2,1])
                  (.choose 20
                    (.finish 0 1 840 [0,0,0,1] [1,1,1])
                    (.finish 1 25200 50400 [2,1,2,1] [2,1,2,2])
                    (.finish 2 210 420 [1,12] [12,1,0,1])))
                (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                (.finish 2 168 4704 [5,4,9] [8,9,5]))
              (.finish 2 7056 84 [8,9,9] [5,4,5])))
          (.finish 1 30 60 [1,1] [1,1,1])
          (.choose 48
            (.finish 0 1 28 [0,1] [1])
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,1] [1,1])
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.choose 63
                  (.finish 0 1 336 [0,0,1] [1,1,1])
                  (.finish 1 168 336 [1,1] [1,1,0,1])
                  (.finish 2 336 4032 [1,12,0,11] [12,1,0,3])))
              (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
              (.choose 7
                (.choose 27
                  (.finish 0 1 168 [0,0,1] [1,1,1])
                  (.finish 1 504 84 [1,1,0,2] [1,1])
                  (.finish 2 756 252 [12,1,0,2] [1,12,0,12]))
                (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                (.finish 2 168 84 [9,4,0,9] [4,9,0,5])))
            (.choose 6
              (.choose 7
                (.finish 0 1 28 [0,0,1] [1,1])
                (.choose 63
                  (.finish 0 1 336 [0,0,1] [1,1,1])
                  (.finish 1 4032 672 [2,1,0,2] [2,1])
                  (.finish 2 168 338688 [3,5,0,2] [10,8,0,12]))
                (.finish 2 168 4704 [5,4,0,9] [8,9,0,5]))
              (.choose 7
                (.choose 14
                  (.choose 125
                    (.finish 0 1 1050 [0,0,0,1] [1,1])
                    (.finish 1 1260 210 [1,2,0,2] [1,2])
                    (.finish 2 211680 94500 [2,12,7,9] [11,1,6,5]))
                  (.finish 1 2520 420 [1,2,1,2] [1,2,1])
                  (.finish 2 1260 211680 [11,1,2,10] [2,12,11,4]))
                (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                (.finish 2 168 4704 [5,4,0,9] [8,9,0,5]))
              (.finish 2 7056 84 [8,9,0,9] [5,4,0,5]))))
        (.choose 4
          (.choose 5
            (.finish 0 1 20 [0,0,1] [1,1,1])
            (.choose 48
              (.finish 0 1 28 [0,0,1] [1])
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.choose 35
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 2520 5040 [1,1,2,1] [1,1,2,2])
                    (.finish 2 1680 151200 [3,10,5,2] [10,3,8,12])))
                (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
                (.choose 7
                  (.choose 14
                    (.finish 0 1 280 [0,0,0,1] [1,1,1])
                    (.finish 1 35280 70560 [2,2,1,1] [2,2,1,2])
                    (.finish 2 12600 2520 [12,1,7,6] [1,12,6,8]))
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.finish 2 168 84 [9,4,0,9] [4,9,0,5])))
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.choose 35
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 2520 5040 [2,1,1,1] [2,1,1,2])
                    (.finish 2 2116800 5040 [10,8,8,3] [3,5,5,11]))
                  (.finish 2 168 4704 [5,4,0,9] [8,9,0,5]))
                (.choose 7
                  (.choose 14
                    (.finish 0 1 280 [0,0,0,1] [1,1,1])
                    (.finish 1 1260 2520 [1,2,2,1] [1,2,2,2])
                    (.finish 2 352800 840 [10,8,8] [3,5,5,1]))
                  (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                  (.finish 2 168 4704 [5,4,0,9] [8,9,0,5]))
                (.finish 2 7056 84 [8,9,0,9] [5,4,0,5])))
            (.finish 2 1800 60 [12,7,7] [1,6,7]))
          (.choose 9
            (.choose 48
              (.finish 0 1 28 [0,0,1] [1])
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.choose 35
                    (.finish 0 1 1260 [0,0,0,1] [1,1,1])
                    (.finish 1 840 1680 [1,1,2] [1,1,2,1])
                    (.finish 2 1680 151200 [3,10,5,2] [10,3,8,12])))
                (.finish 1 84 168 [1,1,0,1] [1,1,0,2])
                (.choose 7
                  (.choose 14
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 70560 11760 [2,2,1,2] [2,2,1])
                    (.finish 2 12600 2520 [12,1,7,6] [1,12,6,8]))
                  (.finish 1 4704 9408 [2,2,0,1] [2,2,0,2])
                  (.finish 2 168 84 [9,4,0,9] [4,9,0,5])))
              (.choose 6
                (.choose 7
                  (.finish 0 1 28 [0,0,0,1] [1,1])
                  (.choose 35
                    (.finish 0 1 1260 [0,0,0,1] [1,1,1])
                    (.finish 1 5040 840 [2,1,1,2] [2,1,1])
                    (.finish 2 2116800 5040 [10,8,8,3] [3,5,5,11]))
                  (.finish 2 168 4704 [5,4,0,9] [8,9,0,5]))
                (.choose 7
                  (.choose 14
                    (.finish 0 1 840 [0,0,0,1] [1,1,1,1])
                    (.finish 1 420 840 [1,2,2] [1,2,2,1])
                    (.finish 2 352800 840 [10,8,8] [3,5,5,1]))
                  (.finish 1 84 168 [1,2,0,1] [1,2,0,2])
                  (.finish 2 168 4704 [5,4,0,9] [8,9,0,5]))
                (.finish 2 7056 84 [8,9,0,9] [5,4,0,5])))
            (.finish 1 60 120 [1,2,1] [1,2,2])
            (.finish 2 1800 180 [6,10,4] [7,3,10]))
          (.finish 2 60 1200 [1,6,7] [12,7,7])))
      (.finish 2 6 12 [1,12] [12,2])))
  (.choose 2
    (.choose 3
      (.finish 0 6 2 [1,1] [1])
      (.finish 1 1 2 [0,1] [1,1])
      (.choose 8
        (.finish 0 6 12 [1] [1,1])
        (.finish 1 1 12 [0,1] [2])
        (.finish 2 72 12 [12,2] [2,10])))
    (.finish 1 1 2 [0,1] [1,2])
    (.choose 3
      (.choose 8
        (.finish 0 6 2 [1] [0,1])
        (.finish 1 1 12 [0,1] [2])
        (.finish 2 6 72 [1,11] [12,3]))
      (.finish 1 1 2 [0,1] [1,1])
      (.finish 2 6 12 [1,12] [12,2])))
  (.choose 2
    (.choose 3
      (.finish 0 6 2 [1,1] [1])
      (.choose 8
        (.finish 0 6 12 [1] [1,1])
        (.finish 1 72 12 [2,2] [2])
        (.finish 2 1 12 [0,1] [7,5]))
      (.finish 2 1 2 [0,1] [1,11]))
    (.choose 3
      (.choose 8
        (.finish 0 6 2 [1] [0,1])
        (.finish 1 6 12 [1,1] [2])
        (.finish 2 1 12 [0,1] [7,5]))
      (.finish 1 6 12 [1,2] [2,2])
      (.finish 2 1 2 [0,1] [1,11]))
    (.finish 2 1 2 [0,1] [1,12])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem tree13_ok : check 13 tree13 [] [] [] = true := by
  decide +kernel

/-- The search bound only depends on the three indices. -/
private theorem find_pronic {p s : ℕ} [Fact p.Prime] (hp : 15750 < p)
    (hs : s.Prime) (special : s=5 ∨ s=7 ∨ s=13)
    (d3 : 3 ∣ p-1) (ds : s ∣ p-1)
    (good : ∀ r : ℕ, r.Prime → r ∣ p-1 → ¬ (test p r 2 ∧ test p r 3))
    (support : ∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=3 ∨ r=s) :
    ∃ k : ℕ, 0 < k ∧ k*(k+1) ≤ 15750 ∧
      ∀ r : ℕ, r.Prime → r ∣ p-1 → ¬ test p r (k*(k+1)) := by
  have odd := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at odd
  have d2 : 2 ∣ p-1 := by omega
  have proper : ∀ r : ℕ, r=2 ∨ r=3 ∨ r=s → ¬ (test p r 2 ∧ test p r 3) := by
    rintro r (rfl|rfl|rfl)
    · exact good 2 (by decide) d2
    · exact good 3 (by decide) d3
    · exact good r hs ds
  obtain ⟨t,ok⟩ : ∃ t : Certificate, check s t [] [] [] = true := by
    rcases special with rfl|rfl|rfl
    · exact ⟨tree5,tree5_ok⟩
    · exact ⟨tree7,tree7_ok⟩
    · exact ⟨tree13,tree13_ok⟩
  by_contra! miss
  refine sound d2 d3 ds proper ?_ t [] [] [] (by simp) (by simp) (by simp) ok
  intro k hk le
  obtain ⟨r,hr,hd,h⟩ := miss k hk le
  rcases support r hr hd with rfl|rfl|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end PronicCover

open PronicCover

theorem OMA.solution :
    OMA.R_oeis_a241492_R1_H2_R1_H2_R1.H3 := by
  intro p q s hp hprime hq hs _ _ _ dq ds _ good support pair
  let _ : Fact p.Prime := ⟨hprime⟩
  rcases pair with ⟨rfl,special⟩ | ⟨rfl,special⟩
  · obtain ⟨k,hk,hb,ok⟩ := find_pronic hp hs special dq ds good support
    exact ⟨k,hk,hb.trans_lt hp,ok⟩
  · have swapped : ∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=3 ∨ r=q := by
      intro r hr hd
      exact (support r hr hd).imp_right Or.symm
    obtain ⟨k,hk,hb,ok⟩ := find_pronic hp hq special ds dq good swapped
    exact ⟨k,hk,hb.trans_lt hp,ok⟩
