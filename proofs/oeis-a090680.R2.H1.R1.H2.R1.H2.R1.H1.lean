import OMAReductions.R_oeis_a090680_R2_H1_R1_H2_R1_H2_R1

-- Adapted from the sibling proof for 1300..2600 (credit: @AIandLabor).

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a090680_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 _
  have hA : 51 ≤ OMA.S_oeis_a090680.A033677 n := by
    unfold OMA.S_oeis_a090680.A033677
    apply le_csInf
    · exact ⟨n, dvd_refl n, Nat.le_mul_self n⟩
    · rintro b ⟨-, hb⟩
      by_contra h
      have : b * b ≤ 50 * 50 := Nat.mul_le_mul (by omega) (by omega)
      omega
  suffices h : ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n + 51 by
    obtain ⟨p, hp, h3, h4⟩ := h
    exact ⟨p, hp, h3, by omega⟩
  rcases Nat.lt_or_ge n 2609 with h | h
  · exact ⟨2609, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2617 with h | h
  · exact ⟨2617, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2621 with h | h
  · exact ⟨2621, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2633 with h | h
  · exact ⟨2633, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2647 with h | h
  · exact ⟨2647, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2657 with h | h
  · exact ⟨2657, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2659 with h | h
  · exact ⟨2659, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2663 with h | h
  · exact ⟨2663, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2671 with h | h
  · exact ⟨2671, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2677 with h | h
  · exact ⟨2677, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2683 with h | h
  · exact ⟨2683, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2687 with h | h
  · exact ⟨2687, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2689 with h | h
  · exact ⟨2689, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2693 with h | h
  · exact ⟨2693, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2699 with h | h
  · exact ⟨2699, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2707 with h | h
  · exact ⟨2707, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2711 with h | h
  · exact ⟨2711, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2713 with h | h
  · exact ⟨2713, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2719 with h | h
  · exact ⟨2719, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2729 with h | h
  · exact ⟨2729, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2731 with h | h
  · exact ⟨2731, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2741 with h | h
  · exact ⟨2741, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2749 with h | h
  · exact ⟨2749, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2753 with h | h
  · exact ⟨2753, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2767 with h | h
  · exact ⟨2767, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2777 with h | h
  · exact ⟨2777, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2789 with h | h
  · exact ⟨2789, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2791 with h | h
  · exact ⟨2791, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2797 with h | h
  · exact ⟨2797, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2801 with h | h
  · exact ⟨2801, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2803 with h | h
  · exact ⟨2803, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2819 with h | h
  · exact ⟨2819, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2833 with h | h
  · exact ⟨2833, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2837 with h | h
  · exact ⟨2837, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2843 with h | h
  · exact ⟨2843, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2851 with h | h
  · exact ⟨2851, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2857 with h | h
  · exact ⟨2857, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2861 with h | h
  · exact ⟨2861, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2879 with h | h
  · exact ⟨2879, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2887 with h | h
  · exact ⟨2887, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2897 with h | h
  · exact ⟨2897, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2903 with h | h
  · exact ⟨2903, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2909 with h | h
  · exact ⟨2909, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2917 with h | h
  · exact ⟨2917, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2927 with h | h
  · exact ⟨2927, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2939 with h | h
  · exact ⟨2939, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2953 with h | h
  · exact ⟨2953, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2957 with h | h
  · exact ⟨2957, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2963 with h | h
  · exact ⟨2963, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2969 with h | h
  · exact ⟨2969, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2971 with h | h
  · exact ⟨2971, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 2999 with h | h
  · exact ⟨2999, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3001 with h | h
  · exact ⟨3001, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3011 with h | h
  · exact ⟨3011, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3019 with h | h
  · exact ⟨3019, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3023 with h | h
  · exact ⟨3023, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3037 with h | h
  · exact ⟨3037, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3041 with h | h
  · exact ⟨3041, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3049 with h | h
  · exact ⟨3049, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3061 with h | h
  · exact ⟨3061, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3067 with h | h
  · exact ⟨3067, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3079 with h | h
  · exact ⟨3079, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3083 with h | h
  · exact ⟨3083, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3089 with h | h
  · exact ⟨3089, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3109 with h | h
  · exact ⟨3109, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3119 with h | h
  · exact ⟨3119, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3121 with h | h
  · exact ⟨3121, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3137 with h | h
  · exact ⟨3137, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3163 with h | h
  · exact ⟨3163, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3167 with h | h
  · exact ⟨3167, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3169 with h | h
  · exact ⟨3169, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3181 with h | h
  · exact ⟨3181, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3187 with h | h
  · exact ⟨3187, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3191 with h | h
  · exact ⟨3191, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3203 with h | h
  · exact ⟨3203, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3209 with h | h
  · exact ⟨3209, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3217 with h | h
  · exact ⟨3217, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3221 with h | h
  · exact ⟨3221, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3229 with h | h
  · exact ⟨3229, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3251 with h | h
  · exact ⟨3251, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3253 with h | h
  · exact ⟨3253, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3257 with h | h
  · exact ⟨3257, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3259 with h | h
  · exact ⟨3259, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3271 with h | h
  · exact ⟨3271, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3299 with h | h
  · exact ⟨3299, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3301 with h | h
  · exact ⟨3301, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3307 with h | h
  · exact ⟨3307, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3313 with h | h
  · exact ⟨3313, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3319 with h | h
  · exact ⟨3319, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3323 with h | h
  · exact ⟨3323, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3329 with h | h
  · exact ⟨3329, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3331 with h | h
  · exact ⟨3331, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3343 with h | h
  · exact ⟨3343, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3347 with h | h
  · exact ⟨3347, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3359 with h | h
  · exact ⟨3359, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3361 with h | h
  · exact ⟨3361, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3371 with h | h
  · exact ⟨3371, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3373 with h | h
  · exact ⟨3373, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3389 with h | h
  · exact ⟨3389, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3391 with h | h
  · exact ⟨3391, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3407 with h | h
  · exact ⟨3407, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3413 with h | h
  · exact ⟨3413, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3433 with h | h
  · exact ⟨3433, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3449 with h | h
  · exact ⟨3449, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3457 with h | h
  · exact ⟨3457, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3461 with h | h
  · exact ⟨3461, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3463 with h | h
  · exact ⟨3463, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3467 with h | h
  · exact ⟨3467, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3469 with h | h
  · exact ⟨3469, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3491 with h | h
  · exact ⟨3491, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3499 with h | h
  · exact ⟨3499, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3511 with h | h
  · exact ⟨3511, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3517 with h | h
  · exact ⟨3517, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3527 with h | h
  · exact ⟨3527, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3529 with h | h
  · exact ⟨3529, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3533 with h | h
  · exact ⟨3533, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3539 with h | h
  · exact ⟨3539, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3541 with h | h
  · exact ⟨3541, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3547 with h | h
  · exact ⟨3547, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3557 with h | h
  · exact ⟨3557, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3559 with h | h
  · exact ⟨3559, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3571 with h | h
  · exact ⟨3571, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3581 with h | h
  · exact ⟨3581, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3583 with h | h
  · exact ⟨3583, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3593 with h | h
  · exact ⟨3593, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3607 with h | h
  · exact ⟨3607, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3613 with h | h
  · exact ⟨3613, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3617 with h | h
  · exact ⟨3617, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3623 with h | h
  · exact ⟨3623, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3631 with h | h
  · exact ⟨3631, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3637 with h | h
  · exact ⟨3637, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3643 with h | h
  · exact ⟨3643, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3659 with h | h
  · exact ⟨3659, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3671 with h | h
  · exact ⟨3671, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3673 with h | h
  · exact ⟨3673, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3677 with h | h
  · exact ⟨3677, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3691 with h | h
  · exact ⟨3691, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3697 with h | h
  · exact ⟨3697, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3701 with h | h
  · exact ⟨3701, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3709 with h | h
  · exact ⟨3709, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3719 with h | h
  · exact ⟨3719, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3727 with h | h
  · exact ⟨3727, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3733 with h | h
  · exact ⟨3733, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3739 with h | h
  · exact ⟨3739, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3761 with h | h
  · exact ⟨3761, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3767 with h | h
  · exact ⟨3767, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3769 with h | h
  · exact ⟨3769, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3779 with h | h
  · exact ⟨3779, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3793 with h | h
  · exact ⟨3793, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3797 with h | h
  · exact ⟨3797, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3803 with h | h
  · exact ⟨3803, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3821 with h | h
  · exact ⟨3821, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3823 with h | h
  · exact ⟨3823, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3833 with h | h
  · exact ⟨3833, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3847 with h | h
  · exact ⟨3847, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3851 with h | h
  · exact ⟨3851, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3853 with h | h
  · exact ⟨3853, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3863 with h | h
  · exact ⟨3863, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3877 with h | h
  · exact ⟨3877, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3881 with h | h
  · exact ⟨3881, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3889 with h | h
  · exact ⟨3889, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3907 with h | h
  · exact ⟨3907, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3911 with h | h
  · exact ⟨3911, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3917 with h | h
  · exact ⟨3917, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3919 with h | h
  · exact ⟨3919, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3923 with h | h
  · exact ⟨3923, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3929 with h | h
  · exact ⟨3929, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3931 with h | h
  · exact ⟨3931, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3943 with h | h
  · exact ⟨3943, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3947 with h | h
  · exact ⟨3947, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3967 with h | h
  · exact ⟨3967, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 3989 with h | h
  · exact ⟨3989, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4001 with h | h
  · exact ⟨4001, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4003 with h | h
  · exact ⟨4003, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4007 with h | h
  · exact ⟨4007, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4013 with h | h
  · exact ⟨4013, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4019 with h | h
  · exact ⟨4019, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4021 with h | h
  · exact ⟨4021, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4027 with h | h
  · exact ⟨4027, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4049 with h | h
  · exact ⟨4049, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4051 with h | h
  · exact ⟨4051, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4057 with h | h
  · exact ⟨4057, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4073 with h | h
  · exact ⟨4073, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4079 with h | h
  · exact ⟨4079, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4091 with h | h
  · exact ⟨4091, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4093 with h | h
  · exact ⟨4093, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4099 with h | h
  · exact ⟨4099, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4111 with h | h
  · exact ⟨4111, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4127 with h | h
  · exact ⟨4127, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4129 with h | h
  · exact ⟨4129, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4133 with h | h
  · exact ⟨4133, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4139 with h | h
  · exact ⟨4139, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4153 with h | h
  · exact ⟨4153, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4157 with h | h
  · exact ⟨4157, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4159 with h | h
  · exact ⟨4159, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4177 with h | h
  · exact ⟨4177, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4201 with h | h
  · exact ⟨4201, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4211 with h | h
  · exact ⟨4211, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4217 with h | h
  · exact ⟨4217, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4219 with h | h
  · exact ⟨4219, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4229 with h | h
  · exact ⟨4229, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4231 with h | h
  · exact ⟨4231, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4241 with h | h
  · exact ⟨4241, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4243 with h | h
  · exact ⟨4243, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4253 with h | h
  · exact ⟨4253, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4259 with h | h
  · exact ⟨4259, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4261 with h | h
  · exact ⟨4261, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4271 with h | h
  · exact ⟨4271, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4273 with h | h
  · exact ⟨4273, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4283 with h | h
  · exact ⟨4283, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4289 with h | h
  · exact ⟨4289, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4297 with h | h
  · exact ⟨4297, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4327 with h | h
  · exact ⟨4327, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4337 with h | h
  · exact ⟨4337, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4339 with h | h
  · exact ⟨4339, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4349 with h | h
  · exact ⟨4349, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4357 with h | h
  · exact ⟨4357, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4363 with h | h
  · exact ⟨4363, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4373 with h | h
  · exact ⟨4373, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4391 with h | h
  · exact ⟨4391, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4397 with h | h
  · exact ⟨4397, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4409 with h | h
  · exact ⟨4409, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4421 with h | h
  · exact ⟨4421, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4423 with h | h
  · exact ⟨4423, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4441 with h | h
  · exact ⟨4441, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4447 with h | h
  · exact ⟨4447, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4451 with h | h
  · exact ⟨4451, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4457 with h | h
  · exact ⟨4457, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4463 with h | h
  · exact ⟨4463, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4481 with h | h
  · exact ⟨4481, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4483 with h | h
  · exact ⟨4483, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4493 with h | h
  · exact ⟨4493, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4507 with h | h
  · exact ⟨4507, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4513 with h | h
  · exact ⟨4513, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4517 with h | h
  · exact ⟨4517, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4519 with h | h
  · exact ⟨4519, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4523 with h | h
  · exact ⟨4523, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4547 with h | h
  · exact ⟨4547, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4549 with h | h
  · exact ⟨4549, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4561 with h | h
  · exact ⟨4561, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4567 with h | h
  · exact ⟨4567, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4583 with h | h
  · exact ⟨4583, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4591 with h | h
  · exact ⟨4591, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4597 with h | h
  · exact ⟨4597, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4603 with h | h
  · exact ⟨4603, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4621 with h | h
  · exact ⟨4621, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4637 with h | h
  · exact ⟨4637, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4639 with h | h
  · exact ⟨4639, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4643 with h | h
  · exact ⟨4643, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4649 with h | h
  · exact ⟨4649, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4651 with h | h
  · exact ⟨4651, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4657 with h | h
  · exact ⟨4657, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4663 with h | h
  · exact ⟨4663, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4673 with h | h
  · exact ⟨4673, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4679 with h | h
  · exact ⟨4679, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4691 with h | h
  · exact ⟨4691, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4703 with h | h
  · exact ⟨4703, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4721 with h | h
  · exact ⟨4721, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4723 with h | h
  · exact ⟨4723, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4729 with h | h
  · exact ⟨4729, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4733 with h | h
  · exact ⟨4733, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4751 with h | h
  · exact ⟨4751, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4759 with h | h
  · exact ⟨4759, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4783 with h | h
  · exact ⟨4783, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4787 with h | h
  · exact ⟨4787, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4789 with h | h
  · exact ⟨4789, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4793 with h | h
  · exact ⟨4793, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4799 with h | h
  · exact ⟨4799, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4801 with h | h
  · exact ⟨4801, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4813 with h | h
  · exact ⟨4813, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4817 with h | h
  · exact ⟨4817, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4831 with h | h
  · exact ⟨4831, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4861 with h | h
  · exact ⟨4861, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4871 with h | h
  · exact ⟨4871, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4877 with h | h
  · exact ⟨4877, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4889 with h | h
  · exact ⟨4889, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4903 with h | h
  · exact ⟨4903, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4909 with h | h
  · exact ⟨4909, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4919 with h | h
  · exact ⟨4919, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4931 with h | h
  · exact ⟨4931, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4933 with h | h
  · exact ⟨4933, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4937 with h | h
  · exact ⟨4937, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4943 with h | h
  · exact ⟨4943, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4951 with h | h
  · exact ⟨4951, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4957 with h | h
  · exact ⟨4957, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4967 with h | h
  · exact ⟨4967, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4969 with h | h
  · exact ⟨4969, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4973 with h | h
  · exact ⟨4973, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4987 with h | h
  · exact ⟨4987, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4993 with h | h
  · exact ⟨4993, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 4999 with h | h
  · exact ⟨4999, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5003 with h | h
  · exact ⟨5003, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5009 with h | h
  · exact ⟨5009, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5011 with h | h
  · exact ⟨5011, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5021 with h | h
  · exact ⟨5021, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5023 with h | h
  · exact ⟨5023, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5039 with h | h
  · exact ⟨5039, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5051 with h | h
  · exact ⟨5051, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5059 with h | h
  · exact ⟨5059, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5077 with h | h
  · exact ⟨5077, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5081 with h | h
  · exact ⟨5081, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5087 with h | h
  · exact ⟨5087, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5099 with h | h
  · exact ⟨5099, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5101 with h | h
  · exact ⟨5101, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5107 with h | h
  · exact ⟨5107, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5113 with h | h
  · exact ⟨5113, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5119 with h | h
  · exact ⟨5119, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5147 with h | h
  · exact ⟨5147, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5153 with h | h
  · exact ⟨5153, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5167 with h | h
  · exact ⟨5167, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5171 with h | h
  · exact ⟨5171, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5179 with h | h
  · exact ⟨5179, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5189 with h | h
  · exact ⟨5189, by norm_num, by omega, by omega⟩
  rcases Nat.lt_or_ge n 5197 with h | h
  · exact ⟨5197, by norm_num, by omega, by omega⟩
  exact ⟨5209, by norm_num, by omega, by omega⟩
