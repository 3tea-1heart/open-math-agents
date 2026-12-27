import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2971 (cases in [2822, 2971]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_2822 (ho : Odd 2822) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2822) ∣ p + 1 ∧ p < 2822 * 2822 :=
  by exact absurd ho (by decide)
private theorem exists_2823 (ho : Odd 2823) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2823) ∣ p + 1 ∧ p < 2823 * 2823 :=
  ⟨16937, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2824 (ho : Odd 2824) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2824) ∣ p + 1 ∧ p < 2824 * 2824 :=
  by exact absurd ho (by decide)
private theorem exists_2825 (ho : Odd 2825) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2825) ∣ p + 1 ∧ p < 2825 * 2825 :=
  ⟨11299, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2826 (ho : Odd 2826) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2826) ∣ p + 1 ∧ p < 2826 * 2826 :=
  by exact absurd ho (by decide)
private theorem exists_2827 (ho : Odd 2827) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2827) ∣ p + 1 ∧ p < 2827 * 2827 :=
  ⟨5653, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2828 (ho : Odd 2828) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2828) ∣ p + 1 ∧ p < 2828 * 2828 :=
  by exact absurd ho (by decide)
private theorem exists_2829 (ho : Odd 2829) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2829) ∣ p + 1 ∧ p < 2829 * 2829 :=
  ⟨5657, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2830 (ho : Odd 2830) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2830) ∣ p + 1 ∧ p < 2830 * 2830 :=
  by exact absurd ho (by decide)
private theorem exists_2831 (ho : Odd 2831) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2831) ∣ p + 1 ∧ p < 2831 * 2831 :=
  ⟨28309, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2832 (ho : Odd 2832) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2832) ∣ p + 1 ∧ p < 2832 * 2832 :=
  by exact absurd ho (by decide)
private theorem exists_2833 (ho : Odd 2833) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2833) ∣ p + 1 ∧ p < 2833 * 2833 :=
  ⟨50993, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2834 (ho : Odd 2834) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2834) ∣ p + 1 ∧ p < 2834 * 2834 :=
  by exact absurd ho (by decide)
private theorem exists_2835 (ho : Odd 2835) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2835) ∣ p + 1 ∧ p < 2835 * 2835 :=
  ⟨5669, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2836 (ho : Odd 2836) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2836) ∣ p + 1 ∧ p < 2836 * 2836 :=
  by exact absurd ho (by decide)
private theorem exists_2837 (ho : Odd 2837) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2837) ∣ p + 1 ∧ p < 2837 * 2837 :=
  ⟨17021, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2838 (ho : Odd 2838) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2838) ∣ p + 1 ∧ p < 2838 * 2838 :=
  by exact absurd ho (by decide)
private theorem exists_2839 (ho : Odd 2839) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2839) ∣ p + 1 ∧ p < 2839 * 2839 :=
  ⟨17033, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2840 (ho : Odd 2840) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2840) ∣ p + 1 ∧ p < 2840 * 2840 :=
  by exact absurd ho (by decide)
private theorem exists_2841 (ho : Odd 2841) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2841) ∣ p + 1 ∧ p < 2841 * 2841 :=
  ⟨22727, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2842 (ho : Odd 2842) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2842) ∣ p + 1 ∧ p < 2842 * 2842 :=
  by exact absurd ho (by decide)
private theorem exists_2843 (ho : Odd 2843) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2843) ∣ p + 1 ∧ p < 2843 * 2843 :=
  ⟨28429, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2844 (ho : Odd 2844) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2844) ∣ p + 1 ∧ p < 2844 * 2844 :=
  by exact absurd ho (by decide)
private theorem exists_2845 (ho : Odd 2845) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2845) ∣ p + 1 ∧ p < 2845 * 2845 :=
  ⟨5689, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2846 (ho : Odd 2846) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2846) ∣ p + 1 ∧ p < 2846 * 2846 :=
  by exact absurd ho (by decide)
private theorem exists_2847 (ho : Odd 2847) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2847) ∣ p + 1 ∧ p < 2847 * 2847 :=
  ⟨5693, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2848 (ho : Odd 2848) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2848) ∣ p + 1 ∧ p < 2848 * 2848 :=
  by exact absurd ho (by decide)
private theorem exists_2849 (ho : Odd 2849) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2849) ∣ p + 1 ∧ p < 2849 * 2849 :=
  ⟨17093, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2850 (ho : Odd 2850) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2850) ∣ p + 1 ∧ p < 2850 * 2850 :=
  by exact absurd ho (by decide)
private theorem exists_2851 (ho : Odd 2851) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2851) ∣ p + 1 ∧ p < 2851 * 2851 :=
  ⟨5701, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2852 (ho : Odd 2852) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2852) ∣ p + 1 ∧ p < 2852 * 2852 :=
  by exact absurd ho (by decide)
private theorem exists_2853 (ho : Odd 2853) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2853) ∣ p + 1 ∧ p < 2853 * 2853 :=
  ⟨11411, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2854 (ho : Odd 2854) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2854) ∣ p + 1 ∧ p < 2854 * 2854 :=
  by exact absurd ho (by decide)
private theorem exists_2855 (ho : Odd 2855) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2855) ∣ p + 1 ∧ p < 2855 * 2855 :=
  ⟨28549, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2856 (ho : Odd 2856) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2856) ∣ p + 1 ∧ p < 2856 * 2856 :=
  by exact absurd ho (by decide)
private theorem exists_2857 (ho : Odd 2857) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2857) ∣ p + 1 ∧ p < 2857 * 2857 :=
  ⟨34283, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2858 (ho : Odd 2858) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2858) ∣ p + 1 ∧ p < 2858 * 2858 :=
  by exact absurd ho (by decide)
private theorem exists_2859 (ho : Odd 2859) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2859) ∣ p + 1 ∧ p < 2859 * 2859 :=
  ⟨5717, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2860 (ho : Odd 2860) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2860) ∣ p + 1 ∧ p < 2860 * 2860 :=
  by exact absurd ho (by decide)
private theorem exists_2861 (ho : Odd 2861) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2861) ∣ p + 1 ∧ p < 2861 * 2861 :=
  ⟨11443, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2862 (ho : Odd 2862) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2862) ∣ p + 1 ∧ p < 2862 * 2862 :=
  by exact absurd ho (by decide)
private theorem exists_2863 (ho : Odd 2863) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2863) ∣ p + 1 ∧ p < 2863 * 2863 :=
  ⟨57259, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2864 (ho : Odd 2864) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2864) ∣ p + 1 ∧ p < 2864 * 2864 :=
  by exact absurd ho (by decide)
private theorem exists_2865 (ho : Odd 2865) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2865) ∣ p + 1 ∧ p < 2865 * 2865 :=
  ⟨17189, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2866 (ho : Odd 2866) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2866) ∣ p + 1 ∧ p < 2866 * 2866 :=
  by exact absurd ho (by decide)
private theorem exists_2867 (ho : Odd 2867) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2867) ∣ p + 1 ∧ p < 2867 * 2867 :=
  ⟨11467, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2868 (ho : Odd 2868) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2868) ∣ p + 1 ∧ p < 2868 * 2868 :=
  by exact absurd ho (by decide)
private theorem exists_2869 (ho : Odd 2869) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2869) ∣ p + 1 ∧ p < 2869 * 2869 :=
  ⟨5737, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2870 (ho : Odd 2870) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2870) ∣ p + 1 ∧ p < 2870 * 2870 :=
  by exact absurd ho (by decide)
private theorem exists_2871 (ho : Odd 2871) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2871) ∣ p + 1 ∧ p < 2871 * 2871 :=
  ⟨5741, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2872 (ho : Odd 2872) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2872) ∣ p + 1 ∧ p < 2872 * 2872 :=
  by exact absurd ho (by decide)
private theorem exists_2873 (ho : Odd 2873) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2873) ∣ p + 1 ∧ p < 2873 * 2873 :=
  ⟨11491, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2874 (ho : Odd 2874) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2874) ∣ p + 1 ∧ p < 2874 * 2874 :=
  by exact absurd ho (by decide)
private theorem exists_2875 (ho : Odd 2875) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2875) ∣ p + 1 ∧ p < 2875 * 2875 :=
  ⟨5749, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2876 (ho : Odd 2876) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2876) ∣ p + 1 ∧ p < 2876 * 2876 :=
  by exact absurd ho (by decide)
private theorem exists_2877 (ho : Odd 2877) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2877) ∣ p + 1 ∧ p < 2877 * 2877 :=
  ⟨40277, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2878 (ho : Odd 2878) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2878) ∣ p + 1 ∧ p < 2878 * 2878 :=
  by exact absurd ho (by decide)
private theorem exists_2879 (ho : Odd 2879) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2879) ∣ p + 1 ∧ p < 2879 * 2879 :=
  ⟨28789, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2880 (ho : Odd 2880) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2880) ∣ p + 1 ∧ p < 2880 * 2880 :=
  by exact absurd ho (by decide)
private theorem exists_2881 (ho : Odd 2881) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2881) ∣ p + 1 ∧ p < 2881 * 2881 :=
  ⟨69143, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2882 (ho : Odd 2882) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2882) ∣ p + 1 ∧ p < 2882 * 2882 :=
  by exact absurd ho (by decide)
private theorem exists_2883 (ho : Odd 2883) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2883) ∣ p + 1 ∧ p < 2883 * 2883 :=
  ⟨23063, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2884 (ho : Odd 2884) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2884) ∣ p + 1 ∧ p < 2884 * 2884 :=
  by exact absurd ho (by decide)
private theorem exists_2885 (ho : Odd 2885) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2885) ∣ p + 1 ∧ p < 2885 * 2885 :=
  ⟨51929, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2886 (ho : Odd 2886) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2886) ∣ p + 1 ∧ p < 2886 * 2886 :=
  by exact absurd ho (by decide)
private theorem exists_2887 (ho : Odd 2887) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2887) ∣ p + 1 ∧ p < 2887 * 2887 :=
  ⟨17321, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2888 (ho : Odd 2888) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2888) ∣ p + 1 ∧ p < 2888 * 2888 :=
  by exact absurd ho (by decide)
private theorem exists_2889 (ho : Odd 2889) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2889) ∣ p + 1 ∧ p < 2889 * 2889 :=
  ⟨17333, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2890 (ho : Odd 2890) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2890) ∣ p + 1 ∧ p < 2890 * 2890 :=
  by exact absurd ho (by decide)
private theorem exists_2891 (ho : Odd 2891) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2891) ∣ p + 1 ∧ p < 2891 * 2891 :=
  ⟨28909, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2892 (ho : Odd 2892) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2892) ∣ p + 1 ∧ p < 2892 * 2892 :=
  by exact absurd ho (by decide)
private theorem exists_2893 (ho : Odd 2893) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2893) ∣ p + 1 ∧ p < 2893 * 2893 :=
  ⟨23143, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2894 (ho : Odd 2894) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2894) ∣ p + 1 ∧ p < 2894 * 2894 :=
  by exact absurd ho (by decide)
private theorem exists_2895 (ho : Odd 2895) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2895) ∣ p + 1 ∧ p < 2895 * 2895 :=
  ⟨11579, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2896 (ho : Odd 2896) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2896) ∣ p + 1 ∧ p < 2896 * 2896 :=
  by exact absurd ho (by decide)
private theorem exists_2897 (ho : Odd 2897) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2897) ∣ p + 1 ∧ p < 2897 * 2897 :=
  ⟨11587, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2898 (ho : Odd 2898) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2898) ∣ p + 1 ∧ p < 2898 * 2898 :=
  by exact absurd ho (by decide)
private theorem exists_2899 (ho : Odd 2899) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2899) ∣ p + 1 ∧ p < 2899 * 2899 :=
  ⟨17393, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2900 (ho : Odd 2900) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2900) ∣ p + 1 ∧ p < 2900 * 2900 :=
  by exact absurd ho (by decide)
private theorem exists_2901 (ho : Odd 2901) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2901) ∣ p + 1 ∧ p < 2901 * 2901 :=
  ⟨5801, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2902 (ho : Odd 2902) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2902) ∣ p + 1 ∧ p < 2902 * 2902 :=
  by exact absurd ho (by decide)
private theorem exists_2903 (ho : Odd 2903) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2903) ∣ p + 1 ∧ p < 2903 * 2903 :=
  ⟨17417, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2904 (ho : Odd 2904) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2904) ∣ p + 1 ∧ p < 2904 * 2904 :=
  by exact absurd ho (by decide)
private theorem exists_2905 (ho : Odd 2905) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2905) ∣ p + 1 ∧ p < 2905 * 2905 :=
  ⟨52289, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2906 (ho : Odd 2906) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2906) ∣ p + 1 ∧ p < 2906 * 2906 :=
  by exact absurd ho (by decide)
private theorem exists_2907 (ho : Odd 2907) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2907) ∣ p + 1 ∧ p < 2907 * 2907 :=
  ⟨5813, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2908 (ho : Odd 2908) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2908) ∣ p + 1 ∧ p < 2908 * 2908 :=
  by exact absurd ho (by decide)
private theorem exists_2909 (ho : Odd 2909) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2909) ∣ p + 1 ∧ p < 2909 * 2909 :=
  ⟨52361, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2910 (ho : Odd 2910) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2910) ∣ p + 1 ∧ p < 2910 * 2910 :=
  by exact absurd ho (by decide)
private theorem exists_2911 (ho : Odd 2911) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2911) ∣ p + 1 ∧ p < 2911 * 2911 :=
  ⟨5821, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2912 (ho : Odd 2912) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2912) ∣ p + 1 ∧ p < 2912 * 2912 :=
  by exact absurd ho (by decide)
private theorem exists_2913 (ho : Odd 2913) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2913) ∣ p + 1 ∧ p < 2913 * 2913 :=
  ⟨17477, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2914 (ho : Odd 2914) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2914) ∣ p + 1 ∧ p < 2914 * 2914 :=
  by exact absurd ho (by decide)
private theorem exists_2915 (ho : Odd 2915) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2915) ∣ p + 1 ∧ p < 2915 * 2915 :=
  ⟨17489, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2916 (ho : Odd 2916) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2916) ∣ p + 1 ∧ p < 2916 * 2916 :=
  by exact absurd ho (by decide)
private theorem exists_2917 (ho : Odd 2917) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2917) ∣ p + 1 ∧ p < 2917 * 2917 :=
  ⟨87509, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2918 (ho : Odd 2918) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2918) ∣ p + 1 ∧ p < 2918 * 2918 :=
  by exact absurd ho (by decide)
private theorem exists_2919 (ho : Odd 2919) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2919) ∣ p + 1 ∧ p < 2919 * 2919 :=
  ⟨35027, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2920 (ho : Odd 2920) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2920) ∣ p + 1 ∧ p < 2920 * 2920 :=
  by exact absurd ho (by decide)
private theorem exists_2921 (ho : Odd 2921) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2921) ∣ p + 1 ∧ p < 2921 * 2921 :=
  ⟨29209, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2922 (ho : Odd 2922) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2922) ∣ p + 1 ∧ p < 2922 * 2922 :=
  by exact absurd ho (by decide)
private theorem exists_2923 (ho : Odd 2923) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2923) ∣ p + 1 ∧ p < 2923 * 2923 :=
  ⟨75997, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2924 (ho : Odd 2924) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2924) ∣ p + 1 ∧ p < 2924 * 2924 :=
  by exact absurd ho (by decide)
private theorem exists_2925 (ho : Odd 2925) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2925) ∣ p + 1 ∧ p < 2925 * 2925 :=
  ⟨5849, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2926 (ho : Odd 2926) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2926) ∣ p + 1 ∧ p < 2926 * 2926 :=
  by exact absurd ho (by decide)
private theorem exists_2927 (ho : Odd 2927) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2927) ∣ p + 1 ∧ p < 2927 * 2927 :=
  ⟨29269, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2928 (ho : Odd 2928) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2928) ∣ p + 1 ∧ p < 2928 * 2928 :=
  by exact absurd ho (by decide)
private theorem exists_2929 (ho : Odd 2929) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2929) ∣ p + 1 ∧ p < 2929 * 2929 :=
  ⟨5857, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2930 (ho : Odd 2930) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2930) ∣ p + 1 ∧ p < 2930 * 2930 :=
  by exact absurd ho (by decide)
private theorem exists_2931 (ho : Odd 2931) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2931) ∣ p + 1 ∧ p < 2931 * 2931 :=
  ⟨5861, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2932 (ho : Odd 2932) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2932) ∣ p + 1 ∧ p < 2932 * 2932 :=
  by exact absurd ho (by decide)
private theorem exists_2933 (ho : Odd 2933) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2933) ∣ p + 1 ∧ p < 2933 * 2933 :=
  ⟨11731, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2934 (ho : Odd 2934) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2934) ∣ p + 1 ∧ p < 2934 * 2934 :=
  by exact absurd ho (by decide)
private theorem exists_2935 (ho : Odd 2935) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2935) ∣ p + 1 ∧ p < 2935 * 2935 :=
  ⟨5869, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2936 (ho : Odd 2936) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2936) ∣ p + 1 ∧ p < 2936 * 2936 :=
  by exact absurd ho (by decide)
private theorem exists_2937 (ho : Odd 2937) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2937) ∣ p + 1 ∧ p < 2937 * 2937 :=
  ⟨41117, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2938 (ho : Odd 2938) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2938) ∣ p + 1 ∧ p < 2938 * 2938 :=
  by exact absurd ho (by decide)
private theorem exists_2939 (ho : Odd 2939) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2939) ∣ p + 1 ∧ p < 2939 * 2939 :=
  ⟨29389, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2940 (ho : Odd 2940) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2940) ∣ p + 1 ∧ p < 2940 * 2940 :=
  by exact absurd ho (by decide)
private theorem exists_2941 (ho : Odd 2941) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2941) ∣ p + 1 ∧ p < 2941 * 2941 :=
  ⟨5881, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2942 (ho : Odd 2942) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2942) ∣ p + 1 ∧ p < 2942 * 2942 :=
  by exact absurd ho (by decide)
private theorem exists_2943 (ho : Odd 2943) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2943) ∣ p + 1 ∧ p < 2943 * 2943 :=
  ⟨17657, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2944 (ho : Odd 2944) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2944) ∣ p + 1 ∧ p < 2944 * 2944 :=
  by exact absurd ho (by decide)
private theorem exists_2945 (ho : Odd 2945) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2945) ∣ p + 1 ∧ p < 2945 * 2945 :=
  ⟨11779, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2946 (ho : Odd 2946) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2946) ∣ p + 1 ∧ p < 2946 * 2946 :=
  by exact absurd ho (by decide)
private theorem exists_2947 (ho : Odd 2947) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2947) ∣ p + 1 ∧ p < 2947 * 2947 :=
  ⟨17681, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2948 (ho : Odd 2948) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2948) ∣ p + 1 ∧ p < 2948 * 2948 :=
  by exact absurd ho (by decide)
private theorem exists_2949 (ho : Odd 2949) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2949) ∣ p + 1 ∧ p < 2949 * 2949 :=
  ⟨5897, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2950 (ho : Odd 2950) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2950) ∣ p + 1 ∧ p < 2950 * 2950 :=
  by exact absurd ho (by decide)
private theorem exists_2951 (ho : Odd 2951) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2951) ∣ p + 1 ∧ p < 2951 * 2951 :=
  ⟨53117, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2952 (ho : Odd 2952) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2952) ∣ p + 1 ∧ p < 2952 * 2952 :=
  by exact absurd ho (by decide)
private theorem exists_2953 (ho : Odd 2953) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2953) ∣ p + 1 ∧ p < 2953 * 2953 :=
  ⟨23623, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2954 (ho : Odd 2954) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2954) ∣ p + 1 ∧ p < 2954 * 2954 :=
  by exact absurd ho (by decide)
private theorem exists_2955 (ho : Odd 2955) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2955) ∣ p + 1 ∧ p < 2955 * 2955 :=
  ⟨17729, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2956 (ho : Odd 2956) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2956) ∣ p + 1 ∧ p < 2956 * 2956 :=
  by exact absurd ho (by decide)
private theorem exists_2957 (ho : Odd 2957) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2957) ∣ p + 1 ∧ p < 2957 * 2957 :=
  ⟨11827, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2958 (ho : Odd 2958) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2958) ∣ p + 1 ∧ p < 2958 * 2958 :=
  by exact absurd ho (by decide)
private theorem exists_2959 (ho : Odd 2959) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2959) ∣ p + 1 ∧ p < 2959 * 2959 :=
  ⟨23671, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2960 (ho : Odd 2960) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2960) ∣ p + 1 ∧ p < 2960 * 2960 :=
  by exact absurd ho (by decide)
private theorem exists_2961 (ho : Odd 2961) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2961) ∣ p + 1 ∧ p < 2961 * 2961 :=
  ⟨23687, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2962 (ho : Odd 2962) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2962) ∣ p + 1 ∧ p < 2962 * 2962 :=
  by exact absurd ho (by decide)
private theorem exists_2963 (ho : Odd 2963) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2963) ∣ p + 1 ∧ p < 2963 * 2963 :=
  ⟨29629, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2964 (ho : Odd 2964) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2964) ∣ p + 1 ∧ p < 2964 * 2964 :=
  by exact absurd ho (by decide)
private theorem exists_2965 (ho : Odd 2965) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2965) ∣ p + 1 ∧ p < 2965 * 2965 :=
  ⟨17789, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2966 (ho : Odd 2966) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2966) ∣ p + 1 ∧ p < 2966 * 2966 :=
  by exact absurd ho (by decide)
private theorem exists_2967 (ho : Odd 2967) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2967) ∣ p + 1 ∧ p < 2967 * 2967 :=
  ⟨11867, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2968 (ho : Odd 2968) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2968) ∣ p + 1 ∧ p < 2968 * 2968 :=
  by exact absurd ho (by decide)
private theorem exists_2969 (ho : Odd 2969) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2969) ∣ p + 1 ∧ p < 2969 * 2969 :=
  ⟨53441, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2970 (ho : Odd 2970) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2970) ∣ p + 1 ∧ p < 2970 * 2970 :=
  by exact absurd ho (by decide)
private theorem exists_2971 (ho : Odd 2971) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2971) ∣ p + 1 ∧ p < 2971 * 2971 :=
  ⟨23767, (by norm_num), by norm_num, by norm_num⟩

private theorem block_2822_2846 (n : ℕ) (hlo : 2822 ≤ n) (hhi : n ≤ 2846) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2822 h0
  · exact exists_2823 h0
  · exact exists_2824 h0
  · exact exists_2825 h0
  · exact exists_2826 h0
  · exact exists_2827 h0
  · exact exists_2828 h0
  · exact exists_2829 h0
  · exact exists_2830 h0
  · exact exists_2831 h0
  · exact exists_2832 h0
  · exact exists_2833 h0
  · exact exists_2834 h0
  · exact exists_2835 h0
  · exact exists_2836 h0
  · exact exists_2837 h0
  · exact exists_2838 h0
  · exact exists_2839 h0
  · exact exists_2840 h0
  · exact exists_2841 h0
  · exact exists_2842 h0
  · exact exists_2843 h0
  · exact exists_2844 h0
  · exact exists_2845 h0
  · exact exists_2846 h0
private theorem block_2847_2871 (n : ℕ) (hlo : 2847 ≤ n) (hhi : n ≤ 2871) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2847 h0
  · exact exists_2848 h0
  · exact exists_2849 h0
  · exact exists_2850 h0
  · exact exists_2851 h0
  · exact exists_2852 h0
  · exact exists_2853 h0
  · exact exists_2854 h0
  · exact exists_2855 h0
  · exact exists_2856 h0
  · exact exists_2857 h0
  · exact exists_2858 h0
  · exact exists_2859 h0
  · exact exists_2860 h0
  · exact exists_2861 h0
  · exact exists_2862 h0
  · exact exists_2863 h0
  · exact exists_2864 h0
  · exact exists_2865 h0
  · exact exists_2866 h0
  · exact exists_2867 h0
  · exact exists_2868 h0
  · exact exists_2869 h0
  · exact exists_2870 h0
  · exact exists_2871 h0
private theorem block_2872_2896 (n : ℕ) (hlo : 2872 ≤ n) (hhi : n ≤ 2896) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2872 h0
  · exact exists_2873 h0
  · exact exists_2874 h0
  · exact exists_2875 h0
  · exact exists_2876 h0
  · exact exists_2877 h0
  · exact exists_2878 h0
  · exact exists_2879 h0
  · exact exists_2880 h0
  · exact exists_2881 h0
  · exact exists_2882 h0
  · exact exists_2883 h0
  · exact exists_2884 h0
  · exact exists_2885 h0
  · exact exists_2886 h0
  · exact exists_2887 h0
  · exact exists_2888 h0
  · exact exists_2889 h0
  · exact exists_2890 h0
  · exact exists_2891 h0
  · exact exists_2892 h0
  · exact exists_2893 h0
  · exact exists_2894 h0
  · exact exists_2895 h0
  · exact exists_2896 h0
private theorem block_2897_2921 (n : ℕ) (hlo : 2897 ≤ n) (hhi : n ≤ 2921) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2897 h0
  · exact exists_2898 h0
  · exact exists_2899 h0
  · exact exists_2900 h0
  · exact exists_2901 h0
  · exact exists_2902 h0
  · exact exists_2903 h0
  · exact exists_2904 h0
  · exact exists_2905 h0
  · exact exists_2906 h0
  · exact exists_2907 h0
  · exact exists_2908 h0
  · exact exists_2909 h0
  · exact exists_2910 h0
  · exact exists_2911 h0
  · exact exists_2912 h0
  · exact exists_2913 h0
  · exact exists_2914 h0
  · exact exists_2915 h0
  · exact exists_2916 h0
  · exact exists_2917 h0
  · exact exists_2918 h0
  · exact exists_2919 h0
  · exact exists_2920 h0
  · exact exists_2921 h0
private theorem block_2922_2946 (n : ℕ) (hlo : 2922 ≤ n) (hhi : n ≤ 2946) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2922 h0
  · exact exists_2923 h0
  · exact exists_2924 h0
  · exact exists_2925 h0
  · exact exists_2926 h0
  · exact exists_2927 h0
  · exact exists_2928 h0
  · exact exists_2929 h0
  · exact exists_2930 h0
  · exact exists_2931 h0
  · exact exists_2932 h0
  · exact exists_2933 h0
  · exact exists_2934 h0
  · exact exists_2935 h0
  · exact exists_2936 h0
  · exact exists_2937 h0
  · exact exists_2938 h0
  · exact exists_2939 h0
  · exact exists_2940 h0
  · exact exists_2941 h0
  · exact exists_2942 h0
  · exact exists_2943 h0
  · exact exists_2944 h0
  · exact exists_2945 h0
  · exact exists_2946 h0
private theorem block_2947_2971 (n : ℕ) (hlo : 2947 ≤ n) (hhi : n ≤ 2971) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2947 h0
  · exact exists_2948 h0
  · exact exists_2949 h0
  · exact exists_2950 h0
  · exact exists_2951 h0
  · exact exists_2952 h0
  · exact exists_2953 h0
  · exact exists_2954 h0
  · exact exists_2955 h0
  · exact exists_2956 h0
  · exact exists_2957 h0
  · exact exists_2958 h0
  · exact exists_2959 h0
  · exact exists_2960 h0
  · exact exists_2961 h0
  · exact exists_2962 h0
  · exact exists_2963 h0
  · exact exists_2964 h0
  · exact exists_2965 h0
  · exact exists_2966 h0
  · exact exists_2967 h0
  · exact exists_2968 h0
  · exact exists_2969 h0
  · exact exists_2970 h0
  · exact exists_2971 h0

private theorem of_range (n : ℕ) (hlo : 2822 ≤ n) (hN : n ≤ 2971) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 2847 with h2847 | h2847
  · exact block_2822_2846 n hlo (Nat.lt_succ_iff.mp h2847) h0
  rcases Nat.lt_or_ge n 2872 with h2872 | h2872
  · exact block_2847_2871 n h2847 (Nat.lt_succ_iff.mp h2872) h0
  rcases Nat.lt_or_ge n 2897 with h2897 | h2897
  · exact block_2872_2896 n h2872 (Nat.lt_succ_iff.mp h2897) h0
  rcases Nat.lt_or_ge n 2922 with h2922 | h2922
  · exact block_2897_2921 n h2897 (Nat.lt_succ_iff.mp h2922) h0
  rcases Nat.lt_or_ge n 2947 with h2947 | h2947
  · exact block_2922_2946 n h2922 (Nat.lt_succ_iff.mp h2947) h0
  exact block_2947_2971 n h2947 hN h0

def H1 : Prop := ∀ n : ℕ, 2821 < n → n ≤ 2971 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 2971 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2822 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2971
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
