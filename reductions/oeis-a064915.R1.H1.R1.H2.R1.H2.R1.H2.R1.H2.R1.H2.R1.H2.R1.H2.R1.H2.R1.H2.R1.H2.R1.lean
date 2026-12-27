import OMAReductions.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3020 (cases in [2871, 3020]). -/

namespace OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2871 (ho : 2871 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2871 = p + q * 2 ^ 2 :=
  ⟨2851, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2872 (ho : 2872 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2872 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2873 (ho : 2873 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2873 = p + q * 2 ^ 2 :=
  ⟨2861, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2874 (ho : 2874 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2874 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2875 (ho : 2875 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2875 = p + q * 2 ^ 2 :=
  ⟨2711, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2876 (ho : 2876 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2876 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2877 (ho : 2877 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2877 = p + q * 2 ^ 2 :=
  ⟨2857, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2878 (ho : 2878 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2878 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2879 (ho : 2879 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2879 = p + q * 2 ^ 2 :=
  ⟨2851, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2880 (ho : 2880 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2880 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2881 (ho : 2881 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2881 = p + q * 2 ^ 2 :=
  ⟨2861, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2882 (ho : 2882 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2882 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2883 (ho : 2883 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2883 = p + q * 2 ^ 2 :=
  ⟨2791, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2884 (ho : 2884 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2884 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2885 (ho : 2885 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2885 = p + q * 2 ^ 2 :=
  ⟨2857, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2886 (ho : 2886 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2886 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2887 (ho : 2887 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2887 = p + q * 2 ^ 2 :=
  ⟨2879, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2888 (ho : 2888 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2888 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2889 (ho : 2889 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2889 = p + q * 2 ^ 2 :=
  ⟨2861, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2890 (ho : 2890 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2890 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2891 (ho : 2891 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2891 = p + q * 2 ^ 2 :=
  ⟨2879, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2892 (ho : 2892 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2892 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2893 (ho : 2893 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2893 = p + q * 2 ^ 2 :=
  ⟨2801, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2894 (ho : 2894 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2894 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2895 (ho : 2895 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2895 = p + q * 2 ^ 2 :=
  ⟨2887, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2896 (ho : 2896 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2896 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2897 (ho : 2897 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2897 = p + q * 2 ^ 2 :=
  ⟨2749, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2898 (ho : 2898 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2898 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2899 (ho : 2899 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2899 = p + q * 2 ^ 2 :=
  ⟨2887, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2900 (ho : 2900 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2900 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2901 (ho : 2901 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2901 = p + q * 2 ^ 2 :=
  ⟨2857, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2902 (ho : 2902 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2902 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2903 (ho : 2903 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2903 = p + q * 2 ^ 2 :=
  ⟨2851, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2904 (ho : 2904 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2904 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2905 (ho : 2905 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2905 = p + q * 2 ^ 2 :=
  ⟨2897, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2906 (ho : 2906 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2906 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2907 (ho : 2907 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2907 = p + q * 2 ^ 2 :=
  ⟨2887, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2908 (ho : 2908 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2908 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2909 (ho : 2909 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2909 = p + q * 2 ^ 2 :=
  ⟨2897, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2910 (ho : 2910 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2910 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2911 (ho : 2911 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2911 = p + q * 2 ^ 2 :=
  ⟨2903, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2912 (ho : 2912 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2912 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2913 (ho : 2913 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2913 = p + q * 2 ^ 2 :=
  ⟨2861, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2914 (ho : 2914 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2914 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2915 (ho : 2915 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2915 = p + q * 2 ^ 2 :=
  ⟨2903, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2916 (ho : 2916 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2916 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2917 (ho : 2917 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2917 = p + q * 2 ^ 2 :=
  ⟨2909, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2918 (ho : 2918 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2918 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2919 (ho : 2919 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2919 = p + q * 2 ^ 2 :=
  ⟨2851, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2920 (ho : 2920 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2920 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2921 (ho : 2921 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2921 = p + q * 2 ^ 2 :=
  ⟨2909, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2922 (ho : 2922 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2922 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2923 (ho : 2923 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2923 = p + q * 2 ^ 2 :=
  ⟨2903, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2924 (ho : 2924 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2924 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2925 (ho : 2925 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2925 = p + q * 2 ^ 2 :=
  ⟨2917, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2926 (ho : 2926 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2926 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2927 (ho : 2927 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2927 = p + q * 2 ^ 2 :=
  ⟨2851, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2928 (ho : 2928 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2928 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2929 (ho : 2929 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2929 = p + q * 2 ^ 2 :=
  ⟨2917, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2930 (ho : 2930 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2930 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2931 (ho : 2931 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2931 = p + q * 2 ^ 2 :=
  ⟨2903, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2932 (ho : 2932 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2932 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2933 (ho : 2933 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2933 = p + q * 2 ^ 2 :=
  ⟨2857, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2934 (ho : 2934 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2934 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2935 (ho : 2935 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2935 = p + q * 2 ^ 2 :=
  ⟨2927, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2936 (ho : 2936 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2936 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2937 (ho : 2937 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2937 = p + q * 2 ^ 2 :=
  ⟨2917, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2938 (ho : 2938 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2938 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2939 (ho : 2939 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2939 = p + q * 2 ^ 2 :=
  ⟨2927, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2940 (ho : 2940 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2940 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2941 (ho : 2941 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2941 = p + q * 2 ^ 2 :=
  ⟨2897, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2942 (ho : 2942 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2942 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2943 (ho : 2943 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2943 = p + q * 2 ^ 2 :=
  ⟨2851, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2944 (ho : 2944 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2944 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2945 (ho : 2945 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2945 = p + q * 2 ^ 2 :=
  ⟨2917, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2946 (ho : 2946 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2946 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2947 (ho : 2947 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2947 = p + q * 2 ^ 2 :=
  ⟨2939, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2948 (ho : 2948 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2948 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2949 (ho : 2949 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2949 = p + q * 2 ^ 2 :=
  ⟨2897, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2950 (ho : 2950 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2950 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2951 (ho : 2951 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2951 = p + q * 2 ^ 2 :=
  ⟨2939, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2952 (ho : 2952 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2952 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2953 (ho : 2953 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2953 = p + q * 2 ^ 2 :=
  ⟨2909, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2954 (ho : 2954 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2954 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2955 (ho : 2955 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2955 = p + q * 2 ^ 2 :=
  ⟨2927, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2956 (ho : 2956 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2956 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2957 (ho : 2957 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2957 = p + q * 2 ^ 2 :=
  ⟨2833, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2958 (ho : 2958 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2958 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2959 (ho : 2959 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2959 = p + q * 2 ^ 2 :=
  ⟨2939, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2960 (ho : 2960 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2960 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2961 (ho : 2961 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2961 = p + q * 2 ^ 2 :=
  ⟨2953, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2962 (ho : 2962 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2962 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2963 (ho : 2963 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2963 = p + q * 2 ^ 2 :=
  ⟨2887, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2964 (ho : 2964 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2964 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2965 (ho : 2965 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2965 = p + q * 2 ^ 2 :=
  ⟨2957, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2966 (ho : 2966 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2966 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2967 (ho : 2967 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2967 = p + q * 2 ^ 2 :=
  ⟨2939, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2968 (ho : 2968 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2968 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2969 (ho : 2969 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2969 = p + q * 2 ^ 2 :=
  ⟨2957, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2970 (ho : 2970 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2970 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2971 (ho : 2971 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2971 = p + q * 2 ^ 2 :=
  ⟨2963, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2972 (ho : 2972 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2972 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2973 (ho : 2973 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2973 = p + q * 2 ^ 2 :=
  ⟨2953, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2974 (ho : 2974 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2974 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2975 (ho : 2975 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2975 = p + q * 2 ^ 2 :=
  ⟨2963, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2976 (ho : 2976 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2976 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2977 (ho : 2977 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2977 = p + q * 2 ^ 2 :=
  ⟨2969, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2978 (ho : 2978 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2978 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2979 (ho : 2979 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2979 = p + q * 2 ^ 2 :=
  ⟨2971, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2980 (ho : 2980 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2980 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2981 (ho : 2981 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2981 = p + q * 2 ^ 2 :=
  ⟨2969, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2982 (ho : 2982 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2982 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2983 (ho : 2983 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2983 = p + q * 2 ^ 2 :=
  ⟨2971, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2984 (ho : 2984 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2984 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2985 (ho : 2985 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2985 = p + q * 2 ^ 2 :=
  ⟨2957, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2986 (ho : 2986 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2986 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2987 (ho : 2987 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2987 = p + q * 2 ^ 2 :=
  ⟨2719, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2988 (ho : 2988 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2988 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2989 (ho : 2989 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2989 = p + q * 2 ^ 2 :=
  ⟨2969, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2990 (ho : 2990 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2990 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2991 (ho : 2991 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2991 = p + q * 2 ^ 2 :=
  ⟨2971, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2992 (ho : 2992 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2992 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2993 (ho : 2993 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2993 = p + q * 2 ^ 2 :=
  ⟨2917, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2994 (ho : 2994 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2994 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2995 (ho : 2995 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2995 = p + q * 2 ^ 2 :=
  ⟨2927, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2996 (ho : 2996 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2996 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2997 (ho : 2997 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2997 = p + q * 2 ^ 2 :=
  ⟨2969, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2998 (ho : 2998 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2998 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_2999 (ho : 2999 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2999 = p + q * 2 ^ 2 :=
  ⟨2971, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3000 (ho : 3000 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3000 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3001 (ho : 3001 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3001 = p + q * 2 ^ 2 :=
  ⟨2957, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3002 (ho : 3002 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3002 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3003 (ho : 3003 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3003 = p + q * 2 ^ 2 :=
  ⟨2927, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3004 (ho : 3004 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3004 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3005 (ho : 3005 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3005 = p + q * 2 ^ 2 :=
  ⟨2953, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3006 (ho : 3006 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3006 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3007 (ho : 3007 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3007 = p + q * 2 ^ 2 :=
  ⟨2999, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3008 (ho : 3008 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3008 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3009 (ho : 3009 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3009 = p + q * 2 ^ 2 :=
  ⟨3001, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3010 (ho : 3010 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3010 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3011 (ho : 3011 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3011 = p + q * 2 ^ 2 :=
  ⟨2999, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3012 (ho : 3012 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3012 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3013 (ho : 3013 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3013 = p + q * 2 ^ 2 :=
  ⟨3001, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3014 (ho : 3014 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3014 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3015 (ho : 3015 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3015 = p + q * 2 ^ 2 :=
  ⟨2971, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3016 (ho : 3016 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3016 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3017 (ho : 3017 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3017 = p + q * 2 ^ 2 :=
  ⟨2749, 67, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3018 (ho : 3018 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3018 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)
private theorem exists_3019 (ho : 3019 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3019 = p + q * 2 ^ 2 :=
  ⟨3011, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3020 (ho : 3020 % 2 = 1) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3020 = p + q * 2 ^ 2 :=
  absurd ho (by norm_num)

private theorem block_2871_2895 (n : ℕ) (hlo : 2871 ≤ n) (hhi : n ≤ 2895) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2871 h0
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
private theorem block_2896_2920 (n : ℕ) (hlo : 2896 ≤ n) (hhi : n ≤ 2920) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2896 h0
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
private theorem block_2921_2945 (n : ℕ) (hlo : 2921 ≤ n) (hhi : n ≤ 2945) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2921 h0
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
private theorem block_2946_2970 (n : ℕ) (hlo : 2946 ≤ n) (hhi : n ≤ 2970) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2946 h0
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
private theorem block_2971_2995 (n : ℕ) (hlo : 2971 ≤ n) (hhi : n ≤ 2995) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2971 h0
  · exact exists_2972 h0
  · exact exists_2973 h0
  · exact exists_2974 h0
  · exact exists_2975 h0
  · exact exists_2976 h0
  · exact exists_2977 h0
  · exact exists_2978 h0
  · exact exists_2979 h0
  · exact exists_2980 h0
  · exact exists_2981 h0
  · exact exists_2982 h0
  · exact exists_2983 h0
  · exact exists_2984 h0
  · exact exists_2985 h0
  · exact exists_2986 h0
  · exact exists_2987 h0
  · exact exists_2988 h0
  · exact exists_2989 h0
  · exact exists_2990 h0
  · exact exists_2991 h0
  · exact exists_2992 h0
  · exact exists_2993 h0
  · exact exists_2994 h0
  · exact exists_2995 h0
private theorem block_2996_3020 (n : ℕ) (hlo : 2996 ≤ n) (hhi : n ≤ 3020) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  interval_cases n
  · exact exists_2996 h0
  · exact exists_2997 h0
  · exact exists_2998 h0
  · exact exists_2999 h0
  · exact exists_3000 h0
  · exact exists_3001 h0
  · exact exists_3002 h0
  · exact exists_3003 h0
  · exact exists_3004 h0
  · exact exists_3005 h0
  · exact exists_3006 h0
  · exact exists_3007 h0
  · exact exists_3008 h0
  · exact exists_3009 h0
  · exact exists_3010 h0
  · exact exists_3011 h0
  · exact exists_3012 h0
  · exact exists_3013 h0
  · exact exists_3014 h0
  · exact exists_3015 h0
  · exact exists_3016 h0
  · exact exists_3017 h0
  · exact exists_3018 h0
  · exact exists_3019 h0
  · exact exists_3020 h0

private theorem of_range (n : ℕ) (hlo : 2871 ≤ n) (hN : n ≤ 3020) (h0 : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2 := by
  rcases Nat.lt_or_ge n 2896 with h2896 | h2896
  · exact block_2871_2895 n hlo (Nat.lt_succ_iff.mp h2896) h0
  rcases Nat.lt_or_ge n 2921 with h2921 | h2921
  · exact block_2896_2920 n h2896 (Nat.lt_succ_iff.mp h2921) h0
  rcases Nat.lt_or_ge n 2946 with h2946 | h2946
  · exact block_2921_2945 n h2921 (Nat.lt_succ_iff.mp h2946) h0
  rcases Nat.lt_or_ge n 2971 with h2971 | h2971
  · exact block_2946_2970 n h2946 (Nat.lt_succ_iff.mp h2971) h0
  rcases Nat.lt_or_ge n 2996 with h2996 | h2996
  · exact block_2971_2995 n h2971 (Nat.lt_succ_iff.mp h2996) h0
  exact block_2996_3020 n h2996 hN h0

def H1 : Prop := ∀ n : ℕ, 2870 < n → n ≤ 3020 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

def H2 : Prop := ∀ n : ℕ, 3020 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q * 2 ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2871 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 3020
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a064915_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
