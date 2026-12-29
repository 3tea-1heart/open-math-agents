import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5020 (cases in [4871, 5020]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4871 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4871 ∧ (4871 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4872 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4872 ∧ (4872 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4873 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4873 ∧ (4873 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4874 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4874 ∧ (4874 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4875 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4875 ∧ (4875 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4876 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4876 ∧ (4876 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4877 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4877 ∧ (4877 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4878 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4878 ∧ (4878 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4879 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4879 ∧ (4879 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4880 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4880 ∧ (4880 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4881 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4881 ∧ (4881 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4882 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4882 ∧ (4882 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4883 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4883 ∧ (4883 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4884 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4884 ∧ (4884 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4885 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4885 ∧ (4885 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4886 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4886 ∧ (4886 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4887 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4887 ∧ (4887 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4888 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4888 ∧ (4888 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4889 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4889 ∧ (4889 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4890 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4890 ∧ (4890 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4891 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4891 ∧ (4891 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4892 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4892 ∧ (4892 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4893 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4893 ∧ (4893 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4894 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4894 ∧ (4894 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4895 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4895 ∧ (4895 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4896 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4896 ∧ (4896 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4897 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4897 ∧ (4897 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4898 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4898 ∧ (4898 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4899 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4899 ∧ (4899 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4900 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4900 ∧ (4900 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4901 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4901 ∧ (4901 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4902 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4902 ∧ (4902 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4903 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4903 ∧ (4903 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4904 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4904 ∧ (4904 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4905 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4905 ∧ (4905 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4906 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4906 ∧ (4906 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4907 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4907 ∧ (4907 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4908 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4908 ∧ (4908 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4909 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4909 ∧ (4909 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4910 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4910 ∧ (4910 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4911 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4911 ∧ (4911 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4912 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4912 ∧ (4912 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4913 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4913 ∧ (4913 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4914 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4914 ∧ (4914 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4915 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4915 ∧ (4915 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4916 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4916 ∧ (4916 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4917 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4917 ∧ (4917 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4918 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4918 ∧ (4918 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4919 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4919 ∧ (4919 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4920 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4920 ∧ (4920 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4921 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4921 ∧ (4921 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4922 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4922 ∧ (4922 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4923 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4923 ∧ (4923 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4924 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4924 ∧ (4924 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4925 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4925 ∧ (4925 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4926 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4926 ∧ (4926 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4927 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4927 ∧ (4927 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4928 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4928 ∧ (4928 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4929 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4929 ∧ (4929 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4930 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4930 ∧ (4930 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4931 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4931 ∧ (4931 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4932 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4932 ∧ (4932 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4933 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4933 ∧ (4933 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4934 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4934 ∧ (4934 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4935 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4935 ∧ (4935 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4936 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4936 ∧ (4936 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4937 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4937 ∧ (4937 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4938 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4938 ∧ (4938 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4939 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4939 ∧ (4939 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4940 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4940 ∧ (4940 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4941 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4941 ∧ (4941 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4942 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4942 ∧ (4942 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4943 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4943 ∧ (4943 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4944 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4944 ∧ (4944 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4945 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4945 ∧ (4945 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4946 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4946 ∧ (4946 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4947 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4947 ∧ (4947 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4948 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4948 ∧ (4948 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4949 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4949 ∧ (4949 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4950 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4950 ∧ (4950 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4951 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4951 ∧ (4951 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4952 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4952 ∧ (4952 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4953 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4953 ∧ (4953 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4954 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4954 ∧ (4954 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4955 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4955 ∧ (4955 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4956 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4956 ∧ (4956 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4957 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4957 ∧ (4957 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4958 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4958 ∧ (4958 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4959 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4959 ∧ (4959 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4960 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4960 ∧ (4960 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4961 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4961 ∧ (4961 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4962 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4962 ∧ (4962 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4963 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4963 ∧ (4963 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4964 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4964 ∧ (4964 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4965 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4965 ∧ (4965 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4966 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4966 ∧ (4966 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4967 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4967 ∧ (4967 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4968 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4968 ∧ (4968 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4969 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4969 ∧ (4969 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4970 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4970 ∧ (4970 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4971 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4971 ∧ (4971 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4972 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4972 ∧ (4972 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4973 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4973 ∧ (4973 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4974 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4974 ∧ (4974 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4975 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4975 ∧ (4975 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4976 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4976 ∧ (4976 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4977 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4977 ∧ (4977 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4978 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4978 ∧ (4978 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4979 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4979 ∧ (4979 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4980 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4980 ∧ (4980 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4981 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4981 ∧ (4981 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4982 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4982 ∧ (4982 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4983 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4983 ∧ (4983 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4984 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4984 ∧ (4984 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4985 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4985 ∧ (4985 * k + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4986 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4986 ∧ (4986 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4987 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4987 ∧ (4987 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4988 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4988 ∧ (4988 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4989 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4989 ∧ (4989 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4990 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4990 ∧ (4990 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4991 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4991 ∧ (4991 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4992 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4992 ∧ (4992 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4993 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4993 ∧ (4993 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4994 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4994 ∧ (4994 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4995 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4995 ∧ (4995 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4996 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4996 ∧ (4996 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4997 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4997 ∧ (4997 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4998 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4998 ∧ (4998 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4999 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4999 ∧ (4999 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5000 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5000 ∧ (5000 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5001 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5001 ∧ (5001 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5002 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5002 ∧ (5002 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5003 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5003 ∧ (5003 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5004 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5004 ∧ (5004 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5005 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5005 ∧ (5005 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5006 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5006 ∧ (5006 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5007 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5007 ∧ (5007 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5008 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5008 ∧ (5008 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5009 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5009 ∧ (5009 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5010 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5010 ∧ (5010 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5011 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5011 ∧ (5011 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5012 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5012 ∧ (5012 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5013 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5013 ∧ (5013 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5014 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5014 ∧ (5014 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5015 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5015 ∧ (5015 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5016 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5016 ∧ (5016 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5017 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5017 ∧ (5017 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5018 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5018 ∧ (5018 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5019 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5019 ∧ (5019 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5020 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5020 ∧ (5020 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem block_4871_4895 (n : ℕ) (hlo : 4871 ≤ n) (hhi : n ≤ 4895) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4871
  · exact exists_4872
  · exact exists_4873
  · exact exists_4874
  · exact exists_4875
  · exact exists_4876
  · exact exists_4877
  · exact exists_4878
  · exact exists_4879
  · exact exists_4880
  · exact exists_4881
  · exact exists_4882
  · exact exists_4883
  · exact exists_4884
  · exact exists_4885
  · exact exists_4886
  · exact exists_4887
  · exact exists_4888
  · exact exists_4889
  · exact exists_4890
  · exact exists_4891
  · exact exists_4892
  · exact exists_4893
  · exact exists_4894
  · exact exists_4895
private theorem block_4896_4920 (n : ℕ) (hlo : 4896 ≤ n) (hhi : n ≤ 4920) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4896
  · exact exists_4897
  · exact exists_4898
  · exact exists_4899
  · exact exists_4900
  · exact exists_4901
  · exact exists_4902
  · exact exists_4903
  · exact exists_4904
  · exact exists_4905
  · exact exists_4906
  · exact exists_4907
  · exact exists_4908
  · exact exists_4909
  · exact exists_4910
  · exact exists_4911
  · exact exists_4912
  · exact exists_4913
  · exact exists_4914
  · exact exists_4915
  · exact exists_4916
  · exact exists_4917
  · exact exists_4918
  · exact exists_4919
  · exact exists_4920
private theorem block_4921_4945 (n : ℕ) (hlo : 4921 ≤ n) (hhi : n ≤ 4945) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4921
  · exact exists_4922
  · exact exists_4923
  · exact exists_4924
  · exact exists_4925
  · exact exists_4926
  · exact exists_4927
  · exact exists_4928
  · exact exists_4929
  · exact exists_4930
  · exact exists_4931
  · exact exists_4932
  · exact exists_4933
  · exact exists_4934
  · exact exists_4935
  · exact exists_4936
  · exact exists_4937
  · exact exists_4938
  · exact exists_4939
  · exact exists_4940
  · exact exists_4941
  · exact exists_4942
  · exact exists_4943
  · exact exists_4944
  · exact exists_4945
private theorem block_4946_4970 (n : ℕ) (hlo : 4946 ≤ n) (hhi : n ≤ 4970) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4946
  · exact exists_4947
  · exact exists_4948
  · exact exists_4949
  · exact exists_4950
  · exact exists_4951
  · exact exists_4952
  · exact exists_4953
  · exact exists_4954
  · exact exists_4955
  · exact exists_4956
  · exact exists_4957
  · exact exists_4958
  · exact exists_4959
  · exact exists_4960
  · exact exists_4961
  · exact exists_4962
  · exact exists_4963
  · exact exists_4964
  · exact exists_4965
  · exact exists_4966
  · exact exists_4967
  · exact exists_4968
  · exact exists_4969
  · exact exists_4970
private theorem block_4971_4995 (n : ℕ) (hlo : 4971 ≤ n) (hhi : n ≤ 4995) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4971
  · exact exists_4972
  · exact exists_4973
  · exact exists_4974
  · exact exists_4975
  · exact exists_4976
  · exact exists_4977
  · exact exists_4978
  · exact exists_4979
  · exact exists_4980
  · exact exists_4981
  · exact exists_4982
  · exact exists_4983
  · exact exists_4984
  · exact exists_4985
  · exact exists_4986
  · exact exists_4987
  · exact exists_4988
  · exact exists_4989
  · exact exists_4990
  · exact exists_4991
  · exact exists_4992
  · exact exists_4993
  · exact exists_4994
  · exact exists_4995
private theorem block_4996_5020 (n : ℕ) (hlo : 4996 ≤ n) (hhi : n ≤ 5020) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4996
  · exact exists_4997
  · exact exists_4998
  · exact exists_4999
  · exact exists_5000
  · exact exists_5001
  · exact exists_5002
  · exact exists_5003
  · exact exists_5004
  · exact exists_5005
  · exact exists_5006
  · exact exists_5007
  · exact exists_5008
  · exact exists_5009
  · exact exists_5010
  · exact exists_5011
  · exact exists_5012
  · exact exists_5013
  · exact exists_5014
  · exact exists_5015
  · exact exists_5016
  · exact exists_5017
  · exact exists_5018
  · exact exists_5019
  · exact exists_5020

private theorem of_range (n : ℕ) (hlo : 4871 ≤ n) (hN : n ≤ 5020) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 4896 with h4896 | h4896
  · exact block_4871_4895 n hlo (Nat.lt_succ_iff.mp h4896)
  rcases Nat.lt_or_ge n 4921 with h4921 | h4921
  · exact block_4896_4920 n h4896 (Nat.lt_succ_iff.mp h4921)
  rcases Nat.lt_or_ge n 4946 with h4946 | h4946
  · exact block_4921_4945 n h4921 (Nat.lt_succ_iff.mp h4946)
  rcases Nat.lt_or_ge n 4971 with h4971 | h4971
  · exact block_4946_4970 n h4946 (Nat.lt_succ_iff.mp h4971)
  rcases Nat.lt_or_ge n 4996 with h4996 | h4996
  · exact block_4971_4995 n h4971 (Nat.lt_succ_iff.mp h4996)
  exact block_4996_5020 n h4996 hN

def H1 : Prop := ∀ n : ℕ, 4870 < n → n ≤ 5020 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 5020 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4871 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5020
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
