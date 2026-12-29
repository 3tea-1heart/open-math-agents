import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258139.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2200 (cases in [2051, 2200]). -/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2051 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2051 + r :=
  ⟨1, 5, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2052 + r :=
  ⟨0, 5, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2053 + r :=
  ⟨1, 5, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2054 + r :=
  ⟨0, 5, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2055 + r :=
  ⟨2, 2, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2056 + r :=
  ⟨1, 2, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2057 + r :=
  ⟨0, 2, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2058 + r :=
  ⟨0, 13, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2059 + r :=
  ⟨1, 7, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2060 + r :=
  ⟨0, 7, 2011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2061 + r :=
  ⟨1, 3, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2062 + r :=
  ⟨0, 3, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2063 + r :=
  ⟨1, 5, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2064 + r :=
  ⟨0, 5, 2039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2065 + r :=
  ⟨1, 7, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2066 + r :=
  ⟨0, 7, 2017, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2067 + r :=
  ⟨0, 2, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2068 + r :=
  ⟨2, 11, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2069 + r :=
  ⟨1, 11, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2070 + r :=
  ⟨0, 11, 1949, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2071 + r :=
  ⟨1, 3, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2072 + r :=
  ⟨0, 3, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2073 + r :=
  ⟨0, 2, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2074 + r :=
  ⟨2, 7, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2075 + r :=
  ⟨1, 7, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2076 + r :=
  ⟨0, 7, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2077 + r :=
  ⟨1, 3, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2078 + r :=
  ⟨0, 3, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2079 + r :=
  ⟨3, 13, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2080 + r :=
  ⟨2, 13, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2081 + r :=
  ⟨1, 13, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2082 + r :=
  ⟨0, 13, 1913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2083 + r :=
  ⟨1, 19, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2084 + r :=
  ⟨0, 19, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2085 + r :=
  ⟨0, 2, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2086 + r :=
  ⟨1, 2, 2083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2087 + r :=
  ⟨0, 2, 2083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2088 + r :=
  ⟨0, 5, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2089 + r :=
  ⟨1, 3, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2090 + r :=
  ⟨0, 3, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2091 + r :=
  ⟨0, 2, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2092 + r :=
  ⟨0, 3, 2083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2093 + r :=
  ⟨0, 2, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2094 + r :=
  ⟨0, 5, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2095 + r :=
  ⟨1, 3, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2096 + r :=
  ⟨0, 3, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2097 + r :=
  ⟨1, 3, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2098 + r :=
  ⟨0, 3, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2099 + r :=
  ⟨1, 11, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2100 + r :=
  ⟨0, 11, 1979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2101 + r :=
  ⟨1, 7, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2102 + r :=
  ⟨0, 7, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2103 + r :=
  ⟨0, 2, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2104 + r :=
  ⟨2, 5, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2105 + r :=
  ⟨1, 5, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2106 + r :=
  ⟨0, 5, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2107 + r :=
  ⟨1, 3, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2108 + r :=
  ⟨0, 3, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2109 + r :=
  ⟨3, 5, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2110 + r :=
  ⟨2, 5, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2111 + r :=
  ⟨1, 5, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2112 + r :=
  ⟨0, 5, 2087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2113 + r :=
  ⟨1, 5, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2114 + r :=
  ⟨0, 5, 2089, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2115 + r :=
  ⟨0, 2, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2116 + r :=
  ⟨1, 2, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2117 + r :=
  ⟨0, 2, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2118 + r :=
  ⟨0, 7, 2069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2119 + r :=
  ⟨1, 3, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2120 + r :=
  ⟨0, 3, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2121 + r :=
  ⟨1, 3, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2122 + r :=
  ⟨0, 3, 2113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2123 + r :=
  ⟨1, 5, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2124 + r :=
  ⟨0, 5, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2125 + r :=
  ⟨1, 23, 1597, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2126 + r :=
  ⟨0, 23, 1597, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2127 + r :=
  ⟨3, 7, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2128 + r :=
  ⟨2, 7, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2129 + r :=
  ⟨1, 7, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2130 + r :=
  ⟨0, 7, 2081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2131 + r :=
  ⟨1, 7, 2083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2132 + r :=
  ⟨0, 7, 2083, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2133 + r :=
  ⟨0, 2, 2129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2134 + r :=
  ⟨1, 2, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2135 + r :=
  ⟨0, 2, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2136 + r :=
  ⟨0, 5, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2137 + r :=
  ⟨1, 3, 2129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2138 + r :=
  ⟨0, 3, 2129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2139 + r :=
  ⟨1, 3, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2140 + r :=
  ⟨0, 3, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2141 + r :=
  ⟨0, 2, 2137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2142 + r :=
  ⟨0, 13, 1973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2143 + r :=
  ⟨1, 19, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2144 + r :=
  ⟨0, 19, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2145 + r :=
  ⟨0, 2, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2146 + r :=
  ⟨0, 3, 2137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2147 + r :=
  ⟨0, 2, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2148 + r :=
  ⟨0, 7, 2099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2149 + r :=
  ⟨1, 3, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2150 + r :=
  ⟨0, 3, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2151 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2151 + r :=
  ⟨1, 3, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2152 + r :=
  ⟨0, 3, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2153 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2153 + r :=
  ⟨1, 5, 2129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2154 + r :=
  ⟨0, 5, 2129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2155 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2155 + r :=
  ⟨1, 5, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2156 + r :=
  ⟨0, 5, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2157 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2157 + r :=
  ⟨0, 2, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2158 + r :=
  ⟨2, 7, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2159 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2159 + r :=
  ⟨1, 7, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2160 + r :=
  ⟨0, 7, 2111, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2161 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2161 + r :=
  ⟨1, 3, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2162 + r :=
  ⟨0, 3, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2163 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2163 + r :=
  ⟨2, 2, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2164 + r :=
  ⟨1, 2, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2165 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2165 + r :=
  ⟨0, 2, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2166 + r :=
  ⟨0, 5, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2167 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2167 + r :=
  ⟨1, 5, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2168 + r :=
  ⟨0, 5, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2169 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2169 + r :=
  ⟨1, 3, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2170 + r :=
  ⟨0, 3, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2171 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2171 + r :=
  ⟨1, 13, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2172 + r :=
  ⟨0, 13, 2003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2173 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2173 + r :=
  ⟨1, 11, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2174 + r :=
  ⟨0, 11, 2053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2175 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2175 + r :=
  ⟨3, 5, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2176 + r :=
  ⟨2, 5, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2177 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2177 + r :=
  ⟨1, 5, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2178 + r :=
  ⟨0, 5, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2179 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2179 + r :=
  ⟨1, 7, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2180 + r :=
  ⟨0, 7, 2131, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2181 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2181 + r :=
  ⟨2, 2, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2182 + r :=
  ⟨1, 2, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2183 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2183 + r :=
  ⟨0, 2, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2184 + r :=
  ⟨0, 11, 2063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2185 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2185 + r :=
  ⟨1, 5, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2186 + r :=
  ⟨0, 5, 2161, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2187 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2187 + r :=
  ⟨1, 3, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2188 + r :=
  ⟨0, 3, 2179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2189 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2189 + r :=
  ⟨1, 7, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2190 + r :=
  ⟨0, 7, 2141, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2191 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2191 + r :=
  ⟨1, 7, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2192 + r :=
  ⟨0, 7, 2143, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2193 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2193 + r :=
  ⟨3, 13, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2194 + r :=
  ⟨2, 13, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2195 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2195 + r :=
  ⟨1, 13, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2196 + r :=
  ⟨0, 13, 2027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2197 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2197 + r :=
  ⟨1, 13, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2198 + r :=
  ⟨0, 13, 2029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2199 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2199 + r :=
  ⟨3, 7, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 2200 + r :=
  ⟨2, 7, 2153, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2051_2075 (n : ℕ) (hlo : 2051 ≤ n) (hhi : n ≤ 2075) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_2051
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
  · exact exists_2059
  · exact exists_2060
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071
  · exact exists_2072
  · exact exists_2073
  · exact exists_2074
  · exact exists_2075
private theorem block_2076_2100 (n : ℕ) (hlo : 2076 ≤ n) (hhi : n ≤ 2100) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_2076
  · exact exists_2077
  · exact exists_2078
  · exact exists_2079
  · exact exists_2080
  · exact exists_2081
  · exact exists_2082
  · exact exists_2083
  · exact exists_2084
  · exact exists_2085
  · exact exists_2086
  · exact exists_2087
  · exact exists_2088
  · exact exists_2089
  · exact exists_2090
  · exact exists_2091
  · exact exists_2092
  · exact exists_2093
  · exact exists_2094
  · exact exists_2095
  · exact exists_2096
  · exact exists_2097
  · exact exists_2098
  · exact exists_2099
  · exact exists_2100
private theorem block_2101_2125 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2125) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_2101
  · exact exists_2102
  · exact exists_2103
  · exact exists_2104
  · exact exists_2105
  · exact exists_2106
  · exact exists_2107
  · exact exists_2108
  · exact exists_2109
  · exact exists_2110
  · exact exists_2111
  · exact exists_2112
  · exact exists_2113
  · exact exists_2114
  · exact exists_2115
  · exact exists_2116
  · exact exists_2117
  · exact exists_2118
  · exact exists_2119
  · exact exists_2120
  · exact exists_2121
  · exact exists_2122
  · exact exists_2123
  · exact exists_2124
  · exact exists_2125
private theorem block_2126_2150 (n : ℕ) (hlo : 2126 ≤ n) (hhi : n ≤ 2150) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_2126
  · exact exists_2127
  · exact exists_2128
  · exact exists_2129
  · exact exists_2130
  · exact exists_2131
  · exact exists_2132
  · exact exists_2133
  · exact exists_2134
  · exact exists_2135
  · exact exists_2136
  · exact exists_2137
  · exact exists_2138
  · exact exists_2139
  · exact exists_2140
  · exact exists_2141
  · exact exists_2142
  · exact exists_2143
  · exact exists_2144
  · exact exists_2145
  · exact exists_2146
  · exact exists_2147
  · exact exists_2148
  · exact exists_2149
  · exact exists_2150
private theorem block_2151_2175 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2175) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_2151
  · exact exists_2152
  · exact exists_2153
  · exact exists_2154
  · exact exists_2155
  · exact exists_2156
  · exact exists_2157
  · exact exists_2158
  · exact exists_2159
  · exact exists_2160
  · exact exists_2161
  · exact exists_2162
  · exact exists_2163
  · exact exists_2164
  · exact exists_2165
  · exact exists_2166
  · exact exists_2167
  · exact exists_2168
  · exact exists_2169
  · exact exists_2170
  · exact exists_2171
  · exact exists_2172
  · exact exists_2173
  · exact exists_2174
  · exact exists_2175
private theorem block_2176_2200 (n : ℕ) (hlo : 2176 ≤ n) (hhi : n ≤ 2200) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_2176
  · exact exists_2177
  · exact exists_2178
  · exact exists_2179
  · exact exists_2180
  · exact exists_2181
  · exact exists_2182
  · exact exists_2183
  · exact exists_2184
  · exact exists_2185
  · exact exists_2186
  · exact exists_2187
  · exact exists_2188
  · exact exists_2189
  · exact exists_2190
  · exact exists_2191
  · exact exists_2192
  · exact exists_2193
  · exact exists_2194
  · exact exists_2195
  · exact exists_2196
  · exact exists_2197
  · exact exists_2198
  · exact exists_2199
  · exact exists_2200

private theorem of_range (n : ℕ) (hlo : 2051 ≤ n) (hN : n ≤ 2200) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  rcases Nat.lt_or_ge n 2076 with h2076 | h2076
  · exact block_2051_2075 n hlo (Nat.lt_succ_iff.mp h2076) h0
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact block_2076_2100 n h2076 (Nat.lt_succ_iff.mp h2101) h0
  rcases Nat.lt_or_ge n 2126 with h2126 | h2126
  · exact block_2101_2125 n h2101 (Nat.lt_succ_iff.mp h2126) h0
  rcases Nat.lt_or_ge n 2151 with h2151 | h2151
  · exact block_2126_2150 n h2126 (Nat.lt_succ_iff.mp h2151) h0
  rcases Nat.lt_or_ge n 2176 with h2176 | h2176
  · exact block_2151_2175 n h2151 (Nat.lt_succ_iff.mp h2176) h0
  exact block_2176_2200 n h2176 hN h0

def H1 : Prop := ∀ n : ℕ, 2050 < n → n ≤ 2200 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop := ∀ n : ℕ, 2200 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
