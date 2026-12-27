import OMAReductions.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 2200 (cases in [2051, 2200]). -/

namespace OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2051 (hm : 2051 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2051 ∧ (2051 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 (hm : 2052 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2052 ∧ (2052 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2053 (hm : 2053 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2053 ∧ (2053 * k + 1).Prime :=
  ⟨46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 (hm : 2054 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2054 ∧ (2054 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2055 (hm : 2055 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2055 ∧ (2055 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 (hm : 2056 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2056 ∧ (2056 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2057 (hm : 2057 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2057 ∧ (2057 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 (hm : 2058 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2058 ∧ (2058 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2059 (hm : 2059 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2059 ∧ (2059 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 (hm : 2060 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2060 ∧ (2060 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2061 (hm : 2061 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2061 ∧ (2061 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 (hm : 2062 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2062 ∧ (2062 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2063 (hm : 2063 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2063 ∧ (2063 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 (hm : 2064 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2064 ∧ (2064 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2065 (hm : 2065 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2065 ∧ (2065 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 (hm : 2066 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2066 ∧ (2066 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2067 (hm : 2067 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2067 ∧ (2067 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 (hm : 2068 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2068 ∧ (2068 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2069 (hm : 2069 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2069 ∧ (2069 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 (hm : 2070 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2070 ∧ (2070 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2071 (hm : 2071 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2071 ∧ (2071 * k + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 (hm : 2072 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2072 ∧ (2072 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2073 (hm : 2073 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2073 ∧ (2073 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 (hm : 2074 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2074 ∧ (2074 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2075 (hm : 2075 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2075 ∧ (2075 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 (hm : 2076 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2076 ∧ (2076 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2077 (hm : 2077 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2077 ∧ (2077 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 (hm : 2078 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2078 ∧ (2078 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2079 (hm : 2079 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2079 ∧ (2079 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 (hm : 2080 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2080 ∧ (2080 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2081 (hm : 2081 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2081 ∧ (2081 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 (hm : 2082 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2082 ∧ (2082 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2083 (hm : 2083 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2083 ∧ (2083 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 (hm : 2084 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2084 ∧ (2084 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2085 (hm : 2085 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2085 ∧ (2085 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 (hm : 2086 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2086 ∧ (2086 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2087 (hm : 2087 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2087 ∧ (2087 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 (hm : 2088 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2088 ∧ (2088 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2089 (hm : 2089 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2089 ∧ (2089 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 (hm : 2090 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2090 ∧ (2090 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2091 (hm : 2091 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2091 ∧ (2091 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 (hm : 2092 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2092 ∧ (2092 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2093 (hm : 2093 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2093 ∧ (2093 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 (hm : 2094 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2094 ∧ (2094 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2095 (hm : 2095 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2095 ∧ (2095 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 (hm : 2096 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2096 ∧ (2096 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2097 (hm : 2097 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2097 ∧ (2097 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 (hm : 2098 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2098 ∧ (2098 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2099 (hm : 2099 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2099 ∧ (2099 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 (hm : 2100 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2100 ∧ (2100 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2101 (hm : 2101 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2101 ∧ (2101 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 (hm : 2102 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2102 ∧ (2102 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2103 (hm : 2103 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2103 ∧ (2103 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 (hm : 2104 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2104 ∧ (2104 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2105 (hm : 2105 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2105 ∧ (2105 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 (hm : 2106 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2106 ∧ (2106 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2107 (hm : 2107 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2107 ∧ (2107 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 (hm : 2108 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2108 ∧ (2108 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2109 (hm : 2109 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2109 ∧ (2109 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 (hm : 2110 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2110 ∧ (2110 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2111 (hm : 2111 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2111 ∧ (2111 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 (hm : 2112 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2112 ∧ (2112 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2113 (hm : 2113 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2113 ∧ (2113 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 (hm : 2114 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2114 ∧ (2114 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2115 (hm : 2115 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2115 ∧ (2115 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 (hm : 2116 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2116 ∧ (2116 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2117 (hm : 2117 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2117 ∧ (2117 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 (hm : 2118 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2118 ∧ (2118 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2119 (hm : 2119 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2119 ∧ (2119 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 (hm : 2120 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2120 ∧ (2120 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2121 (hm : 2121 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2121 ∧ (2121 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 (hm : 2122 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2122 ∧ (2122 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2123 (hm : 2123 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2123 ∧ (2123 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 (hm : 2124 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2124 ∧ (2124 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2125 (hm : 2125 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2125 ∧ (2125 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 (hm : 2126 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2126 ∧ (2126 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2127 (hm : 2127 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2127 ∧ (2127 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 (hm : 2128 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2128 ∧ (2128 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2129 (hm : 2129 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2129 ∧ (2129 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 (hm : 2130 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2130 ∧ (2130 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2131 (hm : 2131 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2131 ∧ (2131 * k + 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 (hm : 2132 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2132 ∧ (2132 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2133 (hm : 2133 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2133 ∧ (2133 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 (hm : 2134 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2134 ∧ (2134 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2135 (hm : 2135 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2135 ∧ (2135 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 (hm : 2136 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2136 ∧ (2136 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2137 (hm : 2137 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2137 ∧ (2137 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 (hm : 2138 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2138 ∧ (2138 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2139 (hm : 2139 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2139 ∧ (2139 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 (hm : 2140 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2140 ∧ (2140 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2141 (hm : 2141 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2141 ∧ (2141 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 (hm : 2142 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2142 ∧ (2142 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2143 (hm : 2143 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2143 ∧ (2143 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 (hm : 2144 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2144 ∧ (2144 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2145 (hm : 2145 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2145 ∧ (2145 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 (hm : 2146 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2146 ∧ (2146 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2147 (hm : 2147 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2147 ∧ (2147 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 (hm : 2148 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2148 ∧ (2148 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2149 (hm : 2149 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2149 ∧ (2149 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 (hm : 2150 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2150 ∧ (2150 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2151 (hm : 2151 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2151 ∧ (2151 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 (hm : 2152 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2152 ∧ (2152 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2153 (hm : 2153 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2153 ∧ (2153 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 (hm : 2154 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2154 ∧ (2154 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2155 (hm : 2155 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2155 ∧ (2155 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 (hm : 2156 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2156 ∧ (2156 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2157 (hm : 2157 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2157 ∧ (2157 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 (hm : 2158 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2158 ∧ (2158 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2159 (hm : 2159 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2159 ∧ (2159 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 (hm : 2160 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2160 ∧ (2160 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2161 (hm : 2161 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2161 ∧ (2161 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 (hm : 2162 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2162 ∧ (2162 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2163 (hm : 2163 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2163 ∧ (2163 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 (hm : 2164 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2164 ∧ (2164 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2165 (hm : 2165 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2165 ∧ (2165 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 (hm : 2166 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2166 ∧ (2166 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2167 (hm : 2167 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2167 ∧ (2167 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 (hm : 2168 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2168 ∧ (2168 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2169 (hm : 2169 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2169 ∧ (2169 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 (hm : 2170 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2170 ∧ (2170 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2171 (hm : 2171 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2171 ∧ (2171 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 (hm : 2172 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2172 ∧ (2172 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2173 (hm : 2173 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2173 ∧ (2173 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 (hm : 2174 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2174 ∧ (2174 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2175 (hm : 2175 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2175 ∧ (2175 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 (hm : 2176 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2176 ∧ (2176 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2177 (hm : 2177 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2177 ∧ (2177 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 (hm : 2178 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2178 ∧ (2178 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2179 (hm : 2179 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2179 ∧ (2179 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 (hm : 2180 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2180 ∧ (2180 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2181 (hm : 2181 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2181 ∧ (2181 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 (hm : 2182 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2182 ∧ (2182 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2183 (hm : 2183 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2183 ∧ (2183 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 (hm : 2184 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2184 ∧ (2184 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2185 (hm : 2185 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2185 ∧ (2185 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 (hm : 2186 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2186 ∧ (2186 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2187 (hm : 2187 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2187 ∧ (2187 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 (hm : 2188 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2188 ∧ (2188 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2189 (hm : 2189 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2189 ∧ (2189 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 (hm : 2190 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2190 ∧ (2190 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2191 (hm : 2191 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2191 ∧ (2191 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 (hm : 2192 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2192 ∧ (2192 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2193 (hm : 2193 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2193 ∧ (2193 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 (hm : 2194 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2194 ∧ (2194 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2195 (hm : 2195 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2195 ∧ (2195 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 (hm : 2196 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2196 ∧ (2196 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2197 (hm : 2197 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2197 ∧ (2197 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 (hm : 2198 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2198 ∧ (2198 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2199 (hm : 2199 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2199 ∧ (2199 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 (hm : 2200 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2200 ∧ (2200 * k + 1).Prime :=
  absurd hm (by norm_num)

private theorem block_2051_2075 (m : ℕ) (hlo : 2051 ≤ m) (hhi : m ≤ 2075) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_2051 h0
  · exact exists_2052 h0
  · exact exists_2053 h0
  · exact exists_2054 h0
  · exact exists_2055 h0
  · exact exists_2056 h0
  · exact exists_2057 h0
  · exact exists_2058 h0
  · exact exists_2059 h0
  · exact exists_2060 h0
  · exact exists_2061 h0
  · exact exists_2062 h0
  · exact exists_2063 h0
  · exact exists_2064 h0
  · exact exists_2065 h0
  · exact exists_2066 h0
  · exact exists_2067 h0
  · exact exists_2068 h0
  · exact exists_2069 h0
  · exact exists_2070 h0
  · exact exists_2071 h0
  · exact exists_2072 h0
  · exact exists_2073 h0
  · exact exists_2074 h0
  · exact exists_2075 h0
private theorem block_2076_2100 (m : ℕ) (hlo : 2076 ≤ m) (hhi : m ≤ 2100) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_2076 h0
  · exact exists_2077 h0
  · exact exists_2078 h0
  · exact exists_2079 h0
  · exact exists_2080 h0
  · exact exists_2081 h0
  · exact exists_2082 h0
  · exact exists_2083 h0
  · exact exists_2084 h0
  · exact exists_2085 h0
  · exact exists_2086 h0
  · exact exists_2087 h0
  · exact exists_2088 h0
  · exact exists_2089 h0
  · exact exists_2090 h0
  · exact exists_2091 h0
  · exact exists_2092 h0
  · exact exists_2093 h0
  · exact exists_2094 h0
  · exact exists_2095 h0
  · exact exists_2096 h0
  · exact exists_2097 h0
  · exact exists_2098 h0
  · exact exists_2099 h0
  · exact exists_2100 h0
private theorem block_2101_2125 (m : ℕ) (hlo : 2101 ≤ m) (hhi : m ≤ 2125) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_2101 h0
  · exact exists_2102 h0
  · exact exists_2103 h0
  · exact exists_2104 h0
  · exact exists_2105 h0
  · exact exists_2106 h0
  · exact exists_2107 h0
  · exact exists_2108 h0
  · exact exists_2109 h0
  · exact exists_2110 h0
  · exact exists_2111 h0
  · exact exists_2112 h0
  · exact exists_2113 h0
  · exact exists_2114 h0
  · exact exists_2115 h0
  · exact exists_2116 h0
  · exact exists_2117 h0
  · exact exists_2118 h0
  · exact exists_2119 h0
  · exact exists_2120 h0
  · exact exists_2121 h0
  · exact exists_2122 h0
  · exact exists_2123 h0
  · exact exists_2124 h0
  · exact exists_2125 h0
private theorem block_2126_2150 (m : ℕ) (hlo : 2126 ≤ m) (hhi : m ≤ 2150) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_2126 h0
  · exact exists_2127 h0
  · exact exists_2128 h0
  · exact exists_2129 h0
  · exact exists_2130 h0
  · exact exists_2131 h0
  · exact exists_2132 h0
  · exact exists_2133 h0
  · exact exists_2134 h0
  · exact exists_2135 h0
  · exact exists_2136 h0
  · exact exists_2137 h0
  · exact exists_2138 h0
  · exact exists_2139 h0
  · exact exists_2140 h0
  · exact exists_2141 h0
  · exact exists_2142 h0
  · exact exists_2143 h0
  · exact exists_2144 h0
  · exact exists_2145 h0
  · exact exists_2146 h0
  · exact exists_2147 h0
  · exact exists_2148 h0
  · exact exists_2149 h0
  · exact exists_2150 h0
private theorem block_2151_2175 (m : ℕ) (hlo : 2151 ≤ m) (hhi : m ≤ 2175) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_2151 h0
  · exact exists_2152 h0
  · exact exists_2153 h0
  · exact exists_2154 h0
  · exact exists_2155 h0
  · exact exists_2156 h0
  · exact exists_2157 h0
  · exact exists_2158 h0
  · exact exists_2159 h0
  · exact exists_2160 h0
  · exact exists_2161 h0
  · exact exists_2162 h0
  · exact exists_2163 h0
  · exact exists_2164 h0
  · exact exists_2165 h0
  · exact exists_2166 h0
  · exact exists_2167 h0
  · exact exists_2168 h0
  · exact exists_2169 h0
  · exact exists_2170 h0
  · exact exists_2171 h0
  · exact exists_2172 h0
  · exact exists_2173 h0
  · exact exists_2174 h0
  · exact exists_2175 h0
private theorem block_2176_2200 (m : ℕ) (hlo : 2176 ≤ m) (hhi : m ≤ 2200) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_2176 h0
  · exact exists_2177 h0
  · exact exists_2178 h0
  · exact exists_2179 h0
  · exact exists_2180 h0
  · exact exists_2181 h0
  · exact exists_2182 h0
  · exact exists_2183 h0
  · exact exists_2184 h0
  · exact exists_2185 h0
  · exact exists_2186 h0
  · exact exists_2187 h0
  · exact exists_2188 h0
  · exact exists_2189 h0
  · exact exists_2190 h0
  · exact exists_2191 h0
  · exact exists_2192 h0
  · exact exists_2193 h0
  · exact exists_2194 h0
  · exact exists_2195 h0
  · exact exists_2196 h0
  · exact exists_2197 h0
  · exact exists_2198 h0
  · exact exists_2199 h0
  · exact exists_2200 h0

private theorem of_range (m : ℕ) (hlo : 2051 ≤ m) (hN : m ≤ 2200) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  rcases Nat.lt_or_ge m 2076 with h2076 | h2076
  · exact block_2051_2075 m hlo (Nat.lt_succ_iff.mp h2076) h0
  rcases Nat.lt_or_ge m 2101 with h2101 | h2101
  · exact block_2076_2100 m h2076 (Nat.lt_succ_iff.mp h2101) h0
  rcases Nat.lt_or_ge m 2126 with h2126 | h2126
  · exact block_2101_2125 m h2101 (Nat.lt_succ_iff.mp h2126) h0
  rcases Nat.lt_or_ge m 2151 with h2151 | h2151
  · exact block_2126_2150 m h2126 (Nat.lt_succ_iff.mp h2151) h0
  rcases Nat.lt_or_ge m 2176 with h2176 | h2176
  · exact block_2151_2175 m h2151 (Nat.lt_succ_iff.mp h2176) h0
  exact block_2176_2200 m h2176 hN h0

def H1 : Prop := ∀ m : ℕ, 2050 < m → m ≤ 2200 → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

def H2 : Prop := ∀ m : ℕ, 2200 < m → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 2051 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 2200
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
