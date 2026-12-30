import OMAReductions.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 2050 (cases in [1901, 2050]). -/

namespace OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1901 (hm : 1901 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1901 ∧ (1901 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 (hm : 1902 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1902 ∧ (1902 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1903 (hm : 1903 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1903 ∧ (1903 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 (hm : 1904 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1904 ∧ (1904 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1905 (hm : 1905 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1905 ∧ (1905 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 (hm : 1906 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1906 ∧ (1906 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1907 (hm : 1907 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1907 ∧ (1907 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 (hm : 1908 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1908 ∧ (1908 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1909 (hm : 1909 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1909 ∧ (1909 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 (hm : 1910 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1910 ∧ (1910 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1911 (hm : 1911 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1911 ∧ (1911 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 (hm : 1912 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1912 ∧ (1912 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1913 (hm : 1913 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1913 ∧ (1913 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 (hm : 1914 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1914 ∧ (1914 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1915 (hm : 1915 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1915 ∧ (1915 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 (hm : 1916 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1916 ∧ (1916 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1917 (hm : 1917 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1917 ∧ (1917 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 (hm : 1918 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1918 ∧ (1918 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1919 (hm : 1919 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1919 ∧ (1919 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 (hm : 1920 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1920 ∧ (1920 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1921 (hm : 1921 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1921 ∧ (1921 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 (hm : 1922 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1922 ∧ (1922 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1923 (hm : 1923 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1923 ∧ (1923 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 (hm : 1924 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1924 ∧ (1924 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1925 (hm : 1925 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1925 ∧ (1925 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 (hm : 1926 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1926 ∧ (1926 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1927 (hm : 1927 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1927 ∧ (1927 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 (hm : 1928 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1928 ∧ (1928 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1929 (hm : 1929 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1929 ∧ (1929 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 (hm : 1930 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1930 ∧ (1930 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1931 (hm : 1931 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1931 ∧ (1931 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 (hm : 1932 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1932 ∧ (1932 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1933 (hm : 1933 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1933 ∧ (1933 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 (hm : 1934 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1934 ∧ (1934 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1935 (hm : 1935 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1935 ∧ (1935 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 (hm : 1936 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1936 ∧ (1936 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1937 (hm : 1937 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1937 ∧ (1937 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 (hm : 1938 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1938 ∧ (1938 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1939 (hm : 1939 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1939 ∧ (1939 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 (hm : 1940 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1940 ∧ (1940 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1941 (hm : 1941 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1941 ∧ (1941 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 (hm : 1942 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1942 ∧ (1942 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1943 (hm : 1943 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1943 ∧ (1943 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 (hm : 1944 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1944 ∧ (1944 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1945 (hm : 1945 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1945 ∧ (1945 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 (hm : 1946 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1946 ∧ (1946 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1947 (hm : 1947 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1947 ∧ (1947 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 (hm : 1948 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1948 ∧ (1948 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1949 (hm : 1949 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1949 ∧ (1949 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 (hm : 1950 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1950 ∧ (1950 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1951 (hm : 1951 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1951 ∧ (1951 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 (hm : 1952 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1952 ∧ (1952 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1953 (hm : 1953 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1953 ∧ (1953 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 (hm : 1954 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1954 ∧ (1954 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1955 (hm : 1955 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1955 ∧ (1955 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 (hm : 1956 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1956 ∧ (1956 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1957 (hm : 1957 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1957 ∧ (1957 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 (hm : 1958 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1958 ∧ (1958 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1959 (hm : 1959 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1959 ∧ (1959 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 (hm : 1960 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1960 ∧ (1960 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1961 (hm : 1961 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1961 ∧ (1961 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 (hm : 1962 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1962 ∧ (1962 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1963 (hm : 1963 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1963 ∧ (1963 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 (hm : 1964 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1964 ∧ (1964 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1965 (hm : 1965 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1965 ∧ (1965 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 (hm : 1966 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1966 ∧ (1966 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1967 (hm : 1967 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1967 ∧ (1967 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 (hm : 1968 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1968 ∧ (1968 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1969 (hm : 1969 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1969 ∧ (1969 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 (hm : 1970 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1970 ∧ (1970 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1971 (hm : 1971 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1971 ∧ (1971 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 (hm : 1972 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1972 ∧ (1972 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1973 (hm : 1973 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1973 ∧ (1973 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 (hm : 1974 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1974 ∧ (1974 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1975 (hm : 1975 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1975 ∧ (1975 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 (hm : 1976 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1976 ∧ (1976 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1977 (hm : 1977 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1977 ∧ (1977 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 (hm : 1978 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1978 ∧ (1978 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1979 (hm : 1979 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1979 ∧ (1979 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 (hm : 1980 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1980 ∧ (1980 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1981 (hm : 1981 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1981 ∧ (1981 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 (hm : 1982 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1982 ∧ (1982 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1983 (hm : 1983 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1983 ∧ (1983 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 (hm : 1984 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1984 ∧ (1984 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1985 (hm : 1985 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1985 ∧ (1985 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 (hm : 1986 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1986 ∧ (1986 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1987 (hm : 1987 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1987 ∧ (1987 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 (hm : 1988 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1988 ∧ (1988 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1989 (hm : 1989 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1989 ∧ (1989 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 (hm : 1990 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1990 ∧ (1990 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1991 (hm : 1991 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1991 ∧ (1991 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 (hm : 1992 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1992 ∧ (1992 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1993 (hm : 1993 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1993 ∧ (1993 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 (hm : 1994 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1994 ∧ (1994 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1995 (hm : 1995 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1995 ∧ (1995 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 (hm : 1996 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1996 ∧ (1996 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1997 (hm : 1997 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1997 ∧ (1997 * k + 1).Prime :=
  ⟨44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 (hm : 1998 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1998 ∧ (1998 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1999 (hm : 1999 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1999 ∧ (1999 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 (hm : 2000 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2000 ∧ (2000 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2001 (hm : 2001 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2001 ∧ (2001 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 (hm : 2002 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2002 ∧ (2002 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2003 (hm : 2003 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2003 ∧ (2003 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 (hm : 2004 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2004 ∧ (2004 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2005 (hm : 2005 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2005 ∧ (2005 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 (hm : 2006 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2006 ∧ (2006 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2007 (hm : 2007 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2007 ∧ (2007 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 (hm : 2008 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2008 ∧ (2008 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2009 (hm : 2009 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2009 ∧ (2009 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 (hm : 2010 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2010 ∧ (2010 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2011 (hm : 2011 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2011 ∧ (2011 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 (hm : 2012 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2012 ∧ (2012 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2013 (hm : 2013 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2013 ∧ (2013 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 (hm : 2014 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2014 ∧ (2014 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2015 (hm : 2015 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2015 ∧ (2015 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 (hm : 2016 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2016 ∧ (2016 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2017 (hm : 2017 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2017 ∧ (2017 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 (hm : 2018 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2018 ∧ (2018 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2019 (hm : 2019 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2019 ∧ (2019 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 (hm : 2020 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2020 ∧ (2020 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2021 (hm : 2021 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2021 ∧ (2021 * k + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 (hm : 2022 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2022 ∧ (2022 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2023 (hm : 2023 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2023 ∧ (2023 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 (hm : 2024 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2024 ∧ (2024 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2025 (hm : 2025 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2025 ∧ (2025 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 (hm : 2026 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2026 ∧ (2026 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2027 (hm : 2027 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2027 ∧ (2027 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 (hm : 2028 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2028 ∧ (2028 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2029 (hm : 2029 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2029 ∧ (2029 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 (hm : 2030 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2030 ∧ (2030 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2031 (hm : 2031 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2031 ∧ (2031 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 (hm : 2032 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2032 ∧ (2032 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2033 (hm : 2033 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2033 ∧ (2033 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 (hm : 2034 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2034 ∧ (2034 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2035 (hm : 2035 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2035 ∧ (2035 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 (hm : 2036 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2036 ∧ (2036 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2037 (hm : 2037 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2037 ∧ (2037 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 (hm : 2038 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2038 ∧ (2038 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2039 (hm : 2039 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2039 ∧ (2039 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 (hm : 2040 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2040 ∧ (2040 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2041 (hm : 2041 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2041 ∧ (2041 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 (hm : 2042 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2042 ∧ (2042 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2043 (hm : 2043 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2043 ∧ (2043 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 (hm : 2044 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2044 ∧ (2044 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2045 (hm : 2045 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2045 ∧ (2045 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 (hm : 2046 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2046 ∧ (2046 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2047 (hm : 2047 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2047 ∧ (2047 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 (hm : 2048 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2048 ∧ (2048 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_2049 (hm : 2049 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2049 ∧ (2049 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 (hm : 2050 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2050 ∧ (2050 * k + 1).Prime :=
  absurd hm (by norm_num)

private theorem block_1901_1925 (m : ℕ) (hlo : 1901 ≤ m) (hhi : m ≤ 1925) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1901 h0
  · exact exists_1902 h0
  · exact exists_1903 h0
  · exact exists_1904 h0
  · exact exists_1905 h0
  · exact exists_1906 h0
  · exact exists_1907 h0
  · exact exists_1908 h0
  · exact exists_1909 h0
  · exact exists_1910 h0
  · exact exists_1911 h0
  · exact exists_1912 h0
  · exact exists_1913 h0
  · exact exists_1914 h0
  · exact exists_1915 h0
  · exact exists_1916 h0
  · exact exists_1917 h0
  · exact exists_1918 h0
  · exact exists_1919 h0
  · exact exists_1920 h0
  · exact exists_1921 h0
  · exact exists_1922 h0
  · exact exists_1923 h0
  · exact exists_1924 h0
  · exact exists_1925 h0
private theorem block_1926_1950 (m : ℕ) (hlo : 1926 ≤ m) (hhi : m ≤ 1950) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1926 h0
  · exact exists_1927 h0
  · exact exists_1928 h0
  · exact exists_1929 h0
  · exact exists_1930 h0
  · exact exists_1931 h0
  · exact exists_1932 h0
  · exact exists_1933 h0
  · exact exists_1934 h0
  · exact exists_1935 h0
  · exact exists_1936 h0
  · exact exists_1937 h0
  · exact exists_1938 h0
  · exact exists_1939 h0
  · exact exists_1940 h0
  · exact exists_1941 h0
  · exact exists_1942 h0
  · exact exists_1943 h0
  · exact exists_1944 h0
  · exact exists_1945 h0
  · exact exists_1946 h0
  · exact exists_1947 h0
  · exact exists_1948 h0
  · exact exists_1949 h0
  · exact exists_1950 h0
private theorem block_1951_1975 (m : ℕ) (hlo : 1951 ≤ m) (hhi : m ≤ 1975) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1951 h0
  · exact exists_1952 h0
  · exact exists_1953 h0
  · exact exists_1954 h0
  · exact exists_1955 h0
  · exact exists_1956 h0
  · exact exists_1957 h0
  · exact exists_1958 h0
  · exact exists_1959 h0
  · exact exists_1960 h0
  · exact exists_1961 h0
  · exact exists_1962 h0
  · exact exists_1963 h0
  · exact exists_1964 h0
  · exact exists_1965 h0
  · exact exists_1966 h0
  · exact exists_1967 h0
  · exact exists_1968 h0
  · exact exists_1969 h0
  · exact exists_1970 h0
  · exact exists_1971 h0
  · exact exists_1972 h0
  · exact exists_1973 h0
  · exact exists_1974 h0
  · exact exists_1975 h0
private theorem block_1976_2000 (m : ℕ) (hlo : 1976 ≤ m) (hhi : m ≤ 2000) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1976 h0
  · exact exists_1977 h0
  · exact exists_1978 h0
  · exact exists_1979 h0
  · exact exists_1980 h0
  · exact exists_1981 h0
  · exact exists_1982 h0
  · exact exists_1983 h0
  · exact exists_1984 h0
  · exact exists_1985 h0
  · exact exists_1986 h0
  · exact exists_1987 h0
  · exact exists_1988 h0
  · exact exists_1989 h0
  · exact exists_1990 h0
  · exact exists_1991 h0
  · exact exists_1992 h0
  · exact exists_1993 h0
  · exact exists_1994 h0
  · exact exists_1995 h0
  · exact exists_1996 h0
  · exact exists_1997 h0
  · exact exists_1998 h0
  · exact exists_1999 h0
  · exact exists_2000 h0
private theorem block_2001_2025 (m : ℕ) (hlo : 2001 ≤ m) (hhi : m ≤ 2025) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_2001 h0
  · exact exists_2002 h0
  · exact exists_2003 h0
  · exact exists_2004 h0
  · exact exists_2005 h0
  · exact exists_2006 h0
  · exact exists_2007 h0
  · exact exists_2008 h0
  · exact exists_2009 h0
  · exact exists_2010 h0
  · exact exists_2011 h0
  · exact exists_2012 h0
  · exact exists_2013 h0
  · exact exists_2014 h0
  · exact exists_2015 h0
  · exact exists_2016 h0
  · exact exists_2017 h0
  · exact exists_2018 h0
  · exact exists_2019 h0
  · exact exists_2020 h0
  · exact exists_2021 h0
  · exact exists_2022 h0
  · exact exists_2023 h0
  · exact exists_2024 h0
  · exact exists_2025 h0
private theorem block_2026_2050 (m : ℕ) (hlo : 2026 ≤ m) (hhi : m ≤ 2050) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_2026 h0
  · exact exists_2027 h0
  · exact exists_2028 h0
  · exact exists_2029 h0
  · exact exists_2030 h0
  · exact exists_2031 h0
  · exact exists_2032 h0
  · exact exists_2033 h0
  · exact exists_2034 h0
  · exact exists_2035 h0
  · exact exists_2036 h0
  · exact exists_2037 h0
  · exact exists_2038 h0
  · exact exists_2039 h0
  · exact exists_2040 h0
  · exact exists_2041 h0
  · exact exists_2042 h0
  · exact exists_2043 h0
  · exact exists_2044 h0
  · exact exists_2045 h0
  · exact exists_2046 h0
  · exact exists_2047 h0
  · exact exists_2048 h0
  · exact exists_2049 h0
  · exact exists_2050 h0

private theorem of_range (m : ℕ) (hlo : 1901 ≤ m) (hN : m ≤ 2050) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  rcases Nat.lt_or_ge m 1926 with h1926 | h1926
  · exact block_1901_1925 m hlo (Nat.lt_succ_iff.mp h1926) h0
  rcases Nat.lt_or_ge m 1951 with h1951 | h1951
  · exact block_1926_1950 m h1926 (Nat.lt_succ_iff.mp h1951) h0
  rcases Nat.lt_or_ge m 1976 with h1976 | h1976
  · exact block_1951_1975 m h1951 (Nat.lt_succ_iff.mp h1976) h0
  rcases Nat.lt_or_ge m 2001 with h2001 | h2001
  · exact block_1976_2000 m h1976 (Nat.lt_succ_iff.mp h2001) h0
  rcases Nat.lt_or_ge m 2026 with h2026 | h2026
  · exact block_2001_2025 m h2001 (Nat.lt_succ_iff.mp h2026) h0
  exact block_2026_2050 m h2026 hN h0

def H1 : Prop := ∀ m : ℕ, 1900 < m → m ≤ 2050 → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

def H2 : Prop := ∀ m : ℕ, 2050 < m → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1901 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 2050
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
