import OMAReductions.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 2000 (cases in [1851, 2000]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1851 (hd : (¬ 3 ∣ 1851)) : ∃ q : ℕ, q.Prime ∧ (2 * 1851 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1852 (hd : (¬ 3 ∣ 1852)) : ∃ q : ℕ, q.Prime ∧ (2 * 1852 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1853 (hd : (¬ 3 ∣ 1853)) : ∃ q : ℕ, q.Prime ∧ (2 * 1853 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1854 (hd : (¬ 3 ∣ 1854)) : ∃ q : ℕ, q.Prime ∧ (2 * 1854 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1855 (hd : (¬ 3 ∣ 1855)) : ∃ q : ℕ, q.Prime ∧ (2 * 1855 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1856 (hd : (¬ 3 ∣ 1856)) : ∃ q : ℕ, q.Prime ∧ (2 * 1856 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1857 (hd : (¬ 3 ∣ 1857)) : ∃ q : ℕ, q.Prime ∧ (2 * 1857 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1858 (hd : (¬ 3 ∣ 1858)) : ∃ q : ℕ, q.Prime ∧ (2 * 1858 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1859 (hd : (¬ 3 ∣ 1859)) : ∃ q : ℕ, q.Prime ∧ (2 * 1859 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1860 (hd : (¬ 3 ∣ 1860)) : ∃ q : ℕ, q.Prime ∧ (2 * 1860 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1861 (hd : (¬ 3 ∣ 1861)) : ∃ q : ℕ, q.Prime ∧ (2 * 1861 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1862 (hd : (¬ 3 ∣ 1862)) : ∃ q : ℕ, q.Prime ∧ (2 * 1862 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1863 (hd : (¬ 3 ∣ 1863)) : ∃ q : ℕ, q.Prime ∧ (2 * 1863 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1864 (hd : (¬ 3 ∣ 1864)) : ∃ q : ℕ, q.Prime ∧ (2 * 1864 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1865 (hd : (¬ 3 ∣ 1865)) : ∃ q : ℕ, q.Prime ∧ (2 * 1865 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1866 (hd : (¬ 3 ∣ 1866)) : ∃ q : ℕ, q.Prime ∧ (2 * 1866 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1867 (hd : (¬ 3 ∣ 1867)) : ∃ q : ℕ, q.Prime ∧ (2 * 1867 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1868 (hd : (¬ 3 ∣ 1868)) : ∃ q : ℕ, q.Prime ∧ (2 * 1868 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1869 (hd : (¬ 3 ∣ 1869)) : ∃ q : ℕ, q.Prime ∧ (2 * 1869 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1870 (hd : (¬ 3 ∣ 1870)) : ∃ q : ℕ, q.Prime ∧ (2 * 1870 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1871 (hd : (¬ 3 ∣ 1871)) : ∃ q : ℕ, q.Prime ∧ (2 * 1871 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1872 (hd : (¬ 3 ∣ 1872)) : ∃ q : ℕ, q.Prime ∧ (2 * 1872 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1873 (hd : (¬ 3 ∣ 1873)) : ∃ q : ℕ, q.Prime ∧ (2 * 1873 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1874 (hd : (¬ 3 ∣ 1874)) : ∃ q : ℕ, q.Prime ∧ (2 * 1874 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1875 (hd : (¬ 3 ∣ 1875)) : ∃ q : ℕ, q.Prime ∧ (2 * 1875 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1876 (hd : (¬ 3 ∣ 1876)) : ∃ q : ℕ, q.Prime ∧ (2 * 1876 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1877 (hd : (¬ 3 ∣ 1877)) : ∃ q : ℕ, q.Prime ∧ (2 * 1877 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1878 (hd : (¬ 3 ∣ 1878)) : ∃ q : ℕ, q.Prime ∧ (2 * 1878 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1879 (hd : (¬ 3 ∣ 1879)) : ∃ q : ℕ, q.Prime ∧ (2 * 1879 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1880 (hd : (¬ 3 ∣ 1880)) : ∃ q : ℕ, q.Prime ∧ (2 * 1880 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1881 (hd : (¬ 3 ∣ 1881)) : ∃ q : ℕ, q.Prime ∧ (2 * 1881 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1882 (hd : (¬ 3 ∣ 1882)) : ∃ q : ℕ, q.Prime ∧ (2 * 1882 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1883 (hd : (¬ 3 ∣ 1883)) : ∃ q : ℕ, q.Prime ∧ (2 * 1883 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1884 (hd : (¬ 3 ∣ 1884)) : ∃ q : ℕ, q.Prime ∧ (2 * 1884 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1885 (hd : (¬ 3 ∣ 1885)) : ∃ q : ℕ, q.Prime ∧ (2 * 1885 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1886 (hd : (¬ 3 ∣ 1886)) : ∃ q : ℕ, q.Prime ∧ (2 * 1886 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1887 (hd : (¬ 3 ∣ 1887)) : ∃ q : ℕ, q.Prime ∧ (2 * 1887 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1888 (hd : (¬ 3 ∣ 1888)) : ∃ q : ℕ, q.Prime ∧ (2 * 1888 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1889 (hd : (¬ 3 ∣ 1889)) : ∃ q : ℕ, q.Prime ∧ (2 * 1889 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1890 (hd : (¬ 3 ∣ 1890)) : ∃ q : ℕ, q.Prime ∧ (2 * 1890 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1891 (hd : (¬ 3 ∣ 1891)) : ∃ q : ℕ, q.Prime ∧ (2 * 1891 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1892 (hd : (¬ 3 ∣ 1892)) : ∃ q : ℕ, q.Prime ∧ (2 * 1892 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1893 (hd : (¬ 3 ∣ 1893)) : ∃ q : ℕ, q.Prime ∧ (2 * 1893 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1894 (hd : (¬ 3 ∣ 1894)) : ∃ q : ℕ, q.Prime ∧ (2 * 1894 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1895 (hd : (¬ 3 ∣ 1895)) : ∃ q : ℕ, q.Prime ∧ (2 * 1895 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1896 (hd : (¬ 3 ∣ 1896)) : ∃ q : ℕ, q.Prime ∧ (2 * 1896 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1897 (hd : (¬ 3 ∣ 1897)) : ∃ q : ℕ, q.Prime ∧ (2 * 1897 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1898 (hd : (¬ 3 ∣ 1898)) : ∃ q : ℕ, q.Prime ∧ (2 * 1898 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1899 (hd : (¬ 3 ∣ 1899)) : ∃ q : ℕ, q.Prime ∧ (2 * 1899 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1900 (hd : (¬ 3 ∣ 1900)) : ∃ q : ℕ, q.Prime ∧ (2 * 1900 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1901 (hd : (¬ 3 ∣ 1901)) : ∃ q : ℕ, q.Prime ∧ (2 * 1901 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1902 (hd : (¬ 3 ∣ 1902)) : ∃ q : ℕ, q.Prime ∧ (2 * 1902 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1903 (hd : (¬ 3 ∣ 1903)) : ∃ q : ℕ, q.Prime ∧ (2 * 1903 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1904 (hd : (¬ 3 ∣ 1904)) : ∃ q : ℕ, q.Prime ∧ (2 * 1904 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1905 (hd : (¬ 3 ∣ 1905)) : ∃ q : ℕ, q.Prime ∧ (2 * 1905 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1906 (hd : (¬ 3 ∣ 1906)) : ∃ q : ℕ, q.Prime ∧ (2 * 1906 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1907 (hd : (¬ 3 ∣ 1907)) : ∃ q : ℕ, q.Prime ∧ (2 * 1907 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1908 (hd : (¬ 3 ∣ 1908)) : ∃ q : ℕ, q.Prime ∧ (2 * 1908 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1909 (hd : (¬ 3 ∣ 1909)) : ∃ q : ℕ, q.Prime ∧ (2 * 1909 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1910 (hd : (¬ 3 ∣ 1910)) : ∃ q : ℕ, q.Prime ∧ (2 * 1910 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1911 (hd : (¬ 3 ∣ 1911)) : ∃ q : ℕ, q.Prime ∧ (2 * 1911 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1912 (hd : (¬ 3 ∣ 1912)) : ∃ q : ℕ, q.Prime ∧ (2 * 1912 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1913 (hd : (¬ 3 ∣ 1913)) : ∃ q : ℕ, q.Prime ∧ (2 * 1913 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1914 (hd : (¬ 3 ∣ 1914)) : ∃ q : ℕ, q.Prime ∧ (2 * 1914 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1915 (hd : (¬ 3 ∣ 1915)) : ∃ q : ℕ, q.Prime ∧ (2 * 1915 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1916 (hd : (¬ 3 ∣ 1916)) : ∃ q : ℕ, q.Prime ∧ (2 * 1916 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1917 (hd : (¬ 3 ∣ 1917)) : ∃ q : ℕ, q.Prime ∧ (2 * 1917 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1918 (hd : (¬ 3 ∣ 1918)) : ∃ q : ℕ, q.Prime ∧ (2 * 1918 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1919 (hd : (¬ 3 ∣ 1919)) : ∃ q : ℕ, q.Prime ∧ (2 * 1919 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1920 (hd : (¬ 3 ∣ 1920)) : ∃ q : ℕ, q.Prime ∧ (2 * 1920 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1921 (hd : (¬ 3 ∣ 1921)) : ∃ q : ℕ, q.Prime ∧ (2 * 1921 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1922 (hd : (¬ 3 ∣ 1922)) : ∃ q : ℕ, q.Prime ∧ (2 * 1922 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1923 (hd : (¬ 3 ∣ 1923)) : ∃ q : ℕ, q.Prime ∧ (2 * 1923 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1924 (hd : (¬ 3 ∣ 1924)) : ∃ q : ℕ, q.Prime ∧ (2 * 1924 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1925 (hd : (¬ 3 ∣ 1925)) : ∃ q : ℕ, q.Prime ∧ (2 * 1925 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1926 (hd : (¬ 3 ∣ 1926)) : ∃ q : ℕ, q.Prime ∧ (2 * 1926 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1927 (hd : (¬ 3 ∣ 1927)) : ∃ q : ℕ, q.Prime ∧ (2 * 1927 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1928 (hd : (¬ 3 ∣ 1928)) : ∃ q : ℕ, q.Prime ∧ (2 * 1928 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1929 (hd : (¬ 3 ∣ 1929)) : ∃ q : ℕ, q.Prime ∧ (2 * 1929 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1930 (hd : (¬ 3 ∣ 1930)) : ∃ q : ℕ, q.Prime ∧ (2 * 1930 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1931 (hd : (¬ 3 ∣ 1931)) : ∃ q : ℕ, q.Prime ∧ (2 * 1931 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1932 (hd : (¬ 3 ∣ 1932)) : ∃ q : ℕ, q.Prime ∧ (2 * 1932 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1933 (hd : (¬ 3 ∣ 1933)) : ∃ q : ℕ, q.Prime ∧ (2 * 1933 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1934 (hd : (¬ 3 ∣ 1934)) : ∃ q : ℕ, q.Prime ∧ (2 * 1934 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1935 (hd : (¬ 3 ∣ 1935)) : ∃ q : ℕ, q.Prime ∧ (2 * 1935 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1936 (hd : (¬ 3 ∣ 1936)) : ∃ q : ℕ, q.Prime ∧ (2 * 1936 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1937 (hd : (¬ 3 ∣ 1937)) : ∃ q : ℕ, q.Prime ∧ (2 * 1937 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1938 (hd : (¬ 3 ∣ 1938)) : ∃ q : ℕ, q.Prime ∧ (2 * 1938 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1939 (hd : (¬ 3 ∣ 1939)) : ∃ q : ℕ, q.Prime ∧ (2 * 1939 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1940 (hd : (¬ 3 ∣ 1940)) : ∃ q : ℕ, q.Prime ∧ (2 * 1940 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1941 (hd : (¬ 3 ∣ 1941)) : ∃ q : ℕ, q.Prime ∧ (2 * 1941 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1942 (hd : (¬ 3 ∣ 1942)) : ∃ q : ℕ, q.Prime ∧ (2 * 1942 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1943 (hd : (¬ 3 ∣ 1943)) : ∃ q : ℕ, q.Prime ∧ (2 * 1943 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1944 (hd : (¬ 3 ∣ 1944)) : ∃ q : ℕ, q.Prime ∧ (2 * 1944 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1945 (hd : (¬ 3 ∣ 1945)) : ∃ q : ℕ, q.Prime ∧ (2 * 1945 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1946 (hd : (¬ 3 ∣ 1946)) : ∃ q : ℕ, q.Prime ∧ (2 * 1946 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1947 (hd : (¬ 3 ∣ 1947)) : ∃ q : ℕ, q.Prime ∧ (2 * 1947 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1948 (hd : (¬ 3 ∣ 1948)) : ∃ q : ℕ, q.Prime ∧ (2 * 1948 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1949 (hd : (¬ 3 ∣ 1949)) : ∃ q : ℕ, q.Prime ∧ (2 * 1949 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1950 (hd : (¬ 3 ∣ 1950)) : ∃ q : ℕ, q.Prime ∧ (2 * 1950 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1951 (hd : (¬ 3 ∣ 1951)) : ∃ q : ℕ, q.Prime ∧ (2 * 1951 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1952 (hd : (¬ 3 ∣ 1952)) : ∃ q : ℕ, q.Prime ∧ (2 * 1952 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1953 (hd : (¬ 3 ∣ 1953)) : ∃ q : ℕ, q.Prime ∧ (2 * 1953 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1954 (hd : (¬ 3 ∣ 1954)) : ∃ q : ℕ, q.Prime ∧ (2 * 1954 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1955 (hd : (¬ 3 ∣ 1955)) : ∃ q : ℕ, q.Prime ∧ (2 * 1955 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1956 (hd : (¬ 3 ∣ 1956)) : ∃ q : ℕ, q.Prime ∧ (2 * 1956 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1957 (hd : (¬ 3 ∣ 1957)) : ∃ q : ℕ, q.Prime ∧ (2 * 1957 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1958 (hd : (¬ 3 ∣ 1958)) : ∃ q : ℕ, q.Prime ∧ (2 * 1958 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1959 (hd : (¬ 3 ∣ 1959)) : ∃ q : ℕ, q.Prime ∧ (2 * 1959 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1960 (hd : (¬ 3 ∣ 1960)) : ∃ q : ℕ, q.Prime ∧ (2 * 1960 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1961 (hd : (¬ 3 ∣ 1961)) : ∃ q : ℕ, q.Prime ∧ (2 * 1961 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1962 (hd : (¬ 3 ∣ 1962)) : ∃ q : ℕ, q.Prime ∧ (2 * 1962 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1963 (hd : (¬ 3 ∣ 1963)) : ∃ q : ℕ, q.Prime ∧ (2 * 1963 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1964 (hd : (¬ 3 ∣ 1964)) : ∃ q : ℕ, q.Prime ∧ (2 * 1964 - q * 9).Prime :=
  ⟨41, by norm_num, by norm_num⟩
private theorem exists_1965 (hd : (¬ 3 ∣ 1965)) : ∃ q : ℕ, q.Prime ∧ (2 * 1965 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1966 (hd : (¬ 3 ∣ 1966)) : ∃ q : ℕ, q.Prime ∧ (2 * 1966 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1967 (hd : (¬ 3 ∣ 1967)) : ∃ q : ℕ, q.Prime ∧ (2 * 1967 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1968 (hd : (¬ 3 ∣ 1968)) : ∃ q : ℕ, q.Prime ∧ (2 * 1968 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1969 (hd : (¬ 3 ∣ 1969)) : ∃ q : ℕ, q.Prime ∧ (2 * 1969 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1970 (hd : (¬ 3 ∣ 1970)) : ∃ q : ℕ, q.Prime ∧ (2 * 1970 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1971 (hd : (¬ 3 ∣ 1971)) : ∃ q : ℕ, q.Prime ∧ (2 * 1971 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1972 (hd : (¬ 3 ∣ 1972)) : ∃ q : ℕ, q.Prime ∧ (2 * 1972 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1973 (hd : (¬ 3 ∣ 1973)) : ∃ q : ℕ, q.Prime ∧ (2 * 1973 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1974 (hd : (¬ 3 ∣ 1974)) : ∃ q : ℕ, q.Prime ∧ (2 * 1974 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1975 (hd : (¬ 3 ∣ 1975)) : ∃ q : ℕ, q.Prime ∧ (2 * 1975 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1976 (hd : (¬ 3 ∣ 1976)) : ∃ q : ℕ, q.Prime ∧ (2 * 1976 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1977 (hd : (¬ 3 ∣ 1977)) : ∃ q : ℕ, q.Prime ∧ (2 * 1977 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1978 (hd : (¬ 3 ∣ 1978)) : ∃ q : ℕ, q.Prime ∧ (2 * 1978 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1979 (hd : (¬ 3 ∣ 1979)) : ∃ q : ℕ, q.Prime ∧ (2 * 1979 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1980 (hd : (¬ 3 ∣ 1980)) : ∃ q : ℕ, q.Prime ∧ (2 * 1980 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1981 (hd : (¬ 3 ∣ 1981)) : ∃ q : ℕ, q.Prime ∧ (2 * 1981 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1982 (hd : (¬ 3 ∣ 1982)) : ∃ q : ℕ, q.Prime ∧ (2 * 1982 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1983 (hd : (¬ 3 ∣ 1983)) : ∃ q : ℕ, q.Prime ∧ (2 * 1983 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1984 (hd : (¬ 3 ∣ 1984)) : ∃ q : ℕ, q.Prime ∧ (2 * 1984 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1985 (hd : (¬ 3 ∣ 1985)) : ∃ q : ℕ, q.Prime ∧ (2 * 1985 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1986 (hd : (¬ 3 ∣ 1986)) : ∃ q : ℕ, q.Prime ∧ (2 * 1986 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1987 (hd : (¬ 3 ∣ 1987)) : ∃ q : ℕ, q.Prime ∧ (2 * 1987 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1988 (hd : (¬ 3 ∣ 1988)) : ∃ q : ℕ, q.Prime ∧ (2 * 1988 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1989 (hd : (¬ 3 ∣ 1989)) : ∃ q : ℕ, q.Prime ∧ (2 * 1989 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1990 (hd : (¬ 3 ∣ 1990)) : ∃ q : ℕ, q.Prime ∧ (2 * 1990 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1991 (hd : (¬ 3 ∣ 1991)) : ∃ q : ℕ, q.Prime ∧ (2 * 1991 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1992 (hd : (¬ 3 ∣ 1992)) : ∃ q : ℕ, q.Prime ∧ (2 * 1992 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1993 (hd : (¬ 3 ∣ 1993)) : ∃ q : ℕ, q.Prime ∧ (2 * 1993 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1994 (hd : (¬ 3 ∣ 1994)) : ∃ q : ℕ, q.Prime ∧ (2 * 1994 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1995 (hd : (¬ 3 ∣ 1995)) : ∃ q : ℕ, q.Prime ∧ (2 * 1995 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1996 (hd : (¬ 3 ∣ 1996)) : ∃ q : ℕ, q.Prime ∧ (2 * 1996 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1997 (hd : (¬ 3 ∣ 1997)) : ∃ q : ℕ, q.Prime ∧ (2 * 1997 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1998 (hd : (¬ 3 ∣ 1998)) : ∃ q : ℕ, q.Prime ∧ (2 * 1998 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1999 (hd : (¬ 3 ∣ 1999)) : ∃ q : ℕ, q.Prime ∧ (2 * 1999 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_2000 (hd : (¬ 3 ∣ 2000)) : ∃ q : ℕ, q.Prime ∧ (2 * 2000 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩

private theorem block_1851_1875 (m : ℕ) (hlo : 1851 ≤ m) (hhi : m ≤ 1875) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1851 h0
  · exact exists_1852 h0
  · exact exists_1853 h0
  · exact exists_1854 h0
  · exact exists_1855 h0
  · exact exists_1856 h0
  · exact exists_1857 h0
  · exact exists_1858 h0
  · exact exists_1859 h0
  · exact exists_1860 h0
  · exact exists_1861 h0
  · exact exists_1862 h0
  · exact exists_1863 h0
  · exact exists_1864 h0
  · exact exists_1865 h0
  · exact exists_1866 h0
  · exact exists_1867 h0
  · exact exists_1868 h0
  · exact exists_1869 h0
  · exact exists_1870 h0
  · exact exists_1871 h0
  · exact exists_1872 h0
  · exact exists_1873 h0
  · exact exists_1874 h0
  · exact exists_1875 h0
private theorem block_1876_1900 (m : ℕ) (hlo : 1876 ≤ m) (hhi : m ≤ 1900) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1876 h0
  · exact exists_1877 h0
  · exact exists_1878 h0
  · exact exists_1879 h0
  · exact exists_1880 h0
  · exact exists_1881 h0
  · exact exists_1882 h0
  · exact exists_1883 h0
  · exact exists_1884 h0
  · exact exists_1885 h0
  · exact exists_1886 h0
  · exact exists_1887 h0
  · exact exists_1888 h0
  · exact exists_1889 h0
  · exact exists_1890 h0
  · exact exists_1891 h0
  · exact exists_1892 h0
  · exact exists_1893 h0
  · exact exists_1894 h0
  · exact exists_1895 h0
  · exact exists_1896 h0
  · exact exists_1897 h0
  · exact exists_1898 h0
  · exact exists_1899 h0
  · exact exists_1900 h0
private theorem block_1901_1925 (m : ℕ) (hlo : 1901 ≤ m) (hhi : m ≤ 1925) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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
private theorem block_1926_1950 (m : ℕ) (hlo : 1926 ≤ m) (hhi : m ≤ 1950) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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
private theorem block_1951_1975 (m : ℕ) (hlo : 1951 ≤ m) (hhi : m ≤ 1975) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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
private theorem block_1976_2000 (m : ℕ) (hlo : 1976 ≤ m) (hhi : m ≤ 2000) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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

private theorem of_range (m : ℕ) (hlo : 1851 ≤ m) (hN : m ≤ 2000) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  rcases Nat.lt_or_ge m 1876 with h1876 | h1876
  · exact block_1851_1875 m hlo (Nat.lt_succ_iff.mp h1876) h0
  rcases Nat.lt_or_ge m 1901 with h1901 | h1901
  · exact block_1876_1900 m h1876 (Nat.lt_succ_iff.mp h1901) h0
  rcases Nat.lt_or_ge m 1926 with h1926 | h1926
  · exact block_1901_1925 m h1901 (Nat.lt_succ_iff.mp h1926) h0
  rcases Nat.lt_or_ge m 1951 with h1951 | h1951
  · exact block_1926_1950 m h1926 (Nat.lt_succ_iff.mp h1951) h0
  rcases Nat.lt_or_ge m 1976 with h1976 | h1976
  · exact block_1951_1975 m h1951 (Nat.lt_succ_iff.mp h1976) h0
  exact block_1976_2000 m h1976 hN h0

def H1 : Prop := ∀ m : ℕ, 1850 < m → m ≤ 2000 → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop := ∀ m : ℕ, 2000 < m → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1851 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 2000
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
