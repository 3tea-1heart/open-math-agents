import OMAReductions.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256119.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1970 (cases in [1821, 1970]). -/

namespace OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1821 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1821 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1822 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1822 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1823 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1823 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1824 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1824 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1825 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1825 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1153, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1826 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1826 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨461, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1827 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1827 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨877, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1828 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1828 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨463, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1829 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1829 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1830 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1830 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1831 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1831 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨181, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1832 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1832 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨467, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1833 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1833 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨281, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1834 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1834 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1835 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1835 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨283, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1836 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1836 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨379, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1837 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1837 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨647, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1838 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1838 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨811, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1839 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1839 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨563, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1840 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1840 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1841 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1841 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1842 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1842 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1291, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1843 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1843 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨193, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1844 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1844 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨479, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1845 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1845 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨293, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1846 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1846 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1847 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1847 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1848 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1848 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨97, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1849 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1849 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨199, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1850 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1850 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨743, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1851 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1851 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨661, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1852 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1852 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1853 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1853 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨577, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1854 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1854 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨103, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1855 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1855 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -35, by norm_num⟩
private theorem exists_1856 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1856 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨491, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1857 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1857 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨907, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1858 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1858 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1859 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1859 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨307, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1860 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1860 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1861 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1861 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨211, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1862 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1862 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1863 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1863 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1864 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1864 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1865 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1865 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1866 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1866 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1867 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1867 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨677, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1868 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1868 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1869 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1869 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1870 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1870 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1319, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1871 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1871 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1429, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1872 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1872 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1873 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1873 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨223, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1874 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1874 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1875 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1875 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨599, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1876 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1876 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨419, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1877 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1877 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨227, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1878 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1878 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1879 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1879 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨229, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1880 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1880 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨773, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1881 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1881 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨691, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1882 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1882 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1883 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1883 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1884 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1884 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨29, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1885 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1885 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1009, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1886 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1886 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨31, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1887 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1887 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨937, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1888 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1888 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1889 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1889 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨239, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1890 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1890 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨139, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1891 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1891 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨241, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1892 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1892 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨37, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1893 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1893 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨617, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1894 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1894 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨787, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1895 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1895 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨619, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1896 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1896 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨41, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1897 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1897 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨947, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1898 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1898 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨43, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1899 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1899 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1900 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1900 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1901 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1901 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨251, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1902 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1902 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1903 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1903 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨953, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1904 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1904 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨797, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1905 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1905 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1906 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1906 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨449, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1907 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1907 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1908 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1908 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1909 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1909 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨719, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1910 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1910 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨883, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1911 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1911 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1912 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1912 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨547, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1913 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1913 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨263, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1914 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1914 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1915 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1915 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1039, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1916 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1916 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1917 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1917 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨641, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1918 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1918 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1919 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1919 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1920 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1920 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨463, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1921 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1921 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨271, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1922 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1922 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1923 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1923 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨647, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1924 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1924 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1925 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1925 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨373, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1926 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1926 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1927 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1927 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨277, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1928 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1928 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1929 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1929 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨653, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1930 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1930 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1931 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1931 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨281, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1932 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1932 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨181, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1933 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1933 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨283, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1934 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1934 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1935 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1935 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1936 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1936 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨479, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1937 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1937 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨661, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1938 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1938 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1939 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1939 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1063, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1940 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1940 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1753, Or.inr ⟨by norm_num, by decide⟩, -11, by norm_num⟩
private theorem exists_1941 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1941 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1942 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1942 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1943 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1943 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨293, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1944 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1944 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1945 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1945 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1069, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1946 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1946 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨839, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1947 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1947 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨757, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1948 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1948 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1949 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1949 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨397, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1950 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1950 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨199, Or.inr ⟨by norm_num, by decide⟩, -34, by norm_num⟩
private theorem exists_1951 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1951 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨761, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1952 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1952 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨97, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1953 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1953 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨by norm_num, by decide⟩, -32, by norm_num⟩
private theorem exists_1954 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1954 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1217, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1955 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1955 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1283, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1956 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1956 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1957 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1957 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨307, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1958 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1958 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨103, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1959 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1959 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨683, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1960 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1960 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨503, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1961 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1961 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1962 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1962 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -36, by norm_num⟩
private theorem exists_1963 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1963 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨by norm_num, by decide⟩, -33, by norm_num⟩
private theorem exists_1964 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1964 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨109, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1965 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1965 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -36, by norm_num⟩
private theorem exists_1966 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1966 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨509, Or.inr ⟨by norm_num, by decide⟩, -31, by norm_num⟩
private theorem exists_1967 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1967 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -36, by norm_num⟩
private theorem exists_1968 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1968 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -35, by norm_num⟩
private theorem exists_1969 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1969 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -36, by norm_num⟩
private theorem exists_1970 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1970 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨863, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩

private theorem block_1821_1845 (n : ℕ) (hlo : 1821 ≤ n) (hhi : n ≤ 1845) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1821
  · exact exists_1822
  · exact exists_1823
  · exact exists_1824
  · exact exists_1825
  · exact exists_1826
  · exact exists_1827
  · exact exists_1828
  · exact exists_1829
  · exact exists_1830
  · exact exists_1831
  · exact exists_1832
  · exact exists_1833
  · exact exists_1834
  · exact exists_1835
  · exact exists_1836
  · exact exists_1837
  · exact exists_1838
  · exact exists_1839
  · exact exists_1840
  · exact exists_1841
  · exact exists_1842
  · exact exists_1843
  · exact exists_1844
  · exact exists_1845
private theorem block_1846_1870 (n : ℕ) (hlo : 1846 ≤ n) (hhi : n ≤ 1870) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1846
  · exact exists_1847
  · exact exists_1848
  · exact exists_1849
  · exact exists_1850
  · exact exists_1851
  · exact exists_1852
  · exact exists_1853
  · exact exists_1854
  · exact exists_1855
  · exact exists_1856
  · exact exists_1857
  · exact exists_1858
  · exact exists_1859
  · exact exists_1860
  · exact exists_1861
  · exact exists_1862
  · exact exists_1863
  · exact exists_1864
  · exact exists_1865
  · exact exists_1866
  · exact exists_1867
  · exact exists_1868
  · exact exists_1869
  · exact exists_1870
private theorem block_1871_1895 (n : ℕ) (hlo : 1871 ≤ n) (hhi : n ≤ 1895) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1871
  · exact exists_1872
  · exact exists_1873
  · exact exists_1874
  · exact exists_1875
  · exact exists_1876
  · exact exists_1877
  · exact exists_1878
  · exact exists_1879
  · exact exists_1880
  · exact exists_1881
  · exact exists_1882
  · exact exists_1883
  · exact exists_1884
  · exact exists_1885
  · exact exists_1886
  · exact exists_1887
  · exact exists_1888
  · exact exists_1889
  · exact exists_1890
  · exact exists_1891
  · exact exists_1892
  · exact exists_1893
  · exact exists_1894
  · exact exists_1895
private theorem block_1896_1920 (n : ℕ) (hlo : 1896 ≤ n) (hhi : n ≤ 1920) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1896
  · exact exists_1897
  · exact exists_1898
  · exact exists_1899
  · exact exists_1900
  · exact exists_1901
  · exact exists_1902
  · exact exists_1903
  · exact exists_1904
  · exact exists_1905
  · exact exists_1906
  · exact exists_1907
  · exact exists_1908
  · exact exists_1909
  · exact exists_1910
  · exact exists_1911
  · exact exists_1912
  · exact exists_1913
  · exact exists_1914
  · exact exists_1915
  · exact exists_1916
  · exact exists_1917
  · exact exists_1918
  · exact exists_1919
  · exact exists_1920
private theorem block_1921_1945 (n : ℕ) (hlo : 1921 ≤ n) (hhi : n ≤ 1945) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1921
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
  · exact exists_1926
  · exact exists_1927
  · exact exists_1928
  · exact exists_1929
  · exact exists_1930
  · exact exists_1931
  · exact exists_1932
  · exact exists_1933
  · exact exists_1934
  · exact exists_1935
  · exact exists_1936
  · exact exists_1937
  · exact exists_1938
  · exact exists_1939
  · exact exists_1940
  · exact exists_1941
  · exact exists_1942
  · exact exists_1943
  · exact exists_1944
  · exact exists_1945
private theorem block_1946_1970 (n : ℕ) (hlo : 1946 ≤ n) (hhi : n ≤ 1970) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1946
  · exact exists_1947
  · exact exists_1948
  · exact exists_1949
  · exact exists_1950
  · exact exists_1951
  · exact exists_1952
  · exact exists_1953
  · exact exists_1954
  · exact exists_1955
  · exact exists_1956
  · exact exists_1957
  · exact exists_1958
  · exact exists_1959
  · exact exists_1960
  · exact exists_1961
  · exact exists_1962
  · exact exists_1963
  · exact exists_1964
  · exact exists_1965
  · exact exists_1966
  · exact exists_1967
  · exact exists_1968
  · exact exists_1969
  · exact exists_1970

private theorem of_range (n : ℕ) (hlo : 1821 ≤ n) (hN : n ≤ 1970) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  rcases Nat.lt_or_ge n 1846 with h1846 | h1846
  · exact block_1821_1845 n hlo (Nat.lt_succ_iff.mp h1846)
  rcases Nat.lt_or_ge n 1871 with h1871 | h1871
  · exact block_1846_1870 n h1846 (Nat.lt_succ_iff.mp h1871)
  rcases Nat.lt_or_ge n 1896 with h1896 | h1896
  · exact block_1871_1895 n h1871 (Nat.lt_succ_iff.mp h1896)
  rcases Nat.lt_or_ge n 1921 with h1921 | h1921
  · exact block_1896_1920 n h1896 (Nat.lt_succ_iff.mp h1921)
  rcases Nat.lt_or_ge n 1946 with h1946 | h1946
  · exact block_1921_1945 n h1921 (Nat.lt_succ_iff.mp h1946)
  exact block_1946_1970 n h1946 hN

def H1 : Prop := ∀ n : ℕ, 1820 < n → n ≤ 1970 → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

def H2 : Prop := ∀ n : ℕ, 1970 < n → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1821 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1970
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
