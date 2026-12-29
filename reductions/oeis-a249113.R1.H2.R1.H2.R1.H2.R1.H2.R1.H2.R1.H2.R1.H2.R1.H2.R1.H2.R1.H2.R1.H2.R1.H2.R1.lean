import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a249113.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1970 (cases in [1821, 1970]). -/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1821 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1821 + k₁ * (k₁ + 1) / 2).Prime ∧ (1821 + k₂ * (k₂ + 1) / 2).Prime ∧ (1821 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1822 + k₁ * (k₁ + 1) / 2).Prime ∧ (1822 + k₂ * (k₂ + 1) / 2).Prime ∧ (1822 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1823 + k₁ * (k₁ + 1) / 2).Prime ∧ (1823 + k₂ * (k₂ + 1) / 2).Prime ∧ (1823 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1824 + k₁ * (k₁ + 1) / 2).Prime ∧ (1824 + k₂ * (k₂ + 1) / 2).Prime ∧ (1824 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 49, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1825 + k₁ * (k₁ + 1) / 2).Prime ∧ (1825 + k₂ * (k₂ + 1) / 2).Prime ∧ (1825 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1826 + k₁ * (k₁ + 1) / 2).Prime ∧ (1826 + k₂ * (k₂ + 1) / 2).Prime ∧ (1826 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1827 + k₁ * (k₁ + 1) / 2).Prime ∧ (1827 + k₂ * (k₂ + 1) / 2).Prime ∧ (1827 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 40, 64, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1828 + k₁ * (k₁ + 1) / 2).Prime ∧ (1828 + k₂ * (k₂ + 1) / 2).Prime ∧ (1828 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1829 + k₁ * (k₁ + 1) / 2).Prime ∧ (1829 + k₂ * (k₂ + 1) / 2).Prime ∧ (1829 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1830 + k₁ * (k₁ + 1) / 2).Prime ∧ (1830 + k₂ * (k₂ + 1) / 2).Prime ∧ (1830 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1831 + k₁ * (k₁ + 1) / 2).Prime ∧ (1831 + k₂ * (k₂ + 1) / 2).Prime ∧ (1831 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1832 + k₁ * (k₁ + 1) / 2).Prime ∧ (1832 + k₂ * (k₂ + 1) / 2).Prime ∧ (1832 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1833 + k₁ * (k₁ + 1) / 2).Prime ∧ (1833 + k₂ * (k₂ + 1) / 2).Prime ∧ (1833 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1834 + k₁ * (k₁ + 1) / 2).Prime ∧ (1834 + k₂ * (k₂ + 1) / 2).Prime ∧ (1834 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 10, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1835 + k₁ * (k₁ + 1) / 2).Prime ∧ (1835 + k₂ * (k₂ + 1) / 2).Prime ∧ (1835 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1836 + k₁ * (k₁ + 1) / 2).Prime ∧ (1836 + k₂ * (k₂ + 1) / 2).Prime ∧ (1836 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 25, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1837 + k₁ * (k₁ + 1) / 2).Prime ∧ (1837 + k₂ * (k₂ + 1) / 2).Prime ∧ (1837 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1838 + k₁ * (k₁ + 1) / 2).Prime ∧ (1838 + k₂ * (k₂ + 1) / 2).Prime ∧ (1838 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨21, 29, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1839 + k₁ * (k₁ + 1) / 2).Prime ∧ (1839 + k₂ * (k₂ + 1) / 2).Prime ∧ (1839 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1840 + k₁ * (k₁ + 1) / 2).Prime ∧ (1840 + k₂ * (k₂ + 1) / 2).Prime ∧ (1840 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1841 + k₁ * (k₁ + 1) / 2).Prime ∧ (1841 + k₂ * (k₂ + 1) / 2).Prime ∧ (1841 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1842 + k₁ * (k₁ + 1) / 2).Prime ∧ (1842 + k₂ * (k₂ + 1) / 2).Prime ∧ (1842 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 34, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1843 + k₁ * (k₁ + 1) / 2).Prime ∧ (1843 + k₂ * (k₂ + 1) / 2).Prime ∧ (1843 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1844 + k₁ * (k₁ + 1) / 2).Prime ∧ (1844 + k₂ * (k₂ + 1) / 2).Prime ∧ (1844 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1845 + k₁ * (k₁ + 1) / 2).Prime ∧ (1845 + k₂ * (k₂ + 1) / 2).Prime ∧ (1845 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1846 + k₁ * (k₁ + 1) / 2).Prime ∧ (1846 + k₂ * (k₂ + 1) / 2).Prime ∧ (1846 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1847 + k₁ * (k₁ + 1) / 2).Prime ∧ (1847 + k₂ * (k₂ + 1) / 2).Prime ∧ (1847 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 35, 44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1848 + k₁ * (k₁ + 1) / 2).Prime ∧ (1848 + k₂ * (k₂ + 1) / 2).Prime ∧ (1848 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨37, 58, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1849 + k₁ * (k₁ + 1) / 2).Prime ∧ (1849 + k₂ * (k₂ + 1) / 2).Prime ∧ (1849 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1850 + k₁ * (k₁ + 1) / 2).Prime ∧ (1850 + k₂ * (k₂ + 1) / 2).Prime ∧ (1850 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1851 + k₁ * (k₁ + 1) / 2).Prime ∧ (1851 + k₂ * (k₂ + 1) / 2).Prime ∧ (1851 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1852 + k₁ * (k₁ + 1) / 2).Prime ∧ (1852 + k₂ * (k₂ + 1) / 2).Prime ∧ (1852 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1853 + k₁ * (k₁ + 1) / 2).Prime ∧ (1853 + k₂ * (k₂ + 1) / 2).Prime ∧ (1853 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1854 + k₁ * (k₁ + 1) / 2).Prime ∧ (1854 + k₂ * (k₂ + 1) / 2).Prime ∧ (1854 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 37, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1855 + k₁ * (k₁ + 1) / 2).Prime ∧ (1855 + k₂ * (k₂ + 1) / 2).Prime ∧ (1855 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1856 + k₁ * (k₁ + 1) / 2).Prime ∧ (1856 + k₂ * (k₂ + 1) / 2).Prime ∧ (1856 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1857 + k₁ * (k₁ + 1) / 2).Prime ∧ (1857 + k₂ * (k₂ + 1) / 2).Prime ∧ (1857 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1858 + k₁ * (k₁ + 1) / 2).Prime ∧ (1858 + k₂ * (k₂ + 1) / 2).Prime ∧ (1858 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1859 + k₁ * (k₁ + 1) / 2).Prime ∧ (1859 + k₂ * (k₂ + 1) / 2).Prime ∧ (1859 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 20, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1860 + k₁ * (k₁ + 1) / 2).Prime ∧ (1860 + k₂ * (k₂ + 1) / 2).Prime ∧ (1860 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1861 + k₁ * (k₁ + 1) / 2).Prime ∧ (1861 + k₂ * (k₂ + 1) / 2).Prime ∧ (1861 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1862 + k₁ * (k₁ + 1) / 2).Prime ∧ (1862 + k₂ * (k₂ + 1) / 2).Prime ∧ (1862 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1863 + k₁ * (k₁ + 1) / 2).Prime ∧ (1863 + k₂ * (k₂ + 1) / 2).Prime ∧ (1863 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1864 + k₁ * (k₁ + 1) / 2).Prime ∧ (1864 + k₂ * (k₂ + 1) / 2).Prime ∧ (1864 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1865 + k₁ * (k₁ + 1) / 2).Prime ∧ (1865 + k₂ * (k₂ + 1) / 2).Prime ∧ (1865 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1866 + k₁ * (k₁ + 1) / 2).Prime ∧ (1866 + k₂ * (k₂ + 1) / 2).Prime ∧ (1866 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 73, 85, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1867 + k₁ * (k₁ + 1) / 2).Prime ∧ (1867 + k₂ * (k₂ + 1) / 2).Prime ∧ (1867 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1868 + k₁ * (k₁ + 1) / 2).Prime ∧ (1868 + k₂ * (k₂ + 1) / 2).Prime ∧ (1868 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1869 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1869 + k₁ * (k₁ + 1) / 2).Prime ∧ (1869 + k₂ * (k₂ + 1) / 2).Prime ∧ (1869 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 40, 115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1870 + k₁ * (k₁ + 1) / 2).Prime ∧ (1870 + k₂ * (k₂ + 1) / 2).Prime ∧ (1870 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1871 + k₁ * (k₁ + 1) / 2).Prime ∧ (1871 + k₂ * (k₂ + 1) / 2).Prime ∧ (1871 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1872 + k₁ * (k₁ + 1) / 2).Prime ∧ (1872 + k₂ * (k₂ + 1) / 2).Prime ∧ (1872 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 34, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1873 + k₁ * (k₁ + 1) / 2).Prime ∧ (1873 + k₂ * (k₂ + 1) / 2).Prime ∧ (1873 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1874 + k₁ * (k₁ + 1) / 2).Prime ∧ (1874 + k₂ * (k₂ + 1) / 2).Prime ∧ (1874 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1875 + k₁ * (k₁ + 1) / 2).Prime ∧ (1875 + k₂ * (k₂ + 1) / 2).Prime ∧ (1875 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1876 + k₁ * (k₁ + 1) / 2).Prime ∧ (1876 + k₂ * (k₂ + 1) / 2).Prime ∧ (1876 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1877 + k₁ * (k₁ + 1) / 2).Prime ∧ (1877 + k₂ * (k₂ + 1) / 2).Prime ∧ (1877 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1878 + k₁ * (k₁ + 1) / 2).Prime ∧ (1878 + k₂ * (k₂ + 1) / 2).Prime ∧ (1878 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1879 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1879 + k₁ * (k₁ + 1) / 2).Prime ∧ (1879 + k₂ * (k₂ + 1) / 2).Prime ∧ (1879 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1880 + k₁ * (k₁ + 1) / 2).Prime ∧ (1880 + k₂ * (k₂ + 1) / 2).Prime ∧ (1880 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 21, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1881 + k₁ * (k₁ + 1) / 2).Prime ∧ (1881 + k₂ * (k₂ + 1) / 2).Prime ∧ (1881 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1882 + k₁ * (k₁ + 1) / 2).Prime ∧ (1882 + k₂ * (k₂ + 1) / 2).Prime ∧ (1882 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1883 + k₁ * (k₁ + 1) / 2).Prime ∧ (1883 + k₂ * (k₂ + 1) / 2).Prime ∧ (1883 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1884 + k₁ * (k₁ + 1) / 2).Prime ∧ (1884 + k₂ * (k₂ + 1) / 2).Prime ∧ (1884 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 49, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1885 + k₁ * (k₁ + 1) / 2).Prime ∧ (1885 + k₂ * (k₂ + 1) / 2).Prime ∧ (1885 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1886 + k₁ * (k₁ + 1) / 2).Prime ∧ (1886 + k₂ * (k₂ + 1) / 2).Prime ∧ (1886 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1887 + k₁ * (k₁ + 1) / 2).Prime ∧ (1887 + k₂ * (k₂ + 1) / 2).Prime ∧ (1887 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 31, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1888 + k₁ * (k₁ + 1) / 2).Prime ∧ (1888 + k₂ * (k₂ + 1) / 2).Prime ∧ (1888 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1889 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1889 + k₁ * (k₁ + 1) / 2).Prime ∧ (1889 + k₂ * (k₂ + 1) / 2).Prime ∧ (1889 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 27, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1890 + k₁ * (k₁ + 1) / 2).Prime ∧ (1890 + k₂ * (k₂ + 1) / 2).Prime ∧ (1890 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1891 + k₁ * (k₁ + 1) / 2).Prime ∧ (1891 + k₂ * (k₂ + 1) / 2).Prime ∧ (1891 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 15, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1892 + k₁ * (k₁ + 1) / 2).Prime ∧ (1892 + k₂ * (k₂ + 1) / 2).Prime ∧ (1892 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1893 + k₁ * (k₁ + 1) / 2).Prime ∧ (1893 + k₂ * (k₂ + 1) / 2).Prime ∧ (1893 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1894 + k₁ * (k₁ + 1) / 2).Prime ∧ (1894 + k₂ * (k₂ + 1) / 2).Prime ∧ (1894 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 14, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1895 + k₁ * (k₁ + 1) / 2).Prime ∧ (1895 + k₂ * (k₂ + 1) / 2).Prime ∧ (1895 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1896 + k₁ * (k₁ + 1) / 2).Prime ∧ (1896 + k₂ * (k₂ + 1) / 2).Prime ∧ (1896 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1897 + k₁ * (k₁ + 1) / 2).Prime ∧ (1897 + k₂ * (k₂ + 1) / 2).Prime ∧ (1897 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1898 + k₁ * (k₁ + 1) / 2).Prime ∧ (1898 + k₂ * (k₂ + 1) / 2).Prime ∧ (1898 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1899 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1899 + k₁ * (k₁ + 1) / 2).Prime ∧ (1899 + k₂ * (k₂ + 1) / 2).Prime ∧ (1899 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 40, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1900 + k₁ * (k₁ + 1) / 2).Prime ∧ (1900 + k₂ * (k₂ + 1) / 2).Prime ∧ (1900 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 17, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1901 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1901 + k₁ * (k₁ + 1) / 2).Prime ∧ (1901 + k₂ * (k₂ + 1) / 2).Prime ∧ (1901 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1902 + k₁ * (k₁ + 1) / 2).Prime ∧ (1902 + k₂ * (k₂ + 1) / 2).Prime ∧ (1902 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 58, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1903 + k₁ * (k₁ + 1) / 2).Prime ∧ (1903 + k₂ * (k₂ + 1) / 2).Prime ∧ (1903 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1904 + k₁ * (k₁ + 1) / 2).Prime ∧ (1904 + k₂ * (k₂ + 1) / 2).Prime ∧ (1904 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1905 + k₁ * (k₁ + 1) / 2).Prime ∧ (1905 + k₂ * (k₂ + 1) / 2).Prime ∧ (1905 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1906 + k₁ * (k₁ + 1) / 2).Prime ∧ (1906 + k₂ * (k₂ + 1) / 2).Prime ∧ (1906 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1907 + k₁ * (k₁ + 1) / 2).Prime ∧ (1907 + k₂ * (k₂ + 1) / 2).Prime ∧ (1907 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1908 + k₁ * (k₁ + 1) / 2).Prime ∧ (1908 + k₂ * (k₂ + 1) / 2).Prime ∧ (1908 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1909 + k₁ * (k₁ + 1) / 2).Prime ∧ (1909 + k₂ * (k₂ + 1) / 2).Prime ∧ (1909 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1910 + k₁ * (k₁ + 1) / 2).Prime ∧ (1910 + k₂ * (k₂ + 1) / 2).Prime ∧ (1910 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1911 + k₁ * (k₁ + 1) / 2).Prime ∧ (1911 + k₂ * (k₂ + 1) / 2).Prime ∧ (1911 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨40, 43, 88, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1912 + k₁ * (k₁ + 1) / 2).Prime ∧ (1912 + k₂ * (k₂ + 1) / 2).Prime ∧ (1912 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1913 + k₁ * (k₁ + 1) / 2).Prime ∧ (1913 + k₂ * (k₂ + 1) / 2).Prime ∧ (1913 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1914 + k₁ * (k₁ + 1) / 2).Prime ∧ (1914 + k₂ * (k₂ + 1) / 2).Prime ∧ (1914 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 37, 85, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1915 + k₁ * (k₁ + 1) / 2).Prime ∧ (1915 + k₂ * (k₂ + 1) / 2).Prime ∧ (1915 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1916 + k₁ * (k₁ + 1) / 2).Prime ∧ (1916 + k₂ * (k₂ + 1) / 2).Prime ∧ (1916 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1917 + k₁ * (k₁ + 1) / 2).Prime ∧ (1917 + k₂ * (k₂ + 1) / 2).Prime ∧ (1917 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 55, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1918 + k₁ * (k₁ + 1) / 2).Prime ∧ (1918 + k₂ * (k₂ + 1) / 2).Prime ∧ (1918 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1919 + k₁ * (k₁ + 1) / 2).Prime ∧ (1919 + k₂ * (k₂ + 1) / 2).Prime ∧ (1919 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1920 + k₁ * (k₁ + 1) / 2).Prime ∧ (1920 + k₂ * (k₂ + 1) / 2).Prime ∧ (1920 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 46, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1921 + k₁ * (k₁ + 1) / 2).Prime ∧ (1921 + k₂ * (k₂ + 1) / 2).Prime ∧ (1921 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1922 + k₁ * (k₁ + 1) / 2).Prime ∧ (1922 + k₂ * (k₂ + 1) / 2).Prime ∧ (1922 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 21, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1923 + k₁ * (k₁ + 1) / 2).Prime ∧ (1923 + k₂ * (k₂ + 1) / 2).Prime ∧ (1923 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1924 + k₁ * (k₁ + 1) / 2).Prime ∧ (1924 + k₂ * (k₂ + 1) / 2).Prime ∧ (1924 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 14, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1925 + k₁ * (k₁ + 1) / 2).Prime ∧ (1925 + k₂ * (k₂ + 1) / 2).Prime ∧ (1925 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1926 + k₁ * (k₁ + 1) / 2).Prime ∧ (1926 + k₂ * (k₂ + 1) / 2).Prime ∧ (1926 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1927 + k₁ * (k₁ + 1) / 2).Prime ∧ (1927 + k₂ * (k₂ + 1) / 2).Prime ∧ (1927 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1928 + k₁ * (k₁ + 1) / 2).Prime ∧ (1928 + k₂ * (k₂ + 1) / 2).Prime ∧ (1928 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1929 + k₁ * (k₁ + 1) / 2).Prime ∧ (1929 + k₂ * (k₂ + 1) / 2).Prime ∧ (1929 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨40, 52, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1930 + k₁ * (k₁ + 1) / 2).Prime ∧ (1930 + k₂ * (k₂ + 1) / 2).Prime ∧ (1930 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1931 + k₁ * (k₁ + 1) / 2).Prime ∧ (1931 + k₂ * (k₂ + 1) / 2).Prime ∧ (1931 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1932 + k₁ * (k₁ + 1) / 2).Prime ∧ (1932 + k₂ * (k₂ + 1) / 2).Prime ∧ (1932 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1933 + k₁ * (k₁ + 1) / 2).Prime ∧ (1933 + k₂ * (k₂ + 1) / 2).Prime ∧ (1933 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1934 + k₁ * (k₁ + 1) / 2).Prime ∧ (1934 + k₂ * (k₂ + 1) / 2).Prime ∧ (1934 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1935 + k₁ * (k₁ + 1) / 2).Prime ∧ (1935 + k₂ * (k₂ + 1) / 2).Prime ∧ (1935 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 52, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1936 + k₁ * (k₁ + 1) / 2).Prime ∧ (1936 + k₂ * (k₂ + 1) / 2).Prime ∧ (1936 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1937 + k₁ * (k₁ + 1) / 2).Prime ∧ (1937 + k₂ * (k₂ + 1) / 2).Prime ∧ (1937 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1938 + k₁ * (k₁ + 1) / 2).Prime ∧ (1938 + k₂ * (k₂ + 1) / 2).Prime ∧ (1938 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1939 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1939 + k₁ * (k₁ + 1) / 2).Prime ∧ (1939 + k₂ * (k₂ + 1) / 2).Prime ∧ (1939 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1940 + k₁ * (k₁ + 1) / 2).Prime ∧ (1940 + k₂ * (k₂ + 1) / 2).Prime ∧ (1940 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨18, 41, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1941 + k₁ * (k₁ + 1) / 2).Prime ∧ (1941 + k₂ * (k₂ + 1) / 2).Prime ∧ (1941 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1942 + k₁ * (k₁ + 1) / 2).Prime ∧ (1942 + k₂ * (k₂ + 1) / 2).Prime ∧ (1942 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1943 + k₁ * (k₁ + 1) / 2).Prime ∧ (1943 + k₂ * (k₂ + 1) / 2).Prime ∧ (1943 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1944 + k₁ * (k₁ + 1) / 2).Prime ∧ (1944 + k₂ * (k₂ + 1) / 2).Prime ∧ (1944 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1945 + k₁ * (k₁ + 1) / 2).Prime ∧ (1945 + k₂ * (k₂ + 1) / 2).Prime ∧ (1945 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1946 + k₁ * (k₁ + 1) / 2).Prime ∧ (1946 + k₂ * (k₂ + 1) / 2).Prime ∧ (1946 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 17, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1947 + k₁ * (k₁ + 1) / 2).Prime ∧ (1947 + k₂ * (k₂ + 1) / 2).Prime ∧ (1947 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1948 + k₁ * (k₁ + 1) / 2).Prime ∧ (1948 + k₂ * (k₂ + 1) / 2).Prime ∧ (1948 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1949 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1949 + k₁ * (k₁ + 1) / 2).Prime ∧ (1949 + k₂ * (k₂ + 1) / 2).Prime ∧ (1949 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1950 + k₁ * (k₁ + 1) / 2).Prime ∧ (1950 + k₂ * (k₂ + 1) / 2).Prime ∧ (1950 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1951 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1951 + k₁ * (k₁ + 1) / 2).Prime ∧ (1951 + k₂ * (k₂ + 1) / 2).Prime ∧ (1951 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1952 + k₁ * (k₁ + 1) / 2).Prime ∧ (1952 + k₂ * (k₂ + 1) / 2).Prime ∧ (1952 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1953 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1953 + k₁ * (k₁ + 1) / 2).Prime ∧ (1953 + k₂ * (k₂ + 1) / 2).Prime ∧ (1953 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1954 + k₁ * (k₁ + 1) / 2).Prime ∧ (1954 + k₂ * (k₂ + 1) / 2).Prime ∧ (1954 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 22, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1955 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1955 + k₁ * (k₁ + 1) / 2).Prime ∧ (1955 + k₂ * (k₂ + 1) / 2).Prime ∧ (1955 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨27, 36, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1956 + k₁ * (k₁ + 1) / 2).Prime ∧ (1956 + k₂ * (k₂ + 1) / 2).Prime ∧ (1956 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1957 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1957 + k₁ * (k₁ + 1) / 2).Prime ∧ (1957 + k₂ * (k₂ + 1) / 2).Prime ∧ (1957 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 40, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1958 + k₁ * (k₁ + 1) / 2).Prime ∧ (1958 + k₂ * (k₂ + 1) / 2).Prime ∧ (1958 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1959 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1959 + k₁ * (k₁ + 1) / 2).Prime ∧ (1959 + k₂ * (k₂ + 1) / 2).Prime ∧ (1959 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 55, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1960 + k₁ * (k₁ + 1) / 2).Prime ∧ (1960 + k₂ * (k₂ + 1) / 2).Prime ∧ (1960 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 18, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1961 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1961 + k₁ * (k₁ + 1) / 2).Prime ∧ (1961 + k₂ * (k₂ + 1) / 2).Prime ∧ (1961 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1962 + k₁ * (k₁ + 1) / 2).Prime ∧ (1962 + k₂ * (k₂ + 1) / 2).Prime ∧ (1962 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1963 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1963 + k₁ * (k₁ + 1) / 2).Prime ∧ (1963 + k₂ * (k₂ + 1) / 2).Prime ∧ (1963 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1964 + k₁ * (k₁ + 1) / 2).Prime ∧ (1964 + k₂ * (k₂ + 1) / 2).Prime ∧ (1964 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1965 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1965 + k₁ * (k₁ + 1) / 2).Prime ∧ (1965 + k₂ * (k₂ + 1) / 2).Prime ∧ (1965 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1966 + k₁ * (k₁ + 1) / 2).Prime ∧ (1966 + k₂ * (k₂ + 1) / 2).Prime ∧ (1966 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1967 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1967 + k₁ * (k₁ + 1) / 2).Prime ∧ (1967 + k₂ * (k₂ + 1) / 2).Prime ∧ (1967 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1968 + k₁ * (k₁ + 1) / 2).Prime ∧ (1968 + k₂ * (k₂ + 1) / 2).Prime ∧ (1968 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 25, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1969 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1969 + k₁ * (k₁ + 1) / 2).Prime ∧ (1969 + k₂ * (k₂ + 1) / 2).Prime ∧ (1969 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1970 + k₁ * (k₁ + 1) / 2).Prime ∧ (1970 + k₂ * (k₂ + 1) / 2).Prime ∧ (1970 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 18, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1821_1845 (n : ℕ) (hlo : 1821 ≤ n) (hhi : n ≤ 1845) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1846_1870 (n : ℕ) (hlo : 1846 ≤ n) (hhi : n ≤ 1870) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1871_1895 (n : ℕ) (hlo : 1871 ≤ n) (hhi : n ≤ 1895) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1896_1920 (n : ℕ) (hlo : 1896 ≤ n) (hhi : n ≤ 1920) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1921_1945 (n : ℕ) (hlo : 1921 ≤ n) (hhi : n ≤ 1945) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1946_1970 (n : ℕ) (hlo : 1946 ≤ n) (hhi : n ≤ 1970) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 1821 ≤ n) (hN : n ≤ 1970) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  rcases Nat.lt_or_ge n 1846 with h1846 | h1846
  · exact block_1821_1845 n hlo (Nat.lt_succ_iff.mp h1846) h0
  rcases Nat.lt_or_ge n 1871 with h1871 | h1871
  · exact block_1846_1870 n h1846 (Nat.lt_succ_iff.mp h1871) h0
  rcases Nat.lt_or_ge n 1896 with h1896 | h1896
  · exact block_1871_1895 n h1871 (Nat.lt_succ_iff.mp h1896) h0
  rcases Nat.lt_or_ge n 1921 with h1921 | h1921
  · exact block_1896_1920 n h1896 (Nat.lt_succ_iff.mp h1921) h0
  rcases Nat.lt_or_ge n 1946 with h1946 | h1946
  · exact block_1921_1945 n h1921 (Nat.lt_succ_iff.mp h1946) h0
  exact block_1946_1970 n h1946 hN h0

def H1 : Prop := ∀ n : ℕ, 1820 < n → n ≤ 1970 → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 1970 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1821 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1970
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
