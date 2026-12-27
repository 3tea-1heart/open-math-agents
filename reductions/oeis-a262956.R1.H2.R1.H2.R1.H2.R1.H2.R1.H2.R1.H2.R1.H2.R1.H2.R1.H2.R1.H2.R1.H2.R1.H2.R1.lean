import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262956.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1970 (cases in [1821, 1970]). -/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1821 : ∃ x w y : ℕ, 0 < y ∧ (1821 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1821 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1822 : ∃ x w y : ℕ, 0 < y ∧ (1822 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1822 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1823 : ∃ x w y : ℕ, 0 < y ∧ (1823 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1823 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1824 : ∃ x w y : ℕ, 0 < y ∧ (1824 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1824 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1825 : ∃ x w y : ℕ, 0 < y ∧ (1825 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1825 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1826 : ∃ x w y : ℕ, 0 < y ∧ (1826 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1826 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 40, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1827 : ∃ x w y : ℕ, 0 < y ∧ (1827 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1827 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 10, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1828 : ∃ x w y : ℕ, 0 < y ∧ (1828 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1828 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 41, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1829 : ∃ x w y : ℕ, 0 < y ∧ (1829 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1829 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 55, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1830 : ∃ x w y : ℕ, 0 < y ∧ (1830 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1830 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1831 : ∃ x w y : ℕ, 0 < y ∧ (1831 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1831 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1832 : ∃ x w y : ℕ, 0 < y ∧ (1832 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1832 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 11, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1833 : ∃ x w y : ℕ, 0 < y ∧ (1833 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1833 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 11, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1834 : ∃ x w y : ℕ, 0 < y ∧ (1834 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1834 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1835 : ∃ x w y : ℕ, 0 < y ∧ (1835 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1835 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1836 : ∃ x w y : ℕ, 0 < y ∧ (1836 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1836 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 35, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1837 : ∃ x w y : ℕ, 0 < y ∧ (1837 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1837 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 39, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1838 : ∃ x w y : ℕ, 0 < y ∧ (1838 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1838 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 38, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1839 : ∃ x w y : ℕ, 0 < y ∧ (1839 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1839 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 60, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1840 : ∃ x w y : ℕ, 0 < y ∧ (1840 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1840 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 3, 60, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1841 : ∃ x w y : ℕ, 0 < y ∧ (1841 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1841 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 7, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1842 : ∃ x w y : ℕ, 0 < y ∧ (1842 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1842 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1843 : ∃ x w y : ℕ, 0 < y ∧ (1843 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1843 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 42, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1844 : ∃ x w y : ℕ, 0 < y ∧ (1844 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1844 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1845 : ∃ x w y : ℕ, 0 < y ∧ (1845 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1845 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1846 : ∃ x w y : ℕ, 0 < y ∧ (1846 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1846 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1847 : ∃ x w y : ℕ, 0 < y ∧ (1847 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1847 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1848 : ∃ x w y : ℕ, 0 < y ∧ (1848 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1848 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 11, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1849 : ∃ x w y : ℕ, 0 < y ∧ (1849 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1849 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1850 : ∃ x w y : ℕ, 0 < y ∧ (1850 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1850 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1851 : ∃ x w y : ℕ, 0 < y ∧ (1851 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1851 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 50, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1852 : ∃ x w y : ℕ, 0 < y ∧ (1852 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1852 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1853 : ∃ x w y : ℕ, 0 < y ∧ (1853 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1853 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1854 : ∃ x w y : ℕ, 0 < y ∧ (1854 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1854 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 40, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1855 : ∃ x w y : ℕ, 0 < y ∧ (1855 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1855 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1856 : ∃ x w y : ℕ, 0 < y ∧ (1856 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1856 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 43, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1857 : ∃ x w y : ℕ, 0 < y ∧ (1857 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1857 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1858 : ∃ x w y : ℕ, 0 < y ∧ (1858 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1858 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1859 : ∃ x w y : ℕ, 0 < y ∧ (1859 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1859 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1860 : ∃ x w y : ℕ, 0 < y ∧ (1860 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1860 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 43, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1861 : ∃ x w y : ℕ, 0 < y ∧ (1861 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1861 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 3, 56, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1862 : ∃ x w y : ℕ, 0 < y ∧ (1862 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1862 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1863 : ∃ x w y : ℕ, 0 < y ∧ (1863 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1863 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1864 : ∃ x w y : ℕ, 0 < y ∧ (1864 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1864 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1865 : ∃ x w y : ℕ, 0 < y ∧ (1865 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1865 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1866 : ∃ x w y : ℕ, 0 < y ∧ (1866 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1866 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 60, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1867 : ∃ x w y : ℕ, 0 < y ∧ (1867 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1867 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 6, 60, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1868 : ∃ x w y : ℕ, 0 < y ∧ (1868 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1868 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 43, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1869 : ∃ x w y : ℕ, 0 < y ∧ (1869 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1869 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1870 : ∃ x w y : ℕ, 0 < y ∧ (1870 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1870 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1871 : ∃ x w y : ℕ, 0 < y ∧ (1871 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1871 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1872 : ∃ x w y : ℕ, 0 < y ∧ (1872 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1872 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1873 : ∃ x w y : ℕ, 0 < y ∧ (1873 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1873 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1874 : ∃ x w y : ℕ, 0 < y ∧ (1874 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1874 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 28, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1875 : ∃ x w y : ℕ, 0 < y ∧ (1875 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1875 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 43, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1876 : ∃ x w y : ℕ, 0 < y ∧ (1876 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1876 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1877 : ∃ x w y : ℕ, 0 < y ∧ (1877 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1877 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1878 : ∃ x w y : ℕ, 0 < y ∧ (1878 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1878 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1879 : ∃ x w y : ℕ, 0 < y ∧ (1879 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1879 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1880 : ∃ x w y : ℕ, 0 < y ∧ (1880 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1880 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 13, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1881 : ∃ x w y : ℕ, 0 < y ∧ (1881 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1881 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 13, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1882 : ∃ x w y : ℕ, 0 < y ∧ (1882 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1882 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 6, 60, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1883 : ∃ x w y : ℕ, 0 < y ∧ (1883 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1883 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 31, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1884 : ∃ x w y : ℕ, 0 < y ∧ (1884 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1884 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1885 : ∃ x w y : ℕ, 0 < y ∧ (1885 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1885 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1886 : ∃ x w y : ℕ, 0 < y ∧ (1886 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1886 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 43, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1887 : ∃ x w y : ℕ, 0 < y ∧ (1887 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1887 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 41, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1888 : ∃ x w y : ℕ, 0 < y ∧ (1888 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1888 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 39, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1889 : ∃ x w y : ℕ, 0 < y ∧ (1889 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1889 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 22, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1890 : ∃ x w y : ℕ, 0 < y ∧ (1890 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1890 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1891 : ∃ x w y : ℕ, 0 < y ∧ (1891 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1891 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1892 : ∃ x w y : ℕ, 0 < y ∧ (1892 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1892 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 1, 61, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1893 : ∃ x w y : ℕ, 0 < y ∧ (1893 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1893 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 1, 61, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1894 : ∃ x w y : ℕ, 0 < y ∧ (1894 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1894 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1895 : ∃ x w y : ℕ, 0 < y ∧ (1895 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1895 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 2, 61, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1896 : ∃ x w y : ℕ, 0 < y ∧ (1896 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1896 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 2, 61, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1897 : ∃ x w y : ℕ, 0 < y ∧ (1897 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1897 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1898 : ∃ x w y : ℕ, 0 < y ∧ (1898 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1898 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1899 : ∃ x w y : ℕ, 0 < y ∧ (1899 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1899 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1900 : ∃ x w y : ℕ, 0 < y ∧ (1900 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1900 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1901 : ∃ x w y : ℕ, 0 < y ∧ (1901 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1901 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1902 : ∃ x w y : ℕ, 0 < y ∧ (1902 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1902 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 51, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1903 : ∃ x w y : ℕ, 0 < y ∧ (1903 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1903 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 51, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1904 : ∃ x w y : ℕ, 0 < y ∧ (1904 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1904 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1905 : ∃ x w y : ℕ, 0 < y ∧ (1905 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1905 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 48, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1906 : ∃ x w y : ℕ, 0 < y ∧ (1906 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1906 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 48, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1907 : ∃ x w y : ℕ, 0 < y ∧ (1907 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1907 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1908 : ∃ x w y : ℕ, 0 < y ∧ (1908 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1908 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1909 : ∃ x w y : ℕ, 0 < y ∧ (1909 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1909 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1910 : ∃ x w y : ℕ, 0 < y ∧ (1910 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1910 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1911 : ∃ x w y : ℕ, 0 < y ∧ (1911 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1911 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 60, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1912 : ∃ x w y : ℕ, 0 < y ∧ (1912 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1912 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1913 : ∃ x w y : ℕ, 0 < y ∧ (1913 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1913 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1914 : ∃ x w y : ℕ, 0 < y ∧ (1914 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1914 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 59, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1915 : ∃ x w y : ℕ, 0 < y ∧ (1915 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1915 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1916 : ∃ x w y : ℕ, 0 < y ∧ (1916 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1916 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 5, 61, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1917 : ∃ x w y : ℕ, 0 < y ∧ (1917 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1917 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1918 : ∃ x w y : ℕ, 0 < y ∧ (1918 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1918 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 42, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1919 : ∃ x w y : ℕ, 0 < y ∧ (1919 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1919 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 56, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1920 : ∃ x w y : ℕ, 0 < y ∧ (1920 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1920 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 56, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1921 : ∃ x w y : ℕ, 0 < y ∧ (1921 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1921 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 18, 56, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1922 : ∃ x w y : ℕ, 0 < y ∧ (1922 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1922 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1923 : ∃ x w y : ℕ, 0 < y ∧ (1923 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1923 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1924 : ∃ x w y : ℕ, 0 < y ∧ (1924 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1924 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 36, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1925 : ∃ x w y : ℕ, 0 < y ∧ (1925 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1925 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1926 : ∃ x w y : ℕ, 0 < y ∧ (1926 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1926 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1927 : ∃ x w y : ℕ, 0 < y ∧ (1927 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1927 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1928 : ∃ x w y : ℕ, 0 < y ∧ (1928 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1928 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1929 : ∃ x w y : ℕ, 0 < y ∧ (1929 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1929 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 35, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1930 : ∃ x w y : ℕ, 0 < y ∧ (1930 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1930 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1931 : ∃ x w y : ℕ, 0 < y ∧ (1931 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1931 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1932 : ∃ x w y : ℕ, 0 < y ∧ (1932 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1932 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 5, 61, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1933 : ∃ x w y : ℕ, 0 < y ∧ (1933 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1933 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 42, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1934 : ∃ x w y : ℕ, 0 < y ∧ (1934 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1934 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1935 : ∃ x w y : ℕ, 0 < y ∧ (1935 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1935 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1936 : ∃ x w y : ℕ, 0 < y ∧ (1936 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1936 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1937 : ∃ x w y : ℕ, 0 < y ∧ (1937 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1937 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 44, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1938 : ∃ x w y : ℕ, 0 < y ∧ (1938 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1938 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 44, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1939 : ∃ x w y : ℕ, 0 < y ∧ (1939 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1939 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 44, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1940 : ∃ x w y : ℕ, 0 < y ∧ (1940 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1940 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1941 : ∃ x w y : ℕ, 0 < y ∧ (1941 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1941 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 43, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1942 : ∃ x w y : ℕ, 0 < y ∧ (1942 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1942 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 44, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1943 : ∃ x w y : ℕ, 0 < y ∧ (1943 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1943 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 44, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1944 : ∃ x w y : ℕ, 0 < y ∧ (1944 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1944 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 35, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1945 : ∃ x w y : ℕ, 0 < y ∧ (1945 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1945 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 43, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1946 : ∃ x w y : ℕ, 0 < y ∧ (1946 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1946 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 44, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1947 : ∃ x w y : ℕ, 0 < y ∧ (1947 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1947 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 44, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1948 : ∃ x w y : ℕ, 0 < y ∧ (1948 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1948 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 39, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1949 : ∃ x w y : ℕ, 0 < y ∧ (1949 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1949 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 36, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1950 : ∃ x w y : ℕ, 0 < y ∧ (1950 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1950 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1951 : ∃ x w y : ℕ, 0 < y ∧ (1951 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1951 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 44, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1952 : ∃ x w y : ℕ, 0 < y ∧ (1952 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1952 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 44, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1953 : ∃ x w y : ℕ, 0 < y ∧ (1953 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1953 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 0, 62, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1954 : ∃ x w y : ℕ, 0 < y ∧ (1954 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1954 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1955 : ∃ x w y : ℕ, 0 < y ∧ (1955 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1955 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 8, 61, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1956 : ∃ x w y : ℕ, 0 < y ∧ (1956 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1956 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1957 : ∃ x w y : ℕ, 0 < y ∧ (1957 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1957 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 44, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1958 : ∃ x w y : ℕ, 0 < y ∧ (1958 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1958 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 44, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1959 : ∃ x w y : ℕ, 0 < y ∧ (1959 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1959 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 15, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1960 : ∃ x w y : ℕ, 0 < y ∧ (1960 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1960 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 48, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1961 : ∃ x w y : ℕ, 0 < y ∧ (1961 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1961 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 48, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1962 : ∃ x w y : ℕ, 0 < y ∧ (1962 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1962 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1963 : ∃ x w y : ℕ, 0 < y ∧ (1963 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1963 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1964 : ∃ x w y : ℕ, 0 < y ∧ (1964 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1964 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 44, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1965 : ∃ x w y : ℕ, 0 < y ∧ (1965 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1965 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 44, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1966 : ∃ x w y : ℕ, 0 < y ∧ (1966 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1966 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1967 : ∃ x w y : ℕ, 0 < y ∧ (1967 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1967 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1968 : ∃ x w y : ℕ, 0 < y ∧ (1968 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1968 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 16, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1969 : ∃ x w y : ℕ, 0 < y ∧ (1969 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1969 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 43, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1970 : ∃ x w y : ℕ, 0 < y ∧ (1970 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1970 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 43, by norm_num, Or.inl (by norm_num)⟩

private theorem block_1821_1845 (n : ℕ) (hlo : 1821 ≤ n) (hhi : n ≤ 1845) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1846_1870 (n : ℕ) (hlo : 1846 ≤ n) (hhi : n ≤ 1870) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1871_1895 (n : ℕ) (hlo : 1871 ≤ n) (hhi : n ≤ 1895) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1896_1920 (n : ℕ) (hlo : 1896 ≤ n) (hhi : n ≤ 1920) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1921_1945 (n : ℕ) (hlo : 1921 ≤ n) (hhi : n ≤ 1945) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1946_1970 (n : ℕ) (hlo : 1946 ≤ n) (hhi : n ≤ 1970) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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

private theorem of_range (n : ℕ) (hlo : 1821 ≤ n) (hN : n ≤ 1970) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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

def H1 : Prop := ∀ n : ℕ, 1820 < n → n ≤ 1970 → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop := ∀ n : ℕ, 1970 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1821 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1970
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
