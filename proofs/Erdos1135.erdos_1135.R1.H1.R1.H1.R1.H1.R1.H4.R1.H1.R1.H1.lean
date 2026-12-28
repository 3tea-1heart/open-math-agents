import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
-- Credit: @walterreade (parent reduction)
-- Source: https://www.erdosproblems.com/1135
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro n _ hn _ hm
  exfalso
  have he : n % 262144 = n := Nat.mod_eq_of_lt (by omega)
  rw [he] at hm
  have hb : ∀ x ∈ ([196927, 196935, 197403, 197659, 197663, 197915, 198191, 198427, 198471, 198719, 198983, 199451, 199487, 199707, 199963, 199983, 199999, 200007, 200223, 200239, 200475, 200479, 200731, 200735, 200751, 213023, 213055] : List ℕ), 301 < x := by decide
  have := hb n hm
  omega
